(* ========================================================================= *)
(* ag32sim: a simulator of the Silver ISA (ag32) for the output of           *)
(* bin/lightcake (export_ag32's .data_word / .code_byte listing).            *)
(*                                                                           *)
(* Plain OCaml: no HOL Light.  Two parts, each a transcription:              *)
(*                                                                           *)
(* - The machine: ag32_Decode, ag32_Run and ag32_Next of                     *)
(*   src/compiler/encoders/ag32/ag32.ml (HOL4 ag32Script.sml), and           *)
(*   ag32_Encode, used to build the machine code below.  Words are OCaml     *)
(*   ints in 0 .. 2^32-1.  The functions keep the names and the order of     *)
(*   the definitions (dfn'Normal is dfn_Normal, ...).                        *)
(*                                                                           *)
(* - The memory image the program runs in: HOL4's                            *)
(*   compiler/backend/ag32/ag32_memoryScript.sml (init_memory_words) and     *)
(*   ag32_machine_configScript.sml, at CakeML v3479 (the release the port    *)
(*   follows; neither file is ported to HOL Light).  It has the startup      *)
(*   code, the command line, standard input, the output buffer, the FFI      *)
(*   routines of the basis (in Silver machine code, transcribed from         *)
(*   ag32_ffi_*_code), the heap, the FFI jump table, and then the program's  *)
(*   code and data.                                                          *)
(*                                                                           *)
(* The machine starts at PC 0 with every register 0 and runs until the PC    *)
(* is halt_pc (targetSem's halt: register 1 is 0 for Success, otherwise      *)
(* Resource_limit_hit).  The only effect on the outside world is at          *)
(* Interrupt, where HOL4's machine appends the whole memory to io_events:    *)
(* there the simulator reads the FFI call id (the byte before the FFI        *)
(* code) and, after a successful write, copies the output buffer to file     *)
(* descriptor 1 or 2 (as ag32_ffi_mem_update describes the buffer).          *)
(*                                                                           *)
(* Departures from the model, all reported as errors:                        *)
(* - memory is memory_size (128 MB) bytes; an access outside it stops the    *)
(*   run (HOL4's memory is total; the program's addresses are inside).       *)
(* - ReservedInstr leaves the state unchanged, so the machine loops for      *)
(*   ever: the simulator stops there.                                        *)
(* - the PC must stay in the code: the startup code, the FFI routines, the   *)
(*   jump table and the program's code (the program never runs code it       *)
(*   writes: ag32 has no Install).  A wrong --ffi list ends up there.        *)
(* - FFI names must be those of FFI_codes (the basis's); HOL4's jump table   *)
(*   is unspecified for others.                                              *)
(*                                                                           *)
(* The FFI names are not in the .S file (ag32_export ignores them): give     *)
(* them with --ffi, in the compiler's order (lab_to_target's                 *)
(* find_ffi_names).  They fix the size of the jump table, so the address     *)
(* the code is loaded at.                                                    *)
(* ========================================================================= *)

let usage = {|usage: ag32sim [--ffi=NAME,...] [--max-steps=N] [--stats] PROG.S [ARG ...]

Runs PROG.S (bin/lightcake's ag32 output) on a simulated Silver machine.
Standard input is the program's stdin (empty if it is a terminal).  ARGs
are its command line, after PROG.S (the program name).

  --ffi=NAME,...   the program's FFI names, in the compiler's order
                   (default: none).  Names: get_arg_count get_arg_length
                   get_arg read write open_in open_out close, and the empty
                   name (write it as --ffi=,write for "" then write)
  --max-steps=N    stop after N instructions (exit status 3)
  --stats          print the number of instructions to stderr

Exit status: 0 the program halted with Success; 1 it halted with
Resource_limit_hit (e.g. out of heap); 2 bad arguments or input file;
3 the step limit was reached; 4 the machine stopped (reserved
instruction, memory access outside the memory, PC outside the code).
|}

(* ------------------------------------------------------------------------- *)
(* Words                                                                     *)
(* ------------------------------------------------------------------------- *)

let mask32 = 0xFFFFFFFF
let w32 x = x land mask32
let ival x = if x land 0x80000000 <> 0 then x - 0x100000000 else x
(* word_sx of a 6-bit immediate                                              *)
let sx6 v = if v land 32 <> 0 then w32 (v - 64) else v

(* ------------------------------------------------------------------------- *)
(* The datatypes of ag32.ml (funcT, shiftT, reg_immT, instruction)           *)
(* ------------------------------------------------------------------------- *)

type funcT =
    FAdd | FAddWithCarry | FSub | FCarry | FOverflow | FInc | FDec
  | FMul | FMulHU | FAnd | FOr | FXor | FEqual | FLess | FLower | FSnd

type shiftT = ShiftLL | ShiftLR | ShiftAR | ShiftRor

(* the 6-bit fields; Imm holds any int, of which Encode takes 6 bits         *)
type reg_immT = Imm of int | Reg of int

type instruction =
    Accelerator of (int * reg_immT)
  | In of int
  | Interrupt
  | Jump of (funcT * int * reg_immT)
  | JumpIfNotZero of (funcT * reg_immT * reg_immT * reg_immT)
  | JumpIfZero of (funcT * reg_immT * reg_immT * reg_immT)
  | LoadConstant of (int * bool * int)
  | LoadMEM of (int * reg_immT)
  | LoadMEMByte of (int * reg_immT)
  | LoadUpperConstant of (int * int)
  | Normal of (funcT * int * reg_immT * reg_immT)
  | Out of (funcT * int * reg_immT * reg_immT)
  | ReservedInstr
  | Shift of (shiftT * int * reg_immT * reg_immT)
  | StoreMEM of (reg_immT * reg_immT)
  | StoreMEMByte of (reg_immT * reg_immT)

let funcT2num = function
    FAdd -> 0 | FAddWithCarry -> 1 | FSub -> 2 | FCarry -> 3
  | FOverflow -> 4 | FInc -> 5 | FDec -> 6 | FMul -> 7
  | FMulHU -> 8 | FAnd -> 9 | FOr -> 10 | FXor -> 11
  | FEqual -> 12 | FLess -> 13 | FLower -> 14 | FSnd -> 15

let funcTs =
  [| FAdd; FAddWithCarry; FSub; FCarry; FOverflow; FInc; FDec; FMul;
     FMulHU; FAnd; FOr; FXor; FEqual; FLess; FLower; FSnd |]
let num2funcT n = funcTs.(n)

let shiftT2num = function
    ShiftLL -> 0 | ShiftLR -> 1 | ShiftAR -> 2 | ShiftRor -> 3
let num2shiftT n = [| ShiftLL; ShiftLR; ShiftAR; ShiftRor |].(n)

(* ------------------------------------------------------------------------- *)
(* The state (ag32_state; io_events is not kept: see interrupt below)        *)
(* ------------------------------------------------------------------------- *)

let memory_size = 128 * 1000 * 1000

exception Machine_error of string

let mem = Bytes.make memory_size '\000'
let regs = Array.make 64 0
let pc = ref 0
let carry_flag = ref false
let overflow_flag = ref false
let data_in = ref 0
let data_out = ref 0

let check_addr a =
  if a >= memory_size then
    raise (Machine_error
             (Printf.sprintf "memory access at 0x%08X, outside the %d bytes of memory"
                a memory_size))

let get_byte a = check_addr a; Char.code (Bytes.unsafe_get mem a)
let set_byte a b =
  check_addr a; Bytes.unsafe_set mem a (Char.unsafe_chr (b land 0xFF))

(* the little-endian word at a (HOL4 get_mem_word, set_mem_word)             *)
let get_mem_word a =
  get_byte a lor (get_byte (w32 (a + 1)) lsl 8) lor
  (get_byte (w32 (a + 2)) lsl 16) lor (get_byte (w32 (a + 3)) lsl 24)
let set_mem_word a w =
  set_byte a w; set_byte (w32 (a + 1)) (w lsr 8);
  set_byte (w32 (a + 2)) (w lsr 16); set_byte (w32 (a + 3)) (w lsr 24)

(* ------------------------------------------------------------------------- *)
(* The semantics of the instructions (ag32.ml, from ALU to ag32_Run)         *)
(* ------------------------------------------------------------------------- *)

let bit b = if b then 1 else 0

let alu (func, a, b) =
  match func with
    FAdd ->
      let ret = w32 (a + b) in
      carry_flag := 0x100000000 <= a + b;
      overflow_flag := ival ret <> ival a + ival b;
      ret
  | FAddWithCarry ->
      let c = bit !carry_flag in
      carry_flag := 0x100000000 <= a + b + c;
      w32 (a + b + c)
  | FSub ->
      let ret = w32 (a - b) in
      overflow_flag := ival ret <> ival a - ival b;
      ret
  | FCarry -> bit !carry_flag
  | FOverflow -> bit !overflow_flag
  | FInc -> w32 (a + 1)
  | FDec -> w32 (a - 1)
  | FMul -> w32 (a * b)       (* OCaml's product is exact modulo 2^63 *)
  | FMulHU ->
      Int64.to_int (Int64.shift_right_logical
                      (Int64.mul (Int64.of_int a) (Int64.of_int b)) 32)
  | FAnd -> a land b
  | FOr -> a lor b
  | FXor -> a lxor b
  | FEqual -> bit (a = b)
  | FLess -> bit (ival a < ival b)
  | FLower -> bit (a < b)
  | FSnd -> b

(* word_shl a (val b), word_ushr, word_ishr, word_ror                        *)
let ag32_shift (shiftOp, a, b) =
  match shiftOp with
    ShiftLL -> if b >= 32 then 0 else w32 (a lsl b)
  | ShiftLR -> if b >= 32 then 0 else a lsr b
  | ShiftAR -> if b >= 32 then (if ival a < 0 then mask32 else 0)
               else w32 (ival a asr b)
  | ShiftRor -> let k = b land 31 in w32 ((a lsr k) lor (a lsl (32 - k)))

let incPC () = pc := w32 (!pc + 4)

let ag32_norm (func, wback, out, w, a, b) =
  let v = alu (func, a, b) in
  if wback then regs.(w) <- v;
  if out then data_out := v land 0x3FF;
  incPC ()

let ri2word = function Reg i -> regs.(i) | Imm v -> sx6 (v land 63)

let dfn_LoadUpperConstant (reg, imm) =
  regs.(reg) <- (regs.(reg) land 0x7FFFFF) lor ((imm land 0x1FF) lsl 23);
  incPC ()

let dfn_LoadConstant (reg, neg, imm) =
  let v = imm land 0x7FFFFF in
  regs.(reg) <- (if neg then w32 (- v) else v);
  incPC ()

let dfn_Normal (func, w, a, b) =
  ag32_norm (func, true, false, w, ri2word a, ri2word b)

let dfn_Shift (shiftOp, w, a, b) =
  regs.(w) <- ag32_shift (shiftOp, ri2word a, ri2word b);
  incPC ()

let dfn_StoreMEM (a, b) =
  let v = ri2word a in
  let alignedAddr = ri2word b land (lnot 3) in
  set_mem_word alignedAddr v;
  incPC ()

let dfn_StoreMEMByte (a, b) =
  set_byte (ri2word b) (ri2word a);
  incPC ()

let dfn_LoadMEM (w, a) =
  let alignedAddr = ri2word a land (lnot 3) in
  regs.(w) <- get_mem_word alignedAddr;
  incPC ()

let dfn_LoadMEMByte (w, a) =
  regs.(w) <- get_byte (ri2word a);
  incPC ()

let dfn_Out (func, w, a, b) =
  ag32_norm (func, true, true, w, ri2word a, ri2word b)

let dfn_In w =
  regs.(w) <- !data_in land 3;
  incPC ()

let accelerator_f arg = ((arg lsr 16) + (arg land 0xFFFF)) land 0xFFFF

let dfn_Accelerator (w, a) =
  regs.(w) <- accelerator_f (ri2word a);
  incPC ()

let dfn_Jump (func, w, a) =
  let old_pc = !pc in
  pc := alu (func, old_pc, ri2word a);
  regs.(w) <- w32 (old_pc + 4)

let dfn_JumpIfZero (func, w, a, b) =
  let v = alu (func, ri2word a, ri2word b) = 0 in
  if v then pc := w32 (!pc + ri2word w) else incPC ()

let dfn_JumpIfNotZero (func, w, a, b) =
  let v = not (alu (func, ri2word a, ri2word b) = 0) in
  if v then pc := w32 (!pc + ri2word w) else incPC ()

(* set below: what the host does with the memory HOL4 appends to io_events   *)
let interrupt_hook = ref (fun () -> ())

let dfn_Interrupt () =
  !interrupt_hook ();
  incPC ()

exception Reserved

let ag32_Run = function
    Interrupt -> dfn_Interrupt ()
  | ReservedInstr -> raise Reserved
  | Accelerator v1 -> dfn_Accelerator v1
  | In v2 -> dfn_In v2
  | Jump v3 -> dfn_Jump v3
  | JumpIfNotZero v4 -> dfn_JumpIfNotZero v4
  | JumpIfZero v5 -> dfn_JumpIfZero v5
  | LoadConstant v6 -> dfn_LoadConstant v6
  | LoadMEM v7 -> dfn_LoadMEM v7
  | LoadMEMByte v8 -> dfn_LoadMEMByte v8
  | LoadUpperConstant v9 -> dfn_LoadUpperConstant v9
  | Normal v10 -> dfn_Normal v10
  | Out v11 -> dfn_Out v11
  | Shift v12 -> dfn_Shift v12
  | StoreMEM v13 -> dfn_StoreMEM v13
  | StoreMEMByte v14 -> dfn_StoreMEMByte v14

let decodeReg_imm (flag, v) = if flag = 0 then Reg v else Imm v

let ag32_Decode opc =
  let bits h l = (opc lsr l) land ((1 lsl (h - l + 1)) - 1) in
  let b i = opc land (1 lsl i) <> 0 in
  if not (b 31) && b 24 && bits 23 9 = 0 then
    LoadUpperConstant (bits 30 25, bits 8 0)
  else if b 31 && b 24 then
    LoadConstant (bits 30 25, b 23, bits 22 0)
  else if b 24 then ReservedInstr
  else
    let op = bits 5 0 in
    let opArg = bits 9 6 in
    let w = decodeReg_imm (bits 31 31, bits 30 25) in
    let a = decodeReg_imm (bits 23 23, bits 22 17) in
    let b = decodeReg_imm (bits 16 16, bits 15 10) in
    let func = num2funcT opArg in
    if op = 10 then JumpIfZero (func, w, a, b)
    else if op = 11 then JumpIfNotZero (func, w, a, b)
    else if op = 12 then Interrupt
    else match w with
           Imm _ -> ReservedInstr
         | Reg wi ->
             if op = 0 then Normal (func, wi, a, b)
             else if op = 1 then Shift (num2shiftT (opArg land 3), wi, a, b)
             else if op = 2 then StoreMEM (a, b)
             else if op = 3 then StoreMEMByte (a, b)
             else if op = 4 then LoadMEM (wi, a)
             else if op = 5 then LoadMEMByte (wi, a)
             else if op = 6 then Out (func, wi, a, b)
             else if op = 7 then In wi
             else if op = 8 then Accelerator (wi, a)
             else if op = 9 then Jump (func, wi, a)
             else ReservedInstr

let ag32_Next () =
  let v = !pc land (lnot 3) in
  ag32_Run (ag32_Decode (get_mem_word v))

(* ------------------------------------------------------------------------- *)
(* The encoder (ag32_Encode)                                                 *)
(* ------------------------------------------------------------------------- *)

let ri2bits = function Reg i -> i land 63 | Imm v -> 64 lor (v land 63)

let enc' (func, w, a, b, opc) =
  (ri2bits w lsl 25) lor (ri2bits a lsl 17) lor (ri2bits b lsl 10) lor
  (funcT2num func lsl 6) lor opc

let encShift (shift, w, a, b, opc) =
  (ri2bits w lsl 25) lor (ri2bits a lsl 17) lor (ri2bits b lsl 10) lor
  (shiftT2num shift lsl 6) lor opc

let ag32_Encode = function
    LoadUpperConstant (rw, c) ->
      ((rw land 63) lsl 25) lor (1 lsl 24) lor (c land 0x1FF)
  | LoadConstant (rw, neg, c) ->
      (1 lsl 31) lor ((rw land 63) lsl 25) lor (1 lsl 24) lor (bit neg lsl 23)
      lor (c land 0x7FFFFF)
  | Normal (func, w, a, b) -> enc' (func, Reg w, a, b, 0)
  | Shift (shift, w, a, b) -> encShift (shift, Reg w, a, b, 1)
  | StoreMEM (a, b) -> enc' (FAdd, Reg 0, a, b, 2)
  | StoreMEMByte (a, b) -> enc' (FAdd, Reg 0, a, b, 3)
  | LoadMEM (w, a) -> enc' (FAdd, Reg w, a, Imm 0, 4)
  | LoadMEMByte (w, a) -> enc' (FAdd, Reg w, a, Imm 0, 5)
  | Out (func, w, a, b) -> enc' (func, Reg w, a, b, 6)
  | In w -> enc' (FAdd, Reg w, Imm 0, Imm 0, 7)
  | Accelerator (w, a) -> enc' (FAdd, Reg w, a, Imm 0, 8)
  | Jump (func, w, a) -> enc' (func, Reg w, a, Imm 0, 9)
  | JumpIfZero (func, w, a, b) -> enc' (func, w, a, b, 10)
  | JumpIfNotZero (func, w, a, b) -> enc' (func, w, a, b, 11)
  | Interrupt -> enc' (FAdd, Imm 0, Imm 0, Imm 0, 12)
  | ReservedInstr -> 63

(* ------------------------------------------------------------------------- *)
(* The memory layout (ag32_memoryScript.sml)                                 *)
(* ------------------------------------------------------------------------- *)

let cline_size = 2 * 1024
let stdin_size = 5 * 1024 * 1024
let output_buffer_size = 2048
let heap_size = 80 * 1024 * 1024
let startup_code_size = 240

let ffi_codes =
  [ "", 0; "get_arg_count", 1; "get_arg_length", 2; "get_arg", 3; "read", 4;
    "write", 5; "open_in", 6; "open_out", 7; "close", 8 ]
let ffi_code_of name = List.assoc name ffi_codes

let stdin_offset = startup_code_size + 4 + cline_size
let output_offset = stdin_offset + 4 + 4 + stdin_size
let ffi_code_start_offset = output_offset + 8 + 4 + output_buffer_size + 4
let length_ag32_ffi_code = 1272
let heap_start_offset = ffi_code_start_offset + length_ag32_ffi_code
let ffi_jumps_offset = heap_start_offset + heap_size
let ffi_offset = 16                     (* lab_to_target *)

(* ------------------------------------------------------------------------- *)
(* The FFI routines (ag32_ffi_*_code), transcribed from HOL4                 *)
(* ------------------------------------------------------------------------- *)

let ag32_ffi_return_code = [
   Normal (FAdd, 1, Imm 0, Imm 0);
   Normal (FSnd, 2, Imm 0, Imm 0);
   Normal (FSnd, 3, Imm 0, Imm 0);
   Normal (FSnd, 4, Imm 0, Imm 0);
   Normal (FSnd, 5, Imm 0, Imm 0);
   Normal (FSnd, 6, Imm 0, Imm 0);
   Normal (FSnd, 7, Imm 0, Imm 0);
   Normal (FSnd, 8, Imm 0, Imm 0);
   Interrupt;
   Jump (FSnd, 0, Reg 0)]

let ag32_ffi_copy_code = [
     JumpIfZero (FSnd, Reg 2, Imm 0, Reg 1);
     LoadMEMByte (8, Reg 3);
     StoreMEMByte (Reg 8, Reg 5);
     Normal (FInc, 3, Reg 3, Imm 1);
     Normal (FInc, 5, Reg 5, Imm 1);
     Normal (FDec, 1, Reg 1, Imm 1);
     JumpIfZero (FSnd, Imm (4 * -6), Imm 0, Imm 0)]

let ag32_ffi__code =
    [
    Normal (FAdd, 5, Imm 0, Imm 0);
    Jump (FSnd, 0, Reg 0)]

let ag32_ffi_get_arg_count_main_code =
    [LoadConstant(5, false, (ffi_code_start_offset - 1));
     StoreMEMByte(Imm (ffi_code_of ("get_arg_count")), Reg 5);
     LoadConstant(5, false,  startup_code_size);
     LoadMEM(5, Reg 5);
     StoreMEMByte (Reg 5, Reg 3);
     Shift (ShiftLR, 5, Reg 5, Imm 8);
     Normal (FInc, 3, Reg 3, Imm 0);
     StoreMEMByte (Reg 5, Reg 3)]

let ag32_ffi_get_arg_count_code =
    ag32_ffi_get_arg_count_main_code
    @ ag32_ffi_return_code

let ag32_ffi_get_arg_length_setup_code =
    [LoadConstant(5, false, (ffi_code_start_offset - 1));
     StoreMEMByte(Imm (ffi_code_of ("get_arg_length")), Reg 5);
     LoadConstant(5, false, (startup_code_size + 4)); (* r5 contains pointer *)
     LoadMEMByte(6, Reg 3);
     Normal(FInc, 3, Reg 3, Imm 1);
     LoadMEMByte(7, Reg 3);
     Shift(ShiftLL, 7, Reg 7, Imm 8);
     Normal(FDec, 3, Reg 3, Imm 1);
     Normal(FInc, 6, Reg 6, Imm 1);
     Normal(FAdd, 6, Reg 6, Reg 7); (* r6 contains index+1 *)
     LoadConstant(7, false, (4 * 8))]

let ag32_ffi_get_arg_length_loop_code =
  (* decompiler version:
    [JumpIfZero (FSnd,Imm (4 * 7),Imm 0,Imm 0);
     Normal (FSnd,4,Reg 4,Imm 0);
     LoadMEMByte (8,Reg 5);
     Normal (FInc,5,Reg 5,Imm 1);
     Normal (FInc,4,Reg 4,Imm 1);
     JumpIfNotZero (FSnd,Imm (4 * -3),Imm 0,Reg 8);
     Normal (FDec,6,Reg 6,Imm 1);
     JumpIfNotZero (FSnd,Imm (4 * -6),Imm 0,Reg 6)]
  *)
    [JumpIfZero (FSnd, Reg 7, Imm 0, Reg 6);
     Normal (FSnd, 4, Reg 4, Imm 0);
     LoadMEMByte (8, Reg 5);
     Normal (FInc, 5, Reg 5, Imm 1);
     Normal (FInc, 4, Reg 4, Imm 1);
     JumpIfNotZero (FSnd, Imm (4 * -3), Imm 0, Reg 8);
     Normal (FDec, 6, Reg 6, Imm 1);
     JumpIfZero (FSnd, Imm (4 * -7), Imm 0, Imm 0)]

let ag32_ffi_get_arg_length_store_code =
    [Normal (FDec, 4, Reg 4, Imm 1);
     StoreMEMByte(Reg 4, Reg 3);
     Shift(ShiftLR, 4, Reg 4, Imm 8);
     Normal(FInc, 3, Reg 3, Imm 1);
     StoreMEMByte(Reg 4, Reg 3)]

let ag32_ffi_get_arg_length_code =
    ag32_ffi_get_arg_length_setup_code @
    ag32_ffi_get_arg_length_loop_code @
    ag32_ffi_get_arg_length_store_code @
    ag32_ffi_return_code

let ag32_ffi_get_arg_setup_code =
    [LoadConstant(5, false, (ffi_code_start_offset - 1));
     StoreMEMByte(Imm (ffi_code_of ("get_arg")), Reg 5);
     LoadConstant(5, false, (startup_code_size + 4)); (* r5 contains pointer *)
     LoadMEMByte(6, Reg 3);
     Normal(FInc, 3, Reg 3, Imm 1);
     LoadMEMByte(7, Reg 3);
     Shift(ShiftLL, 7, Reg 7, Imm 8);
     Normal(FDec, 3, Reg 3, Imm 1);
     Normal(FAdd, 6, Reg 6, Reg 7)] (* r6 contains index *)

let ag32_ffi_get_arg_find_code =
    [JumpIfZero (FSnd, Imm (4 * 6), Imm 0, Reg 6);
     LoadMEMByte (8, Reg 5);
     Normal (FInc, 5, Reg 5, Imm 1);
     JumpIfNotZero (FSnd, Imm (4 * -2), Imm 0, Reg 8);
     Normal (FDec, 6, Reg 6, Imm 1);
     JumpIfZero (FSnd, Imm (4 * -5), Imm 0, Imm 0)]

let ag32_ffi_get_arg_store_code =
    [LoadMEMByte (8, Reg 5);
     JumpIfZero (FSnd, Imm (4 * 5), Imm 0, Reg 8);
     StoreMEMByte(Reg 8, Reg 3);
     Normal(FInc, 3, Reg 3, Imm 1);
     Normal(FInc, 5, Reg 5, Imm 1);
     JumpIfZero (FSnd, Imm (4 * -5), Imm 0, Imm 0)]

let ag32_ffi_get_arg_code =
    ag32_ffi_get_arg_setup_code @
    ag32_ffi_get_arg_find_code @
    ag32_ffi_get_arg_store_code @
    ag32_ffi_return_code

let ag32_ffi_read_set_id_code =
    [LoadConstant(5, false, (ffi_code_start_offset - 1));
     StoreMEMByte(Imm (ffi_code_of ("read")), Reg 5)]

let ag32_ffi_read_check_conf_code = [
     Normal (FEqual, 6, Reg 2, Imm 8); (* r6 = (LENGTH conf = 8) *)
     Normal (FSub, 4, Reg 4, Imm 4);   (* r4 = LENGTH tll *)
     LoadMEMByte (2, Reg 1);            (* r2 = conf7 *)
     Normal (FEqual, 7, Reg 2, Imm 0); (* r7 = conf7 = 0 *)
     Normal (FAnd, 6, Reg 6, Reg 7);   (* r6 = (LENGTH conf = 8) /\ conf7 = 0 *)
     Normal (FInc, 1, Reg 1, Imm 1);   (* r1 -> conf6::conf5...conf0 *)
     LoadMEMByte (2, Reg 1);            (* r2 = conf6 *)
     Normal (FEqual, 7, Reg 2, Imm 0); (* r7 = conf6 = 0 *)
     Normal (FAnd, 6, Reg 6, Reg 7);   (* r6 = (LENGTH conf = 8) /\ conf{7..6} = 0 *)
     Normal (FInc, 1, Reg 1, Imm 1);   (* r1 -> conf5::conf4...conf0 *)
     LoadMEMByte (2, Reg 1);            (* r2 = conf5 *)
     Normal (FEqual, 7, Reg 2, Imm 0); (* r7 = conf5 = 0 *)
     Normal (FAnd, 6, Reg 6, Reg 7);   (* r6 = (LENGTH conf = 8) /\ conf{7..5} = 0 *)
     Normal (FInc, 1, Reg 1, Imm 1);   (* r1 -> conf4::conf3...conf0 *)
     LoadMEMByte (2, Reg 1);            (* r2 = conf4 *)
     Normal (FEqual, 7, Reg 2, Imm 0); (* r7 = conf4 = 0 *)
     Normal (FAnd, 6, Reg 6, Reg 7);   (* r6 = (LENGTH conf = 8) /\ conf{7..4} = 0 *)
     Normal (FInc, 1, Reg 1, Imm 1);   (* r1 -> conf3::conf2...conf0 *)
     LoadMEMByte (2, Reg 1);            (* r2 = conf3 *)
     Normal (FEqual, 7, Reg 2, Imm 0); (* r7 = conf3 = 0 *)
     Normal (FAnd, 6, Reg 6, Reg 7);   (* r6 = (LENGTH conf = 8) /\ conf{7..3} = 0 *)
     Normal (FInc, 1, Reg 1, Imm 1);   (* r1 -> conf2::conf1::conf0 *)
     LoadMEMByte (2, Reg 1);            (* r2 = conf2 *)
     Normal (FEqual, 7, Reg 2, Imm 0); (* r7 = conf2 = 0 *)
     Normal (FAnd, 6, Reg 6, Reg 7);   (* r6 = (LENGTH conf = 8) /\ conf{7..2} = 0 *)
     Normal (FInc, 1, Reg 1, Imm 1);   (* r1 -> conf1::conf0 *)
     LoadMEMByte (2, Reg 1);            (* r2 = conf1 *)
     Normal (FEqual, 7, Reg 2, Imm 0); (* r7 = conf1 = 0 *)
     Normal (FAnd, 6, Reg 6, Reg 7);   (* r6 = (LENGTH conf = 8) /\ conf{7..1} = 0 *)
     Normal (FInc, 1, Reg 1, Imm 1);   (* r1 -> conf0 *)
     LoadMEMByte (2, Reg 1);            (* r2 = conf0 *)
     Normal (FEqual, 7, Reg 2, Imm 0); (* r7 = conf0 = 0 *)
     Normal (FAnd, 6, Reg 6, Reg 7)]   (* r6 = (LENGTH conf = 8) /\ w82n conf = 0 *)

let ag32_ffi_read_load_lengths_code = [     (* r3 -> n1::n0::... *)
     LoadMEMByte (1, Reg 3);            (* r1 = [0; 0; 0; n1] *)
     Shift (ShiftLL, 1, Reg 1, Imm 8); (* r1 = [0; 0; n1; 0] *)
     Normal (FInc, 3, Reg 3, Imm 1);   (* r3 -> n0::... *)
     LoadMEMByte (8, Reg 3);            (* r8 = [0; 0; 0; n0] *)
     Normal (FXor, 1, Reg 1, Reg 8);   (* r1 = [0; 0; n1; n0] (= w22n [n1; n0]) *)
     Normal (FDec, 3, Reg 3, Imm 1);   (* r3 -> n1::n0::... *)
     LoadConstant (8, false, (stdin_offset)); (* r8 = stdin_offset *)
     LoadMEM (5, Reg 8);                (* r5 = off *)
     Normal (FAdd, 8, Reg 8, Imm 4);   (* r8 = stdin_offset + 4 *)
     LoadMEM (7, Reg 8);                (* r7 = LENGTH content *)
     Normal (FSub, 7, Reg 7, Reg 5)]   (* r7 = LENGTH content - off *)

let ag32_ffi_read_check_length_code = [
     Normal (FLower, 8, Reg 4, Reg 1); (* r8 = LENGTH tll < w22n [n1; n0] *)
     Normal (FSub, 8, Imm 1, Reg 8);   (* r8 = ~(LENGTH tll < w22n [n1; n0] *)
     Normal (FAnd, 6, Reg 6, Reg 8);   (* r6 = (LENGTH conf = 8) /\ w82n conf < 3 /\
                                                  w22n [n1; n0] <= LENGTH tll *)
     LoadConstant (4, false, 4 * 26);
     JumpIfZero (FAnd, Reg 4, Reg 6, Reg 8)]

let ag32_ffi_read_num_written_code = [
     StoreMEMByte(Imm 0, Reg 3);        (* r3 -> 0::n0::pad1::pad2::tll *)
     Normal (FInc, 3, Reg 3, Imm 1);   (* r3 -> n0::pad1::pad2::tll *)
     LoadConstant (8, false, (output_buffer_size+1)); (* r8 = output_buffer_size+1 *)
     JumpIfZero (FLess, Imm 8, Reg 8, Reg 1);  (* skip if ~(output_buffer_size+1 < w22n [n1; n0]) *)
     Normal (FSnd, 1, Reg 1, Reg 8);   (* r1 = MIN (output_buffer_size+1) n *)
     JumpIfZero (FLess, Imm 8, Reg 7, Reg 1);  (* skip if ~(LENGTH content - off < MIN (output_buffer_size+1) n) *)
     Normal (FSnd, 1, Reg 1, Reg 7);   (* r1 = MIN n (MIN (LENGTH content - off) (output_buffer_size+1)) *)
     Shift (ShiftLR, 8, Reg 1, Imm 8); (* r8 = r1 DIV 256 *)
     StoreMEMByte (Reg 8, Reg 3);       (* r3 -> k1::pad1::pad2::tll *)
     Normal (FInc, 4, Reg 3, Imm 1);   (* r4 -> pad1::pad2::tll *)
     StoreMEMByte (Reg 1, Reg 4);       (* r4 -> k0::pad2::tll *)
     Normal (FAdd, 8, Reg 5, Reg 1);   (* r8 = off + k *)
     LoadConstant (2, false,  stdin_offset); (* r2 = stdin_offset *)
     StoreMEM (Reg 8, Reg 2);           (* stdin pointer updated *)
     Normal (FAdd, 2, Reg 2, Imm 8);   (* r2 -> stdin *)
     Normal (FAdd, 3, Reg 2, Reg 5);   (* r3 -> DROP off stdin *)
     Normal (FAdd, 5, Reg 4, Imm 2);   (* r5 -> tll *)
     LoadConstant (2, false, 4 * 8)]

let ag32_ffi_read_code =
     ag32_ffi_read_set_id_code @
     ag32_ffi_read_check_conf_code @
     ag32_ffi_read_load_lengths_code @
     ag32_ffi_read_check_length_code @
     ag32_ffi_read_num_written_code @
     ag32_ffi_copy_code @
     [ StoreMEMByte (Imm 1, Reg 3) ] @
     ag32_ffi_return_code

(* the entry points of the FFI routines, relative to ffi_code_start_offset
   (HOL4 ag32_ffi_*_entrypoint; the routine of "" is first) *)
let ag32_ffi__entrypoint = 0
let ag32_ffi_get_arg_count_entrypoint =
  ag32_ffi__entrypoint + 4 * List.length ag32_ffi__code
let ag32_ffi_get_arg_length_entrypoint =
  ag32_ffi_get_arg_count_entrypoint + 4 * List.length ag32_ffi_get_arg_count_code
let ag32_ffi_get_arg_entrypoint =
  ag32_ffi_get_arg_length_entrypoint + 4 * List.length ag32_ffi_get_arg_length_code
let ag32_ffi_read_entrypoint =
  ag32_ffi_get_arg_entrypoint + 4 * List.length ag32_ffi_get_arg_code
let ag32_ffi_write_entrypoint =
  ag32_ffi_read_entrypoint + 4 * List.length ag32_ffi_read_code

let ag32_ffi_write_set_id_code =
    [Jump (FAdd, 5, Imm 4);
     LoadConstant(6, false, (ag32_ffi_write_entrypoint + 4));
     Normal (FSub, 5, Reg 5, Reg 6);   (* r5 = ffi_code_start_offset *)
     Normal (FDec, 5, Reg 5, Imm 0);
     StoreMEMByte(Imm (ffi_code_of ("write")), Reg 5)]

let ag32_ffi_write_check_conf_code = [
     Normal (FEqual, 6, Reg 2, Imm 8); (* r6 = (LENGTH conf = 8) *)
     Normal (FSub, 4, Reg 4, Imm 4);   (* r4 = LENGTH tll *)
     LoadMEMByte (2, Reg 1);            (* r2 = conf7 *)
     Normal (FEqual, 7, Reg 2, Imm 0); (* r7 = conf7 = 0 *)
     Normal (FAnd, 6, Reg 6, Reg 7);   (* r6 = (LENGTH conf = 8) /\ conf7 = 0 *)
     Normal (FInc, 1, Reg 1, Imm 1);   (* r1 -> conf6::conf5...conf0 *)
     LoadMEMByte (2, Reg 1);            (* r2 = conf6 *)
     Normal (FEqual, 7, Reg 2, Imm 0); (* r7 = conf6 = 0 *)
     Normal (FAnd, 6, Reg 6, Reg 7);   (* r6 = (LENGTH conf = 8) /\ conf{7..6} = 0 *)
     Normal (FInc, 1, Reg 1, Imm 1);   (* r1 -> conf5::conf4...conf0 *)
     LoadMEMByte (2, Reg 1);            (* r2 = conf5 *)
     Normal (FEqual, 7, Reg 2, Imm 0); (* r7 = conf5 = 0 *)
     Normal (FAnd, 6, Reg 6, Reg 7);   (* r6 = (LENGTH conf = 8) /\ conf{7..5} = 0 *)
     Normal (FInc, 1, Reg 1, Imm 1);   (* r1 -> conf4::conf3...conf0 *)
     LoadMEMByte (2, Reg 1);            (* r2 = conf4 *)
     Normal (FEqual, 7, Reg 2, Imm 0); (* r7 = conf4 = 0 *)
     Normal (FAnd, 6, Reg 6, Reg 7);   (* r6 = (LENGTH conf = 8) /\ conf{7..4} = 0 *)
     Normal (FInc, 1, Reg 1, Imm 1);   (* r1 -> conf3::conf2...conf0 *)
     LoadMEMByte (2, Reg 1);            (* r2 = conf3 *)
     Normal (FEqual, 7, Reg 2, Imm 0); (* r7 = conf3 = 0 *)
     Normal (FAnd, 6, Reg 6, Reg 7);   (* r6 = (LENGTH conf = 8) /\ conf{7..3} = 0 *)
     Normal (FInc, 1, Reg 1, Imm 1);   (* r1 -> conf2::conf1::conf0 *)
     LoadMEMByte (2, Reg 1);            (* r2 = conf2 *)
     Normal (FEqual, 7, Reg 2, Imm 0); (* r7 = conf2 = 0 *)
     Normal (FAnd, 6, Reg 6, Reg 7);   (* r6 = (LENGTH conf = 8) /\ conf{7..2} = 0 *)
     Normal (FInc, 1, Reg 1, Imm 1);   (* r1 -> conf1::conf0 *)
     LoadMEMByte (2, Reg 1);            (* r2 = conf1 *)
     Normal (FEqual, 7, Reg 2, Imm 0); (* r7 = conf1 = 0 *)
     Normal (FAnd, 6, Reg 6, Reg 7);   (* r6 = (LENGTH conf = 8) /\ conf{7..1} = 0 *)
     Normal (FInc, 1, Reg 1, Imm 1);   (* r1 -> conf0 *)
     LoadMEMByte (2, Reg 1);            (* r2 = conf0 *)
     Normal (FLess, 7, Reg 2, Imm 3);  (* r7 = conf0 < 3 *)
     Normal (FAnd, 6, Reg 6, Reg 7);   (* r6 = (LENGTH conf = 8) /\ w82n conf < 3 *)
     Normal (FLess, 7, Imm 0, Reg 2);  (* r7 = 0 < conf0 *)
     Normal (FAnd, 6, Reg 6, Reg 7)]   (* r6 = (LENGTH conf = 8) /\ 0 < w82n conf < 3 *)

let ag32_ffi_write_load_noff_code = [       (* r3 -> n1::n0::off1::off0::... *)
     LoadMEMByte (1, Reg 3);            (* r1 = [0; 0; 0; n1] *)
     Shift (ShiftLL, 1, Reg 1, Imm 8); (* r1 = [0; 0; n1; 0] *)
     Normal (FInc, 3, Reg 3, Imm 1);   (* r3 -> n0::off1::off0::... *)
     LoadMEMByte (8, Reg 3);            (* r8 = [0; 0; 0; n0] *)
     Normal (FXor, 1, Reg 1, Reg 8);   (* r1 = [0; 0; n1; n0] (= w22n [n1; n0]) *)
     Normal (FInc, 3, Reg 3, Imm 1);   (* r3 -> off1::off0::... *)
     LoadMEMByte (7, Reg 3);            (* r7 = [0; 0; 0; off1] *)
     Shift (ShiftLL, 7, Reg 7, Imm 8); (* r7 = [0; 0; off1; 0] *)
     Normal (FInc, 3, Reg 3, Imm 1);   (* r3 -> off0::... *)
     LoadMEMByte (8, Reg 3);            (* r8 = [0; 0; 0; off0] *)
     Normal (FXor, 7, Reg 7, Reg 8);   (* r7 = [0; 0; off1; off0] (= w22n [off1; off0]) *)
     Normal (FSub, 3, Reg 3, Imm 3)]   (* r3 -> n1::n0::off1::off0::... *)

let ag32_ffi_write_check_lengths_code = [
     Normal (FLower, 8, Reg 4, Reg 7); (* r8 = LENGTH tll < w22n [off1; off0] *)
     Normal (FSub, 8, Imm 1, Reg 8);   (* r8 = ~(LENGTH tll < w22n [off1; off0] *)
     Normal (FAnd, 6, Reg 6, Reg 8);   (* r6 = (LENGTH conf = 8) /\ w82n conf < 3 /\
                                                  w22n [off1; off0] <= LENGTH tll *)
     Normal (FSub, 4, Reg 4, Reg 7);   (* r4 = LENGTH tll - w22n [off1; off0] *)
     Normal (FLower, 8, Reg 4, Reg 1); (* r8 = LENGTH tll - w22n [off1; off0] < w22n [n1; n0] *)
     Normal (FSub, 8, Imm 1, Reg 8);   (* r8 = ~(LENGTH tll - w22n [off1; off0] < w22n [n1; n0] *)
     LoadConstant(4, false, ((ffi_code_start_offset - 1) - output_offset));
     Normal (FSub, 5, Reg 5, Reg 4);   (* r5 = output_offset *)
     LoadConstant (4, false, 4 * 34);
     JumpIfZero (FAnd, Reg 4, Reg 6, Reg 8)]

let ag32_ffi_write_write_header_code = [
     StoreMEM (Imm 0, Reg 5);
     Normal (FAdd, 5, Reg 5, Imm 4);   (* r5 = output_offset + 4 *)
     Shift (ShiftLL, 2, Reg 2, Imm 24);(* r2 = [conf0; 0; 0; 0] *)
     StoreMEM (Reg 2, Reg 5);
     Normal (FAdd, 5, Reg 5, Imm 4);   (* r5 = output_offset + 8 *)
     StoreMEMByte (Imm 0, Reg 5);
     Normal (FInc, 5, Reg 5, Imm 1);   (* r5 = output_offset + 9 *)
     StoreMEMByte (Imm 0, Reg 5);
     Normal (FInc, 5, Reg 5, Imm 1);   (* r5 = output_offset + 10 *)
     Shift (ShiftLR, 2, Reg 1, Imm 8); (* r2 = [0; 0; 0; n1] *)
     StoreMEMByte (Reg 2, Reg 5);
     Normal (FInc, 5, Reg 5, Imm 1);   (* r5 = output_offset + 11 *)
     StoreMEMByte (Reg 1, Reg 5);
     Normal (FInc, 5, Reg 5, Imm 1);   (* r5 = output_offset + 12 *)
     StoreMEMByte (Imm 0, Reg 3)]

let ag32_ffi_write_num_written_code = [
     (* calculate k and write to mutable array *)
     Normal (FInc, 3, Reg 3, Imm 1);   (* r3 -> n0::off1::off0::tll *)
     LoadConstant (8, false,  output_buffer_size); (* r8 = output_buffer_size *)
     JumpIfZero (FLess, Imm 8, Reg 8, Reg 1);  (* skip if ~(output_buffer_size < w22n [n1; n0]) *)
     Normal (FSnd, 1, Reg 1, Reg 8);   (* r1 = MIN output_buffer_size (w22n [n1; n0]) *)
     Shift (ShiftLR, 8, Reg 1, Imm 8); (* r8 = r1 DIV 256 *)
     StoreMEMByte (Reg 8, Reg 3);
     Normal (FInc, 3, Reg 3, Imm 1);   (* r3 -> off1::off0::tll *)
     StoreMEMByte (Reg 1, Reg 3);
     Normal (FAdd, 3, Reg 3, Imm 2);
     Normal (FAdd, 3, Reg 3, Reg 7);   (* r3 -> DROP off tll *)
     LoadConstant (2, false, 4 * 9)]

let ag32_ffi_write_code =
     ag32_ffi_write_set_id_code @
     ag32_ffi_write_check_conf_code @
     ag32_ffi_write_load_noff_code @
     ag32_ffi_write_check_lengths_code @
     ag32_ffi_write_write_header_code @
     ag32_ffi_write_num_written_code @
     ag32_ffi_copy_code @
     [ (* error case *)
      StoreMEMByte (Imm 1, Reg 3);
      StoreMEMByte (Imm 1, Reg 5) ] @
     ag32_ffi_return_code

let ag32_ffi_open_in_entrypoint =
  ag32_ffi_write_entrypoint + 4 * List.length ag32_ffi_write_code

let ag32_ffi_fail_code ffiname =
    [LoadConstant(5, false, (ffi_code_start_offset - 1));
     StoreMEMByte(Imm (ffi_code_of ffiname), Reg 5);
     StoreMEMByte(Imm 1, Reg 3)]

let ag32_ffi_open_in_code = ag32_ffi_fail_code "open_in" @ ag32_ffi_return_code

let ag32_ffi_open_out_code = ag32_ffi_fail_code "open_out" @ ag32_ffi_return_code

let ag32_ffi_close_code = ag32_ffi_fail_code "close" @ ag32_ffi_return_code

let ag32_ffi_open_out_entrypoint =
  ag32_ffi_open_in_entrypoint + 4 * List.length ag32_ffi_open_in_code
let ag32_ffi_close_entrypoint =
  ag32_ffi_open_out_entrypoint + 4 * List.length ag32_ffi_open_out_code

let ffi_entrypoints = [
  "", ag32_ffi__entrypoint;
  "get_arg_count", ag32_ffi_get_arg_count_entrypoint;
  "get_arg_length", ag32_ffi_get_arg_length_entrypoint;
  "get_arg", ag32_ffi_get_arg_entrypoint;
  "read", ag32_ffi_read_entrypoint;
  "write", ag32_ffi_write_entrypoint;
  "open_in", ag32_ffi_open_in_entrypoint;
  "open_out", ag32_ffi_open_out_entrypoint;
  "close", ag32_ffi_close_entrypoint ]

let ag32_ffi_code =
  List.map ag32_Encode
    (ag32_ffi__code @
     ag32_ffi_get_arg_count_code @
     ag32_ffi_get_arg_length_code @
     ag32_ffi_get_arg_code @
     ag32_ffi_read_code @
     ag32_ffi_write_code @
     ag32_ffi_open_in_code @
     ag32_ffi_open_out_code @
     ag32_ffi_close_code)

(* HOL4 LENGTH_ag32_ffi_code_check                                           *)
let () = assert (4 * List.length ag32_ffi_code = length_ag32_ffi_code)

(* ------------------------------------------------------------------------- *)
(* The FFI jump table (ag32_ffi_jumps) and the startup code                  *)
(* ------------------------------------------------------------------------- *)

let index_of x l =
  let rec go i = function [] -> raise Not_found | y :: r -> if x = y then i else go (i + 1) r in
  go 0 l

let mk_jump_ag32_code ffi_names name =
  let index = index_of name ffi_names in
  let entrypoint = List.assoc name ffi_entrypoints in
  let dist_to_ffi_code =
    8 + ffi_offset * (List.length ffi_names - 1 - index) +
    heap_size + length_ag32_ffi_code - entrypoint in
  [ag32_Encode (LoadConstant (5, false, dist_to_ffi_code land 0x7FFFFF));
   ag32_Encode (LoadUpperConstant (5, (dist_to_ffi_code lsr 23) land 0x1FF));
   ag32_Encode (Jump (FSub, 5, Reg 5));
   0]

let ccache_jump_ag32_code = [ag32_Encode (Jump (FSnd, 0, Reg 0)); 0; 0; 0]
let halt_jump_ag32_code = [ag32_Encode (Jump (FAdd, 0, Imm 0)); 0; 0; 0]

let ag32_ffi_jumps ffi_names =
  List.concat_map (mk_jump_ag32_code ffi_names) (List.rev ffi_names) @
  ccache_jump_ag32_code @ halt_jump_ag32_code

let code_start_offset num_ffis = ffi_jumps_offset + ffi_offset * (2 + num_ffis)

(* ag32_target's ag32_constant (r, v)                                        *)
let ag32_constant (r, v) =
  if -0x7FFFFF <= ival v && ival v < 0x7FFFFF then
    let (b, n) = if 0 <= ival v then (false, v) else (true, w32 (- v)) in
    [LoadConstant (r, b, n land 0x7FFFFF)]
  else
    [LoadConstant (r, false, v land 0x7FFFFF); LoadUpperConstant (r, (v lsr 23) land 0x1FF)]

(* startup_asm_code, encoded by ag32_target's ag32_enc: Const r i is
   ag32_constant (r, i); Arith (Binop Add r1 r2 (Reg r3)) is Normal (fAdd,
   r1, Reg r2, Reg r3); Mem Store r1 (Addr r2 a) (a small) is Normal (fAdd,
   63, Reg r2, Imm a) then StoreMEM (Reg r1, Reg 63); JumpReg r is Jump
   (fSnd, 63, Reg r). *)
let startup_code num_ffis code_length bitmaps_length =
  let const r i = ag32_constant (r, w32 i) in
  let add r1 r2 r3 = [Normal (FAdd, r1, Reg r2, Reg r3)] in
  let store r1 r2 a = [Normal (FAdd, 63, Reg r2, Imm a); StoreMEM (Reg r1, Reg 63)] in
  List.map ag32_Encode (List.concat [
    const 2 heap_start_offset;
    const 4 (code_start_offset num_ffis);
    const 1 code_length;
    add 4 4 1;
    store 4 2 0;
    store 4 2 12;
    store 4 2 16;
    const 1 bitmaps_length;
    add 4 1 4;
    store 4 2 4;
    store 4 2 8;
    const 1 heap_size;
    add 4 2 1;
    const 1 (code_start_offset num_ffis);
    [Jump (FSnd, 63, Reg 1)]])

(* ------------------------------------------------------------------------- *)
(* The initial memory (init_memory_words); the rest of memory is 0           *)
(* ------------------------------------------------------------------------- *)

exception Bad_input of string
let bad fmt = Printf.ksprintf (fun s -> raise (Bad_input s)) fmt

let init_memory code data ffi_names cl stdin =
  let put_words a ws = List.iteri (fun i w -> set_mem_word (a + 4 * i) w) ws in
  let put_string a s = String.iteri (fun i c -> set_byte (a + i) (Char.code c)) s in
  let num_ffis = List.length ffi_names in
  let startup = startup_code num_ffis (String.length code) (4 * List.length data) in
  if 4 * List.length startup > startup_code_size then bad "startup code too long";
  put_words 0 startup;
  (* the command line: the count, then each argument with a 0 byte *)
  let cline = String.concat "" (List.map (fun s -> s ^ "\000") cl) in
  if String.length cline > cline_size then
    bad "command line too long (%d bytes, at most %d)" (String.length cline) cline_size;
  set_mem_word startup_code_size (List.length cl);
  put_string (startup_code_size + 4) cline;
  (* stdin: the pointer (0), the length, the contents *)
  if String.length stdin > stdin_size then
    bad "standard input too long (%d bytes, at most %d)" (String.length stdin) stdin_size;
  set_mem_word stdin_offset 0;
  set_mem_word (stdin_offset + 4) (String.length stdin);
  put_string (stdin_offset + 8) stdin;
  put_words ffi_code_start_offset ag32_ffi_code;
  put_words ffi_jumps_offset (ag32_ffi_jumps ffi_names);
  let cs = code_start_offset num_ffis in
  if cs + String.length code + 4 * List.length data > memory_size then
    bad "program too large for the memory (%d bytes of code, %d data words)"
      (String.length code) (List.length data);
  put_string cs code;
  put_words (cs + String.length code) data

(* ------------------------------------------------------------------------- *)
(* The output: at Interrupt, after a successful write                        *)
(* ------------------------------------------------------------------------- *)

(* ag32_ffi_mem_update: a write that succeeds puts conf (8 bytes, the file
   descriptor last), 0, 0, n1, n0 and then the min n output_buffer_size bytes
   written at output_offset; one that fails puts 1 at output_offset. *)
let host_interrupt () =
  if get_byte (ffi_code_start_offset - 1) = ffi_code_of "write"
     && get_byte output_offset = 0 then begin
    let fd = get_byte (output_offset + 7) in
    let n = get_byte (output_offset + 10) * 256 + get_byte (output_offset + 11) in
    let k = min n output_buffer_size in
    let s = Bytes.sub_string mem (output_offset + 12) k in
    match fd with
      1 -> print_string s
    | 2 -> flush stdout; prerr_string s; flush stderr
    | _ -> ()
  end

(* ------------------------------------------------------------------------- *)
(* The input file                                                            *)
(* ------------------------------------------------------------------------- *)

let read_file name =
  try
    let ic = open_in_bin name in
    let s = really_input_string ic (in_channel_length ic) in
    close_in ic; s
  with Sys_error e -> bad "%s" e

let read_all ic =
  let b = Buffer.create 65536 in
  (try while true do Buffer.add_channel b ic 1 done with End_of_file -> ());
  Buffer.contents b

(* the code bytes and the data words of export_ag32's listing                *)
let parse_listing name text =
  let code = Buffer.create 65536 and data = ref [] in
  let items prefix line =
    let n = String.length prefix in
    String.split_on_char ',' (String.sub line n (String.length line - n)) in
  let num lineno s =
    match int_of_string_opt (String.trim s) with
      Some v when v >= 0 -> v
    | _ -> bad "%s:%d: bad number %S" name lineno s in
  List.iteri (fun i line ->
      let lineno = i + 1 in
      let starts p = String.length line >= String.length p &&
                     String.sub line 0 (String.length p) = p in
      if String.trim line = "" then ()
      else if starts ".code_byte " then
        List.iter (fun s -> let v = num lineno s in
                    if v > 0xFF then bad "%s:%d: byte out of range" name lineno;
                    Buffer.add_char code (Char.chr v))
          (items ".code_byte " line)
      else if starts ".data_word " then
        List.iter (fun s -> let v = num lineno s in
                    if v > mask32 then bad "%s:%d: word out of range" name lineno;
                    data := v :: !data)
          (items ".data_word " line)
      else bad "%s:%d: not a .code_byte or .data_word line" name lineno)
    (String.split_on_char '\n' text);
  let code = Buffer.contents code in
  if String.length code mod 4 <> 0 then
    bad "%s: the code is %d bytes, not a multiple of 4" name (String.length code);
  (code, List.rev !data)

(* ------------------------------------------------------------------------- *)
(* Main                                                                      *)
(* ------------------------------------------------------------------------- *)

let () =
  let ffi_names = ref [] and max_steps = ref (-1) and stats = ref false in
  let rec opts = function
      a :: r when String.length a > 6 && String.sub a 0 6 = "--ffi=" ->
        ffi_names := String.split_on_char ',' (String.sub a 6 (String.length a - 6));
        opts r
    | "--ffi=" :: r -> ffi_names := []; opts r
    | a :: r when String.length a > 12 && String.sub a 0 12 = "--max-steps=" ->
        (match int_of_string_opt (String.sub a 12 (String.length a - 12)) with
           Some n when n >= 0 -> max_steps := n
         | _ -> prerr_string usage; exit 2);
        opts r
    | "--stats" :: r -> stats := true; opts r
    | ("--help" | "-h") :: _ -> print_string usage; exit 0
    | a :: _ when String.length a > 1 && a.[0] = '-' ->
        Printf.eprintf "ag32sim: unknown option %s\n%s" a usage; exit 2
    | l -> l in
  let prog, args =
    match opts (List.tl (Array.to_list Sys.argv)) with
      p :: a -> (p, a)
    | [] -> prerr_string usage; exit 2 in
  let steps = ref 0 in
  let status =
    try
      List.iter (fun n -> if not (List.mem_assoc n ffi_codes) then
                    bad "FFI name %S is not one of ag32's (FFI_codes)" n) !ffi_names;
      let (code, data) = parse_listing prog (read_file prog) in
      let stdin = if Unix.isatty Unix.stdin then "" else read_all stdin in
      init_memory code data !ffi_names (prog :: args) stdin;
      interrupt_hook := host_interrupt;
      let halt_pc = code_start_offset (List.length !ffi_names) - ffi_offset in
      let max = !max_steps in
      (* where instructions are: the startup code, the FFI routines, and the
         jump table with the program's code *)
      let code_end = halt_pc + ffi_offset + String.length code in
      let in_code a =
        a < startup_code_size || (ffi_code_start_offset <= a && a < heap_start_offset)
        || (ffi_jumps_offset <= a && a < code_end) in
      (try
         while !pc <> halt_pc do
           if !steps = max then raise Exit;
           if not (in_code !pc) then
             raise (Machine_error "the PC is outside the code (are the --ffi names right?)");
           ag32_Next ();
           incr steps
         done;
         if regs.(1) = 0 then 0
         else (flush stdout; prerr_endline "ag32sim: halted with Resource_limit_hit"; 1)
       with
         Exit ->
           flush stdout;
           Printf.eprintf "ag32sim: step limit (%d) reached at PC 0x%08X\n" max !pc; 3
       | Reserved ->
           flush stdout;
           Printf.eprintf "ag32sim: reserved instruction 0x%08X at PC 0x%08X\n"
             (get_mem_word (!pc land lnot 3)) !pc; 4
       | Machine_error e ->
           flush stdout; Printf.eprintf "ag32sim: %s (PC 0x%08X)\n" e !pc; 4)
    with Bad_input e -> flush stdout; Printf.eprintf "ag32sim: %s\n" e; 2 in
  flush stdout;
  if !stats then Printf.eprintf "ag32sim: %d instructions\n" !steps;
  exit status
