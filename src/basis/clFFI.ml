(* ========================================================================= *)
(* clFFI: port of HOL4 basis/clFFIScript.sml (CakeML v3479).                 *)
(* Logical model of the commandline state: simply a list of mlstrings.      *)
(*                                                                           *)
(* Notes on the rendering:                                                   *)
(* - Names (doc/names.tsv): encode and decode and their theorems             *)
(*   are clFFI_encode, clFFI_decode, clFFI_encode_11, ...; the ffi value     *)
(*   function Str is cf_Str.  HOL4's local theorems encode_11 and            *)
(*   encode_decode_exists are clFFI_encode_11 and clFFI_encode_decode_exists.*)
(* - word8 is byte, n2w is word and w2n is val; an mlstring literal is       *)
(*   implode of a string literal; CHR 0 is the null character.               *)
(* - As in HOL4, ffi_get_arg_count is polymorphic in the type of the        *)
(*   arguments (only their number is used).                                  *)
(* ========================================================================= *)

needs "misc/misc.ml";;
needs "basis/pure/mlstring.ml";;
needs "characteristic/cfHeapsBase.ml";;

type_invention_error := true;;

(* a valid argument has a length that fits 16 bits and no null bytes *)

let validArg_def = cake_def
  `validArg s <=> strlen s < 256 * 256 /\ ~MEM (CHR 0) (explode s)`;;

(* there are 3 FFI functions over the commandline state: *)

let ffi_get_arg_count_def = cake_def
  `ffi_get_arg_count (conf:byte list) (bytes:byte list) (args:A list) =
     if LENGTH bytes = 2 /\ LENGTH args < 256 * 256 then
       SOME (FFIreturn [word (LENGTH args); word (LENGTH args DIV 256)] args)
     else NONE`;;

let ffi_get_arg_length_def = cake_def
  `ffi_get_arg_length (conf:byte list) (bytes:byte list) args =
     if LENGTH bytes = 2 /\ LENGTH args < 256 * 256 then
       (let index = val (EL 1 bytes) * 256 + val (EL 0 bytes) in
          if index < LENGTH args then
            SOME (FFIreturn [word (strlen (EL index args));
                             word (strlen (EL index args) DIV 256)] args)
          else NONE)
     else NONE`;;

let ffi_get_arg_def = cake_def
  `ffi_get_arg (conf:byte list) (bytes:byte list) args =
     if 2 <= LENGTH bytes then
       (let index = val (EL 1 bytes) * 256 + val (EL 0 bytes) in
        let arg = EL index args in
          if index < LENGTH args /\ strlen (EL index args) <= LENGTH bytes then
            SOME (FFIreturn (APPEND (MAP (word o ORD) (explode arg))
                                    (DROP (strlen arg) bytes)) args)
          else NONE)
     else NONE`;;

(* lengths *)

let ffi_get_arg_count_length = prove
 (`ffi_get_arg_count conf bytes (args:A list) = SOME (FFIreturn bytes' args')
   ==> LENGTH bytes' = LENGTH bytes`,
  FS[ffi_get_arg_count_def] THEN RW[] THEN FS[]);;

let ffi_get_arg_length_length = prove
 (`ffi_get_arg_length conf bytes args = SOME (FFIreturn bytes' args')
   ==> LENGTH bytes' = LENGTH bytes`,
  FS[ffi_get_arg_length_def] THEN RW[] THEN FS[]);;

let ffi_get_arg_length = prove
 (`ffi_get_arg conf bytes args = SOME (FFIreturn bytes' args')
   ==> LENGTH bytes' = LENGTH bytes`,
  FS[ffi_get_arg_def] THEN RW[] THEN FS[LENGTH_explode; ARITH_ss]);;

(* FFI part for the commandline *)

let clFFI_encode_def = cake_def
  `clFFI_encode = encode_list cf_Str`;;

(* HOL4: encode_11 (local) *)
let clFFI_encode_11 = prove
 (`!x y. clFFI_encode x = clFFI_encode y <=> x = y`,
  RW[] THEN EQ_TAC THEN FS[clFFI_encode_def] THEN RW[] THEN
  DRULE encode_list_11 THEN FS[]);;

(* HOL4: encode_decode_exists (local) *)
let clFFI_encode_decode_exists = prove
 (`?decode. !cls. decode (clFFI_encode cls) = SOME cls`,
  QEXISTS_TAC "\\f. some c. clFFI_encode c = f" THEN
  FS[clFFI_encode_11; some_EQ]);;

(* HOL4: decode_encode, new_specification of decode *)
let clFFI_decode_encode =
  new_specification ["clFFI_decode"] clFFI_encode_decode_exists;;
let _ = cake_add_simps [clFFI_decode_encode];;

let cl_ffi_part_def = cake_def
  `cl_ffi_part = (clFFI_encode,clFFI_decode,
     [(implode "get_arg_count",ffi_get_arg_count);
      (implode "get_arg_length",ffi_get_arg_length);
      (implode "get_arg",ffi_get_arg)])`;;
