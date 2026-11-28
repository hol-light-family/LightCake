(* ========================================================================= *)
(* runtimeFFI: port of HOL4 basis/runtimeFFIScript.sml (CakeML v3479).      *)
(* Logical model of the Runtime module's exit function calls.               *)
(*                                                                           *)
(* Notes on the rendering:                                                   *)
(* - Names (doc/names.tsv): encode and decode and their theorems             *)
(*   are runtimeFFI_encode, runtimeFFI_decode, runtimeFFI_encode_11, ...;    *)
(*   HOL4's local theorem encode_11 is runtimeFFI_encode_11.                 *)
(* - HOL4's unit type is :1 and () is one; K is combin_K; word8 is byte;     *)
(*   the ffi value function List is cf_List; an mlstring literal is implode  *)
(*   of a string literal.  HOL4's simp rewrites every value of the unit      *)
(*   type to (): here that is ONCE_REWRITE_TAC[one].                         *)
(* ========================================================================= *)

needs "misc/misc.ml";;
needs "characteristic/cfHeapsBase.ml";;

type_invention_error := true;;

let ffi_exit_def = cake_def
  `ffi_exit (conf:byte list) (bytes:byte list) one =
     SOME (FFIdiverge:(1)cf_ffi_result)`;;

let ffi_exit_length = prove
 (`ffi_exit (conf:byte list) (bytes:byte list) u = SOME (FFIreturn bytes' args')
   ==> LENGTH bytes' = LENGTH bytes`,
  QCASES_ON "u" THEN RW[ffi_exit_def]);;

(* FFI part for the runtime *)

let runtimeFFI_encode_def = cake_def
  `runtimeFFI_encode = combin_K (cf_List []):1->ffi`;;

let runtimeFFI_decode_def = cake_def
  `runtimeFFI_decode = (combin_K (SOME one)):ffi->(1)option`;;

(* HOL4: encode_11 (local) *)
let runtimeFFI_encode_11 = prove
 (`!x y. runtimeFFI_encode x = runtimeFFI_encode y <=> x = y`,
  RW[runtimeFFI_encode_def] THEN ONCE_REWRITE_TAC[one] THEN REWRITE_TAC[]);;

let runtimeFFI_decode_encode = prove
 (`runtimeFFI_decode (runtimeFFI_encode cls) = SOME cls`,
  RW[runtimeFFI_decode_def; runtimeFFI_encode_def] THEN
  ONCE_REWRITE_TAC[one] THEN REWRITE_TAC[]);;

let runtime_ffi_part_def = cake_def
  `runtime_ffi_part = (runtimeFFI_encode,runtimeFFI_decode,
     [(implode "exit",ffi_exit)])`;;
