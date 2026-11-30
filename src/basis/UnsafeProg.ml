(* ========================================================================= *)
(* UnsafeProg: port of HOL4 basis/UnsafeProgScript.sml (CakeML v3479).      *)
(* This module defines functions for accessing CakeML's unsafe array         *)
(* primitives, i.e. primitives that crash if the index is out of bounds.    *)
(* This is not part of the basis.                                            *)
(*                                                                           *)
(* This script defines four functions (HOL4's header):                       *)
(*   Unsafe.sub -- unsafe version of Array.sub                               *)
(*   Unsafe.update -- unsafe version of Array.update                         *)
(*   Unsafe.w8sub -- unsafe version of Word8Array.sub                        *)
(*   Unsafe.w8update -- unsafe version of Word8Array.update                  *)
(* (the script also declares Unsafe.w8xor_str, the unsafe xor of a string    *)
(* into a byte array, and translates vsub, the unsafe vector sub).           *)
(*                                                                           *)
(* HOL4's declarations verbatim (the mlstring literal of HOL4 is implode of  *)
(* the string, mk_binop is mlbasicsProg_mk_binop); the closure constants     *)
(* are Unsafe_sub_v, Unsafe_update_v, Unsafe_w8sub_v, Unsafe_w8update_v and  *)
(* Unsafe_w8xor_str_v, their definitions ml_prog_fetch "Unsafe_sub_v_def",   *)
(* .. (OCaml cannot bind Unsafe_sub_v_def).  HOL4's vsub is UnsafeProg_vsub  *)
(* (doc/names.tsv: a short name), with the CakeML name vsub                  *)
(* (next_ml_names), so its translation gives HOL4's generated names vsub_v,  *)
(* vsub_v_def, vsub_v_thm, vsub_side, vsub_side_def.  HOL4's [simp] on       *)
(* vsub_def is cake_add_simps.                                               *)
(* ========================================================================= *)

needs "misc/misc.ml";;
needs "basis/pure/mlvector.ml";;
needs "basis/basisProg.ml";;
needs "translator/ml_translatorLib.ml";;
needs "translator/ml_progLib.ml";;
needs "basis/basisFunctionsLib.ml";;

type_invention_error := true;;

translation_extends "basisProg";;

ml_prog_update (ml_prog_open_module "Unsafe");;

append_decs
  `[mlbasicsProg_mk_binop (implode "sub") Asub_unsafe;
    Dlet unknown_loc (Pvar (implode "update"))
     (Fun (implode "x") (Fun (implode "y") (Fun (implode "z")
       (App Aupdate_unsafe [Var (Short (implode "x")); Var (Short (implode "y"));
                            Var (Short (implode "z"))]))))]`;;

append_decs
  `[mlbasicsProg_mk_binop (implode "w8sub") Aw8sub_unsafe;
    Dlet unknown_loc (Pvar (implode "w8update"))
     (Fun (implode "x") (Fun (implode "y") (Fun (implode "z")
       (App Aw8update_unsafe [Var (Short (implode "x")); Var (Short (implode "y"));
                              Var (Short (implode "z"))]))))]`;;

append_decs
  `[mlbasicsProg_mk_binop (implode "w8xor_str") XorAw8Str_unsafe]`;;

(* HOL4: Definition vsub_def[simp] *)
let UnsafeProg_vsub_def = cake_def
  `UnsafeProg_vsub (v:A vector) n = sub_unsafe v n`;;
let _ = cake_add_simps [UnsafeProg_vsub_def];;

(* The translator names a function after the HOL4 name of its constant     *)
(* (ml_translatorSyntax.ml's tr_hol4_name_table, decision D4); the table    *)
(* has no row for UnsafeProg_vsub (HOL4 UnsafeProg vsub), which is added    *)
(* here, so that the generated names are HOL4's (vsub_v, vsub_side, ..).    *)
tr_hol4_name_table := ("UnsafeProg_vsub",("UnsafeProg","vsub","vsub")) :: !tr_hol4_name_table;;

next_ml_names := ["vsub"];;
let _ = translate UnsafeProg_vsub_def;;
let _ = update_precondition (tr_fetch "vsub_side_def");;

ml_prog_update (ml_prog_close_module None);;

finalise_translation ();;
