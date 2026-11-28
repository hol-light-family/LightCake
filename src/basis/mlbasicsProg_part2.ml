(* ========================================================================= *)
(* mlbasicsProg_part2: the specification part of HOL4                        *)
(* basis/mlbasicsProgScript.sml (CakeML v3479), decision D2: the CF          *)
(* specifications of the reference operators of mlbasicsProg.ml, deref_spec  *)
(* and assign_spec (HOL4 lines 65-96, where ref_spec is commented out), in  *)
(* HOL4's order, with HOL4's statements and steps (the CF tactics of         *)
(* characteristic/cfTacticsLib.ml).                                          *)
(*                                                                           *)
(* HOL4's local tactic prove_ref_spec is CFT3AUX_prove_ref_spec.  HOL4's     *)
(* ^(fetch_v "op !" (get_ml_prog_state ())) and the one of "op :=" are the   *)
(* closure constants deref_v and assign_v.  Notation: HOL4's cond is        *)
(* set_sep_cond, its star STAR, () one; its irule IRULE; its fs              *)
(* RFS[ARITH_LIN_ss; ..] (HOL4's fs takes the newest assumption first, as    *)
(* the kit's RFS, and has ARITH_ss).  Each specification is registered for  *)
(* xapp and xlet_auto (cf_save_spec, HOL4's theory and name).                *)
(* ========================================================================= *)

needs "basis/mlbasicsProg.ml";;
needs "translator/ml_translator.ml";;
needs "characteristic/cf.ml";;
needs "characteristic/cfTacticsLib.ml";;

type_invention_error := true;;

(* the program state of mlbasicsProg, which the CF tactics read (HOL4: the  *)
(* theory's own state)                                                       *)
translation_extends "mlbasicsProg";;

(* HOL4: fun prove_ref_spec op_name *)
let CFT3AUX_prove_ref_spec (op_name:string) : tactic =
  REPEAT STRIP_TAC THEN
  xcf op_name (get_ml_prog_state()) THEN
  RFS[ARITH_LIN_ss; cf_ref_def; cf_deref_def; cf_assign_def] THEN IRULE local_elim THEN
  reduce_tac THEN RFS[ARITH_LIN_ss; app_ref_def; app_deref_def; app_assign_def] THEN
  xsimpl THEN RFS[ARITH_LIN_ss; UNIT_TYPE_def];;

(* HOL4: Theorem ref_spec (for "op ref") is commented out in HOL4's script *)

let deref_spec = prove
 (`!xv. cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) deref_v [rv]
          (rv ~~> xv) (POSTv yv. set_sep_cond (xv = yv) STAR rv ~~> xv)`,
  CFT3AUX_prove_ref_spec "op !");;
let _ = cf_save_spec "mlbasicsProg" "deref_spec" deref_spec;;

let assign_spec = prove
 (`!rv xv yv.
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) assign_v [rv; yv]
       (rv ~~> xv) (POSTv v. set_sep_cond (UNIT_TYPE one v) STAR rv ~~> yv)`,
  CFT3AUX_prove_ref_spec "op :=");;
let _ = cf_save_spec "mlbasicsProg" "assign_spec" assign_spec;;
