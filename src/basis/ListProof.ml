(* ========================================================================= *)
(* ListProof: port of HOL4 basis/ListProofScript.sml (CakeML v3479).        *)
(* Proofs about the module about the list type: the specification app_spec  *)
(* of List.app.                                                              *)
(*                                                                           *)
(* HOL4's tactic script step by step with the CF tools (xcf_lib.ml,          *)
(* cfTacticsLib.ml) and the kit's HOL4 tactics: Induct is HOL4_INDUCT_TAC,   *)
(* >- is THENL [t; ALL_TAC], impl_tac ANTS_TAC, HOL4's simp / rw (bossLib:   *)
(* srw_ss with ARITH_ss) are SIMP / RW with the ARITH_LIN_ss marker.  HOL4's *)
(* ^(fetch_v "List.app" st) is the closure constant List_app_v, xcf          *)
(* "List.app" st is xcf "List.app" (get_ml_prog_state ()) (the state of      *)
(* ListProg, as HOL4's st).  HOL4's EL_CONS is rich_list_EL_CONS (HOL Light  *)
(* has an EL_CONS of its own).                                               *)
(* The theorem is HOL4's Q.prove(..) |> CONV_RULE SWAP_FORALL_CONV |> Q.SPEC *)
(* `0` |> SIMP_RULE (srw_ss()) [] |> Q.GENL [`eff`,`fv`], with the same      *)
(* steps (srw_ss () is the kit's simpset of this file); HOL4's start+n+1 is  *)
(* (start + n) + 1 (HOL Light's + is right associative).                     *)
(* Notation: HOL4's app is cfApp_app, its star STAR, its ampersand          *)
(* set_sep_cond, () one; the type 'ffi ffi_proj is written out as            *)
(* (FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list).               *)
(* Local helpers (not in the kit): ARR1AUX_sort_vars (HOL4 HolKernel         *)
(* sort_vars) and ARR1AUX_SWAP_FORALL_CONV (HOL4 Conv.SWAP_FORALL_CONV).     *)
(* The specification is registered for xapp (cf_save_spec, HOL4's theory     *)
(* and name).                                                                *)
(* ========================================================================= *)

needs "misc/misc.ml";;
needs "translator/ml_translator.ml";;
needs "basis/ListProg.ml";;
needs "basis/ListProg_part2.ml";;
needs "translator/ml_translatorLib.ml";;
needs "translator/ml_progLib.ml";;
needs "characteristic/cfHeapsBase.ml";;
needs "characteristic/cfHeaps.ml";;
needs "characteristic/cfTacticsBaseLib.ml";;
needs "characteristic/cfHeapsBaseLib.ml";;
needs "characteristic/cfTacticsLib.ml";;
needs "characteristic/xcf_lib.ml";;
needs "characteristic/cfLetAuto.ml";;
needs "characteristic/cfLetAutoLib.ml";;
needs "characteristic/cfMain.ml";;

type_invention_error := true;;

cake_hol4_case_names ();;

(* HOL4: val _ = translation_extends "ListProg" *)
translation_extends "ListProg";;

(* HOL4 HolKernel sort_vars names: the variables named in names first, in    *)
(* that order, then the others in their order (Portable.pull_prefix)         *)
let ARR1AUX_sort_vars (names:string list) (vs:term list) : term list =
  let rec pull ns rest =
    match ns with
      [] -> rest
    | n::ns' ->
        (match filter (fun v -> fst (dest_var v) = n) rest with
           v::_ -> v :: pull ns' (filter (fun u -> not (u = v)) rest)
         | [] -> pull ns' rest) in
  pull names vs;;

(* HOL4 Conv.SWAP_FORALL_CONV: !x y. t = !y x. t, the bound names kept      *)
let ARR1AUX_SWAP_FORALL_CONV (tm:term) : thm =
  let x,b = dest_forall tm in
  let y,t = dest_forall b in
  let tm' = mk_forall(y,mk_forall(x,t)) in
  IMP_ANTISYM_RULE
    (DISCH tm (GEN y (GEN x (SPEC y (SPEC x (ASSUME tm))))))
    (DISCH tm' (GEN x (GEN y (SPEC x (SPEC y (ASSUME tm'))))));;

let app_spec =
  prove
   (`!l start lv (A:A->v->bool).
      LIST_TYPE A l lv /\
      (!n xv. n < LENGTH l /\ A (EL n l) xv ==>
        cfApp_app p fv [xv] (eff (start+n))
          (POSTv v. set_sep_cond (UNIT_TYPE one v) STAR (eff ((start+n)+1))))
      ==>
      cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
        List_app_v [fv; lv] (eff start)
        (POSTv v. set_sep_cond (UNIT_TYPE one v) STAR (eff (start + (LENGTH l))))`,
    (HOL4_INDUCT_TAC THEN RW[ARITH_LIN_ss; LIST_TYPE_def]) THENL
     [xcf "List.app" (get_ml_prog_state ()) THEN xmatch THEN xcon THEN xsimpl;
      ALL_TAC] THEN
    xcf "List.app" (get_ml_prog_state ()) THEN
    xmatch THEN
    xlet "POSTv v. set_sep_cond (UNIT_TYPE one v) STAR eff (start+1)" THENL
     [xapp THEN
      CONV_TAC (RESORT_EXISTS_CONV (ARR1AUX_sort_vars ["n"])) THEN
      QEXISTS_TAC "0" THEN xsimpl;
      ALL_TAC] THEN
    FIRST_X_ASSUM DRULE THEN
    DISCH_THEN (QSPEC_THEN "start+1" MP_TAC) THEN
    SIMP[ARITH_LIN_ss; ADD1] THEN
    ANTS_TAC THENL
     [RW[ARITH_LIN_ss] THEN
      FIRST_X_ASSUM (QSPEC_THEN "n+1" MP_TAC) THEN
      SIMP[ARITH_LIN_ss; rich_list_EL_CONS; PRE_SUB1];
      ALL_TAC] THEN
    STRIP_TAC THEN xapp)
  |> CONV_RULE ARR1AUX_SWAP_FORALL_CONV
  |> SPEC `0`
  |> CONV_RULE (CAKE_SIMPLIFY_CONV (srw_ss ()) [])
  |> GENL [`eff:num->(heap_part->bool)->bool`; `fv:v`];;
let _ = cf_save_spec "ListProof" "app_spec" app_spec;;
