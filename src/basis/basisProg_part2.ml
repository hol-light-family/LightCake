(* ========================================================================= *)
(* basisProg_part2: the specification part of HOL4 basis/basisProgScript.sml *)
(* (CakeML v3479), decision D2: the CF specifications of the printing        *)
(* functions of basisProg.ml, print_app_list_aux_spec, print_app_list_spec,  *)
(* print_int_spec and print_pp_spec (HOL4 lines 53-125), in HOL4's order,    *)
(* with HOL4's statements and steps (the CF tactics of                       *)
(* characteristic/cfTacticsLib.ml and cfLetAutoLib.ml).                      *)
(* ========================================================================= *)

needs "basis/basisProg.ml";;
needs "basis/TextIOProof_p4.ml";;
needs "characteristic/cfHeapsBaseLib.ml";;
needs "characteristic/cfTacticsBaseLib.ml";;
needs "characteristic/xcf_lib.ml";;
needs "characteristic/cfTacticsLib.ml";;
needs "characteristic/cfLetAutoLib.ml";;

type_invention_error := true;;

(* the program state of basisProg, which the CF tactics read (HOL4: the     *)
(* theory's own state at each specification)                                 *)
translation_extends "basisProg";;

(* Translator issue: the table of the translator's                           *)
(* saved theorems (tr_saved_thms, HOL4 save_thm) is keyed by the HOL4 name   *)
(* only, and RatProg's tostring_v_thm replaces IntProg's, so that xlet_auto  *)
(* (HOL4: DB.matchp over the ancestor theories) finds no specification of    *)
(* Int.toString. IntProg's certificate (the translator's tr_v_thms) is       *)
(* registered here under its HOL4 theory and name.                           *)
let _ = cf_save_spec "IntProg" "tostring_v_thm"
  (get_cert (get_bare_v_thm `toString:int->mlstring`));;

(* print_app_list_aux_spec (HOL4 lines 53-82, [local]): HOL4's script step   *)
(* by step. HOL4's metis_tac is ASM_MESON_TAC.                               *)
let print_app_list_aux_spec = prove
 (`!ls lv (out:A). APP_LIST_TYPE STRING_TYPE ls lv ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       print_app_list_aux_v [lv]
       (STDIO fs)
       (POSTv v. set_sep_cond (UNIT_TYPE one v) STAR
                 STDIO (TextIOProof_add_stdo 1 "stdout" fs (mlstring_concat (append ls))))`,
  (* HOL4: reverse (Cases_on `STD_streams fs`) >- (rw [STDIO_def] \\ xpull) *)
  QCASES_ON "STD_streams fs" THENL [ALL_TAC; RW[ARITH_LIN_ss; STDIO_def] THEN xpull] THEN
  (* HOL4: pop_assum mp_tac \\ simp [PULL_FORALL] \\ qid_spec_tac `fs` *)
  POP_ASSUM MP_TAC THEN SIMP[ARITH_LIN_ss; PULL_FORALL] THEN SPEC_TAC(`fs:IO_fs`,`fs:IO_fs`) THEN
  (* HOL4: reverse (Induct_on `ls`) \\ rw [APP_LIST_TYPE_def], then the     *)
  (* goals Nil, Append, List; here THENL in the order List, Append, Nil     *)
  HOL4_INDUCT_ON "ls" THEN RW[ARITH_LIN_ss; tr_fetch "APP_LIST_TYPE_def"] THENL
   [(* List *)
    xcf_with_def (ml_prog_fetch "print_app_list_aux_v_def") THEN
    xmatch THEN
    xapp THEN
    SIMP[ARITH_LIN_ss];
    (* Append *)
    xcf_with_def (ml_prog_fetch "print_app_list_aux_v_def") THEN
    xmatch THEN
    (xlet_auto THENL [xsimpl; ALL_TAC]) THEN
    xapp THEN
    (* HOL4 qmatch_goalsub_abbrev_tac (TextIOProof_p1's helper; the binding  *)
    (* is to a non-variable term, where it is HOL4's)                         *)
    BAS6SAUX_MATCH_GOALSUB_ABBREV_TAC "STDIO fs'" THEN
    (* HOL4 SWAP_EXISTS_CONV *)
    CONV_TAC (GEN_REWRITE_CONV I [SWAP_EXISTS_THM]) THEN QEXISTS_TAC "fs'" THEN xsimpl THEN
    (* HOL4 simp [Abbr `fs'`, STD_streams_add_stdout] *)
    BAS6SAUX_UNABBREV_TAC ["fs'"] THEN SIMP[ARITH_LIN_ss; STD_streams_add_stdout] THEN
    DEP_REWRITE_TAC[GEN_ALL add_stdo_o] THEN
    SIMP[ARITH_LIN_ss; concat_thm; strcat_thm] THEN
    xsimpl THEN
    (* HOL4 metis_tac *)
    ASM_MESON_TAC[STD_streams_stdout];
    (* Nil *)
    xcf_with_def (ml_prog_fetch "print_app_list_aux_v_def") THEN
    xmatch THEN xcon THEN
    DEP_REWRITE_TAC[GEN_ALL add_stdo_nil] THEN
    xsimpl THEN ASM_MESON_TAC[STD_streams_stdout]]);;
let _ = cf_save_local_spec "basisProg" "print_app_list_aux_spec" print_app_list_aux_spec;;

(* print_app_list_spec (HOL4 lines 84-94): HOL4's script step by step.       *)
let print_app_list_spec = prove
 (`!ls lv (out:A). APP_LIST_TYPE STRING_TYPE ls lv ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       print_app_list_v [lv]
       (STDIO fs)
       (POSTv v. set_sep_cond (UNIT_TYPE one v) STAR
                 STDIO (TextIOProof_add_stdo 1 "stdout" fs (mlstring_concat (append ls))))`,
  RW[ARITH_LIN_ss] THEN
  xcf_with_def (ml_prog_fetch "print_app_list_v_def") THEN
  (xlet_auto THENL [xsimpl; ALL_TAC]) THEN
  ONCE_REWRITE_TAC[GSYM str_app_list_opt_thm] THEN
  xapp_spec print_app_list_aux_spec THEN RFS[ARITH_LIN_ss]);;
let _ = cf_save_spec "basisProg" "print_app_list_spec" print_app_list_spec;;

(* print_int_spec (HOL4 lines 100-109): HOL4's script step by step. HOL4's   *)
(* ^(fetch_v "print_int" (get_ml_prog_state ())) is the closure constant     *)
(* print_int_v.                                                              *)
let print_int_spec = prove
 (`ml_INT i iv ==>
   cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
     print_int_v [iv]
     (STDIO fs)
     (POSTv v. set_sep_cond (UNIT_TYPE one v) STAR
               STDIO (TextIOProof_add_stdo 1 "stdout" fs (toString i)))`,
  STRIP_TAC THEN
  xcf "print_int" (get_ml_prog_state()) THEN
  (xlet_auto THENL [xsimpl; ALL_TAC]) THEN
  xapp THEN xsimpl);;
let _ = cf_save_spec "basisProg" "print_int_spec" print_int_spec;;

(* print_pp_spec (HOL4 lines 115-125): HOL4's script step by step. HOL4's    *)
(* ^(fetch_v "print_pp" (get_ml_prog_state ())) is the closure constant      *)
(* print_pp_v.                                                               *)
let print_pp_spec = prove
 (`!pp lv (out:A). PP_DATA_TYPE pp lv ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       print_pp_v [lv]
       (STDIO fs)
       (POSTv v. set_sep_cond (UNIT_TYPE one v) STAR
                 STDIO (TextIOProof_add_stdo 1 "stdout" fs
                          (mlstring_concat (append (pp_contents pp)))))`,
  REPEAT STRIP_TAC THEN
  xcf "print_pp" (get_ml_prog_state()) THEN
  (xlet_auto THENL [xsimpl; ALL_TAC]) THEN
  xapp THEN
  xsimpl);;
let _ = cf_save_spec "basisProg" "print_pp_spec" print_pp_spec;;
