(* ========================================================================= *)
(* cfMain: port of HOL4 characteristic/cfMainScript.sml (CakeML v3479).      *)
(* The following section culminates in call_main_thm2 which takes a spec    *)
(* and some aspects of the current state, and proves a Semantics_prog        *)
(* statement.  It also proves call_FFI_rel^* between the initial state, and *)
(* the state after creating the prog and then calling the main function -   *)
(* this is useful for theorizing about the output of the program.           *)
(*                                                                           *)
(* Notation as in characteristic/cfHeapsBase.ml (STAR for HOL4's star,       *)
(* set_sep_cond for its ampersand and cond, POSTv and POSTf binders); HOL4's *)
(* app, lookup_var and call_FFI_rel^* are cfApp_app, ml_lookup_var and RTC   *)
(* call_FFI_rel; () is one; 'ffi semanticPrimitives$state and 'ffi ffi_proj  *)
(* are written out as (FFI)state and                                         *)
(* (FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list).  HOL4's        *)
(* statements keep their free variables.  HOL4's SML term ^main_call (made   *)
(* by its function mk_main_call from the variable fname) is written out:     *)
(* Dlet unknown_loc (Pcon NONE []) (App Opapp [Var (Short fname); Con NONE   *)
(* []]); mk_main_call itself is not ported here (basis_ffi has a copy).      *)
(* ========================================================================= *)

needs "semantics/semanticPrimitives.ml";;
needs "translator/ml_translator.ml";;
needs "translator/ml_prog.ml";;
needs "characteristic/cfHeaps.ml";;
needs "characteristic/cf.ml";;
needs "semantics/proofs/evaluateProps.ml";;
needs "semantics/evaluate.ml";;
needs "translator/evaluate_dec.ml";;

type_invention_error := true;;

let call_main_thm1 = prove
 (`Decls env1 (st1:(FFI)state) prog env2 st2 ==>
   ml_lookup_var fname env2 = SOME fv ==>
   cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) fv
     [Conv NONE []] P (POSTv uv. set_sep_cond (UNIT_TYPE one uv) STAR Q) ==>
   SPLIT (st2heap p st2) (h1,h2) /\ P h1 ==>
   ?st3.
     Decls env1 st1
       (SNOC (Dlet unknown_loc (Pcon NONE []) (App Opapp [Var (Short fname); Con NONE []]))
          prog) env2 st3 /\
     (?h3 h4. SPLIT3 (st2heap p st3) (h3,h2,h4) /\ Q h3)`,
  RW[LISTAUX_SNOC_APPEND; Decls_APPEND; PULL_EXISTS] THEN
  (* HOL4 unfolds the main call's evaluation in the goal at this point (simp     *)
  (* with Decls_def, fs with evaluate_dec_list_def, evaluate_def and the case    *)
  (* equations) and finds the witnesses with asm_exists_tac at the end; here    *)
  (* the assumptions get HOL4's steps, the witnesses are given, and then the    *)
  (* main call is evaluated with the same definitions.                           *)
  RULE_ASSUM_TAC (REWRITE_RULE[ml_lookup_var_def; cfApp_app_def; cfApp_app_basic_def]) THEN
  FIRST_X_ASSUM DRULE THEN FS[] THEN STRIP_TAC THEN FS[] THEN
  FS[POSTv_def; POST_def] THEN
  QCASES_ON "r" THEN FS[cond_STAR] THEN FS[set_sep_cond_def] THEN
  FS[UNIT_TYPE_def] THEN RVEQ_TAC THEN FS[] THEN
  FS[ml_Decls_def; evaluate_to_heap_def; evaluate_ck_def] THEN
  DRULE evaluate_add_to_clock THEN
  DISCH_THEN (QSPEC_THEN "ck2" MP_TAC) THEN SIMP[] THEN
  QPAT_X_ASSUM "_ env1 prog = _" ASSUME_TAC THEN
  DRULE evaluate_dec_list_add_to_clock THEN
  DISCH_THEN (QSPEC_THEN "ck" MP_TAC) THEN SIMP[] THEN
  REPEAT STRIP_TAC THEN
  QBY "evaluate_dec_list (state_clock_fupd (combin_K (ck + ck1)) st1) env1 prog =
       (state_clock_fupd (combin_K (ck + ck2)) st2,Rval env2)" (FS[ADD_SYM]) THEN
  QBY "evaluate (state_clock_fupd (combin_K ((ck + ck2 + 1) - 1)) st2) env [exp] =
       (state_clock_fupd (combin_K (ck2 + state_clock st'))
          (state_clock_fupd (combin_K (state_clock st2)) st'),Rval [Conv NONE []])"
    (FS[ADD_SUB; ADD_ASSOC] THEN FS[ADD_SYM]) THEN
  MAP_EVERY EXISTS_TAC
    [`state_clock_fupd (combin_K (state_clock (st2:(FFI)state))) (st':(FFI)state)`;
     `h_f:heap`; `h_g:heap`; `env2:v sem_env`;
     `sem_env_REC (alist_to_ns []) nsEmpty:v sem_env`; `st2:(FFI)state`] THEN
  SIMP[] THEN REPEAT CONJ_TAC THENL
   [ASM_EXISTS_TAC THEN FS[];
    MAP_EVERY EXISTS_TAC [`ck + ck2 + 1`; `ck2 + state_clock (st':(FFI)state)`] THEN
    SIMP[evaluate_dec_list_def; pat_bindings_def; evaluate_def; do_con_check_def;
         build_conv_def; nsLookup_merge_env; dec_clock_def] THEN
    SIMP[pmatch_def];
    SIMP[merge_env_def];
    FS[st2heap_clock]]);;

(* HOL4 [local] *)
let prog_to_semantics_dec_list = prove
 (`!init_env (inp:(FFI)state) prog (st:A) (c:B) (r:C) env2 s2.
     Decls init_env inp prog env2 s2 ==>
     semantics_dec_list inp init_env prog
       (Terminate Success (ffi_state_io_events (state_ffi s2)))`,
  RW[ml_Decls_def] THEN
  FS[semantics_dec_list_def; PULL_EXISTS] THEN
  FS[evaluate_dec_list_with_clock_def] THEN
  QEXISTS_TAC "ck1" THEN FS[]);;

(* HOL4 [local] *)
let clock_eq_lemma = prove
 (`!c. state_clock_fupd (combin_K a) (st:(FFI)state) = state_clock_fupd (combin_K b) st2 ==>
       state_clock_fupd (combin_K c) st = state_clock_fupd (combin_K c) st2`,
  SIMP[state_component_equality]);;

(* HOL4 [local] *)
let state_eq_semantics_dec_list = prove
 (`state_clock_fupd (combin_K a) (st:(FFI)state) = state_clock_fupd (combin_K b) st2 ==>
   (semantics_dec_list st env prog r <=> semantics_dec_list st2 env prog r)`,
  STRIP_TAC THEN CASES_ON `r:behaviour` THEN
  SIMP[semantics_dec_list_def; evaluate_dec_list_with_clock_def] THEN
  IMP_RES_TAC clock_eq_lemma THEN
  FS[]);;

(* HOL4 [local] *)
let prog_SNOC_semantics_dec_list = prove
 (`!prog1 init_env decl (st1:(FFI)state) (c:A) outcome events env2 st2.
     Decls init_env st1 prog1 env2 st2 /\
     semantics_dec_list st2 (merge_env env2 init_env) [decl] (Terminate outcome events)
     ==>
     semantics_dec_list st1 init_env (SNOC decl prog1) (Terminate outcome events)`,
  RW[semantics_dec_list_def; ml_Decls_def; LISTAUX_SNOC_APPEND] THEN
  GVS[evaluate_dec_list_with_clock_def] THEN
  QPAT_X_ASSUM "_ = (_,_)" MP_TAC THEN
  DXRULE evaluate_dec_list_set_clock THEN
  (* HOL4's drule gives !ck. _ ==> ?ck1. _ (its MP_GENEQ_CANON moves the forall *)
  (* to the front), as the kit's DRULE does; the REWRITE_RULE then changes none *)
  DISCH_THEN (QSPEC_THEN "k" ASSUME_TAC o REWRITE_RULE[RIGHT_IMP_FORALL_THM]) THEN GVS[] THEN
  RENAME_TAC ["evaluate_dec_list (state_clock_fupd (combin_K ck5) st1) _ _ = (_,Rval env2)"] THEN
  PAIRARG_TAC THEN GVS[] THEN
  STRIP_TAC THEN GVS[] THEN
  QEXISTS_TAC "ck5" THEN
  GVS[evaluate_dec_list_append; extend_dec_env_def; merge_env_def] THEN
  QCASES_ON "r" THEN GVS[combine_dec_result_def]);;

let FFI_part_hprop_def = cake_def
  `FFI_part_hprop (Q:hprop) <=>
     (!h. Q h ==> (?s u ns us. cf_FFI_part s u ns us IN h))`;;

let FFI_part_hprop_STAR = prove
 (`FFI_part_hprop P \/ FFI_part_hprop Q ==> FFI_part_hprop (P STAR Q)`,
  RW[FFI_part_hprop_def] THEN
  FS[STAR_def; SPLIT_def] THEN RW[] THEN
  ASM_METIS_TAC[]);;

let FFI_part_hprop_SEP_EXISTS = prove
 (`(!x:A. FFI_part_hprop (P x)) ==> FFI_part_hprop (SEP_EXISTS x. P x)`,
  RW[FFI_part_hprop_def; SEP_EXISTS_THM] THEN RES_TAC);;

let call_main_thm2 = prove
 (`Decls env1 (st1:(FFI)state) prog env2 st2 ==>
   ml_lookup_var fname env2 = SOME fv ==>
   cfApp_app (proj1,proj2) fv [Conv NONE []] P
     (POSTv uv. set_sep_cond (UNIT_TYPE one uv) STAR Q) ==>
   FFI_part_hprop Q ==>
   SPLIT (st2heap (proj1,proj2) st2) (h1,h2) /\ P h1
   ==>
   ?st3.
     semantics_dec_list st1 env1
       (SNOC (Dlet unknown_loc (Pcon NONE []) (App Opapp [Var (Short fname); Con NONE []]))
          prog)
       (Terminate Success (ffi_state_io_events (state_ffi st3))) /\
     (?h3 h4. SPLIT3 (st2heap (proj1,proj2) st3) (h3,h2,h4) /\ Q h3) /\
     RTC call_FFI_rel (state_ffi st1) (state_ffi st3)`,
  RW[] THEN
  (* HOL4 abbreviates the three conjuncts of the goal as A st3, B st3 and       *)
  (* C st1 st3 (qho_match_abbrev_tac); they are written out here, and B st3,     *)
  (* which is an assumption in HOL4's last step, is closed from its parts.      *)
  QSUFFICES_BY
    "?st3. Decls env1 st1 (SNOC (Dlet unknown_loc (Pcon NONE [])
                                   (App Opapp [Var (Short fname); Con NONE []])) prog)
             env2 st3 /\\
           (?h3 h4. SPLIT3 (st2heap (proj1,proj2) st3) (h3,h2,h4) /\\ Q h3) /\\
           RTC call_FFI_rel (state_ffi st1) (state_ffi st3)"
    (MESON_TAC[prog_to_semantics_dec_list]) THEN
  QSUBGOAL
    "?st3. Decls env1 st1 (SNOC (Dlet unknown_loc (Pcon NONE [])
                                   (App Opapp [Var (Short fname); Con NONE []])) prog)
             env2 st3 /\\
           (?h3 h4. SPLIT3 (st2heap (proj1,proj2) st3) (h3,h2,h4) /\\ Q h3)" THENL
   [DRULE (GEN_ALL call_main_thm1) THEN
    REPEAT (DISCH_THEN DRULE) THEN
    SIMP[] THEN STRIP_TAC THEN
    ASM_EXISTS_TAC THEN SIMP[];
    ASM_EXISTS_TAC THEN FS[] THEN CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    FS[ml_Decls_def] THEN
    IMP_RES_TAC evaluate_dec_list_call_FFI_rel_imp THEN FS[]]);;

let call_main_thm2_ffidiv = prove
 (`Decls env1 (st1:(FFI)state) prog env2 st2 ==>
   ml_lookup_var fname env2 = SOME fv ==>
   cfApp_app (proj1,proj2) fv [Conv NONE []] P (POSTf n. \c b. Q n c b) ==>
   SPLIT (st2heap (proj1,proj2) st2) (h1,h2) /\ P h1
   ==>
   ?st3 n c b.
     semantics_dec_list st1 env1
       (SNOC (Dlet unknown_loc (Pcon NONE []) (App Opapp [Var (Short fname); Con NONE []]))
          prog)
       (Terminate (FFI_outcome (Final_event (ExtCall n) c b FFI_diverged))
          (ffi_state_io_events (state_ffi st3))) /\
     (?h3 h4. SPLIT3 (st2heap (proj1,proj2) st3) (h3,h2,h4) /\ Q n c b h3) /\
     RTC call_FFI_rel (state_ffi st1) (state_ffi st3)`,
  RW[] THEN
  (* HOL4 abbreviates the conjuncts as A st3 n c b, B st3 n c b and C st1 st3  *)
  (* (qho_match_abbrev_tac); they are written out here                         *)
  QSUFFICES_BY
    "?st3 st4 n c b. Decls env1 st1 prog env2 st3 /\\
       semantics_dec_list st3 (merge_env env2 env1)
         [Dlet unknown_loc (Pcon NONE []) (App Opapp [Var (Short fname); Con NONE []])]
         (Terminate (FFI_outcome (Final_event (ExtCall n) c b FFI_diverged))
            (ffi_state_io_events (state_ffi st4))) /\\
       (?h3 h4. SPLIT3 (st2heap (proj1,proj2) st4) (h3,h2,h4) /\\ Q n c b h3) /\\
       RTC call_FFI_rel (state_ffi st1) (state_ffi st4)"
    (METIS_TAC[prog_SNOC_semantics_dec_list]) THEN
  FS[] THEN
  ASM_EXISTS_TAC THEN FS[cfApp_app_def; cfApp_app_basic_def] THEN
  FIRST_X_ASSUM DRULE THEN ANTS_TAC THENL [SIMP[]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  QCASES_ON "r" THENL
   [FS[set_sep_cond_def];
    FS[set_sep_cond_def];
    FS[evaluate_to_heap_def] THEN
    RENAME1 "Final_event (ExtCall name) conf bytes _" THEN
    RENAME1 "evaluate_ck _ _ _ _ = (st4,_)" THEN
    MAP_EVERY QEXISTS_TAC ["st4"; "name"; "conf"; "bytes"] THEN
    CONJ_TAC THENL
     [FS[semantics_dec_list_def; evaluate_dec_list_with_clock_def;
         evaluate_dec_list_def] THEN
      SIMP[ONCE evaluate_def] THEN
      SIMP[pat_bindings_def] THEN
      SIMP[ONCE evaluate_def] THEN
      SIMP[ONCE evaluate_def] THEN
      SIMP[do_con_check_def; build_conv_def] THEN
      SIMP[ONCE evaluate_def] THEN
      SIMP[nsLookup_merge_env] THEN
      FS[ml_lookup_var_def; evaluate_ck_def] THEN
      QREFINE_TAC "SUC k" THEN FS[] THEN
      (* HOL4's simp has SUC_SUB1 *)
      SIMP[dec_clock_def; SUC_SUB1] THEN
      QEXISTS_TAC "ck" THEN SIMP[];
      ALL_TAC] THEN
    CONJ_TAC THENL [ASM_METIS_TAC[]; ALL_TAC] THEN
    FS[ml_Decls_def] THEN
    DRULE evaluate_dec_list_call_FFI_rel_imp THEN
    STRIP_TAC THEN
    FS[evaluate_ck_def] THEN
    IMP_RES_TAC evaluate_call_FFI_rel_imp THEN
    FS[] THEN ASM_METIS_TAC[RTC_TRANS];
    FS[set_sep_cond_def]]);;
