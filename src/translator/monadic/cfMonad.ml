(* ========================================================================= *)
(* cfMonad: port of HOL4 translator/monadic/cfMonadScript.sml (CakeML        *)
(* v3479).  Proves a connection between the monadic translator's ArrowP     *)
(* judgement and CF's app judgement.                                         *)
(*                                                                           *)
(* Notation as in characteristic/cfHeapsBase.ml (STAR for HOL4's star,       *)
(* set_sep_cond for its ampersand and cond, POSTv a binder) and              *)
(* translator/monadic/ml_monad_translator.ml; HOL4's app, app_basic, Eval,   *)
(* GC and emp are cfApp_app, cfApp_app_basic, ml_Eval, cf_GC and            *)
(* set_sep_emp; 'ffi ffi_proj and 'ffi semanticPrimitives$state are written *)
(* out, the refs type 'refs is REFS.  HOL4's variable C (an exception        *)
(* invariant) is C' (C is a HOL Light constant).  HOL4's GC_T is cf_GC_T     *)
(* (names.tsv).  The SML functions of the HOL4 script (dest_pure_fact,        *)
(* PURE_FACTS_FIRST_CONV, EXTRACT_PURE_FACTS_CONV, EXTRACT_PURE_FACTS_TAC,    *)
(* copies of ml_monadStoreLib's) are not used by its proofs and not ported.  *)
(* ========================================================================= *)

needs "translator/monadic/ml_monad_translatorBase.ml";;
needs "translator/monadic/ml_monad_translator.ml";;
needs "characteristic/cfHeapsBase.ml";;
needs "hol4/set_sep.ml";;
needs "characteristic/cfStore.ml";;
needs "semantics/semanticPrimitives.ml";;
needs "semantics/evaluate.ml";;
needs "translator/ml_translator.ml";;
needs "characteristic/cfApp.ml";;
needs "semantics/proofs/evaluateProps.ml";;
needs "translator/ml_prog.ml";;
needs "characteristic/cfTacticsBaseLib.ml";;

type_invention_error := true;;

(* HOL4 [local] *)
let REFS_PRED_lemma = prove
 (`SPLIT (st2heap (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
           (st:(FFI)state)) (h1,h2) /\ H (refs:REFS) h1 ==>
   REFS_PRED (H,p) refs st`,
  RW[REFS_PRED_def; STAR_def] THEN
  QEXISTS_TAC "h1" THEN QEXISTS_TAC "h2" THEN
  FS[SAT_GC]);;

(* HOL4 [local] *)
let HPROP_SPLIT3 = prove
 (`(H1 STAR H2 STAR H3) (h:A->bool) ==>
   ?h1 h2 h3. SPLIT3 h (h1,h2,h3) /\ H1 h1 /\ H2 h2 /\ H3 h3`,
  RW[STAR_def; SPLIT_def; SPLIT3_def] THEN
  FS[DISJOINT_UNION] THEN
  ASM_METIS_TAC[]);;

(* HOL4 [local] *)
let HPROP_SPLIT3_clock0 = prove
 (`(H1 STAR H2 STAR H3)
     (st2heap (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
        (st:(FFI)state)) ==>
   ?h1 h2 h3. SPLIT3 (st2heap p (state_clock_fupd (combin_K 0) st)) (h1,h2,h3) /\
              H1 h1 /\ H2 h2 /\ H3 h3`,
  RW[STAR_def; SPLIT_def; SPLIT3_def] THEN
  FS[DISJOINT_UNION; st2heap_def] THEN
  ASM_METIS_TAC[]);;

(* HOL4 [local] *)
let REFS_PRED_from_SPLIT = prove
 (`!(state:REFS) (st:(FFI)state) H
    (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) h1 h2.
     H state h1 ==>
     SPLIT (st2heap p st) (h1,h2) ==>
     REFS_PRED (H,p) state st`,
  RW[REFS_PRED_def] THEN
  RW[STAR_def] THEN
  ASM_METIS_TAC[SAT_GC]);;

let ArrowP_PURE_to_app = prove
 (`!(A:A->v->bool) (B:B->v->bool) f fv x1 xv1 xv2 xvl (H:REFS->hprop) Q ro state
    (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)).
     A x1 xv1 ==>
     (!gv. B (f x1) gv ==>
           cfApp_app p gv (CONS xv2 xvl) (H state) (Q state)) ==>
     ArrowP ro (H,p) (PURE A) (PURE B) f fv ==>
     cfApp_app p fv (CONS xv1 (CONS xv2 xvl)) (H state) (Q state)`,
  RW[cfApp_app_def; cfApp_app_basic_def; ArrowP_def; PURE_def] THEN
  DRULE REFS_PRED_from_SPLIT THEN
  DISCH_THEN DRULE THEN RW[] THEN FS[PULL_EXISTS] THEN
  FIRST_X_ASSUM (QSPECL_THEN ["x1"; "state"; "st"; "xv1"] ASSUME_TAC) THEN
  FS[state_component_equality] THEN
  FS[GSYM IMP_IMP] THEN FS[] THEN
  FIRST_X_ASSUM (QSPEC_THEN "[]" STRIP_ASSUME_TAC) THEN
  RW[] THEN
  FS[REFS_PRED_FRAME_def; REFS_PRED_def] THEN
  (* HOL4: by rw [STAR_def] \\ SATISFY_TAC *)
  QBY "(H state STAR ((=) h_k)) (st2heap p st)"
    (RW[STAR_def] THEN ASM_EXISTS_TAC THEN ASM_REWRITE_TAC[]) THEN
  FIRST_X_ASSUM DRULE THEN RW[] THEN
  DRULE HPROP_SPLIT3_clock0 THEN RW[] THEN
  ASM_EXISTS_TAC THEN FS[] THEN
  LAST_X_ASSUM DRULE THEN RW[] THEN
  QEXISTS_TAC "cf_Val v" THEN FS[] THEN
  FS[SEP_CLAUSES; SEP_EXISTS_THM; PULL_EXISTS] THEN
  CAKE_SIMP_TAC[cond_STAR] THEN
  ASM_EXISTS_TAC THEN FS[] THEN
  FS[evaluate_to_heap_def; evaluate_ck_def; with_same_refs] THEN
  DRULE evaluate_set_clock THEN RW[] THEN
  FIRST_X_ASSUM (QSPEC_THEN "0" MP_TAC) THEN STRIP_TAC THEN
  cf_instantiate);;

let ArrowP_MONAD_to_app = prove
 (`!(A:A->v->bool) (B:B->v->bool) (C':C->v->bool) (f:A->REFS->(B,C)exc#REFS) fv
    (H:REFS->hprop) x xv ro refs
    (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)).
     A x xv ==>
     ArrowP ro (H,p) (PURE A) (MONAD B C') f fv ==>
     cfApp_app p fv [xv] (H refs)
       (POSTve
          (\rv. SEP_EXISTS refs' r. H refs' STAR
                set_sep_cond (f x refs = (M_success r,refs')) STAR set_sep_cond (B r rv))
          (\ev. SEP_EXISTS refs' e. H refs' STAR
                set_sep_cond (f x refs = (M_failure e,refs')) STAR set_sep_cond (C' e ev)))`,
  RW[cfApp_app_def; cfApp_app_basic_def; ArrowP_def; EqSt_def; PURE_def] THEN
  FS[PULL_EXISTS] THEN
  FIRST_X_ASSUM DRULE THEN
  DISCH_THEN (QSPECL_THEN ["refs"; "st"] MP_TAC) THEN
  (* HOL4: impl_keep_tac >- metis_tac [REFS_PRED_lemma] *)
  DISCH_THEN (fun th -> SUBGOAL_THEN (lhand (concl th))
    (fun lth -> ASSUME_TAC lth THEN MP_TAC (MP th lth))) THENL
   [ASM_METIS_TAC[REFS_PRED_lemma]; ALL_TAC] THEN
  RW[] THEN
  FIRST_X_ASSUM (QSPEC_THEN "[]" STRIP_ASSUME_TAC) THEN RW[] THEN
  FS[REFS_PRED_FRAME_def] THEN
  FS[with_same_refs] THEN
  FS[evaluate_to_heap_def; evaluate_ck_def] THEN
  (* HOL4: by rw [STAR_def] \\ SATISFY_TAC *)
  QBY "(H refs STAR ((=) h_k)) (st2heap p st)"
    (RW[STAR_def] THEN ASM_EXISTS_TAC THEN ASM_REWRITE_TAC[]) THEN
  FIRST_X_ASSUM DRULE THEN RW[] THEN
  DRULE HPROP_SPLIT3_clock0 THEN RW[] THEN
  ASM_EXISTS_TAC THEN FS[] THEN
  (* HOL4: Cases_on `res3` \\ Cases_on `f x refs` \\ Cases_on `q` \\ fs [MONAD_def],  *)
  (* with HOL4's names e, q, r; the exc value is b in both cases; HOL4's fs is RFS   *)
  NAMED_CASES_ON "res3" ["a"; "e"] THEN NAMED_CASES_ON "f x refs" ["q r"] THEN
  NAMED_CASES_ON "q" ["b"; "b"] THEN RFS[MONAD_def] THEN
  TRY (QCASES_ON "e" THEN FS[]) THEN
  IMP_RES_TAC evaluate_sing THEN RVEQ_TAC THEN FS[] THEN
  (* HOL4: rename1 `Rval [a]`, rename1 `Rerr (Rraise a)` (the kit's RENAME1 needs the  *)
  (* type here: its first matches are under binders)                                *)
  TRY (RENAME1 "Rval [a]:(v list,v)result" THEN QEXISTS_TAC "cf_Val a") THEN
  TRY (RENAME1 "Rerr (Rraise a):(v list,v)result" THEN QEXISTS_TAC "cf_Exn a") THEN
  DRULE evaluate_set_clock THEN FS[] THEN
  DISCH_THEN (QSPEC_THEN "0" STRIP_ASSUME_TAC) THEN RW[SEP_EXISTS_THM] THEN
  (* HOL4: TRY (rename1 `&(b = _ /\ r = _)` \\ qexists_tac `r` \\ qexists_tac `b`    *)
  (* \\ rw [SEP_CLAUSES]); the kit's RENAME1 does not match under the existentials,  *)
  (* so the witnesses are named directly (HOL4's r is st3 here)                      *)
  TRY (QEXISTS_TAC "st3" THEN QEXISTS_TAC "b" THEN RW[SEP_CLAUSES]) THEN
  QEXISTS_TAC "ck1" THEN
  FS[SEP_CLAUSES; SEP_EXISTS_THM; PULL_EXISTS]);;

let ArrowP_MONAD_EqSt_to_app = prove
 (`!(A:A->v->bool) (B:B->v->bool) (C':C->v->bool) (f:A->REFS->(B,C)exc#REFS) fv
    (H:REFS->hprop) x xv ro refs
    (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)).
     A x xv ==>
     ArrowP ro (H,p) (EqSt (PURE A) refs) (MONAD B C') f fv ==>
     cfApp_app p fv [xv] (H refs)
       (POSTve
          (\rv. SEP_EXISTS refs' r. H refs' STAR
                set_sep_cond (f x refs = (M_success r,refs')) STAR set_sep_cond (B r rv))
          (\ev. SEP_EXISTS refs' e. H refs' STAR
                set_sep_cond (f x refs = (M_failure e,refs')) STAR set_sep_cond (C' e ev)))`,
  RW[cfApp_app_def; cfApp_app_basic_def; ArrowP_def; EqSt_def; PURE_def] THEN
  FS[PULL_EXISTS] THEN
  FIRST_X_ASSUM DRULE THEN
  DISCH_THEN (QSPECL_THEN ["st"] MP_TAC) THEN
  (* HOL4: impl_keep_tac >- metis_tac [REFS_PRED_lemma] *)
  DISCH_THEN (fun th -> SUBGOAL_THEN (lhand (concl th))
    (fun lth -> ASSUME_TAC lth THEN MP_TAC (MP th lth))) THENL
   [ASM_METIS_TAC[REFS_PRED_lemma]; ALL_TAC] THEN
  RW[] THEN
  FIRST_X_ASSUM (QSPEC_THEN "[]" STRIP_ASSUME_TAC) THEN RW[] THEN
  FS[REFS_PRED_FRAME_def] THEN
  FS[with_same_refs] THEN
  FS[evaluate_to_heap_def; evaluate_ck_def] THEN
  (* HOL4: by rw [STAR_def] \\ SATISFY_TAC *)
  QBY "(H refs STAR ((=) h_k)) (st2heap p st)"
    (RW[STAR_def] THEN ASM_EXISTS_TAC THEN ASM_REWRITE_TAC[]) THEN
  FIRST_X_ASSUM DRULE THEN RW[] THEN
  DRULE HPROP_SPLIT3_clock0 THEN RW[] THEN
  ASM_EXISTS_TAC THEN FS[] THEN
  (* HOL4: Cases_on `res3` \\ Cases_on `f x refs` \\ Cases_on `q` \\ fs [MONAD_def],  *)
  (* with HOL4's names e, q, r; the exc value is b in both cases; HOL4's fs is RFS   *)
  NAMED_CASES_ON "res3" ["a"; "e"] THEN NAMED_CASES_ON "f x refs" ["q r"] THEN
  NAMED_CASES_ON "q" ["b"; "b"] THEN RFS[MONAD_def] THEN
  TRY (QCASES_ON "e" THEN FS[]) THEN
  IMP_RES_TAC evaluate_sing THEN RVEQ_TAC THEN FS[] THEN
  (* HOL4: rename1 `Rval [a]`, rename1 `Rerr (Rraise a)` (the kit's RENAME1 needs the  *)
  (* type here: its first matches are under binders)                                *)
  TRY (RENAME1 "Rval [a]:(v list,v)result" THEN QEXISTS_TAC "cf_Val a") THEN
  TRY (RENAME1 "Rerr (Rraise a):(v list,v)result" THEN QEXISTS_TAC "cf_Exn a") THEN
  RW[] THEN
  DRULE evaluate_set_clock THEN FS[] THEN
  DISCH_THEN (QSPEC_THEN "0" STRIP_ASSUME_TAC) THEN RW[SEP_EXISTS_THM] THEN
  (* HOL4: TRY (rename1 `&(b = _ /\ r = _)` \\ qexists_tac `r` \\ qexists_tac `b`    *)
  (* \\ rw [SEP_CLAUSES]), as in ArrowP_MONAD_to_app                                 *)
  TRY (QEXISTS_TAC "st3" THEN QEXISTS_TAC "b" THEN RW[SEP_CLAUSES]) THEN
  QEXISTS_TAC "ck1" THEN
  FS[SEP_CLAUSES; SEP_EXISTS_THM; PULL_EXISTS]);;

let st2heap_with_clock = prove
 (`st2heap (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
     (state_clock_fupd (combin_K c) (s:(FFI)state)) = st2heap p s`,
  FS[st2heap_def]);;
let _ = cake_add_simps [st2heap_with_clock];;

let SPLIT3_IMP_STAR_STAR = prove
 (`!(x:A->bool) s1 s2 s3 p1 p2 p3.
     p1 s1 /\ p2 s2 /\ p3 s3 /\ SPLIT3 x (s1,s2,s3) ==> (p1 STAR p2 STAR p3) x`,
  FS[STAR_def; PULL_EXISTS] THEN RW[] THEN
  QEXISTS_TAC "s1 UNION s2" THEN
  QEXISTS_TAC "s3" THEN
  QEXISTS_TAC "s1" THEN
  QEXISTS_TAC "s2" THEN
  FS[IN_DISJOINT; EXTENSION; IN_UNION; IN_DIFF; SPLIT_def; SPLIT3_def] THEN
  ASM_METIS_TAC[]);;

let cf_GC_T = prove
 (`!x. cf_GC x`,
  RW[cf_GC_def; SEP_EXISTS_THM] THEN
  QEXISTS_TAC "combin_K T" THEN FS[]);;

let st2heap_new_refs_UNION = prove
 (`!(st:(FFI)state) new_refs
    (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)).
     ?x. st2heap p (state_refs_fupd (combin_K (APPEND (state_refs st) new_refs)) st) =
         st2heap p st UNION x /\
         DISJOINT (st2heap p st) x`,
  FS[st2heap_with_refs_append] THEN RW[] THEN
  QBY "state_refs_fupd (combin_K (state_refs st)) st = st"
    (FS[state_component_equality]) THEN
  FS[] THEN
  QEXISTS_TAC "store2heap_aux (LENGTH (state_refs st)) new_refs DIFF st2heap p st" THEN
  FS[IN_DISJOINT; EXTENSION; IN_UNION; IN_DIFF] THEN
  ASM_METIS_TAC[]);;

let EvalM_from_app_gen = prove
 (`!(eff_v:v) (ARG_TYPE:A->v->bool) (EXC_TYPE:C->v->bool) (P:REFS->bool).
     (!x s. ?r t. (f:A->REFS->(B,C)exc#REFS) x s = (M_success r,t)) /\
     (!x xv s ret new_s.
        P s ==>
        ARG_TYPE x xv ==>
        f x s = (M_success ret,new_s) ==>
        cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) fun_v [xv]
          (H s) (POSTv rv. set_sep_cond (RET_TYPE ret rv) STAR H new_s))
     ==>
     P st /\
     ml_Eval env fun_exp (ARG_TYPE x) /\
     nsLookup (sem_env_v env) fun_name = SOME fun_v ==>
     EvalM F env st (App Opapp [Var fun_name; fun_exp])
       (MONAD RET_TYPE EXC_TYPE (f x)) (H,p)`,
  RW[EvalM_def] THEN FS[ml_Eval_def] THEN
  FIRST_X_ASSUM (QSPEC_THEN "state_refs s" STRIP_ASSUME_TAC) THEN
  FS[cfApp_app_def; cfApp_app_basic_def; evaluate_to_heap_def] THEN
  SIMP[MONAD_def] THEN
  FIRST_X_ASSUM (QSPECL_THEN ["x"; "st"] STRIP_ASSUME_TAC) THEN FS[] THEN
  FIRST_ASSUM DRULE THEN
  DISCH_THEN DRULE THEN
  (* HOL4: RESORT_FORALL_CONV rev *)
  DISCH_THEN (MP_TAC o CONV_RULE (REWR_CONV SWAP_FORALL_THM)) THEN
  FS[REFS_PRED_def; STAR_def] THEN
  (* HOL4 abbreviates s.refs ++ refs' as rss for this subgoal only *)
  QSUBGOAL "?hk. SPLIT (st2heap p (state_refs_fupd (combin_K (APPEND (state_refs s) refs')) s))
                       (u,hk)" THENL
   [FS[SPLIT_EQ; st2heap_with_refs_append; st2heap_def; SUBSET_DEF]; ALL_TAC] THEN
  REPEAT (DISCH_THEN DRULE) THEN RW[] THEN
  FS[POSTv_def; POST_def] THEN
  FULL_CASE_TAC THEN FS[set_sep_cond_def] THEN
  RW[evaluate_def; getOpClass_def; PULL_EXISTS] THEN
  CONV_TAC (REWR_CONV SWAP_EXISTS_THM) THEN
  (* HOL4's variable val is vl (val is a HOL Light constant) *)
  RENAME1 "RET_TYPE r vl" THEN
  QEXISTS_TAC "Rval [vl]" THEN FS[PULL_EXISTS] THEN
  FS[UNIT_TYPE_def] THEN
  RW[MONAD_def; PULL_EXISTS] THEN
  (* HOL4: Q.SPEC `s with refs := s.refs` of evaluate_empty_state_IMP, with its *)
  (* other variables quantified                                                 *)
  MP_TAC (GENL [`env:v sem_env`; `exp:exp`; `refs':(v store_v)list`; `x:v`]
    (INST [`state_refs_fupd (combin_K (state_refs (s:(FFI)state))) s`,`s:(FFI)state`]
       evaluate_empty_state_IMP)) THEN FS[] THEN
  DISCH_THEN DRULE THEN RW[] THEN
  FS[with_same_refs] THEN
  FS[eval_rel_def] THEN
  (* HOL4: qmatch_asmsub_abbrev_tac `do_opapp [a;_]`, RESORT_EXISTS_CONV rev and *)
  (* fs [Abbr `a`]                                                               *)
  CONV_TAC (REWR_CONV SWAP_EXISTS_THM) THEN FS[] THEN
  (* HOL4: qhdtm_x_assum `evaluate_ck` mp_tac *)
  QPAT_X_ASSUM "evaluate_ck _ _ _ _ = _" MP_TAC THEN
  SIMP[evaluate_ck_def] THEN STRIP_TAC THEN FS[] THEN
  POP_ASSUM MP_TAC THEN
  DRULE evaluate_set_clock THEN
  (* HOL4's drule moves the forall in front of the antecedent; the kit's does not *)
  DISCH_THEN (QSPEC_THEN "ck+1" MP_TAC o REWRITE_RULE[RIGHT_IMP_FORALL_THM]) THEN
  STRIP_TAC THEN
  FS[] THEN RW[] THEN
  RENAME1 "evaluate (state_clock_fupd (combin_K ck88) s) env [fun_exp] = _" THEN
  QEXISTS_TAC "ck88" THEN FS[dec_clock_def] THEN
  FS[REFS_PRED_FRAME_def] THEN
  SIMP[ONCE STAR_def; PULL_EXISTS] THEN
  RW[] THEN
  (* HOL4 abbreviates the final state of the body as s6 *)
  RENAME1 "SPLIT (st2heap p s) (u1,v1)" THEN
  QBY "?he. SPLIT (st2heap p (state_clock_fupd (combin_K ck)
                 (state_refs_fupd (combin_K (APPEND (state_refs s) refs')) s)))
               (u1,v1 UNION he)"
    (QSPECL_THEN ["s"; "refs'"; "p"] STRIP_ASSUME_TAC st2heap_new_refs_UNION THEN
     FS[] THEN QEXISTS_TAC "x'" THEN FS[] THEN
     FS[IN_DISJOINT; EXTENSION; IN_UNION; IN_DIFF; SPLIT_def] THEN
     ASM_METIS_TAC[]) THEN
  FIRST_X_ASSUM DRULE THEN
  DISCH_THEN DRULE THEN
  DISCH_THEN DRULE THEN
  DISCH_THEN DRULE THEN
  RW[] THEN
  FULL_CASE_TAC THEN FS[cond_STAR] THEN
  FS[set_sep_cond_def] THEN RW[] THEN
  RENAME1 "SPLIT3 (st2heap p st9) _" THEN
  FS[SPLIT_emp1] THEN RW[] THEN
  QSUFF_TAC "?ck. st' = state_clock_fupd (combin_K ck) st9" THENL
   [RW[] THEN FS[] THEN
    MATCH_MP_TAC SPLIT3_IMP_STAR_STAR THEN
    (* HOL4: asm_exists_tac \\ fs [] twice (it takes the first conjunct only); *)
    (* the kit's ASM_EXISTS_TAC would also take cf_GC v for the third set      *)
    QEXISTS_TAC "h_f'" THEN FS[] THEN
    QEXISTS_TAC "v1" THEN FS[] THEN
    RENAME1 "SPLIT3 _ (h1,h2 UNION h3,h4)" THEN
    QEXISTS_TAC "(h4 UNION h3) DIFF h2" THEN
    FS[cf_GC_T; SPLIT3_def] THEN
    FS[IN_DISJOINT; EXTENSION; IN_UNION; IN_DIFF] THEN
    ASM_METIS_TAC[];
    ALL_TAC] THEN
  FS[evaluate_ck_def] THEN
  DRULE evaluate_add_to_clock THEN
  DISCH_THEN (QSPEC_THEN "ck" MP_TAC) THEN FS[] THEN
  QPAT_X_ASSUM "_ = (_,Rval [vl])" ASSUME_TAC THEN
  DRULE evaluate_add_to_clock THEN
  DISCH_THEN (QSPEC_THEN "ck'" MP_TAC) THEN
  (* HOL4's fs equates ck' + ck and ck + ck' (ARITH_ss) *)
  FS[ARITH_LIN_ss] THEN
  SIMP[state_component_equality]);;

let EvalM_from_app = prove
 (`!(eff_v:v) (ARG_TYPE:A->v->bool) (EXC_TYPE:C->v->bool).
     (!x s. ?r t. (f:A->REFS->(B,C)exc#REFS) x s = (M_success r,t)) /\
     (!x xv s ret new_s.
        ARG_TYPE x xv ==>
        f x s = (M_success ret,new_s) ==>
        cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) fun_v [xv]
          (H s) (POSTv rv. set_sep_cond (RET_TYPE ret rv) STAR H new_s))
     ==>
     ml_Eval env fun_exp (ARG_TYPE x) /\
     nsLookup (sem_env_v env) fun_name = SOME fun_v ==>
     EvalM F env st (App Opapp [Var fun_name; fun_exp])
       (MONAD RET_TYPE EXC_TYPE (f x)) (H,p)`,
  RW[] THEN IRULE EvalM_from_app_gen THEN RW[] THEN
  CONV_TAC (REWR_CONV SWAP_EXISTS_THM) THEN QEXISTS_TAC "combin_K T" THEN
  SIMP[] THEN ASM_METIS_TAC[]);;

let EvalM_from_app_unit_gen = prove
 (`!(eff_v:v) (EXC_TYPE:C->v->bool) (P:REFS->bool).
     (!s. ?r t. (f:REFS->(B,C)exc#REFS) s = (M_success r,t)) /\
     (!xv s ret new_s.
        P s ==>
        UNIT_TYPE one xv ==>
        f s = (M_success ret,new_s) ==>
        cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) fun_v [xv]
          (H s) (POSTv rv. set_sep_cond (RET_TYPE ret rv) STAR H new_s))
     ==>
     P st /\
     ml_Eval env fun_exp (UNIT_TYPE one) /\
     nsLookup (sem_env_v env) fun_name = SOME fun_v ==>
     EvalM F env st (App Opapp [Var fun_name; fun_exp])
       (MONAD RET_TYPE EXC_TYPE f) (H,p)`,
  RW[EvalM_def] THEN FS[ml_Eval_def] THEN
  FIRST_X_ASSUM (QSPEC_THEN "state_refs s" STRIP_ASSUME_TAC) THEN
  FS[cfApp_app_def; cfApp_app_basic_def; evaluate_to_heap_def] THEN
  SIMP[MONAD_def] THEN
  FIRST_X_ASSUM (QSPECL_THEN ["st"] STRIP_ASSUME_TAC) THEN FS[] THEN
  FIRST_ASSUM DRULE THEN
  (* HOL4 reverses xv ret new_s (RESORT_FORALL_CONV rev), its fs eliminates ret   *)
  (* and new_s and rpt (disch_then drule) below meets UNIT_TYPE () xv first; the  *)
  (* kit's FS keeps the equations of ret and new_s under the antecedent           *)
  (* UNIT_TYPE one xv, so that antecedent is discharged first, as the gen proof   *)
  (* does with ARG_TYPE x xv                                                       *)
  DISCH_THEN DRULE THEN
  DISCH_THEN (MP_TAC o CONV_RULE (REWR_CONV SWAP_FORALL_THM)) THEN
  FS[REFS_PRED_def; STAR_def] THEN
  (* HOL4 abbreviates s.refs ++ refs' as rss for this subgoal only *)
  QSUBGOAL "?hk. SPLIT (st2heap p (state_refs_fupd (combin_K (APPEND (state_refs s) refs')) s))
                       (u,hk)" THENL
   [FS[SPLIT_EQ; st2heap_with_refs_append; st2heap_def; SUBSET_DEF]; ALL_TAC] THEN
  REPEAT (DISCH_THEN DRULE) THEN RW[] THEN
  FS[POSTv_def; POST_def] THEN
  FULL_CASE_TAC THEN FS[set_sep_cond_def] THEN
  RW[evaluate_def; getOpClass_def; PULL_EXISTS] THEN
  CONV_TAC (REWR_CONV SWAP_EXISTS_THM) THEN
  (* HOL4's variable val is vl (val is a HOL Light constant) *)
  RENAME1 "RET_TYPE r vl" THEN
  QEXISTS_TAC "Rval [vl]" THEN FS[PULL_EXISTS] THEN
  FS[UNIT_TYPE_def] THEN
  RW[MONAD_def; PULL_EXISTS] THEN
  (* HOL4: Q.SPEC `s with refs := s.refs` of evaluate_empty_state_IMP, with its *)
  (* other variables quantified                                                 *)
  MP_TAC (GENL [`env:v sem_env`; `exp:exp`; `refs':(v store_v)list`; `x:v`]
    (INST [`state_refs_fupd (combin_K (state_refs (s:(FFI)state))) s`,`s:(FFI)state`]
       evaluate_empty_state_IMP)) THEN FS[] THEN
  DISCH_THEN DRULE THEN RW[] THEN
  FS[with_same_refs] THEN
  FS[eval_rel_def] THEN
  (* HOL4: qmatch_asmsub_abbrev_tac `do_opapp [a;_]`, RESORT_EXISTS_CONV rev and *)
  (* fs [Abbr `a`]                                                               *)
  CONV_TAC (REWR_CONV SWAP_EXISTS_THM) THEN FS[] THEN
  (* HOL4: qhdtm_x_assum `evaluate_ck` mp_tac *)
  QPAT_X_ASSUM "evaluate_ck _ _ _ _ = _" MP_TAC THEN
  SIMP[evaluate_ck_def] THEN STRIP_TAC THEN FS[] THEN
  POP_ASSUM MP_TAC THEN
  DRULE evaluate_set_clock THEN
  (* HOL4's drule moves the forall in front of the antecedent; the kit's does not *)
  DISCH_THEN (QSPEC_THEN "ck+1" MP_TAC o REWRITE_RULE[RIGHT_IMP_FORALL_THM]) THEN
  STRIP_TAC THEN
  FS[] THEN RW[] THEN
  RENAME1 "evaluate (state_clock_fupd (combin_K ck88) s) env [fun_exp] = _" THEN
  QEXISTS_TAC "ck88" THEN FS[dec_clock_def] THEN
  FS[REFS_PRED_FRAME_def] THEN
  SIMP[ONCE STAR_def; PULL_EXISTS] THEN
  RW[] THEN
  (* HOL4 abbreviates the final state of the body as s6 *)
  RENAME1 "SPLIT (st2heap p s) (u1,v1)" THEN
  QBY "?he. SPLIT (st2heap p (state_clock_fupd (combin_K ck)
                 (state_refs_fupd (combin_K (APPEND (state_refs s) refs')) s)))
               (u1,v1 UNION he)"
    (QSPECL_THEN ["s"; "refs'"; "p"] STRIP_ASSUME_TAC st2heap_new_refs_UNION THEN
     FS[] THEN QEXISTS_TAC "x" THEN FS[] THEN
     FS[IN_DISJOINT; EXTENSION; IN_UNION; IN_DIFF; SPLIT_def] THEN
     ASM_METIS_TAC[]) THEN
  FIRST_X_ASSUM DRULE THEN
  (* HOL4's fs [UNIT_TYPE_def] above also unwinds xv = Conv NONE [] in the spec; *)
  (* the kit's FS leaves it, so it is unwound here                              *)
  DISCH_THEN (MP_TAC o CONV_RULE FORALL_UNWIND_CONV) THEN
  DISCH_THEN DRULE THEN
  DISCH_THEN DRULE THEN
  RW[] THEN
  FULL_CASE_TAC THEN FS[cond_STAR] THEN
  FS[set_sep_cond_def] THEN RW[] THEN
  RENAME1 "SPLIT3 (st2heap p st9) _" THEN
  FS[SPLIT_emp1] THEN RW[] THEN
  QSUFF_TAC "?ck. st' = state_clock_fupd (combin_K ck) st9" THENL
   [RW[] THEN FS[] THEN
    MATCH_MP_TAC SPLIT3_IMP_STAR_STAR THEN
    (* HOL4: asm_exists_tac \\ fs [] twice (it takes the first conjunct only); *)
    (* the kit's ASM_EXISTS_TAC would also take cf_GC v for the third set      *)
    QEXISTS_TAC "h_f'" THEN FS[] THEN
    QEXISTS_TAC "v1" THEN FS[] THEN
    RENAME1 "SPLIT3 _ (h1,h2 UNION h3,h4)" THEN
    QEXISTS_TAC "(h4 UNION h3) DIFF h2" THEN
    FS[cf_GC_T; SPLIT3_def] THEN
    FS[IN_DISJOINT; EXTENSION; IN_UNION; IN_DIFF] THEN
    ASM_METIS_TAC[];
    ALL_TAC] THEN
  FS[evaluate_ck_def] THEN
  DRULE evaluate_add_to_clock THEN
  DISCH_THEN (QSPEC_THEN "ck" MP_TAC) THEN FS[] THEN
  QPAT_X_ASSUM "_ = (_,Rval [vl])" ASSUME_TAC THEN
  DRULE evaluate_add_to_clock THEN
  DISCH_THEN (QSPEC_THEN "ck'" MP_TAC) THEN
  (* HOL4's fs equates ck' + ck and ck + ck' (ARITH_ss) *)
  FS[ARITH_LIN_ss] THEN
  SIMP[state_component_equality]);;

let EvalM_from_app_unit = prove
 (`!(eff_v:v) (EXC_TYPE:C->v->bool).
     (!s. ?r t. (f:REFS->(B,C)exc#REFS) s = (M_success r,t)) /\
     (!xv s ret new_s.
        UNIT_TYPE one xv ==>
        f s = (M_success ret,new_s) ==>
        cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) fun_v [xv]
          (H s) (POSTv rv. set_sep_cond (RET_TYPE ret rv) STAR H new_s))
     ==>
     ml_Eval env fun_exp (UNIT_TYPE one) /\
     nsLookup (sem_env_v env) fun_name = SOME fun_v ==>
     EvalM F env st (App Opapp [Var fun_name; fun_exp])
       (MONAD RET_TYPE EXC_TYPE f) (H,p)`,
  RW[] THEN
  IRULE EvalM_from_app_unit_gen THEN
  RW[] THEN QEXISTS_TAC "combin_K T" THEN
  SIMP[]);;
