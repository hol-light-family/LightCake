(* ========================================================================= *)
(* cf_p4: part 4 of the port of HOL4 characteristic/cfScript.sml (CakeML     *)
(* v3479), HOL4 lines 2653-3685: the soundness theorem cf_sound (HOL4: the   *)
(* Theorem cf_sound with its Resume blocks) and its corollaries cf_sound',   *)
(* cf_sound_local, app_basic_of_cf, app_of_cf and app_rec_of_cf.            *)
(*                                                                           *)
(* Notation and names as in characteristic/cf_p1.ml .. cf_p3.ml.  HOL4 proves *)
(* cf_sound by one induction on cf_ind with a Resume block per expression    *)
(* form and a case per operation; here each case is a helper lemma           *)
(* CF2BAUX_sound_X (one per cf_def clause and one per operation), proved     *)
(* with the helpers that replace HOL4's ML tactics cf_strip_sound_tac,       *)
(* cf_evaluate_step_tac, cf_exp2v_evaluate_tac and add_to_clock, and         *)
(* cf_sound is the induction that puts them together.  HOL4's free variable  *)
(* p of the corollaries is quantified.  Helper lemmas that are not HOL4      *)
(* theorems are CF2BAUX_.                                                    *)
(* ========================================================================= *)

needs "characteristic/cf_p3.ml";;

type_invention_error := true;;
cake_distinct_names ();;

(* helpers: a Hoare triple whose expression terminates in one go, with the  *)
(* clock unchanged; the soundness of such formulae                          *)
let CF2BAUX_htriple_valid_step = prove
 (CASE_TERM `!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) e env H Q.
     (!(st:(FFI)state) h_i h_k.
        SPLIT (st2heap p st) (h_i,h_k) /\ H h_i ==>
        ?r h_f h_g st'.
          SPLIT3 (st2heap p st') (h_f,h_k,h_g) /\ Q r h_f /\
          state_next_type_stamp st' = state_next_type_stamp st /\
          state_next_exn_stamp st' = state_next_exn_stamp st /\
          match r with
            cf_Val v -> evaluate st env [e] = (st',Rval [v])
          | cf_Exn v -> evaluate st env [e] = (st',Rerr (Rraise v))
          | cf_FFIDiv name conf bytes ->
              evaluate st env [e] =
              (st',Rerr (Rabort (Rffi_error (Final_event (ExtCall name) conf bytes
                                               FFI_diverged))))
          | cf_Div io -> F)
     ==> htriple_valid p e env H Q`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[htriple_valid_def] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`st:(FFI)state`; `h_i:heap`; `h_k:heap`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:res` (X_CHOOSE_THEN `h_f:heap` (X_CHOOSE_THEN `h_g:heap`
    (X_CHOOSE_THEN `st':(FFI)state` STRIP_ASSUME_TAC)))) THEN
  MAP_EVERY EXISTS_TAC [`r:res`; `h_f:heap`; `h_g:heap`; `st2heap p (st':(FFI)state)`] THEN
  ASM_REWRITE_TAC[evaluate_to_heap_def; evaluate_ck_def] THEN
  POP_ASSUM MP_TAC THEN QCASES_ON "r" THEN CAKE_REWRITE_TAC[] THEN
  DISCH_TAC THEN TRY(FIRST_ASSUM CONTR_TAC) THEN
  EXISTS_TAC `state_clock (st:(FFI)state)` THEN ASM_REWRITE_TAC[with_clock_self] THEN
  EXISTS_TAC `st':(FFI)state` THEN ASM_REWRITE_TAC[]);;

let CF2BAUX_sound_step = prove
 (CASE_TERM `!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) e R.
     (!env H Q (st:(FFI)state) h_i h_k.
        R env H Q /\ SPLIT (st2heap p st) (h_i,h_k) /\ H h_i ==>
        ?r h_f h_g st'.
          SPLIT3 (st2heap p st') (h_f,h_k,h_g) /\ Q r h_f /\
          state_next_type_stamp st' = state_next_type_stamp st /\
          state_next_exn_stamp st' = state_next_exn_stamp st /\
          match r with
            cf_Val v -> evaluate st env [e] = (st',Rval [v])
          | cf_Exn v -> evaluate st env [e] = (st',Rerr (Rraise v))
          | cf_FFIDiv name conf bytes ->
              evaluate st env [e] =
              (st',Rerr (Rabort (Rffi_error (Final_event (ExtCall name) conf bytes
                                               FFI_diverged))))
          | cf_Div io -> F)
     ==> cf_sound p e (\env. cf_local (R env))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC sound_local THEN REWRITE_TAC[cf_sound_def] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CF2BAUX_htriple_valid_step THEN ASM_MESON_TAC[]);;

(* helpers: expressions with the same runs have the same Hoare triples      *)
let CF2BAUX_sound_cong = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) e1 e2 R.
     (!env (st:(FFI)state). evaluate st env [e1] = evaluate st env [e2]) ==>
     (cf_sound p e1 R <=> cf_sound p e2 R)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cf_sound_def] THEN
  SUBGOAL_THEN `!env H Q. htriple_valid (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
                             e1 env H Q <=> htriple_valid p e2 env H Q`
    (fun th -> REWRITE_TAC[th]) THEN
  REPEAT GEN_TAC THEN MATCH_MP_TAC CF2BAUX_htriple_valid_cong THEN
  ASM_REWRITE_TAC[evaluate_ck_def]);;

(* The cases of cf_sound *)

let CF2BAUX_sound_Lit = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) l.
     cf_sound p (Lit l) (cf_lit l)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cf_lit_def] THEN MATCH_MP_TAC CF2BAUX_sound_step THEN
  REWRITE_TAC[SEP_IMP_def] THEN REPEAT STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`cf_Val (Litv l)`; `h_i:heap`; `{}:heap`; `st:(FFI)state`] THEN
  ASM_SIMP_TAC[SPLIT3_of_SPLIT_emp3] THEN CAKE_REWRITE_TAC[evaluate_def]);;

let CF2BAUX_sound_Con = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) cn args.
     cf_sound p (Con cn args) (cf_con cn args)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cf_con_def] THEN MATCH_MP_TAC CF2BAUX_sound_step THEN
  REWRITE_TAC[SEP_IMP_def] THEN REPEAT STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`cf_Val cv`; `h_i:heap`; `{}:heap`; `st:(FFI)state`] THEN
  ASM_SIMP_TAC[SPLIT3_of_SPLIT_emp3] THEN CAKE_REWRITE_TAC[evaluate_def] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP exp2v_list_REVERSE th]) THEN
  CAKE_REWRITE_TAC[REVERSE_REVERSE] THEN ASM_REWRITE_TAC[] THEN CAKE_REWRITE_TAC[]);;

let CF2BAUX_sound_Var = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) name.
     cf_sound p (Var name) (cf_var name)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cf_var_def] THEN MATCH_MP_TAC CF2BAUX_sound_step THEN
  REWRITE_TAC[SEP_IMP_def] THEN REPEAT STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`cf_Val v`; `h_i:heap`; `{}:heap`; `st:(FFI)state`] THEN
  ASM_SIMP_TAC[SPLIT3_of_SPLIT_emp3] THEN CAKE_REWRITE_TAC[evaluate_def] THEN
  ASM_REWRITE_TAC[] THEN CAKE_REWRITE_TAC[]);;

let CF2BAUX_sound_Raise = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) e.
     cf_sound p (Raise e) (cf_raise e)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cf_raise_def] THEN MATCH_MP_TAC CF2BAUX_sound_step THEN
  REWRITE_TAC[SEP_IMP_def] THEN REPEAT STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`cf_Exn v`; `h_i:heap`; `{}:heap`; `st:(FFI)state`] THEN
  ASM_SIMP_TAC[SPLIT3_of_SPLIT_emp3] THEN CAKE_REWRITE_TAC[evaluate_def] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP exp2v_evaluate th]) THEN
  CAKE_REWRITE_TAC[HD]);;

let CF2BAUX_sound_Lannot = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) e x.
     cf_sound p e (cf_cf p e) ==> cf_sound p (Lannot e x) (cf_cf p e)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC(TAUT `(a <=> b) ==> b ==> a`) THEN
  MATCH_MP_TAC CF2BAUX_sound_cong THEN REWRITE_TAC[evaluate_def]);;

let CF2BAUX_sound_Tannot = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) e x.
     cf_sound p e (cf_cf p e) ==> cf_sound p (Tannot e x) (cf_cf p e)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC(TAUT `(a <=> b) ==> b ==> a`) THEN
  MATCH_MP_TAC CF2BAUX_sound_cong THEN REWRITE_TAC[evaluate_def]);;

let CF2BAUX_sound_If = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) cond e1 e2.
     cf_sound p e1 (cf_cf p e1) /\ cf_sound p e2 (cf_cf p e2) ==>
     cf_sound p (If cond e1 e2) (cf_if cond (cf_cf p e1) (cf_cf p e2))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cf_if_def] THEN STRIP_TAC THEN
  MATCH_MP_TAC sound_local THEN REWRITE_TAC[cf_sound_def] THEN
  MAP_EVERY X_GEN_TAC [`env:v sem_env`; `H:hprop`; `Q:res->hprop`] THEN
  DISCH_THEN(X_CHOOSE_THEN `condv:v` (X_CHOOSE_THEN `b:bool` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `!(st:(FFI)state). evaluate st env [If cond e1 e2] =
                 evaluate st env [if b then e1 else e2]` ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[evaluate_def] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP exp2v_evaluate th]) THEN
    REWRITE_TAC[fix_clock_def; LE_REFL; with_clock_self] THEN CAKE_REWRITE_TAC[HD] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ml_BOOL_def]) THEN ASM_REWRITE_TAC[do_if_def] THEN
    REWRITE_TAC[semanticPrimitivesProps_Boolv_11] THEN QCASES_ON "b" THEN REWRITE_TAC[] THEN
    CAKE_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)`;
                 `env:v sem_env`; `If cond e1 e2`; `env:v sem_env`;
                 `if b then e1 else e2:exp`; `H:hprop`; `Q:res->hprop`]
                CF2BAUX_htriple_valid_cong) THEN
  ASM_REWRITE_TAC[evaluate_ck_def] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_CASES_TAC `b:bool` THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[cf_sound_def]) THEN ASM_SIMP_TAC[]);;

let CF2BAUX_sound_Log = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) lop e1 e2.
     cf_sound p e2 (cf_cf p e2) ==>
     cf_sound p (Log lop e1 e2) (cf_log lop e1 (cf_cf p e2))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cf_log_def] THEN DISCH_TAC THEN
  MATCH_MP_TAC sound_local THEN REWRITE_TAC[cf_sound_def] THEN
  MAP_EVERY X_GEN_TAC [`env:v sem_env`; `H:hprop`; `Q:res->hprop`] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:v` (X_CHOOSE_THEN `b:bool` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN (CASE_TERM `!(st:(FFI)state). evaluate st env [Log lop e1 e2] =
                 match do_log lop v e2 with
                   NONE -> (st,Rerr (Rabort Rtype_error))
                 | SOME (Exp e) -> evaluate st env [e]
                 | SOME (Val v) -> (st,Rval [v])`) ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[evaluate_def] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP exp2v_evaluate th]) THEN
    REWRITE_TAC[fix_clock_def; LE_REFL; with_clock_self] THEN CAKE_REWRITE_TAC[HD];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ml_BOOL_def; do_log_def]) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) && lhs(concl th) = `v:v`)) THEN
  QPAT_X_ASSUM "!st. evaluate _ _ _ = _" MP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    try fst(dest_const(fst(strip_comb(concl th)))) = "lop_CASE" with _ -> false)) THEN
  QCASES_ON "lop" THEN BOOL_CASES_TAC `b:bool` THEN
  CAKE_REWRITE_TAC[semanticPrimitivesProps_Boolv_11; distinctness "lop"] THEN
  REPEAT DISCH_TAC THENL
   [MP_TAC(ISPECL [`p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)`;
                   `env:v sem_env`; `Log Andalso e1 e2`; `env:v sem_env`; `e2:exp`;
                   `H:hprop`; `Q:res->hprop`] CF2BAUX_htriple_valid_cong) THEN
    ASM_REWRITE_TAC[evaluate_ck_def] THEN DISCH_THEN SUBST1_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[cf_sound_def]) THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC CF2BAUX_htriple_valid_step THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SEP_IMP_def]) THEN REPEAT STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`cf_Val (Boolv F)`; `h_i:heap`; `{}:heap`; `st:(FFI)state`] THEN
    ASM_SIMP_TAC[SPLIT3_of_SPLIT_emp3] THEN CAKE_REWRITE_TAC[];
    MATCH_MP_TAC CF2BAUX_htriple_valid_step THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SEP_IMP_def]) THEN REPEAT STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`cf_Val (Boolv T)`; `h_i:heap`; `{}:heap`; `st:(FFI)state`] THEN
    ASM_SIMP_TAC[SPLIT3_of_SPLIT_emp3] THEN CAKE_REWRITE_TAC[];
    MP_TAC(ISPECL [`p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)`;
                   `env:v sem_env`; `Log Orelse e1 e2`; `env:v sem_env`; `e2:exp`;
                   `H:hprop`; `Q:res->hprop`] CF2BAUX_htriple_valid_cong) THEN
    ASM_REWRITE_TAC[evaluate_ck_def] THEN DISCH_THEN SUBST1_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[cf_sound_def]) THEN ASM_SIMP_TAC[]]);;

let CF2BAUX_sound_Mat = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) e branches.
     (!y. MEM y branches ==> cf_sound p (SND y) (cf_cf p (SND y))) ==>
     cf_sound p (Mat e branches)
       (cf_match e (MAP (\b. (FST b,cf_cf p (SND b))) branches))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cf_match_def] THEN DISCH_TAC THEN
  MATCH_MP_TAC sound_local THEN REWRITE_TAC[cf_sound_def; htriple_valid_def] THEN
  MAP_EVERY X_GEN_TAC [`env:v sem_env`; `H:hprop`; `Q:res->hprop`] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:v` STRIP_ASSUME_TAC) THEN
  MAP_EVERY X_GEN_TAC [`st:(FFI)state`; `h_i:heap`; `h_k:heap`] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`v:v`; `env:v sem_env`; `H:hprop`; `Q:res->hprop`; `bind_exn_v`;
                 `branches:(pat#exp)list`;
                 `p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)`;
                 `st:(FFI)state`; `h_i:heap`; `h_k:heap`] cf_cases_evaluate_match) THEN
  ASM_REWRITE_TAC[GSYM ALL_MEM] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:res` (X_CHOOSE_THEN `h_f:heap` (X_CHOOSE_THEN `h_g:heap`
    (X_CHOOSE_THEN `heap:heap` STRIP_ASSUME_TAC)))) THEN
  MAP_EVERY EXISTS_TAC [`r:res`; `h_f:heap`; `h_g:heap`; `heap:heap`] THEN
  ASM_REWRITE_TAC[evaluate_to_heap_def; evaluate_ck_def] THEN
  SUBGOAL_THEN `!ck. evaluate (state_clock_fupd (combin_K ck) (st:(FFI)state)) env
                       [Mat e branches] =
                     evaluate_match (state_clock_fupd (combin_K ck) st) env v branches
                       bind_exn_v` (fun th -> ASM_REWRITE_TAC[th]) THEN
  GEN_TAC THEN REWRITE_TAC[evaluate_def] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP exp2v_evaluate th]) THEN
  REWRITE_TAC[fix_clock_def; LE_REFL; with_clock_self; with_clock_clock] THEN
  CAKE_REWRITE_TAC[HD] THEN SIMP[] THEN ASM_REWRITE_TAC[]);;

let CF2BAUX_sound_Letrec = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) funs e.
     (!x. MEM x (letrec_pull_params funs) ==>
          cf_sound p (SND (SND x)) (cf_cf p (SND (SND x)))) /\
     cf_sound p e (cf_cf p e) ==>
     cf_sound p (Letrec funs e)
       (cf_fun_rec p (MAP (\fx. (fx,cf_cf p (SND (SND fx)))) (letrec_pull_params funs))
          (cf_cf p e))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cf_fun_rec_def] THEN MATCH_MP_TAC sound_local THEN
  MP_TAC(SPECL [`p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)`;
                `funs:(mlstring#mlstring#exp)list`; `e:exp`] cf_letrec_sound) THEN
  ASM_REWRITE_TAC[cf_sound_def] THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`env:v sem_env`; `H:hprop`; `Q:res->hprop`] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[MAP_MAP_o; o_DEF] THEN
  CAKE_REWRITE_TAC[ETA_AX; MAP_ID] THEN
  DISCH_THEN(MP_TAC o SPEC (CASE_TERM
    `MAP (\x. match x with (f,_,_) -> naryRecclosure env (letrec_pull_params funs) f)
         (funs:(mlstring#mlstring#exp)list)`)) THEN
  REWRITE_TAC[LENGTH_MAP; letrec_pull_params_LENGTH] THEN
  REWRITE_TAC[letrec_pull_params_names] THEN
  DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[]);;

(* helpers: an evaluation in two parts, the first one an evaluation of es  *)
(* that ends normally (with res0) and the second a continuation K that has *)
(* the clock properties of evaluate and evaluate_match                     *)
let CF2BAUX_seq_Div = prove
 (`!(st:(FFI)state) env es st' res0 (K:(FFI)state->(FFI)state#(v list,v)result)
    (E:num->(FFI)state#(v list,v)result) io.
     (?ck. evaluate (state_clock_fupd (combin_K ck) st) env es = (st',res0)) /\
     ~(res0 = Rerr (Rabort Rtimeout_error)) /\
     (!k ck1. evaluate (state_clock_fupd (combin_K k) st) env es =
              (state_clock_fupd (combin_K ck1) st',res0) ==>
              E k = K (state_clock_fupd (combin_K ck1) st')) /\
     (!k st1. evaluate (state_clock_fupd (combin_K k) st) env es =
              (st1,Rerr (Rabort Rtimeout_error)) ==>
              E k = (st1,Rerr (Rabort Rtimeout_error))) /\
     (!s. io_events_mono (state_ffi s) (state_ffi (FST (K s)))) /\
     (!ck. ?s. K (state_clock_fupd (combin_K ck) st') = (s,Rerr (Rabort Rtimeout_error))) /\
     lprefix_lub
       (IMAGE (\ck. llist_fromList (ffi_state_io_events (state_ffi
                      (FST (K (state_clock_fupd (combin_K ck) st')))))) (:num)) io
     ==> (!k. ?s. E k = (s,Rerr (Rabort Rtimeout_error))) /\
         lprefix_lub
           (IMAGE (\k. llist_fromList (ffi_state_io_events (state_ffi (FST (E k)))))
                  (:num)) io`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `ck0:num`) (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "B") (CONJUNCTS_THEN2 (LABEL_TAC "C")
    (CONJUNCTS_THEN2 (LABEL_TAC "mono") (CONJUNCTS_THEN2 (LABEL_TAC "D")
    (LABEL_TAC "lub"))))))) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] evaluate_set_init_clock)) THEN
  ASM_REWRITE_TAC[with_clock_with_clock] THEN DISCH_THEN(LABEL_TAC "init") THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] evaluate_set_clock)) THEN
  ASM_REWRITE_TAC[with_clock_with_clock] THEN DISCH_THEN(LABEL_TAC "set") THEN
  CONJ_TAC THENL
   [X_GEN_TAC `k:num` THEN USE_THEN "init" (STRIP_ASSUME_TAC o SPEC `k:num`) THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
      USE_THEN "B" (fun th -> FIRST_ASSUM(SUBST1_TAC o MATCH_MP th)) THEN
      ASM_REWRITE_TAC[];
      FIRST_X_ASSUM SUBST_ALL_TAC THEN
      USE_THEN "C" (fun th -> FIRST_ASSUM(SUBST1_TAC o MATCH_MP th)) THEN
      MESON_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL [`IMAGE (\ck. llist_fromList (ffi_state_io_events (state_ffi
                      (FST ((K:(FFI)state->(FFI)state#(v list,v)result)
                             (state_clock_fupd (combin_K ck) st')))))) (:num)`]
               lprefix_lub_subset) THEN
  ASM_REWRITE_TAC[SUBSET; IN_IMAGE; IN_UNIV] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:io_event llist` THEN DISCH_THEN(X_CHOOSE_THEN `ck:num` SUBST1_TAC) THEN
    USE_THEN "set" (X_CHOOSE_TAC `ck1:num` o SPEC `ck:num`) THEN
    EXISTS_TAC `ck1:num` THEN
    USE_THEN "B" (fun th -> FIRST_ASSUM(SUBST1_TAC o MATCH_MP th)) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `x:io_event llist` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `k:num` SUBST1_TAC) ASSUME_TAC) THEN
  USE_THEN "init" (STRIP_ASSUME_TAC o SPEC `k:num`) THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
    USE_THEN "B" (fun th -> FIRST_ASSUM(SUBST1_TAC o MATCH_MP th)) THEN
    MESON_TAC[GEN_ALL LPREFIX_REFL];
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    USE_THEN "C" (fun th -> FIRST_ASSUM(SUBST1_TAC o MATCH_MP th)) THEN
    EXISTS_TAC `llist_fromList (ffi_state_io_events (state_ffi
                  (FST ((K:(FFI)state->(FFI)state#(v list,v)result)
                         (state_clock_fupd (combin_K 0) st')))))` THEN
    CONJ_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[LPREFIX_fromList_fromList] THEN
    MATCH_MP_TAC cf_isPREFIX_TRANS THEN
    EXISTS_TAC `ffi_state_io_events (state_ffi (st':(FFI)state))` THEN CONJ_TAC THENL
     [ASM_MESON_TAC[io_events_mono_def];
      USE_THEN "mono" (MP_TAC o SPEC `state_clock_fupd (combin_K 0) (st':(FFI)state)`) THEN
      REWRITE_TAC[io_events_mono_def] THEN SIMP[]]]);;

let CF2BAUX_seq_term = prove
 (`!(st:(FFI)state) env es st' res0 (K:(FFI)state->(FFI)state#(v list,v)result)
    (E:num->(FFI)state#(v list,v)result) ck ck2 st2 res.
     evaluate (state_clock_fupd (combin_K ck) st) env es = (st',res0) /\
     ~(res0 = Rerr (Rabort Rtimeout_error)) /\
     (!k ck1. evaluate (state_clock_fupd (combin_K k) st) env es =
              (state_clock_fupd (combin_K ck1) st',res0) ==>
              E k = K (state_clock_fupd (combin_K ck1) st')) /\
     (!s s2 r extra. K s = (s2,r) /\ ~(r = Rerr (Rabort Rtimeout_error)) ==>
        K (state_clock_fupd (combin_K (state_clock s + extra)) s) =
        (state_clock_fupd (combin_K (state_clock s2 + extra)) s2,r)) /\
     K (state_clock_fupd (combin_K ck2) st') = (st2,res) /\
     ~(res = Rerr (Rabort Rtimeout_error))
     ==> E (ck + ck2) =
         (state_clock_fupd (combin_K (state_clock st2 + state_clock st')) st2,res)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "B") (CONJUNCTS_THEN2 (LABEL_TAC "add")
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))) THEN
  MP_TAC(ISPECL [`state_clock_fupd (combin_K ck) (st:(FFI)state)`; `env:v sem_env`;
                 `es:exp list`; `st':(FFI)state`; `res0:(v list,v)result`; `ck2:num`]
                evaluate_add_to_clock) THEN
  ASM_REWRITE_TAC[with_clock_with_clock; with_clock_clock] THEN DISCH_TAC THEN
  USE_THEN "B" (fun th -> FIRST_ASSUM(SUBST1_TAC o MATCH_MP th)) THEN
  REMOVE_THEN "add" (MP_TAC o SPECL [`state_clock_fupd (combin_K ck2) (st':(FFI)state)`;
    `st2:(FFI)state`; `res:(v list,v)result`; `state_clock (st':(FFI)state)`]) THEN
  ASM_REWRITE_TAC[with_clock_with_clock; with_clock_clock] THEN
  SUBGOAL_THEN `ck2 + state_clock (st':(FFI)state) = state_clock st' + ck2` SUBST1_TAC THENL
   [ARITH_TAC; SIMP_TAC[]]);;

(* helpers: the runs of Let *)
let CF2BAUX_fix_clock_evaluate = prove
 (`!(s:(FFI)state) env e s1 r.
     evaluate s env e = (s1,r) ==> fix_clock s (s1,r) = (s1,r)`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(ASSUME_TAC o MATCH_MP (CONJUNCT1 evaluate_clock)) THEN
  ASM_REWRITE_TAC[fix_clock_def; with_clock_self]);;

let CF2BAUX_evaluate_Let_val = prove
 (`!(s:(FFI)state) env opt e1 e2 s1 v.
     evaluate s env [e1] = (s1,Rval [v]) ==>
     evaluate s env [Let opt e1 e2] =
     evaluate s1 (sem_env_v_fupd (combin_K (nsOptBind opt v (sem_env_v env))) env) [e2]`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[evaluate_def] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[th; MATCH_MP CF2BAUX_fix_clock_evaluate th]) THEN
  CAKE_REWRITE_TAC[HD]);;

let CF2BAUX_evaluate_Let_err = prove
 (`!(s:(FFI)state) env opt e1 e2 s1 err.
     evaluate s env [e1] = (s1,Rerr err) ==>
     evaluate s env [Let opt e1 e2] = (s1,Rerr err)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[evaluate_def] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[th; MATCH_MP CF2BAUX_fix_clock_evaluate th]) THEN
  CAKE_REWRITE_TAC[]);;

(* helpers: the runs of a let (first e1, then e2) and of a handle (first e, *)
(* then the rows).  The tactics act on the goals of CF2BAUX_sound_Let and    *)
(* CF2BAUX_sound_Handle and use their names: st and env (the initial state   *)
(* and environment), ck and st1 (the run of the first part), h_f h_g heap    *)
(* (its heaps) and the label "inv" (the post-condition implication).  The    *)
(* arguments: es and res0 (the first part and its result), kt (the run of    *)
(* the second part from a state), et (the run of the whole expression from   *)
(* a clock), btac and ctac (they prove that et is the composition).          *)
let CF2BAUX_seq_tac es res0 kt et btac =
  FIRST_X_ASSUM(X_CHOOSE_THEN `ck2:num` (X_CHOOSE_THEN `st2:(FFI)state` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC
    [`ck + ck2:num`;
     `state_clock_fupd (combin_K (state_clock st2 + state_clock (st1:(FFI)state)))
        (st2:(FFI)state)`] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC (BETA_RULE (ISPECL
      [`st:(FFI)state`; `env:v sem_env`; es; `st1:(FFI)state`; res0; kt; et]
      CF2BAUX_seq_term)) THEN
    ASM_REWRITE_TAC[] THEN CAKE_REWRITE_TAC[] THEN CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [btac;
      FIRST [MATCH_MP_TAC evaluate_add_to_clock; MATCH_MP_TAC evaluate_match_add_to_clock] THEN
      ASM_REWRITE_TAC[]];
    SIMP[st2heap_clock] THEN ASM_REWRITE_TAC[]];;

let CF2BAUX_seq_div_tac es res0 kt et btac ctac =
  MATCH_MP_TAC (BETA_RULE (ISPECL
      [`st:(FFI)state`; `env:v sem_env`; es; `st1:(FFI)state`; res0; kt; et]
      CF2BAUX_seq_Div)) THEN
  ASM_REWRITE_TAC[CONJUNCT1 evaluate_io_events_mono;
                  CONJUNCT1 (CONJUNCT2 evaluate_io_events_mono)] THEN
  CAKE_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [EXISTS_TAC `ck:num` THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN btac;
    REPEAT STRIP_TAC THEN ctac];;

(* the first part ends with an error r that the post-condition implication  *)
(* passes on; lemma gives the run of the whole expression                   *)
let CF2BAUX_first_err_tac r lemma =
  USE_THEN "inv" (STRIP_ASSUME_TAC o REWRITE_RULE(SEP_IMP_def :: SEP_IMPPOST_VARIANTS)) THEN
  MAP_EVERY EXISTS_TAC [r; `h_f:heap`; `h_g:heap`; `heap:heap`] THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[evaluate_to_heap_def; evaluate_ck_def] THEN CAKE_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `ck:num` (X_CHOOSE_THEN `st1:(FFI)state` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`ck:num`; `st1:(FFI)state`] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP lemma th]) THEN
  ASM_REWRITE_TAC[];;

(* the first part diverges (cf_Div io); eqt says that each run of the whole *)
(* expression is the run of the first part                                  *)
let CF2BAUX_first_div_tac r eqt lemma =
  USE_THEN "inv" (STRIP_ASSUME_TAC o REWRITE_RULE(SEP_IMP_def :: SEP_IMPPOST_VARIANTS)) THEN
  MAP_EVERY EXISTS_TAC [r; `h_f:heap`; `h_g:heap`; `heap:heap`] THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[evaluate_to_heap_def; evaluate_ck_def] THEN CAKE_REWRITE_TAC[] THEN
  SUBGOAL_THEN eqt (fun th -> ASM_REWRITE_TAC[th]) THEN
  X_GEN_TAC `ck:num` THEN
  FIRST_ASSUM(X_CHOOSE_TAC `st1:(FFI)state` o SPEC `ck:num` o CONJUNCT1) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP lemma th]) THEN
  ASM_REWRITE_TAC[];;

(* [cf_sound], case Let (a let that does not bind a function) *)
let CF2BAUX_sound_Let = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) opt e1 e2.
     cf_sound p e1 (cf_cf p e1) /\ cf_sound p e2 (cf_cf p e2) ==>
     cf_sound p (Let opt e1 e2) (cf_let opt (cf_cf p e1) (cf_cf p e2))`,
  let es = `[e1]:exp list` and res0 = `Rval [a]:(v list,v)result`
  and kt = `\s:(FFI)state. evaluate s (sem_env_v_fupd (combin_K (nsOptBind opt (a:v)
              (sem_env_v env))) (env:v sem_env)) [e2]`
  and et = `\k. evaluate (state_clock_fupd (combin_K k) (st:(FFI)state)) env [Let opt e1 e2]`
  and btac = MATCH_MP_TAC CF2BAUX_evaluate_Let_val THEN ASM_REWRITE_TAC[]
  and ctac = MATCH_MP_TAC CF2BAUX_evaluate_Let_err THEN ASM_REWRITE_TAC[] in
  REPEAT GEN_TAC THEN REWRITE_TAC[cf_let_def] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih1") (LABEL_TAC "ih2")) THEN
  MATCH_MP_TAC sound_local THEN REWRITE_TAC[cf_sound_def; htriple_valid_def] THEN
  MAP_EVERY X_GEN_TAC [`env:v sem_env`; `H:hprop`; `Q:res->hprop`] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q':res->hprop` (CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "inv")) (LABEL_TAC "rest"))) THEN
  MAP_EVERY X_GEN_TAC [`st:(FFI)state`; `h_i:heap`; `h_k:heap`] THEN REPEAT DISCH_TAC THEN
  USE_THEN "ih1" (MP_TAC o SPECL [`env:v sem_env`; `H:hprop`; `Q':res->hprop`] o
     REWRITE_RULE[cf_sound_def]) THEN
  ASM_REWRITE_TAC[htriple_valid_def] THEN
  DISCH_THEN(MP_TAC o SPECL [`st:(FFI)state`; `h_i:heap`; `h_k:heap`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r1:res` (X_CHOOSE_THEN `h_f:heap` (X_CHOOSE_THEN `h_g:heap`
     (X_CHOOSE_THEN `heap:heap` STRIP_ASSUME_TAC)))) THEN
  QCASES_ON "r1" THEN RULE_ASSUM_TAC(REWRITE_RULE[evaluate_to_heap_def; evaluate_ck_def]) THEN
  RULE_ASSUM_TAC(CAKE_REWRITE_RULE[]) THENL
   [(* e1 returns a value a: run e2 *)
    FIRST_X_ASSUM(X_CHOOSE_THEN `ck:num` (X_CHOOSE_THEN `st1:(FFI)state` STRIP_ASSUME_TAC)) THEN
    REMOVE_THEN "rest" (ASSUME_TAC o SPEC `a:v`) THEN
    REMOVE_THEN "ih2" (MP_TAC o SPECL
      [`sem_env_v_fupd (combin_K (nsOptBind opt (a:v) (sem_env_v env))) (env:v sem_env)`;
       `(Q':res->hprop) (cf_Val a)`; `Q:res->hprop`] o REWRITE_RULE[cf_sound_def]) THEN
    ASM_REWRITE_TAC[htriple_valid_def] THEN
    DISCH_THEN(MP_TAC o SPECL [`st1:(FFI)state`; `h_f:heap`; `h_k UNION h_g:heap`]) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[SPLIT_of_SPLIT3_2u3]; ALL_TAC] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `r2:res` (X_CHOOSE_THEN `h_f2:heap` (X_CHOOSE_THEN `h_g2:heap`
      (X_CHOOSE_THEN `heap2:heap` STRIP_ASSUME_TAC)))) THEN
    MAP_EVERY EXISTS_TAC [`r2:res`; `h_f2:heap`; `h_g UNION h_g2:heap`; `heap2:heap`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [SPLIT_TAC; ALL_TAC] THEN
    QCASES_ON "r2" THEN RULE_ASSUM_TAC(REWRITE_RULE[evaluate_to_heap_def; evaluate_ck_def]) THEN
    RULE_ASSUM_TAC(CAKE_REWRITE_RULE[]) THEN
    REWRITE_TAC[evaluate_to_heap_def; evaluate_ck_def] THEN CAKE_REWRITE_TAC[] THENL
     [CF2BAUX_seq_tac es res0 kt et btac; CF2BAUX_seq_tac es res0 kt et btac;
      CF2BAUX_seq_tac es res0 kt et btac; CF2BAUX_seq_div_tac es res0 kt et btac ctac];
    CF2BAUX_first_err_tac `cf_Exn a` CF2BAUX_evaluate_Let_err;
    CF2BAUX_first_err_tac `cf_FFIDiv a0 a1 a2` CF2BAUX_evaluate_Let_err;
    CF2BAUX_first_div_tac `cf_Div a`
      `!ck. evaluate (state_clock_fupd (combin_K ck) (st:(FFI)state)) env [Let opt e1 e2] =
            evaluate (state_clock_fupd (combin_K ck) st) env [e1]`
      CF2BAUX_evaluate_Let_err]);;

(* helpers: the runs of Handle *)
let CF2BAUX_evaluate_Handle_val = prove
 (`!(s:(FFI)state) env e pes s1 vs.
     evaluate s env [e] = (s1,Rval vs) ==>
     evaluate s env [Handle e pes] = (s1,Rval vs)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[evaluate_def] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[th; MATCH_MP CF2BAUX_fix_clock_evaluate th]) THEN
  CAKE_REWRITE_TAC[]);;

let CF2BAUX_evaluate_Handle_abort = prove
 (`!(s:(FFI)state) env e pes s1 a.
     evaluate s env [e] = (s1,Rerr (Rabort a)) ==>
     evaluate s env [Handle e pes] = (s1,Rerr (Rabort a))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[evaluate_def] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[th; MATCH_MP CF2BAUX_fix_clock_evaluate th]) THEN
  CAKE_REWRITE_TAC[]);;

let CF2BAUX_evaluate_Handle_raise = prove
 (`!(s:(FFI)state) env e pes s1 v.
     evaluate s env [e] = (s1,Rerr (Rraise v)) /\
     can_pmatch_all (sem_env_c env) (state_refs s1) (MAP FST pes) v ==>
     evaluate s env [Handle e pes] = evaluate_match s1 env v pes v`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[evaluate_def] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[th; MATCH_MP CF2BAUX_fix_clock_evaluate th]) THEN
  CAKE_REWRITE_TAC[] THEN ASM_REWRITE_TAC[]);;

(* [cf_sound], case Handle *)
let CF2BAUX_sound_Handle = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) e branches.
     cf_sound p e (cf_cf p e) /\
     (!y. MEM y branches ==> cf_sound p (SND y) (cf_cf p (SND y))) ==>
     cf_sound p (Handle e branches)
       (cf_handle (cf_cf p e) (MAP (\b. (FST b,cf_cf p (SND b))) branches))`,
  let es = `[e]:exp list` and res0 = `Rerr (Rraise a):(v list,v)result`
  and kt = `\s:(FFI)state. evaluate_match s (env:v sem_env) (a:v) branches a`
  and et = `\k. evaluate (state_clock_fupd (combin_K k) (st:(FFI)state)) env
                  [Handle e branches]`
  and btac = MATCH_MP_TAC CF2BAUX_evaluate_Handle_raise THEN ASM_REWRITE_TAC[] THEN
             SIMP[] THEN ASM_REWRITE_TAC[]
  and ctac = MATCH_MP_TAC CF2BAUX_evaluate_Handle_abort THEN ASM_REWRITE_TAC[] in
  REPEAT GEN_TAC THEN REWRITE_TAC[cf_handle_def] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih1") (LABEL_TAC "ih2")) THEN
  MATCH_MP_TAC sound_local THEN REWRITE_TAC[cf_sound_def; htriple_valid_def] THEN
  MAP_EVERY X_GEN_TAC [`env:v sem_env`; `H:hprop`; `Q:res->hprop`] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q':res->hprop` (CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "inv")) (LABEL_TAC "rest"))) THEN
  MAP_EVERY X_GEN_TAC [`st:(FFI)state`; `h_i:heap`; `h_k:heap`] THEN REPEAT DISCH_TAC THEN
  USE_THEN "ih1" (MP_TAC o SPECL [`env:v sem_env`; `H:hprop`; `Q':res->hprop`] o
     REWRITE_RULE[cf_sound_def]) THEN
  ASM_REWRITE_TAC[htriple_valid_def] THEN
  DISCH_THEN(MP_TAC o SPECL [`st:(FFI)state`; `h_i:heap`; `h_k:heap`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r1:res` (X_CHOOSE_THEN `h_f:heap` (X_CHOOSE_THEN `h_g:heap`
     (X_CHOOSE_THEN `heap:heap` STRIP_ASSUME_TAC)))) THEN
  QCASES_ON "r1" THEN RULE_ASSUM_TAC(REWRITE_RULE[evaluate_to_heap_def; evaluate_ck_def]) THEN
  RULE_ASSUM_TAC(CAKE_REWRITE_RULE[]) THENL
   [CF2BAUX_first_err_tac `cf_Val a` CF2BAUX_evaluate_Handle_val;
    (* e raises a: run the rows *)
    FIRST_X_ASSUM(X_CHOOSE_THEN `ck:num` (X_CHOOSE_THEN `st1:(FFI)state` STRIP_ASSUME_TAC)) THEN
    REMOVE_THEN "rest" (ASSUME_TAC o SPEC `a:v`) THEN
    MP_TAC(ISPECL [`a:v`; `env:v sem_env`; `(Q':res->hprop) (cf_Exn a)`; `Q:res->hprop`;
      `a:v`; `branches:(pat#exp)list`;
      `p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)`;
      `st1:(FFI)state`; `h_f:heap`; `h_k UNION h_g:heap`] cf_cases_evaluate_match) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[GSYM ALL_MEM] THEN BETA_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[SPLIT_of_SPLIT3_2u3]; ALL_TAC] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `r2:res` (X_CHOOSE_THEN `h_f2:heap` (X_CHOOSE_THEN `h_g2:heap`
      (X_CHOOSE_THEN `heap2:heap` STRIP_ASSUME_TAC)))) THEN
    MAP_EVERY EXISTS_TAC [`r2:res`; `h_f2:heap`; `h_g UNION h_g2:heap`; `heap2:heap`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [SPLIT_TAC; ALL_TAC] THEN
    QCASES_ON "r2" THEN RULE_ASSUM_TAC(CAKE_REWRITE_RULE[]) THEN
    REWRITE_TAC[evaluate_to_heap_def; evaluate_ck_def] THEN CAKE_REWRITE_TAC[] THENL
     [CF2BAUX_seq_tac es res0 kt et btac; CF2BAUX_seq_tac es res0 kt et btac;
      CF2BAUX_seq_tac es res0 kt et btac; CF2BAUX_seq_div_tac es res0 kt et btac ctac];
    CF2BAUX_first_err_tac `cf_FFIDiv a0 a1 a2` CF2BAUX_evaluate_Handle_abort;
    CF2BAUX_first_div_tac `cf_Div a`
      `!ck. evaluate (state_clock_fupd (combin_K ck) (st:(FFI)state)) env [Handle e branches] =
            evaluate (state_clock_fupd (combin_K ck) st) env [e]`
      CF2BAUX_evaluate_Handle_abort]);;

(* [cf_sound], case Let of a function: the closure naryClosure of the      *)
(* parameters and the body is a curried function that satisfies the        *)
(* specification of cf_fun (HOL4: the first branch of Resume cf_sound[Let])  *)
let CF2BAUX_sound_Let_Fun = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) opt e1 e2 body.
     is_bound_Fun opt e1 /\ Fun_body e1 = SOME body /\
     cf_sound p body (cf_cf p body) /\ cf_sound p e2 (cf_cf p e2) ==>
     cf_sound p (Let opt e1 e2)
       (cf_fun p (THE opt) (Fun_params e1) (cf_cf p body) (cf_cf p e2))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "ihb") (LABEL_TAC "ih2")))) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `n:mlstring` (X_CHOOSE_THEN `body0:exp` SUBST_ALL_TAC) o
    MATCH_MP is_bound_Fun_unfold) THEN
  QCASES_ON "opt" THEN RULE_ASSUM_TAC(REWRITE_RULE[is_bound_Fun_def]) THEN
  TRY(FIRST_ASSUM CONTR_TAC) THEN REWRITE_TAC[THE_DEF; cf_fun_def; cf_Fun_params_def] THEN
  MATCH_MP_TAC sound_local THEN REWRITE_TAC[cf_sound_def] THEN
  MAP_EVERY X_GEN_TAC [`env:v sem_env`; `H:hprop`; `Q:res->hprop`] THEN
  DISCH_THEN(MP_TAC o SPEC `naryClosure env (CONS n (Fun_params body0)) body`) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] curried_naryClosure) THEN REWRITE_TAC[NOT_CONS_NIL];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] app_of_htriple_valid) THEN
      REWRITE_TAC[NOT_CONS_NIL] THEN CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "ihb" (MATCH_MP_TAC o REWRITE_RULE[cf_sound_def]) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> USE_THEN "ih2" (fun ih ->
    MP_TAC(MATCH_MP (REWRITE_RULE[cf_sound_def] ih) th))) THEN
  MATCH_MP_TAC(TAUT `(b <=> a) ==> a ==> b`) THEN
  MATCH_MP_TAC CF2BAUX_htriple_valid_cong THEN REWRITE_TAC[evaluate_ck_def] THEN
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `naryClosure env (CONS n (Fun_params body0)) body = Closure env n body0`
    SUBST1_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP Fun_params_Fun_body_repack) THEN
    REWRITE_TAC[cf_Fun_params_def; naryFun_def; injectivity "exp"; naryClosure_def];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`state_clock_fupd (combin_K ck) (st:(FFI)state)`; `env:v sem_env`;
    `SOME a:mlstring option`; `Fun n body0`; `e2:exp`;
    `state_clock_fupd (combin_K ck) (st:(FFI)state)`; `Closure env n body0`]
    CF2BAUX_evaluate_Let_val) THEN
  REWRITE_TAC[evaluate_def] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[nsOptBind_def] THEN CAKE_REWRITE_TAC[]);;

(* helpers: the operations of class Simple that the characteristic formulae *)
(* cover end with a value v, change at most the store (to refs') and leave  *)
(* the frame h_k alone (HOL4: cf_strip_sound_tac, cf_evaluate_step_tac and   *)
(* cf_exp2v_evaluate_tac in each case of Resume cf_sound[App])              *)
let CF2BAUX_sound_app = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) op args R.
     getOpClass op = Simple /\
     (!env H Q (st:(FFI)state) h_i h_k.
        R env H Q /\ SPLIT (st2heap p st) (h_i,h_k) /\ H h_i ==>
        ?argsv refs' v h_f.
          exp2v_list env args = SOME argsv /\
          do_app (state_refs st,state_ffi st) op argsv = SOME ((refs',state_ffi st),Rval v) /\
          SPLIT (st2heap p (state_refs_fupd (combin_K refs') st)) (h_f,h_k) /\
          Q (cf_Val v) h_f)
     ==> cf_sound p (App op args) (\env. cf_local (R env))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "step")) THEN
  MATCH_MP_TAC CF2BAUX_sound_step THEN
  MAP_EVERY X_GEN_TAC [`env:v sem_env`; `H:hprop`; `Q:res->hprop`; `st:(FFI)state`;
                       `h_i:heap`; `h_k:heap`] THEN DISCH_TAC THEN
  REMOVE_THEN "step" (MP_TAC o SPECL [`env:v sem_env`; `H:hprop`; `Q:res->hprop`;
    `st:(FFI)state`; `h_i:heap`; `h_k:heap`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `argsv:v list` (X_CHOOSE_THEN `refs':(v store_v)list`
    (X_CHOOSE_THEN `v:v` (X_CHOOSE_THEN `h_f:heap` STRIP_ASSUME_TAC)))) THEN
  MAP_EVERY EXISTS_TAC [`cf_Val v`; `h_f:heap`; `{}:heap`;
                        `state_refs_fupd (combin_K refs') (st:(FFI)state)`] THEN
  ASM_REWRITE_TAC[SPLIT3_emp3] THEN CAKE_REWRITE_TAC[] THEN
  CONJ_TAC THENL [SIMP[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`st:(FFI)state`; `env:v sem_env`; `op:op`; `args:exp list`;
                 `argsv:v list`] CF2BAUX_evaluate_Simple) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN CAKE_REWRITE_TAC[list_result_def] THEN
  SIMP[RECORD_SELFID_ss]);;

(* the operations that read the store at most *)
let CF2BAUX_sound_app_pure = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) op args R.
     getOpClass op = Simple /\
     (!env H Q (st:(FFI)state) h_i h_k.
        R env H Q /\ SPLIT (st2heap p st) (h_i,h_k) /\ H h_i ==>
        ?argsv v.
          exp2v_list env args = SOME argsv /\
          do_app (state_refs st,state_ffi st) op argsv =
            SOME ((state_refs st,state_ffi st),Rval v) /\
          Q (cf_Val v) h_i)
     ==> cf_sound p (App op args) (\env. cf_local (R env))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "step")) THEN
  MATCH_MP_TAC CF2BAUX_sound_app THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`env:v sem_env`; `H:hprop`; `Q:res->hprop`; `st:(FFI)state`;
                       `h_i:heap`; `h_k:heap`] THEN DISCH_TAC THEN
  REMOVE_THEN "step" (MP_TAC o SPECL [`env:v sem_env`; `H:hprop`; `Q:res->hprop`;
    `st:(FFI)state`; `h_i:heap`; `h_k:heap`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `argsv:v list` (X_CHOOSE_THEN `v:v` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`argsv:v list`; `state_refs (st:(FFI)state)`; `v:v`; `h_i:heap`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `state_refs_fupd (combin_K (state_refs st)) (st:(FFI)state) = st`
    (fun th -> ASM_REWRITE_TAC[th]) THEN SIMP[RECORD_SELFID_ss]);;

(* [cf_sound], the operations without effects on the heap (HOL4: the cases *)
(* Arith a IntT, FromTo ..., Equality and Test (Compare cmp) IntT of Resume  *)
(* cf_sound[App])                                                            *)
let CF2BAUX_pure_op_tac cfdef appdef argsv extra =
  REPEAT GEN_TAC THEN REWRITE_TAC[cfdef] THEN MATCH_MP_TAC CF2BAUX_sound_app_pure THEN
  REWRITE_TAC[getOpClass_def] THEN CAKE_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[appdef; SEP_IMP_def]) THEN
  EXISTS_TAC argsv THEN
  ASM_REWRITE_TAC[exp2v_list_def] THEN CAKE_REWRITE_TAC[] THEN
  REWRITE_TAC[do_app_def] THEN CAKE_REWRITE_TAC extra THEN
  ASM_REWRITE_TAC[EXISTS_REFL; GSYM EXISTS_REFL] THEN CAKE_REWRITE_TAC[] THEN
  REWRITE_TAC[option_INJ; PAIR_EQ; injectivity "result"; UNWIND_THM1] THEN ASM_SIMP_TAC[];;

let CF2BAUX_sound_arith = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) arith x1 x2.
     cf_sound p (App (Arith arith IntT) [x1; x2]) (cf_arith arith x1 x2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cf_arith_def] THEN MATCH_MP_TAC CF2BAUX_sound_app_pure THEN
  REWRITE_TAC[getOpClass_def] THEN CAKE_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  QPAT_X_ASSUM "app_arith _ _ _ _ _" (MP_TAC o REWRITE_RULE[app_arith_def; MEM]) THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  RULE_ASSUM_TAC(CAKE_REWRITE_RULE[SEP_IMP_def]) THEN
  EXISTS_TAC `[Litv (IntLit i1); Litv (IntLit i2)]` THEN
  ASM_REWRITE_TAC[exp2v_list_def] THEN CAKE_REWRITE_TAC[] THEN
  REWRITE_TAC[do_app_def] THEN
  CAKE_REWRITE_TAC[check_type_def; do_arith_def; ALL; MAP; the_Litv_IntLit_def] THEN
  ASM_REWRITE_TAC[EXISTS_REFL; GSYM EXISTS_REFL] THEN CAKE_REWRITE_TAC[] THEN
  REWRITE_TAC[option_INJ; PAIR_EQ; injectivity "result"; UNWIND_THM1] THEN
  ASM_SIMP_TAC[]);;

let CF2BAUX_sound_int_cmp = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) cmp x1 x2.
     cf_sound p (App (Test (Compare cmp) IntT) [x1; x2]) (cf_int_cmp cmp x1 x2)`,
  CF2BAUX_pure_op_tac cf_int_cmp_def app_int_cmp_def
    `[Litv (IntLit i1); Litv (IntLit i2)]` [do_test_def; dest_Litv_def]);;

let CF2BAUX_sound_equality = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) x1 x2.
     cf_sound p (App Equality [x1; x2]) (cf_equality x1 x2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cf_equality_def] THEN
  MATCH_MP_TAC CF2BAUX_sound_app_pure THEN
  REWRITE_TAC[getOpClass_def] THEN CAKE_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  QPAT_X_ASSUM "app_equality _ _ _ _" (STRIP_ASSUME_TAC o REWRITE_RULE[app_equality_def]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SEP_IMP_def]) THEN
  EXISTS_TAC `[v1:v; v2]` THEN
  ASM_REWRITE_TAC[exp2v_list_def] THEN CAKE_REWRITE_TAC[] THEN
  REWRITE_TAC[do_app_def] THEN CAKE_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP (CONJUNCT1 type_match_implies_do_eq_succeeds) th]) THEN
  CAKE_REWRITE_TAC[] THEN
  REWRITE_TAC[option_INJ; PAIR_EQ; injectivity "result"; UNWIND_THM1] THEN ASM_SIMP_TAC[]);;

let CF2BAUX_sound_wordFromInt_W8 = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) x.
     cf_sound p (App (FromTo IntT (WordT W8)) [x]) (cf_wordFromInt_W8 x)`,
  CF2BAUX_pure_op_tac cf_wordFromInt_W8_def app_wordFromInt_W8_def
    `[Litv (IntLit i)]` [check_type_def; do_conversion_def; the_Litv_IntLit_def]);;

let CF2BAUX_sound_wordFromInt_W64 = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) x.
     cf_sound p (App (FromTo IntT (WordT W64)) [x]) (cf_wordFromInt_W64 x)`,
  CF2BAUX_pure_op_tac cf_wordFromInt_W64_def app_wordFromInt_W64_def
    `[Litv (IntLit i)]` [check_type_def; do_conversion_def; the_Litv_IntLit_def]);;

let CF2BAUX_sound_wordToInt_W8 = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) x.
     cf_sound p (App (FromTo (WordT W8) IntT) [x]) (cf_wordToInt_W8 x)`,
  CF2BAUX_pure_op_tac cf_wordToInt_W8_def app_wordToInt_def
    `[Litv (Word8 w)]` [check_type_def; do_conversion_def; the_Litv_Word8_def]);;

let CF2BAUX_sound_wordToInt_W64 = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) x.
     cf_sound p (App (FromTo (WordT W64) IntT) [x]) (cf_wordToInt_W64 x)`,
  CF2BAUX_pure_op_tac cf_wordToInt_W64_def app_wordToInt_def
    `[Litv (Word64 w)]` [check_type_def; do_conversion_def; the_Litv_Word64_def]);;

let CF2BAUX_sound_fpfromword = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) x.
     cf_sound p (App (FromTo (WordT W64) Float64T) [x]) (cf_fpfromword x)`,
  CF2BAUX_pure_op_tac cf_fpfromword_def app_fpfromword_def
    `[Litv (Word64 w)]` [check_type_def; do_conversion_def; the_Litv_Word64_def]);;

let CF2BAUX_sound_fptoword = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) x.
     cf_sound p (App (FromTo Float64T (WordT W64)) [x]) (cf_fptoword x)`,
  CF2BAUX_pure_op_tac cf_fptoword_def app_fptoword_def
    `[Litv (Float64 fp)]` [check_type_def; do_conversion_def; the_Litv_Float64_def]);;

(* helpers: references and arrays in a heap, and the heaps of the stores   *)
(* after an update or an allocation (HOL4: store2heap_IN_LENGTH,             *)
(* store2heap_IN_EL, store2heap_LUPDATE, store2heap_alloc_disjoint and       *)
(* SPLIT_TAC in the cases Opassign, Opref, ... of Resume cf_sound[App])      *)
let CF2BAUX_STAR_REF = prove
 (`!(P:hprop) r x (h:heap).
     (P STAR cf_REF r x) h <=>
     ?l. r = Loc T l /\ cf_Mem l (Refv x) IN h /\ P (h DELETE cf_Mem l (Refv x))`,
  SUBGOAL_THEN `!c (Q:hprop). set_sep_cond c STAR Q = \s. c /\ Q s`
    (fun th -> REWRITE_TAC[cf_REF_def; cf_cell_def; th]) THENL
   [REWRITE_TAC[FUN_EQ_THM; cond_STAR]; ALL_TAC] THEN
  REWRITE_TAC[STAR_def; SEP_EXISTS_THM; set_sep_one_def] THEN
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[CF2BAUX_SPLIT_SING]) THEN ASM_MESON_TAC[];
    STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`(h:heap) DELETE cf_Mem l (Refv x)`; `{cf_Mem l (Refv x)}`] THEN
    ASM_REWRITE_TAC[CF2BAUX_SPLIT_SING] THEN ASM_MESON_TAC[]]);;

let CF2BAUX_STAR_ARRAY = prove
 (`!(P:hprop) a vs (h:heap).
     (P STAR cf_ARRAY a vs) h <=>
     ?l. a = Loc T l /\ cf_Mem l (Varray vs) IN h /\ P (h DELETE cf_Mem l (Varray vs))`,
  SUBGOAL_THEN `!c (Q:hprop). set_sep_cond c STAR Q = \s. c /\ Q s`
    (fun th -> REWRITE_TAC[cf_ARRAY_def; cf_cell_def; th]) THENL
   [REWRITE_TAC[FUN_EQ_THM; cond_STAR]; ALL_TAC] THEN
  REWRITE_TAC[STAR_def; SEP_EXISTS_THM; set_sep_one_def] THEN
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[CF2BAUX_SPLIT_SING]) THEN ASM_MESON_TAC[];
    STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`(h:heap) DELETE cf_Mem l (Varray vs)`; `{cf_Mem l (Varray vs)}`] THEN
    ASM_REWRITE_TAC[CF2BAUX_SPLIT_SING] THEN ASM_MESON_TAC[]]);;

let CF2BAUX_store_IN = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) (st:(FFI)state)
    h_i h_k l x.
     SPLIT (st2heap p st) (h_i,h_k) /\ cf_Mem l x IN h_i ==>
     l < LENGTH (state_refs st) /\ EL l (state_refs st) = x /\
     store_lookup l (state_refs st) = SOME x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `cf_Mem l x IN store2heap (state_refs (st:(FFI)state))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:num`; `x:v store_v`; `p:(FFI->(mlstring,ffi)fmap)#
                    (((mlstring)list#ffi_next)list)`; `state_ffi (st:(FFI)state)`]
                  (GEN_ALL Mem_NOT_IN_ffi2heap)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SPLIT_def; st2heap_def]) THEN ASM SET_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP store2heap_IN_LENGTH) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP store2heap_IN_EL) THEN
  ASM_REWRITE_TAC[store_lookup_def]);;

let CF2BAUX_Mem_IN_st2heap = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) (st:(FFI)state)
    h_i h_k z.
     SPLIT (st2heap p st) (h_i,h_k) /\ (z IN h_i \/ z IN h_k) ==> z IN st2heap p st`,
  REWRITE_TAC[SPLIT_def] THEN SET_TAC[]);;

let CF2BAUX_DELETE_update = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) (st:(FFI)state)
    h_i h_k.
     SPLIT (st2heap p st) (h_i,h_k) ==>
     !l x y. cf_Mem l x IN h_i ==>
             (cf_Mem l y INSERT (h_i DELETE cf_Mem l x)) DELETE cf_Mem l y =
             h_i DELETE cf_Mem l x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(cf_Mem l y IN h_i DELETE cf_Mem l x)` MP_TAC THENL
   [REWRITE_TAC[IN_DELETE; injectivity "heap_part"] THEN STRIP_TAC THEN
    UNDISCH_TAC `~(y:v store_v = x)` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC CF2BAUX_Mem_IN_st2heap_unique THEN
    MAP_EVERY EXISTS_TAC [`p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)`;
                          `st:(FFI)state`; `l:num`] THEN
    ASM_MESON_TAC[CF2BAUX_Mem_IN_st2heap];
    SET_TAC[]]);;

let CF2BAUX_SPLIT_update = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) (st:(FFI)state)
    h_i h_k l x y.
     SPLIT (st2heap p st) (h_i,h_k) /\ cf_Mem l x IN h_i ==>
     SPLIT (st2heap p (state_refs_fupd (combin_K (LUPDATE y l (state_refs st))) st))
           (cf_Mem l y INSERT (h_i DELETE cf_Mem l x),h_k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `cf_Mem l x IN store2heap (state_refs (st:(FFI)state))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:num`; `x:v store_v`; `p:(FFI->(mlstring,ffi)fmap)#
                    (((mlstring)list#ffi_next)list)`; `state_ffi (st:(FFI)state)`]
                  (GEN_ALL Mem_NOT_IN_ffi2heap)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SPLIT_def; st2heap_def]) THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(cf_Mem l y IN h_k)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `y:v store_v = x` SUBST_ALL_TAC THENL
     [MATCH_MP_TAC CF2BAUX_Mem_IN_st2heap_unique THEN
      MAP_EVERY EXISTS_TAC [`p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)`;
                            `st:(FFI)state`; `l:num`] THEN
      ASM_MESON_TAC[CF2BAUX_Mem_IN_st2heap];
      RULE_ASSUM_TAC(REWRITE_RULE[SPLIT_def]) THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[st2heap_def] THEN SIMP[] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP store2heap_LUPDATE th]) THEN
  MP_TAC(ISPECL [`l:num`; `x:v store_v`; `p:(FFI->(mlstring,ffi)fmap)#
                  (((mlstring)list#ffi_next)list)`; `state_ffi (st:(FFI)state)`]
                (GEN_ALL Mem_NOT_IN_ffi2heap)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SPLIT_def; st2heap_def]) THEN REWRITE_TAC[SPLIT_def] THEN
  ASM SET_TAC[]);;

let CF2BAUX_SPLIT_alloc = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) (st:(FFI)state)
    h_i h_k x.
     SPLIT (st2heap p st) (h_i,h_k) ==>
     SPLIT (st2heap p (state_refs_fupd (combin_K (APPEND (state_refs st) [x])) st))
           (cf_Mem (LENGTH (state_refs st)) x INSERT h_i,h_k) /\
     ~(cf_Mem (LENGTH (state_refs st)) x IN h_i)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[st2heap_def] THEN SIMP[] THEN
  REWRITE_TAC[store2heap_append; SPLIT_def] THEN
  MP_TAC(ISPECL [`LENGTH (state_refs (st:(FFI)state))`; `x:v store_v`;
                 `p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)`;
                 `state_ffi (st:(FFI)state)`] (GEN_ALL Mem_NOT_IN_ffi2heap)) THEN
  MP_TAC(ISPECL [`state_refs (st:(FFI)state)`; `x:v store_v`] store2heap_alloc_disjoint) THEN
  SET_TAC[]);;

(* [cf_sound], the operations on references and arrays (HOL4: the cases     *)
(* Opref, Opassign, Opderef, Aalloc, AallocEmpty, Asub, Alength, Aupdate,   *)
(* Aw8alloc, Aw8sub, Aw8length and Aw8update of Resume cf_sound[App]; the   *)
(* unsafe variants have the same characteristic formulae)                   *)

(* the cell (location loc) of the pre-condition HF STAR (cell) of the      *)
(* assumption H ==>> HF STAR (cell), for the heap h_i where H holds         *)
let CF2BAUX_cell_at_tac starlemma loc =
  FIRST_X_ASSUM(fun th ->
    let th' = MATCH_MP th (ASSUME `(H:hprop) h_i`) in
    let th'' = ONCE_REWRITE_RULE[starlemma] th' in
    if concl th'' = concl th' then failwith "CF2BAUX_cell_at_tac" else
    X_CHOOSE_THEN loc (CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC) th'');;

let CF2BAUX_cell_tac starlemma = CF2BAUX_cell_at_tac starlemma `l:num`;;

(* the store facts of the cell at loc with contents x *)
let CF2BAUX_store_at_tac loc x =
  SUBGOAL_THEN (subst [x,`x:v store_v`; loc,`l:num`]
    `l < LENGTH (state_refs (st:(FFI)state)) /\ EL l (state_refs st) = x /\
     store_lookup l (state_refs st) = SOME (x:v store_v)`) STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[CF2BAUX_store_IN; IN_DELETE]; ALL_TAC];;

let CF2BAUX_store_tac x = CF2BAUX_store_at_tac `l:num` x;;

let CF2BAUX_DELETE_INSERT = SET_RULE
  `!x s:heap. ~(x IN s) ==> (x INSERT s) DELETE x = s`;;

let CF2BAUX_sound_ref = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) x.
     cf_sound p (App Opref [x]) (cf_ref x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cf_ref_def] THEN MATCH_MP_TAC CF2BAUX_sound_app THEN
  REWRITE_TAC[getOpClass_def] THEN CAKE_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `Refv xv:v store_v` o MATCH_MP CF2BAUX_SPLIT_alloc) THEN
  MAP_EVERY EXISTS_TAC [`[xv:v]`; `APPEND (state_refs (st:(FFI)state)) [Refv xv]`;
     `Loc T (LENGTH (state_refs (st:(FFI)state)))`;
     `cf_Mem (LENGTH (state_refs (st:(FFI)state))) (Refv xv) INSERT h_i`] THEN
  ASM_REWRITE_TAC[exp2v_list_def] THEN CAKE_REWRITE_TAC[] THEN
  CONJ_TAC THENL [REWRITE_TAC[do_app_def] THEN CAKE_REWRITE_TAC[store_alloc_def]; ALL_TAC] THEN
  QPAT_X_ASSUM "app_ref _ _ _" (MP_TAC o SPEC `Loc T (LENGTH (state_refs (st:(FFI)state)))` o
    REWRITE_RULE[app_ref_def; SEP_IMP_def]) THEN
  DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[CF2BAUX_STAR_REF; injectivity "v"; UNWIND_THM1] THEN
  ASM_SIMP_TAC[CF2BAUX_DELETE_INSERT; IN_INSERT]);;

let CF2BAUX_sound_assign = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) r x.
     cf_sound p (App Opassign [r; x]) (cf_assign r x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cf_assign_def] THEN MATCH_MP_TAC CF2BAUX_sound_app THEN
  REWRITE_TAC[getOpClass_def] THEN CAKE_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  QPAT_X_ASSUM "app_assign _ _ _ _"
    (STRIP_ASSUME_TAC o REWRITE_RULE[app_assign_def; SEP_IMP_def]) THEN
  CF2BAUX_cell_tac CF2BAUX_STAR_REF THEN CF2BAUX_store_tac `Refv x':v store_v` THEN
  MAP_EVERY EXISTS_TAC [`[Loc T l; xv]`; `LUPDATE (Refv xv) l (state_refs (st:(FFI)state))`;
     `Conv NONE []`; `cf_Mem l (Refv xv) INSERT (h_i DELETE cf_Mem l (Refv x'))`] THEN
  ASM_REWRITE_TAC[exp2v_list_def] THEN CAKE_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[do_app_def] THEN CAKE_REWRITE_TAC[store_assign_def] THEN
    ASM_REWRITE_TAC[store_v_same_type_def] THEN CAKE_REWRITE_TAC[];
    MATCH_MP_TAC CF2BAUX_SPLIT_update THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[CF2BAUX_STAR_REF; injectivity "v"; UNWIND_THM1; IN_INSERT] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP CF2BAUX_DELETE_update th])]);;

let CF2BAUX_sound_deref = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) r.
     cf_sound p (App Opderef [r]) (cf_deref r)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cf_deref_def] THEN MATCH_MP_TAC CF2BAUX_sound_app_pure THEN
  REWRITE_TAC[getOpClass_def] THEN CAKE_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  QPAT_X_ASSUM "app_deref _ _ _"
    (STRIP_ASSUME_TAC o REWRITE_RULE[app_deref_def; SEP_IMP_def]) THEN
  CF2BAUX_cell_tac CF2BAUX_STAR_REF THEN CF2BAUX_store_tac `Refv x:v store_v` THEN
  MAP_EVERY EXISTS_TAC [`[Loc T l]`; `x:v`] THEN
  ASM_REWRITE_TAC[exp2v_list_def] THEN CAKE_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[do_app_def] THEN CAKE_REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
    CAKE_REWRITE_TAC[];
    ASM_SIMP_TAC[]]);;

let CF2BAUX_sound_aalloc = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) xn xv.
     cf_sound p (App Aalloc [xn; xv]) (cf_aalloc xn xv)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cf_aalloc_def] THEN MATCH_MP_TAC CF2BAUX_sound_app THEN
  REWRITE_TAC[getOpClass_def] THEN CAKE_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  QPAT_X_ASSUM "app_aalloc _ _ _ _"
    (LABEL_TAC "aa" o REWRITE_RULE[app_aalloc_def; SEP_IMP_def]) THEN
  SUBGOAL_THEN `abs (n:int) = n /\ ~(n < &0)` STRIP_ASSUME_TAC THENL
   [USE_THEN "aa" (MP_TAC o CONJUNCT1 o SPEC `Conv NONE []`) THEN INT_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `Varray (REPLICATE (num_of_int n) v):v store_v` o
    MATCH_MP CF2BAUX_SPLIT_alloc) THEN
  MAP_EVERY EXISTS_TAC [`[Litv (IntLit n); v]`;
     `APPEND (state_refs (st:(FFI)state)) [Varray (REPLICATE (num_of_int n) v)]`;
     `Loc T (LENGTH (state_refs (st:(FFI)state)))`;
     `cf_Mem (LENGTH (state_refs (st:(FFI)state))) (Varray (REPLICATE (num_of_int n) v))
        INSERT h_i`] THEN
  ASM_REWRITE_TAC[exp2v_list_def] THEN CAKE_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[do_app_def] THEN CAKE_REWRITE_TAC[store_alloc_def; I_THM] THEN
    ASM_REWRITE_TAC[] THEN CAKE_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "aa" (MP_TAC o CONJUNCT2 o SPEC `Loc T (LENGTH (state_refs (st:(FFI)state)))`) THEN
  DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[CF2BAUX_STAR_ARRAY; injectivity "v"; UNWIND_THM1] THEN
  ASM_SIMP_TAC[CF2BAUX_DELETE_INSERT; IN_INSERT]);;

let CF2BAUX_sound_aalloc_empty = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) xu.
     cf_sound p (App AallocEmpty [xu]) (cf_aalloc_empty xu)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cf_aalloc_empty_def] THEN MATCH_MP_TAC CF2BAUX_sound_app THEN
  REWRITE_TAC[getOpClass_def] THEN CAKE_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  QPAT_X_ASSUM "app_aalloc _ _ _ _"
    (LABEL_TAC "aa" o REWRITE_RULE[app_aalloc_def; SEP_IMP_def; NUM_OF_INT_OF_NUM;
                                   REPLICATE]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `Varray []:v store_v` o MATCH_MP CF2BAUX_SPLIT_alloc) THEN
  MAP_EVERY EXISTS_TAC [`[Conv NONE []]`;
     `APPEND (state_refs (st:(FFI)state)) [Varray []]`;
     `Loc T (LENGTH (state_refs (st:(FFI)state)))`;
     `cf_Mem (LENGTH (state_refs (st:(FFI)state))) (Varray []) INSERT h_i`] THEN
  ASM_REWRITE_TAC[exp2v_list_def] THEN CAKE_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[do_app_def] THEN CAKE_REWRITE_TAC[store_alloc_def]; ALL_TAC] THEN
  REMOVE_THEN "aa" (MP_TAC o CONJUNCT2 o SPEC `Loc T (LENGTH (state_refs (st:(FFI)state)))`) THEN
  DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[CF2BAUX_STAR_ARRAY; injectivity "v"; UNWIND_THM1] THEN
  ASM_SIMP_TAC[CF2BAUX_DELETE_INSERT; IN_INSERT]);;

let CF2BAUX_asub_tac =
  REPEAT GEN_TAC THEN REWRITE_TAC[cf_asub_def] THEN MATCH_MP_TAC CF2BAUX_sound_app_pure THEN
  REWRITE_TAC[getOpClass_def] THEN CAKE_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  QPAT_X_ASSUM "app_asub _ _ _ _"
    (STRIP_ASSUME_TAC o REWRITE_RULE[app_asub_def; SEP_IMP_def]) THEN
  CF2BAUX_cell_tac CF2BAUX_STAR_ARRAY THEN CF2BAUX_store_tac `Varray vs:v store_v` THEN
  SUBGOAL_THEN `abs (i:int) = i /\ ~(i < &0)` STRIP_ASSUME_TAC THENL
   [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`[Loc T l; Litv (IntLit i)]`; `EL (num_of_int i) vs:v`] THEN
  ASM_REWRITE_TAC[exp2v_list_def] THEN CAKE_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[do_app_def] THEN CAKE_REWRITE_TAC[I_THM] THEN ASM_REWRITE_TAC[] THEN
    CAKE_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
    ASM_SIMP_TAC[ARITH_RULE `a < b ==> ~(a >= b:num)`];
    ASM_SIMP_TAC[]];;

let CF2BAUX_sound_asub = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) xa xi.
     cf_sound p (App Asub [xa; xi]) (cf_asub xa xi)`,
  CF2BAUX_asub_tac);;

let CF2BAUX_sound_asub_unsafe = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) xa xi.
     cf_sound p (App Asub_unsafe [xa; xi]) (cf_asub xa xi)`,
  CF2BAUX_asub_tac);;

let CF2BAUX_sound_alength = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) xa.
     cf_sound p (App Alength [xa]) (cf_alength xa)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cf_alength_def] THEN MATCH_MP_TAC CF2BAUX_sound_app_pure THEN
  REWRITE_TAC[getOpClass_def] THEN CAKE_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  QPAT_X_ASSUM "app_alength _ _ _"
    (STRIP_ASSUME_TAC o REWRITE_RULE[app_alength_def; SEP_IMP_def]) THEN
  CF2BAUX_cell_tac CF2BAUX_STAR_ARRAY THEN CF2BAUX_store_tac `Varray vs:v store_v` THEN
  MAP_EVERY EXISTS_TAC [`[Loc T l]`; `Litv (IntLit (&(LENGTH (vs:v list))))`] THEN
  ASM_REWRITE_TAC[exp2v_list_def] THEN CAKE_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[do_app_def] THEN CAKE_REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
    CAKE_REWRITE_TAC[];
    ASM_SIMP_TAC[]]);;

let CF2BAUX_aupdate_tac =
  REPEAT GEN_TAC THEN REWRITE_TAC[cf_aupdate_def] THEN MATCH_MP_TAC CF2BAUX_sound_app THEN
  REWRITE_TAC[getOpClass_def] THEN CAKE_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  QPAT_X_ASSUM "app_aupdate _ _ _ _ _"
    (STRIP_ASSUME_TAC o REWRITE_RULE[app_aupdate_def; SEP_IMP_def]) THEN
  CF2BAUX_cell_tac CF2BAUX_STAR_ARRAY THEN CF2BAUX_store_tac `Varray vs:v store_v` THEN
  SUBGOAL_THEN `abs (i:int) = i /\ ~(i < &0)` STRIP_ASSUME_TAC THENL
   [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`[Loc T l; Litv (IntLit i); v]`;
     `LUPDATE (Varray (LUPDATE v (num_of_int i) vs)) l (state_refs (st:(FFI)state))`;
     `Conv NONE []`;
     `cf_Mem l (Varray (LUPDATE v (num_of_int i) vs)) INSERT
        (h_i DELETE cf_Mem l (Varray vs))`] THEN
  ASM_REWRITE_TAC[exp2v_list_def] THEN CAKE_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[do_app_def] THEN CAKE_REWRITE_TAC[I_THM] THEN ASM_REWRITE_TAC[] THEN
    CAKE_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
    ASM_SIMP_TAC[ARITH_RULE `a < b ==> ~(a >= b:num)`] THEN
    CAKE_REWRITE_TAC[store_assign_def] THEN
    ASM_REWRITE_TAC[store_v_same_type_def] THEN CAKE_REWRITE_TAC[];
    MATCH_MP_TAC CF2BAUX_SPLIT_update THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[CF2BAUX_STAR_ARRAY; injectivity "v"; UNWIND_THM1; IN_INSERT] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP CF2BAUX_DELETE_update th])];;

let CF2BAUX_sound_aupdate = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) xa xi xv.
     cf_sound p (App Aupdate [xa; xi; xv]) (cf_aupdate xa xi xv)`,
  CF2BAUX_aupdate_tac);;

let CF2BAUX_sound_aupdate_unsafe = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) xa xi xv.
     cf_sound p (App Aupdate_unsafe [xa; xi; xv]) (cf_aupdate xa xi xv)`,
  CF2BAUX_aupdate_tac);;

let CF2BAUX_sound_aw8alloc = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) xn xw.
     cf_sound p (App Aw8alloc [xn; xw]) (cf_aw8alloc xn xw)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cf_aw8alloc_def] THEN MATCH_MP_TAC CF2BAUX_sound_app THEN
  REWRITE_TAC[getOpClass_def] THEN CAKE_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  QPAT_X_ASSUM "app_aw8alloc _ _ _ _"
    (LABEL_TAC "aa" o REWRITE_RULE[app_aw8alloc_def; SEP_IMP_def]) THEN
  SUBGOAL_THEN `abs (n:int) = n /\ ~(n < &0)` STRIP_ASSUME_TAC THENL
   [USE_THEN "aa" (MP_TAC o CONJUNCT1 o SPEC `Conv NONE []`) THEN INT_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `W8array (REPLICATE (num_of_int n) w):v store_v` o
    MATCH_MP CF2BAUX_SPLIT_alloc) THEN
  MAP_EVERY EXISTS_TAC [`[Litv (IntLit n); Litv (Word8 w)]`;
     `APPEND (state_refs (st:(FFI)state)) [W8array (REPLICATE (num_of_int n) w)]`;
     `Loc T (LENGTH (state_refs (st:(FFI)state)))`;
     `cf_Mem (LENGTH (state_refs (st:(FFI)state))) (W8array (REPLICATE (num_of_int n) w))
        INSERT h_i`] THEN
  ASM_REWRITE_TAC[exp2v_list_def] THEN CAKE_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[do_app_def] THEN CAKE_REWRITE_TAC[store_alloc_def; I_THM] THEN
    ASM_REWRITE_TAC[] THEN CAKE_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "aa" (MP_TAC o CONJUNCT2 o SPEC `Loc T (LENGTH (state_refs (st:(FFI)state)))`) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[CF2BAUX_STAR_W8ARRAY; injectivity "v"; UNWIND_THM1] THEN
  ASM_SIMP_TAC[CF2BAUX_DELETE_INSERT; IN_INSERT]);;

let CF2BAUX_aw8sub_tac =
  REPEAT GEN_TAC THEN REWRITE_TAC[cf_aw8sub_def] THEN MATCH_MP_TAC CF2BAUX_sound_app_pure THEN
  REWRITE_TAC[getOpClass_def] THEN CAKE_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  QPAT_X_ASSUM "app_aw8sub _ _ _ _"
    (STRIP_ASSUME_TAC o REWRITE_RULE[app_aw8sub_def; SEP_IMP_def]) THEN
  CF2BAUX_cell_tac CF2BAUX_STAR_W8ARRAY THEN CF2BAUX_store_tac `W8array ws:v store_v` THEN
  SUBGOAL_THEN `abs (i:int) = i /\ ~(i < &0)` STRIP_ASSUME_TAC THENL
   [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`[Loc T l; Litv (IntLit i)]`;
                        `Litv (Word8 (EL (num_of_int i) ws))`] THEN
  ASM_REWRITE_TAC[exp2v_list_def] THEN CAKE_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[do_app_def] THEN CAKE_REWRITE_TAC[I_THM] THEN ASM_REWRITE_TAC[] THEN
    CAKE_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
    ASM_SIMP_TAC[ARITH_RULE `a < b ==> ~(a >= b:num)`];
    ASM_SIMP_TAC[]];;

let CF2BAUX_sound_aw8sub = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) xa xi.
     cf_sound p (App Aw8sub [xa; xi]) (cf_aw8sub xa xi)`,
  CF2BAUX_aw8sub_tac);;

let CF2BAUX_sound_aw8sub_unsafe = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) xa xi.
     cf_sound p (App Aw8sub_unsafe [xa; xi]) (cf_aw8sub xa xi)`,
  CF2BAUX_aw8sub_tac);;

let CF2BAUX_sound_aw8length = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) xa.
     cf_sound p (App Aw8length [xa]) (cf_aw8length xa)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cf_aw8length_def] THEN MATCH_MP_TAC CF2BAUX_sound_app_pure THEN
  REWRITE_TAC[getOpClass_def] THEN CAKE_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  QPAT_X_ASSUM "app_aw8length _ _ _"
    (STRIP_ASSUME_TAC o REWRITE_RULE[app_aw8length_def; SEP_IMP_def]) THEN
  CF2BAUX_cell_tac CF2BAUX_STAR_W8ARRAY THEN CF2BAUX_store_tac `W8array ws:v store_v` THEN
  MAP_EVERY EXISTS_TAC [`[Loc T l]`; `Litv (IntLit (&(LENGTH (ws:byte list))))`] THEN
  ASM_REWRITE_TAC[exp2v_list_def] THEN CAKE_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[do_app_def] THEN CAKE_REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
    CAKE_REWRITE_TAC[];
    ASM_SIMP_TAC[]]);;

let CF2BAUX_aw8update_tac =
  REPEAT GEN_TAC THEN REWRITE_TAC[cf_aw8update_def] THEN MATCH_MP_TAC CF2BAUX_sound_app THEN
  REWRITE_TAC[getOpClass_def] THEN CAKE_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  QPAT_X_ASSUM "app_aw8update _ _ _ _ _"
    (STRIP_ASSUME_TAC o REWRITE_RULE[app_aw8update_def; SEP_IMP_def]) THEN
  CF2BAUX_cell_tac CF2BAUX_STAR_W8ARRAY THEN CF2BAUX_store_tac `W8array ws:v store_v` THEN
  SUBGOAL_THEN `abs (i:int) = i /\ ~(i < &0)` STRIP_ASSUME_TAC THENL
   [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`[Loc T l; Litv (IntLit i); Litv (Word8 w)]`;
     `LUPDATE (W8array (LUPDATE w (num_of_int i) ws)) l (state_refs (st:(FFI)state))`;
     `Conv NONE []`;
     `cf_Mem l (W8array (LUPDATE w (num_of_int i) ws)) INSERT
        (h_i DELETE cf_Mem l (W8array ws))`] THEN
  ASM_REWRITE_TAC[exp2v_list_def] THEN CAKE_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[do_app_def] THEN CAKE_REWRITE_TAC[I_THM] THEN ASM_REWRITE_TAC[] THEN
    CAKE_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
    ASM_SIMP_TAC[ARITH_RULE `a < b ==> ~(a >= b:num)`] THEN
    CAKE_REWRITE_TAC[store_assign_def] THEN
    ASM_REWRITE_TAC[store_v_same_type_def] THEN CAKE_REWRITE_TAC[];
    MATCH_MP_TAC CF2BAUX_SPLIT_update THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[CF2BAUX_STAR_W8ARRAY; injectivity "v"; UNWIND_THM1; IN_INSERT] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP CF2BAUX_DELETE_update th])];;

let CF2BAUX_sound_aw8update = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) xa xi xw.
     cf_sound p (App Aw8update [xa; xi; xw]) (cf_aw8update xa xi xw)`,
  CF2BAUX_aw8update_tac);;

let CF2BAUX_sound_aw8update_unsafe = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) xa xi xw.
     cf_sound p (App Aw8update_unsafe [xa; xi; xw]) (cf_aw8update xa xi xw)`,
  CF2BAUX_aw8update_tac);;

(* helpers: copy_array within the bounds (HOL4: copy_array_def with        *)
(* integerTheory.INT_ABS and intLib.ARITH_TAC in the cases CopyStrAw8,       *)
(* CopyAw8Str and CopyAw8Aw8 of Resume cf_sound[App])                        *)
let CF2BAUX_num_of_int_add = prove
 (`!a b. &0 <= a /\ &0 <= b ==> num_of_int (a + b) = num_of_int a + num_of_int b`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_ADD] THEN
  ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_LE_ADD]);;

let CF2BAUX_copy_array_tac =
  REPEAT STRIP_TAC THEN REWRITE_TAC[copy_array_def; I_THM] THEN
  ASM_SIMP_TAC[INT_ARITH `!x:int. &0 <= x ==> abs x = x /\ ~(x < &0)`; INT_LE_ADD;
               CF2BAUX_num_of_int_add;
               ARITH_RULE `!a b:num. a <= b ==> ~(b < a)`] THEN
  CAKE_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  ASM_SIMP_TAC[INT_ARITH `!x:int. &0 <= x ==> abs x = x /\ ~(x < &0)`; INT_LE_ADD;
               CF2BAUX_num_of_int_add;
               ARITH_RULE `!a b:num. a <= b ==> ~(b < a)`];;

let CF2BAUX_copy_array_NONE = prove
 (`!(src:A list) so l.
     &0 <= so /\ &0 <= l /\ num_of_int so + num_of_int l <= LENGTH src ==>
     copy_array (src,so) l NONE = SOME (TAKE (num_of_int l) (DROP (num_of_int so) src))`,
  CF2BAUX_copy_array_tac);;

let CF2BAUX_copy_array_SOME = prove
 (`!(src:A list) so l dst do'.
     &0 <= so /\ &0 <= l /\ num_of_int so + num_of_int l <= LENGTH src /\
     &0 <= do' /\ num_of_int do' + num_of_int l <= LENGTH dst ==>
     copy_array (src,so) l (SOME (dst,do')) =
     SOME (APPEND (APPEND (TAKE (num_of_int do') dst)
                          (TAKE (num_of_int l) (DROP (num_of_int so) src)))
                  (DROP (num_of_int do' + num_of_int l) dst))`,
  CF2BAUX_copy_array_tac);;

(* [cf_sound], the copy operations and xor (HOL4: the cases CopyStrAw8,  *)
(* CopyAw8Str, CopyAw8Aw8 and XorAw8Str_unsafe of Resume cf_sound[App])   *)
let CF2BAUX_sound_copyaw8str = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) xs xso xl.
     cf_sound p (App CopyAw8Str [xs; xso; xl]) (cf_copyaw8str xs xso xl)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cf_copyaw8str_def] THEN
  MATCH_MP_TAC CF2BAUX_sound_app_pure THEN
  REWRITE_TAC[getOpClass_def] THEN CAKE_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  QPAT_X_ASSUM "app_copyaw8str _ _ _ _ _"
    (STRIP_ASSUME_TAC o REWRITE_RULE[app_copyaw8str_def; SEP_IMP_def]) THEN
  SUBGOAL_THEN `((HF:hprop) STAR cf_W8ARRAY s ws) h_i` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `ls:num` (CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC) o
    REWRITE_RULE[CF2BAUX_STAR_W8ARRAY]) THEN
  CF2BAUX_store_at_tac `ls:num` `W8array ws:v store_v` THEN
  MAP_EVERY EXISTS_TAC [`[Loc T ls; Litv (IntLit so); Litv (IntLit l)]`;
     `Litv (StrLit (implode (MAP (CHR o val)
        (TAKE (num_of_int l) (DROP (num_of_int so) (ws:byte list))))))`] THEN
  ASM_REWRITE_TAC[exp2v_list_def] THEN CAKE_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[do_app_def] THEN CAKE_REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
    CAKE_REWRITE_TAC[] THEN ASM_SIMP_TAC[CF2BAUX_copy_array_NONE] THEN
    CAKE_REWRITE_TAC[ws_to_chars_def; o_DEF];
    ASM_MESON_TAC[]]);;

(* helpers: the byte and character conversions of CopyStrAw8 *)
let CF2BAUX_chars_to_ws = prove
 (`!cs. chars_to_ws cs = MAP ((word:num->byte) o ORD) cs`,
  REWRITE_TAC[chars_to_ws_def; i2w_pos; o_DEF]);;

let CF2BAUX_ws_to_chars_inv = prove
 (`!ws. MAP ((word:num->byte) o ORD) (ws_to_chars ws) = ws`,
  REWRITE_TAC[ws_to_chars_def; MAP_MAP_o; o_DEF; n2w_ORD_CHR_w2n_simp; MAP_ID]);;

let CF2BAUX_sound_copystraw8 = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) xs xso xl xd xdo.
     cf_sound p (App CopyStrAw8 [xs; xso; xl; xd; xdo]) (cf_copystraw8 xs xso xl xd xdo)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cf_copystraw8_def] THEN MATCH_MP_TAC CF2BAUX_sound_app THEN
  REWRITE_TAC[getOpClass_def] THEN CAKE_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  QPAT_X_ASSUM "app_copystraw8 _ _ _ _ _ _ _"
    (STRIP_ASSUME_TAC o REWRITE_RULE[app_copystraw8_def; SEP_IMP_def]) THEN
  CF2BAUX_cell_at_tac CF2BAUX_STAR_W8ARRAY `ld:num` THEN
  CF2BAUX_store_at_tac `ld:num` `W8array wd:v store_v` THEN
  ABBREV_TAC `wd' = APPEND (APPEND (TAKE (num_of_int do') wd)
      (MAP ((word:num->byte) o ORD) (TAKE (num_of_int l) (DROP (num_of_int so) (explode s)))))
      (DROP (num_of_int do' + num_of_int l) (wd:byte list))` THEN
  MAP_EVERY EXISTS_TAC [`[Litv (StrLit s); Litv (IntLit so); Litv (IntLit l); Loc T ld;
                          Litv (IntLit do')]`;
     `LUPDATE (W8array wd') ld (state_refs (st:(FFI)state))`;
     `Conv NONE []`; `cf_Mem ld (W8array wd') INSERT (h_i DELETE cf_Mem ld (W8array wd))`] THEN
  ASM_REWRITE_TAC[exp2v_list_def] THEN CAKE_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[do_app_def] THEN CAKE_REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
    CAKE_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[CF2BAUX_copy_array_SOME; ws_to_chars_def; LENGTH_MAP; LENGTH_explode] THEN
    CAKE_REWRITE_TAC[store_assign_def] THEN
    ASM_REWRITE_TAC[store_v_same_type_def] THEN CAKE_REWRITE_TAC[] THEN
    EXPAND_TAC "wd'" THEN
    REWRITE_TAC[CF2BAUX_chars_to_ws; MAP_APPEND; MAP_TAKE; MAP_DROP; GSYM ws_to_chars_def;
                CF2BAUX_ws_to_chars_inv];
    MATCH_MP_TAC CF2BAUX_SPLIT_update THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[CF2BAUX_STAR_W8ARRAY; injectivity "v"; UNWIND_THM1; IN_INSERT] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP CF2BAUX_DELETE_update th])]);;

let CF2BAUX_sound_copyaw8aw8 = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) xs xso xl xd xdo.
     cf_sound p (App CopyAw8Aw8 [xs; xso; xl; xd; xdo]) (cf_copyaw8aw8 xs xso xl xd xdo)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cf_copyaw8aw8_def] THEN MATCH_MP_TAC CF2BAUX_sound_app THEN
  REWRITE_TAC[getOpClass_def] THEN CAKE_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  QPAT_X_ASSUM "app_copyaw8aw8 _ _ _ _ _ _ _"
    (STRIP_ASSUME_TAC o REWRITE_RULE[app_copyaw8aw8_def; SEP_IMP_def]) THEN
  CF2BAUX_cell_at_tac CF2BAUX_STAR_W8ARRAY `ld:num` THEN
  FIRST_ASSUM(X_CHOOSE_THEN `ls:num` (CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC) o
    REWRITE_RULE[CF2BAUX_STAR_W8ARRAY]) THEN
  CF2BAUX_store_at_tac `ld:num` `W8array wd:v store_v` THEN
  CF2BAUX_store_at_tac `ls:num` `W8array ws:v store_v` THEN
  ABBREV_TAC `wd' = APPEND (APPEND (TAKE (num_of_int do') wd)
      (TAKE (num_of_int l) (DROP (num_of_int so) ws)))
      (DROP (num_of_int do' + num_of_int l) (wd:byte list))` THEN
  MAP_EVERY EXISTS_TAC [`[Loc T ls; Litv (IntLit so); Litv (IntLit l); Loc T ld;
                          Litv (IntLit do')]`;
     `LUPDATE (W8array wd') ld (state_refs (st:(FFI)state))`;
     `Conv NONE []`; `cf_Mem ld (W8array wd') INSERT (h_i DELETE cf_Mem ld (W8array wd))`] THEN
  ASM_REWRITE_TAC[exp2v_list_def] THEN CAKE_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[do_app_def] THEN CAKE_REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
    CAKE_REWRITE_TAC[] THEN ASM_SIMP_TAC[CF2BAUX_copy_array_SOME] THEN
    CAKE_REWRITE_TAC[store_assign_def] THEN
    ASM_REWRITE_TAC[store_v_same_type_def] THEN CAKE_REWRITE_TAC[];
    MATCH_MP_TAC CF2BAUX_SPLIT_update THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ONCE_REWRITE_TAC[CF2BAUX_STAR_W8ARRAY] THEN
    REWRITE_TAC[injectivity "v"; UNWIND_THM1; IN_INSERT] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP CF2BAUX_DELETE_update th])]);;

let CF2BAUX_sound_xoraw8str = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) xd xs.
     cf_sound p (App XorAw8Str_unsafe [xd; xs]) (cf_xoraw8str xs xd)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cf_xoraw8str_def] THEN MATCH_MP_TAC CF2BAUX_sound_app THEN
  REWRITE_TAC[getOpClass_def] THEN CAKE_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  QPAT_X_ASSUM "app_xoraw8str _ _ _ _"
    (STRIP_ASSUME_TAC o REWRITE_RULE[app_xoraw8str_def; SEP_IMP_def]) THEN
  CF2BAUX_cell_at_tac CF2BAUX_STAR_W8ARRAY `ld:num` THEN
  CF2BAUX_store_at_tac `ld:num` `W8array wd:v store_v` THEN
  FIRST_ASSUM(X_CHOOSE_TAC `xr:byte list` o MATCH_MP IMP_xor_bytes_SOME) THEN
  MAP_EVERY EXISTS_TAC [`[Loc T ld; Litv (StrLit s)]`;
     `LUPDATE (W8array xr) ld (state_refs (st:(FFI)state))`;
     `Conv NONE []`; `cf_Mem ld (W8array xr) INSERT (h_i DELETE cf_Mem ld (W8array wd))`] THEN
  ASM_REWRITE_TAC[exp2v_list_def] THEN CAKE_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[do_app_def] THEN CAKE_REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
    CAKE_REWRITE_TAC[store_assign_def] THEN
    ASM_REWRITE_TAC[store_v_same_type_def] THEN CAKE_REWRITE_TAC[];
    MATCH_MP_TAC CF2BAUX_SPLIT_update THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[THE_DEF] THEN
    REWRITE_TAC[CF2BAUX_STAR_W8ARRAY; injectivity "v"; UNWIND_THM1; IN_INSERT] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP CF2BAUX_DELETE_update th])]);;

(* helpers: the runs of App Opapp (HOL4: dest_opapp_def, cf_evaluate_step_tac *)
(* and cf_exp2v_evaluate_tac in Resume cf_sound[App_Opapp])                  *)
let CF2BAUX_dest_opapp_SOME = prove
 (`!args f xs.
     dest_opapp (App Opapp args) = SOME (f,xs) <=>
     ?f0 x. args = [f0; x] /\
            (dest_opapp f0 = NONE /\ f = f0 /\ xs = [x] \/
             ?pxs. dest_opapp f0 = SOME (f,pxs) /\ xs = APPEND pxs [x])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[dest_opapp_def] THEN REPEAT TOP_CASE_TAC THEN
  REWRITE_TAC[CONS_11; NOT_CONS_NIL; option_DISTINCT; option_INJ; PAIR_EQ] THEN
  ASM_MESON_TAC[option_DISTINCT; option_INJ; PAIR_EQ]);;

let CF2BAUX_evaluate_Opapp = prove
 (CASE_TERM `!(st:(FFI)state) env es vs.
     exp2v_list env es = SOME vs ==>
     evaluate st env [App Opapp es] =
     match do_opapp vs with
       SOME (env',e) ->
         if state_clock st = 0 then (st,Rerr (Rabort Rtimeout_error))
         else evaluate (dec_clock st) env' [e]
     | NONE -> (st,Rerr (Rabort Rtype_error))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[evaluate_def] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP exp2v_list_REVERSE th]) THEN
  REWRITE_TAC[fix_clock_def; LE_REFL; with_clock_self] THEN CAKE_REWRITE_TAC[getOpClass_def] THEN
  REWRITE_TAC[REVERSE_REVERSE]);;

let CF2BAUX_evaluate_Opapp2_val = prove
 (CASE_TERM `!(s:(FFI)state) env f0 x xv s1 g.
     exp2v env x = SOME xv /\ evaluate s env [f0] = (s1,Rval [g]) ==>
     evaluate s env [App Opapp [f0; x]] =
     match do_opapp [g; xv] with
       SOME (env',e) ->
         if state_clock s1 = 0 then (s1,Rerr (Rabort Rtimeout_error))
         else evaluate (dec_clock s1) env' [e]
     | NONE -> (s1,Rerr (Rabort Rtype_error))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP (CONJUNCT1 evaluate_clock)) THEN
  REWRITE_TAC[evaluate_def; REVERSE; APPEND] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP exp2v_evaluate th]) THEN
  ASM_REWRITE_TAC[fix_clock_def; LE_REFL; with_clock_self] THEN
  CAKE_REWRITE_TAC[getOpClass_def; HD; REVERSE; APPEND] THEN
  ASM_REWRITE_TAC[] THEN CAKE_REWRITE_TAC[HD; REVERSE; APPEND] THEN
  ASM_REWRITE_TAC[fix_clock_def; with_clock_self]);;

let CF2BAUX_evaluate_Opapp2_err = prove
 (`!(s:(FFI)state) env f0 x xv s1 err.
     exp2v env x = SOME xv /\ evaluate s env [f0] = (s1,Rerr err) ==>
     evaluate s env [App Opapp [f0; x]] = (s1,Rerr err)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP (CONJUNCT1 evaluate_clock)) THEN
  REWRITE_TAC[evaluate_def; REVERSE; APPEND] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP exp2v_evaluate th]) THEN
  ASM_REWRITE_TAC[fix_clock_def; LE_REFL; with_clock_self] THEN
  CAKE_REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN CAKE_REWRITE_TAC[] THEN
  ASM_REWRITE_TAC[fix_clock_def; with_clock_self]);;

(* helpers: a run that starts with a tick of the clock (Opapp): K s is R   *)
(* (dec_clock s) when the clock of s is not 0                               *)
let CF2BAUX_tick = prove
 (`!(K:(FFI)state->(FFI)state#(v list,v)result) (R:(FFI)state->(FFI)state#(v list,v)result).
     (!s. K s = if state_clock s = 0 then (s,Rerr (Rabort Rtimeout_error))
                else R (dec_clock s)) /\
     (!s. io_events_mono (state_ffi s) (state_ffi (FST (R s)))) /\
     (!s s2 r extra. R s = (s2,r) /\ ~(r = Rerr (Rabort Rtimeout_error)) ==>
        R (state_clock_fupd (combin_K (state_clock s + extra)) s) =
        (state_clock_fupd (combin_K (state_clock s2 + extra)) s2,r))
     ==>
     (!s ck. K (state_clock_fupd (combin_K (ck + 1)) s) =
             R (state_clock_fupd (combin_K ck) s)) /\
     (!s. io_events_mono (state_ffi s) (state_ffi (FST (K s)))) /\
     (!s s2 r extra. K s = (s2,r) /\ ~(r = Rerr (Rabort Rtimeout_error)) ==>
        K (state_clock_fupd (combin_K (state_clock s + extra)) s) =
        (state_clock_fupd (combin_K (state_clock s2 + extra)) s2,r)) /\
     (!st io.
        (!ck. ?s. R (state_clock_fupd (combin_K ck) st) = (s,Rerr (Rabort Rtimeout_error))) /\
        lprefix_lub (IMAGE (\ck. llist_fromList (ffi_state_io_events (state_ffi
                      (FST (R (state_clock_fupd (combin_K ck) st)))))) (:num)) io ==>
        (!ck. ?s. K (state_clock_fupd (combin_K ck) st) = (s,Rerr (Rabort Rtimeout_error))) /\
        lprefix_lub (IMAGE (\ck. llist_fromList (ffi_state_io_events (state_ffi
                      (FST (K (state_clock_fupd (combin_K ck) st)))))) (:num)) io)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "K") (CONJUNCTS_THEN2 (LABEL_TAC "mono")
    (LABEL_TAC "add"))) THEN
  SUBGOAL_THEN `!s ck. (K:(FFI)state->(FFI)state#(v list,v)result)
                  (state_clock_fupd (combin_K (ck + 1)) s) =
                  R (state_clock_fupd (combin_K ck) (s:(FFI)state))` (LABEL_TAC "tick") THENL
   [REPEAT GEN_TAC THEN USE_THEN "K" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[with_clock_clock; dec_clock_def; with_clock_with_clock; ADD_EQ_0; ARITH_EQ;
                ADD_SUB];
    ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "tick" ACCEPT_TAC; ALL_TAC] THEN CONJ_TAC THENL
   [GEN_TAC THEN USE_THEN "K" (fun th -> REWRITE_TAC[th]) THEN COND_CASES_TAC THEN
    REWRITE_TAC[io_events_mono_refl] THEN
    USE_THEN "mono" (MP_TAC o SPEC `dec_clock (s:(FFI)state)`) THEN
    MATCH_MP_TAC(TAUT `(a <=> b) ==> a ==> b`) THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[dec_clock_def] THEN SIMP[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN USE_THEN "K" (fun th -> REWRITE_TAC[th]) THEN COND_CASES_TAC THENL
     [REWRITE_TAC[PAIR_EQ] THEN MESON_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[with_clock_clock; ADD_EQ_0] THEN
    REMOVE_THEN "add" (MP_TAC o SPECL [`dec_clock (s:(FFI)state)`; `s2:(FFI)state`;
      `r:(v list,v)result`; `extra:num`]) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[dec_clock_def; with_clock_clock; with_clock_with_clock] THEN
    SUBGOAL_THEN `(state_clock (s:(FFI)state) + extra) - 1 = (state_clock s - 1) + extra`
      SUBST1_TAC THENL
     [UNDISCH_TAC `~(state_clock (s:(FFI)state) = 0)` THEN ARITH_TAC; REWRITE_TAC[]];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "D") (LABEL_TAC "lub")) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `ck:num` THEN ASM_CASES_TAC `ck = 0` THENL
     [USE_THEN "K" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[with_clock_clock] THEN
      MESON_TAC[];
      SUBGOAL_THEN `ck = (ck - 1) + 1` SUBST1_TAC THENL
       [UNDISCH_TAC `~(ck = 0)` THEN ARITH_TAC; ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  MATCH_MP_TAC (ISPECL [`IMAGE (\ck. llist_fromList (ffi_state_io_events (state_ffi
     (FST ((R:(FFI)state->(FFI)state#(v list,v)result) (state_clock_fupd (combin_K ck) st))))))
     (:num)`] lprefix_lub_subset) THEN
  CONJ_TAC THENL [USE_THEN "lub" ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_IMAGE; IN_UNIV] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:io_event llist` THEN DISCH_THEN(X_CHOOSE_THEN `ck:num` SUBST1_TAC) THEN
    EXISTS_TAC `ck + 1` THEN USE_THEN "tick" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  X_GEN_TAC `x:io_event llist` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `k:num` SUBST1_TAC) ASSUME_TAC) THEN
  ASM_CASES_TAC `k = 0` THENL
   [EXISTS_TAC `llist_fromList (ffi_state_io_events (state_ffi (FST
       ((R:(FFI)state->(FFI)state#(v list,v)result) (state_clock_fupd (combin_K 0) st)))))` THEN
    CONJ_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
    USE_THEN "K" (fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[with_clock_clock; LPREFIX_fromList_fromList] THEN
    USE_THEN "mono" (MP_TAC o SPEC `state_clock_fupd (combin_K 0) (st:(FFI)state)`) THEN
    REWRITE_TAC[io_events_mono_def] THEN SIMP[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(K:(FFI)state->(FFI)state#(v list,v)result) (state_clock_fupd (combin_K k) st) =
                R (state_clock_fupd (combin_K (k - 1)) st)` SUBST1_TAC THENL
   [USE_THEN "tick" (MP_TAC o SPECL [`st:(FFI)state`; `k - 1`]) THEN
    SUBGOAL_THEN `(k - 1) + 1 = k` SUBST1_TAC THENL
     [UNDISCH_TAC `~(k = 0)` THEN ARITH_TAC; REWRITE_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `llist_fromList (ffi_state_io_events (state_ffi (FST
       ((R:(FFI)state->(FFI)state#(v list,v)result) (state_clock_fupd (combin_K (k - 1)) st)))))` THEN
  REWRITE_TAC[LPREFIX_REFL] THEN MESON_TAC[]);;

let CF2BAUX_evaluate_to_heap_tick = prove
 (`!(st:(FFI)state) env e env' e'
    (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) heap r.
     (!s:(FFI)state. evaluate s env [e] =
          if state_clock s = 0 then (s,Rerr (Rabort Rtimeout_error))
          else evaluate (dec_clock s) env' [e']) /\
     evaluate_to_heap st env' e' p heap r ==>
     evaluate_to_heap st env e p heap r`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ev") MP_TAC) THEN
  MP_TAC(ISPECL [`\s:(FFI)state. evaluate s env [e:exp]`;
                 `\s:(FFI)state. evaluate s env' [e':exp]`] CF2BAUX_tick) THEN
  BETA_TAC THEN ANTS_TAC THENL
   [REMOVE_THEN "ev" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[CONJUNCT1 evaluate_io_events_mono] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC evaluate_add_to_clock THEN ASM_REWRITE_TAC[];
    REMOVE_THEN "ev" (K ALL_TAC)] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tick") (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "div")))) THEN
  QCASES_ON "r" THEN REWRITE_TAC[evaluate_to_heap_def; evaluate_ck_def] THEN
  CAKE_REWRITE_TAC[] THENL
   [STRIP_TAC THEN EXISTS_TAC `ck + 1` THEN EXISTS_TAC `st':(FFI)state` THEN
    ASM_REWRITE_TAC[];
    STRIP_TAC THEN EXISTS_TAC `ck + 1` THEN EXISTS_TAC `st':(FFI)state` THEN
    ASM_REWRITE_TAC[];
    STRIP_TAC THEN EXISTS_TAC `ck + 1` THEN EXISTS_TAC `st':(FFI)state` THEN
    ASM_REWRITE_TAC[];
    USE_THEN "div" (fun th -> REWRITE_TAC[th])]);;

let CF2BAUX_dest_opapp_App = prove
 (`!e f xs. dest_opapp e = SOME (f,xs) ==> ?args. e = App Opapp args`,
  GEN_TAC THEN QCASES_ON "e" THEN REWRITE_TAC[dest_opapp_def; option_DISTINCT] THEN
  RENAME1 "App opr l" THEN QCASES_ON "opr" THEN REWRITE_TAC[dest_opapp_def; option_DISTINCT] THEN
  MESON_TAC[]);;

let CF2BAUX_evaluate_to_heap_Opapp1 = prove
 (`!(st:(FFI)state) env f x fv xv env' e
    (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) heap r.
     exp2v env f = SOME fv /\ exp2v env x = SOME xv /\ do_opapp [fv; xv] = SOME (env',e) /\
     evaluate_to_heap st env' e p heap r ==>
     evaluate_to_heap st env (App Opapp [f; x]) p heap r`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CF2BAUX_evaluate_to_heap_tick THEN
  MAP_EVERY EXISTS_TAC [`env':v sem_env`; `e:exp`] THEN ASM_REWRITE_TAC[] THEN
  GEN_TAC THEN
  SUBGOAL_THEN `exp2v_list env [f; x] = SOME [fv; xv]`
    (fun th -> REWRITE_TAC[MATCH_MP CF2BAUX_evaluate_Opapp th]) THENL
   [ASM_REWRITE_TAC[exp2v_list_def] THEN CAKE_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CAKE_REWRITE_TAC[]);;

let CF2BAUX_evaluate_to_heap_Opapp2 = prove
 (`!(st:(FFI)state) env f0 x xv ck st1 g env' e
    (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) heap2 r2.
     exp2v env x = SOME xv /\
     evaluate (state_clock_fupd (combin_K ck) st) env [f0] = (st1,Rval [g]) /\
     state_next_type_stamp st1 = state_next_type_stamp st /\
     state_next_exn_stamp st1 = state_next_exn_stamp st /\
     do_opapp [g; xv] = SOME (env',e) /\
     evaluate_to_heap st1 env' e p heap2 r2 ==>
     evaluate_to_heap st env (App Opapp [f0; x]) p heap2 r2`,
  let kt = `\s:(FFI)state. if state_clock s = 0 then (s,Rerr (Rabort Rtimeout_error))
                           else evaluate (dec_clock s) env' [e:exp]`
  and et = `\k. evaluate (state_clock_fupd (combin_K k) (st:(FFI)state)) env
                  [App Opapp [f0; x]]` in
  let btac =
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP CF2BAUX_evaluate_Opapp2_val
      (CONJ (ASSUME `exp2v env x = SOME (xv:v)`) th))) THEN
    ASM_REWRITE_TAC[] THEN CAKE_REWRITE_TAC[] in
  let term_tac =
    DISCH_THEN(X_CHOOSE_THEN `ck2:num` (X_CHOOSE_THEN `st2:(FFI)state` STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC
      [`ck + (ck2 + 1)`;
       `state_clock_fupd (combin_K (state_clock st2 + state_clock (st1:(FFI)state)))
          (st2:(FFI)state)`] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC (BETA_RULE (ISPECL
        [`st:(FFI)state`; `env:v sem_env`; `[f0]:exp list`; `st1:(FFI)state`;
         `Rval [g]:(v list,v)result`; kt; et] CF2BAUX_seq_term)) THEN
      ASM_REWRITE_TAC[] THEN CAKE_REWRITE_TAC[] THEN btac;
      SIMP[st2heap_clock] THEN ASM_REWRITE_TAC[]]
  and div_tac =
    DISCH_THEN(fun th -> USE_THEN "div" (MP_TAC o C MATCH_MP th o SPECL [`st1:(FFI)state`;
      `a:io_event llist`])) THEN STRIP_TAC THEN
    MATCH_MP_TAC (BETA_RULE (ISPECL
        [`st:(FFI)state`; `env:v sem_env`; `[f0]:exp list`; `st1:(FFI)state`;
         `Rval [g]:(v list,v)result`; kt; et] CF2BAUX_seq_Div)) THEN
    ASM_REWRITE_TAC[] THEN CAKE_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [EXISTS_TAC `ck:num` THEN ASM_REWRITE_TAC[];
      btac;
      REPEAT STRIP_TAC THEN MATCH_MP_TAC CF2BAUX_evaluate_Opapp2_err THEN
      EXISTS_TAC `xv:v` THEN ASM_REWRITE_TAC[]] in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))))) THEN
  MP_TAC(ISPECL [`\s:(FFI)state. if state_clock s = 0 then (s,Rerr (Rabort Rtimeout_error))
                                 else evaluate (dec_clock s) env' [e:exp]`;
                 `\s:(FFI)state. evaluate s env' [e:exp]`] CF2BAUX_tick) THEN
  BETA_TAC THEN REWRITE_TAC[CONJUNCT1 evaluate_io_events_mono] THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC evaluate_add_to_clock THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tick") (CONJUNCTS_THEN2 (LABEL_TAC "mono")
    (CONJUNCTS_THEN2 (LABEL_TAC "add") (LABEL_TAC "div")))) THEN
  QCASES_ON "r2" THEN REWRITE_TAC[evaluate_to_heap_def; evaluate_ck_def] THEN
  CAKE_REWRITE_TAC[] THENL
   [term_tac; term_tac; term_tac; div_tac]);;

(* [cf_sound], case App Opapp: induction on the number of arguments      *)
(* (HOL4: Resume cf_sound[App_Opapp], completeInduct_on LENGTH xs)        *)
let CF2BAUX_opapp_htriple = prove
 (`!n args f xs (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) env H Q fv argsv.
     LENGTH xs = n /\ dest_opapp (App Opapp args) = SOME (f,xs) /\
     exp2v env f = SOME fv /\ exp2v_list env xs = SOME argsv /\
     cfApp_app p fv argsv H Q
     ==> htriple_valid p (App Opapp args) env H Q`,
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_THEN(LABEL_TAC "ih") THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[CF2BAUX_dest_opapp_SOME] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `f0:exp` (X_CHOOSE_THEN `x:exp` (CONJUNCTS_THEN2 SUBST_ALL_TAC
       (DISJ_CASES_THEN2 STRIP_ASSUME_TAC (X_CHOOSE_THEN `pxs:exp list` STRIP_ASSUME_TAC)))))
    STRIP_ASSUME_TAC)) THENL
   [(* one argument *)
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
         let l,r = dest_eq(concl th) in l = `f:exp` || l = `xs:exp list`))) THEN
      MP_TAC(ISPECL [`[]:exp list`; `x:exp`; `argsv:v list`; `env:v sem_env`] exp2v_list_rcons) THEN
      ASM_REWRITE_TAC[APPEND; exp2v_list_def; option_INJ] THEN
      DISCH_THEN(X_CHOOSE_THEN `xvs:v list` (X_CHOOSE_THEN `xv:v` (CONJUNCTS_THEN2 SUBST_ALL_TAC
        (CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM) ASSUME_TAC)))) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[APPEND; cfApp_app_def]) THEN
      REWRITE_TAC[htriple_valid_def] THEN
      MAP_EVERY X_GEN_TAC [`st:(FFI)state`; `h_i:heap`; `h_k:heap`] THEN REPEAT DISCH_TAC THEN
      QPAT_X_ASSUM "cfApp_app_basic _ _ _ _ _" (MP_TAC o
        SPECL [`h_i:heap`; `h_k:heap`; `st:(FFI)state`] o REWRITE_RULE[cfApp_app_basic_def]) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `env':v sem_env` (X_CHOOSE_THEN `e0:exp` (X_CHOOSE_THEN `r:res`
        (X_CHOOSE_THEN `h_f:heap` (X_CHOOSE_THEN `h_g:heap` (X_CHOOSE_THEN `heap:heap`
         STRIP_ASSUME_TAC)))))) THEN
      MAP_EVERY EXISTS_TAC [`r:res`; `h_f:heap`; `h_g:heap`; `heap:heap`] THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CF2BAUX_evaluate_to_heap_Opapp1 THEN
      MAP_EVERY EXISTS_TAC [`fv:v`; `xv:v`; `env':v sem_env`; `e0:exp`] THEN ASM_REWRITE_TAC[];
    (* two or more arguments *)
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
         let l,r = dest_eq(concl th) in l = `xs:exp list`)) THEN
      FIRST_ASSUM(X_CHOOSE_THEN `args0:exp list` SUBST_ALL_TAC o MATCH_MP CF2BAUX_dest_opapp_App) THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP dest_opapp_not_empty_arglist) THEN
      FIRST_ASSUM(X_CHOOSE_THEN `xvs:v list` (X_CHOOSE_THEN `xv:v`
        (CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC)) o MATCH_MP exp2v_list_rcons) THEN
      SUBGOAL_THEN `~(xvs:v list = [])` ASSUME_TAC THENL
       [FIRST_ASSUM(MP_TAC o MATCH_MP exp2v_list_LENGTH o
          check (fun th -> rand(lhs(concl th)) = `pxs:exp list`)) THEN
        ASM_MESON_TAC[LENGTH_EQ_NIL];
        ALL_TAC] THEN
      SUBGOAL_THEN `htriple_valid (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
         (App Opapp args0) env H
         (POSTv g. SEP_EXISTS H'. H' STAR set_sep_cond (cfApp_app_basic p g xv H' Q))`
        (LABEL_TAC "hv0") THENL
       [REMOVE_THEN "ih" (MP_TAC o SPEC `LENGTH (pxs:exp list)`) THEN ANTS_TAC THENL
         [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> rand(concl th) = `n:num`)) THEN
          REWRITE_TAC[LENGTH_APPEND; LENGTH] THEN ARITH_TAC;
          ALL_TAC] THEN
        DISCH_THEN MATCH_MP_TAC THEN
        MAP_EVERY EXISTS_TAC [`f:exp`; `pxs:exp list`; `fv:v`; `xvs:v list`] THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] app_alt_ind_w) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
    REWRITE_TAC[htriple_valid_def] THEN
      MAP_EVERY X_GEN_TAC [`st:(FFI)state`; `h_i:heap`; `h_k:heap`] THEN REPEAT DISCH_TAC THEN
      REMOVE_THEN "hv0" (MP_TAC o SPECL [`st:(FFI)state`; `h_i:heap`; `h_k:heap`] o
        REWRITE_RULE[htriple_valid_def]) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `r1:res` (X_CHOOSE_THEN `h_f:heap` (X_CHOOSE_THEN `h_g:heap`
        (X_CHOOSE_THEN `heap:heap` STRIP_ASSUME_TAC)))) THEN
      POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN QCASES_ON "r1" THEN
      REWRITE_TAC[POSTv_Val; POSTv_Exn; POSTv_FFIDiv; POSTv_Div; SEP_EXISTS_THM; cond_STAR] THEN
      REWRITE_TAC[set_sep_cond_def] THEN
      DISCH_THEN(X_CHOOSE_THEN `H':hprop` STRIP_ASSUME_TAC) THEN
      DISCH_THEN(MP_TAC o CAKE_REWRITE_RULE[] o REWRITE_RULE[evaluate_to_heap_def; evaluate_ck_def]) THEN
      DISCH_THEN(X_CHOOSE_THEN `ck:num` (X_CHOOSE_THEN `st1:(FFI)state` STRIP_ASSUME_TAC)) THEN
      QPAT_X_ASSUM "cfApp_app_basic _ _ _ _ _" (MP_TAC o
        SPECL [`h_f:heap`; `h_k UNION h_g:heap`; `st1:(FFI)state`] o
        REWRITE_RULE[cfApp_app_basic_def]) THEN
      ANTS_TAC THENL [ASM_MESON_TAC[SPLIT_of_SPLIT3_2u3]; ALL_TAC] THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `env':v sem_env` (X_CHOOSE_THEN `e0:exp` (X_CHOOSE_THEN `r2:res`
        (X_CHOOSE_THEN `h_f2:heap` (X_CHOOSE_THEN `h_g2:heap` (X_CHOOSE_THEN `heap2:heap`
         STRIP_ASSUME_TAC)))))) THEN
      MAP_EVERY EXISTS_TAC [`r2:res`; `h_f2:heap`; `h_g UNION h_g2:heap`; `heap2:heap`] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [SPLIT_TAC; ALL_TAC] THEN
      MATCH_MP_TAC CF2BAUX_evaluate_to_heap_Opapp2 THEN
      MAP_EVERY EXISTS_TAC [`xv:v`; `ck:num`; `st1:(FFI)state`; `a:v`; `env':v sem_env`; `e0:exp`] THEN
      ASM_REWRITE_TAC[]]);;

let CF2BAUX_sound_opapp = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) args f xs.
     dest_opapp (App Opapp args) = SOME (f,xs) ==>
     cf_sound p (App Opapp args) (cf_app p f xs)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cf_app_def] THEN MATCH_MP_TAC sound_local THEN
  REWRITE_TAC[cf_sound_def] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CF2BAUX_opapp_htriple THEN
  MAP_EVERY EXISTS_TAC [`LENGTH (xs:exp list)`; `f:exp`; `xs:exp list`; `fv:v`;
                        `argsv:v list`] THEN
  ASM_REWRITE_TAC[]);;

(* [cf_sound], case App (FFI ffi_index): cf_ffi_sound *)
let CF2BAUX_sound_ffi = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) ffi_index c r.
     cf_sound p (App (FFI ffi_index) [c; r]) (cf_ffi ffi_index c r)`,
  REWRITE_TAC[cf_ffi_def; cf_ffi_sound]);;

(* [cf_sound], case App: one lemma per operation *)
let CF2BAUX_app_case_thms =
  [CF2BAUX_sound_arith; CF2BAUX_sound_int_cmp; CF2BAUX_sound_equality;
   CF2BAUX_sound_wordFromInt_W8; CF2BAUX_sound_wordFromInt_W64;
   CF2BAUX_sound_wordToInt_W8; CF2BAUX_sound_wordToInt_W64;
   CF2BAUX_sound_fpfromword; CF2BAUX_sound_fptoword;
   CF2BAUX_sound_ref; CF2BAUX_sound_assign; CF2BAUX_sound_deref;
   CF2BAUX_sound_aalloc; CF2BAUX_sound_aalloc_empty; CF2BAUX_sound_asub;
   CF2BAUX_sound_asub_unsafe; CF2BAUX_sound_alength; CF2BAUX_sound_aupdate;
   CF2BAUX_sound_aupdate_unsafe; CF2BAUX_sound_aw8alloc; CF2BAUX_sound_aw8sub;
   CF2BAUX_sound_aw8sub_unsafe; CF2BAUX_sound_aw8length; CF2BAUX_sound_aw8update;
   CF2BAUX_sound_aw8update_unsafe; CF2BAUX_sound_copyaw8aw8; CF2BAUX_sound_copystraw8;
   CF2BAUX_sound_copyaw8str; CF2BAUX_sound_xoraw8str; CF2BAUX_sound_ffi];;

let CF2BAUX_sound_App = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) op args.
     cf_sound p (App op args) (cf_cf p (App op args))`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC RAND_CONV [cf_cf_def] THEN REPEAT TOP_CASE_TAC THEN
  FIRST (map MATCH_ACCEPT_TAC CF2BAUX_app_case_thms @
         [REWRITE_TAC[cf_bottom_def; sound_local_false] THEN NO_TAC;
          FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP CF2BAUX_sound_opapp)]));;

(* ------------------------------------------------------------------------- *)
(* The soundness theorem                                                     *)
(* ------------------------------------------------------------------------- *)

let cf_sound = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) e.
     cf_sound p e (cf_cf p e)`,
  REC_IND_TAC cf_cf_ind THEN REPEAT STRIP_TAC THEN
  TRY(MATCH_ACCEPT_TAC CF2BAUX_sound_App) THEN
  GEN_REWRITE_TAC RAND_CONV [cf_cf_def] THEN
  TRY COND_CASES_TAC THEN TRY TOP_CASE_TAC THEN
  FIRST [MATCH_ACCEPT_TAC CF2BAUX_sound_Lit; MATCH_ACCEPT_TAC CF2BAUX_sound_Con;
         MATCH_ACCEPT_TAC CF2BAUX_sound_Var; MATCH_ACCEPT_TAC CF2BAUX_sound_Raise;
         REWRITE_TAC[cf_bottom_def; sound_local_false] THEN NO_TAC;
         MATCH_MP_TAC CF2BAUX_sound_Let_Fun THEN ASM_MESON_TAC[];
         MATCH_MP_TAC CF2BAUX_sound_Let THEN ASM_MESON_TAC[];
         MATCH_MP_TAC CF2BAUX_sound_Letrec THEN ASM_REWRITE_TAC[];
         MATCH_MP_TAC CF2BAUX_sound_Log THEN ASM_REWRITE_TAC[];
         MATCH_MP_TAC CF2BAUX_sound_If THEN ASM_REWRITE_TAC[];
         MATCH_MP_TAC CF2BAUX_sound_Mat THEN ASM_REWRITE_TAC[];
         MATCH_MP_TAC CF2BAUX_sound_Handle THEN ASM_REWRITE_TAC[];
         MATCH_MP_TAC CF2BAUX_sound_Lannot THEN ASM_REWRITE_TAC[];
         MATCH_MP_TAC CF2BAUX_sound_Tannot THEN ASM_REWRITE_TAC[]]);;

let cf_sound' = prove
 (CASE_TERM `!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) e env H Q
     (st:(FFI)state).
     cf_cf p e env H Q ==> H (st2heap p st) ==>
     ?r h_f h_g heap.
       SPLIT heap (h_f,h_g) /\
       Q r h_f /\
       match r with
         cf_Val v ->
           (?ck st'. evaluate (state_clock_fupd (combin_K ck) st) env [e] = (st',Rval [v]) /\
                     state_next_type_stamp st' = state_next_type_stamp st /\
                     state_next_exn_stamp st' = state_next_exn_stamp st /\
                     st2heap p st' = heap)
       | cf_Exn v ->
           (?ck st'. evaluate (state_clock_fupd (combin_K ck) st) env [e] =
                     (st',Rerr (Rraise v)) /\
                     state_next_type_stamp st' = state_next_type_stamp st /\
                     state_next_exn_stamp st' = state_next_exn_stamp st /\
                     st2heap p st' = heap)
       | cf_FFIDiv name conf bytes ->
           (?ck st'.
              evaluate (state_clock_fupd (combin_K ck) st) env [e] =
              (st',Rerr (Rabort (Rffi_error (Final_event (ExtCall name) conf bytes
                                               FFI_diverged)))) /\
              state_next_type_stamp st' = state_next_type_stamp st /\
              state_next_exn_stamp st' = state_next_exn_stamp st /\
              st2heap p st' = heap)
       | cf_Div io ->
           (!ck. ?st'. evaluate (state_clock_fupd (combin_K ck) st) env [e] =
                       (st',Rerr (Rabort Rtimeout_error))) /\
           lprefix_lub
             (IMAGE (\ck. llist_fromList (ffi_state_io_events (state_ffi
                       (FST (evaluate (state_clock_fupd (combin_K ck) st) env [e])))))
                    (:num))
             io`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)`; `e:exp`]
    cf_sound) THEN
  REWRITE_TAC[cf_sound_def; htriple_valid_def] THEN
  DISCH_THEN(MP_TAC o SPECL [`env:v sem_env`; `H:hprop`; `Q:res->hprop`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`st:(FFI)state`; `st2heap
    (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) (st:(FFI)state)`;
    `{}:heap`]) THEN
  ASM_REWRITE_TAC[SPLIT_emp2] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:res` (X_CHOOSE_THEN `h_f:heap` (X_CHOOSE_THEN `h_g:heap`
    (X_CHOOSE_THEN `heap:heap` STRIP_ASSUME_TAC)))) THEN
  MAP_EVERY EXISTS_TAC [`r:res`; `h_f:heap`; `h_g:heap`; `heap:heap`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[evaluate_to_heap_def; evaluate_ck_def]) THEN
  ASM_REWRITE_TAC[] THEN SPLIT_TAC);;

let cf_sound_local = prove
 (CASE_TERM `!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) e env H Q h i
     (st:(FFI)state).
     cf_cf p e env H Q ==>
     SPLIT (st2heap p st) (h,i) ==>
     H h ==>
     ?r h' g heap.
       SPLIT3 heap (h',g,i) /\
       Q r h' /\
       match r with
         cf_Val v ->
           (?ck st'. evaluate (state_clock_fupd (combin_K ck) st) env [e] = (st',Rval [v]) /\
                     state_next_type_stamp st' = state_next_type_stamp st /\
                     state_next_exn_stamp st' = state_next_exn_stamp st /\
                     st2heap p st' = heap)
       | cf_Exn v ->
           (?ck st'. evaluate (state_clock_fupd (combin_K ck) st) env [e] =
                     (st',Rerr (Rraise v)) /\
                     state_next_type_stamp st' = state_next_type_stamp st /\
                     state_next_exn_stamp st' = state_next_exn_stamp st /\
                     st2heap p st' = heap)
       | cf_FFIDiv name conf bytes ->
           (?ck st'.
              evaluate (state_clock_fupd (combin_K ck) st) env [e] =
              (st',Rerr (Rabort (Rffi_error (Final_event (ExtCall name) conf bytes
                                               FFI_diverged)))) /\
              state_next_type_stamp st' = state_next_type_stamp st /\
              state_next_exn_stamp st' = state_next_exn_stamp st /\
              st2heap p st' = heap)
       | cf_Div io ->
           (!ck. ?st'. evaluate (state_clock_fupd (combin_K ck) st) env [e] =
                       (st',Rerr (Rabort Rtimeout_error))) /\
           lprefix_lub
             (IMAGE (\ck. llist_fromList (ffi_state_io_events (state_ffi
                       (FST (evaluate (state_clock_fupd (combin_K ck) st) env [e])))))
                    (:num))
             io`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)`; `e:exp`]
    cf_sound) THEN
  REWRITE_TAC[cf_sound_def; htriple_valid_def] THEN
  DISCH_THEN(MP_TAC o SPECL [`env:v sem_env`; `H:hprop`; `Q:res->hprop`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`st:(FFI)state`; `h:heap`; `i:heap`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:res` (X_CHOOSE_THEN `h_f:heap` (X_CHOOSE_THEN `h_g:heap`
    (X_CHOOSE_THEN `heap:heap` STRIP_ASSUME_TAC)))) THEN
  MAP_EVERY EXISTS_TAC [`r:res`; `h_f:heap`; `h_g:heap`; `heap:heap`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[evaluate_to_heap_def; evaluate_ck_def]) THEN
  ASM_SIMP_TAC[SPLIT3_swap23]);;

let app_basic_of_cf = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) clos body x
    (env:v sem_env) env' (v:v) H Q.
     do_opapp [clos; x] = SOME (env',body) ==>
     cf_cf p body env' H Q ==>
     cfApp_app_basic p clos x H Q`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP app_basic_of_htriple_valid) THEN
  MP_TAC(SPECL [`p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)`; `body:exp`]
    cf_sound) THEN
  REWRITE_TAC[cf_sound_def] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let app_of_cf = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) ns env body xvs H Q.
     ~(ns = []) ==>
     LENGTH xvs = LENGTH ns ==>
     cf_cf p body (cf_extend_env ns xvs env) H Q ==>
     cfApp_app p (naryClosure env ns body) xvs H Q`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] app_of_htriple_valid) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)`; `body:exp`]
    cf_sound) THEN
  REWRITE_TAC[cf_sound_def] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let app_rec_of_cf = prove
 (CASE_TERM `!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) f params body
    funs xvs env H Q.
     ~(params = []) ==>
     LENGTH params = LENGTH xvs ==>
     ALL_DISTINCT (MAP (\x. match x with (f,_,_) -> f) funs) ==>
     find_recfun f (letrec_pull_params funs) = SOME (params,body) ==>
     cf_cf p body
       (cf_extend_env_rec
          (MAP (\x. match x with (f,_,_) -> f) funs)
          (MAP (\x. match x with (f,_,_) -> naryRecclosure env (letrec_pull_params funs) f)
               funs)
          params xvs env)
       H Q ==>
     cfApp_app p (naryRecclosure env (letrec_pull_params funs) f) xvs H Q`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] app_rec_of_htriple_valid) THEN
  MAP_EVERY EXISTS_TAC [`params:mlstring list`; `body:exp`] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)`; `body:exp`]
    cf_sound) THEN
  REWRITE_TAC[cf_sound_def] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;
