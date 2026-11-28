(* ========================================================================= *)
(* cf_p3: part 3 of the port of HOL4 characteristic/cfScript.sml (CakeML     *)
(* v3479), HOL4 lines 2052-2652: the soundness of the cases Letrec           *)
(* (cf_letrec_sound), Mat and Handle (cf_cases_evaluate_match) and FFI       *)
(* (cf_ffi_sound), and the lemmas about clocks and prefixes that cf_sound    *)
(* uses.                                                                     *)
(*                                                                           *)
(* Notation and names as in characteristic/cf_p1.ml and cf_p2.ml.  HOL4's    *)
(* DROP_EL_CONS and isPREFIX_TRANS are cf_DROP_EL_CONS and cf_isPREFIX_TRANS *)
(* (names.tsv; both are proved from the library's DROP_CONS_EL and           *)
(* isPREFIX_TRANS).  can_pmatch_all_NIL_IMP comes right after pmatch_NIL_IMP *)
(* (HOL4: after IMP_xor_bytes_SOME): cf_cases_evaluate_match uses it here.  *)
(* HOL4's ML tactics cf_base_case_tac ... cf_exp2v_evaluate_tac and          *)
(* add_to_clock are replaced by the helper lemmas CF2BAUX_evaluate_Simple,   *)
(* CF2BAUX_htriple_valid_cong and the clock lemmas.  Helper lemmas that are  *)
(* not HOL4 theorems are CF2BAUX_.                                           *)
(* ========================================================================= *)

needs "characteristic/cf_p2.ml";;

type_invention_error := true;;
cake_distinct_names ();;

let cf_DROP_EL_CONS = prove
 (`!l:A list n. n < LENGTH l ==> DROP n l = CONS (EL n l) (DROP (SUC n) l)`,
  MESON_TAC[DROP_CONS_EL]);;

let FST_rw = prove
 (CASE_TERM `(\x:A#B#C. match x with (f,_,_) -> f) = FST`,
  REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM] THEN CAKE_REWRITE_TAC[]);;

(* helpers: evaluate_to_heap and htriple_valid only depend on the runs, and *)
(* the run of a Letrec *)
let CF2BAUX_evaluate_to_heap_cong = prove
 (`!(st:(FFI)state) env1 e1 env2 e2 p heap r.
     (!ck. evaluate_ck ck st env1 [e1] = evaluate_ck ck st env2 [e2]) ==>
     (evaluate_to_heap st env1 e1 p heap r <=> evaluate_to_heap st env2 e2 p heap r)`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[evaluate_to_heap_def]);;

let CF2BAUX_htriple_valid_cong = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) env1 e1 env2 e2 H Q.
     (!(st:(FFI)state) ck. evaluate_ck ck st env1 [e1] = evaluate_ck ck st env2 [e2]) ==>
     (htriple_valid p e1 env1 H Q <=> htriple_valid p e2 env2 H Q)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[htriple_valid_def; evaluate_to_heap_def] THEN
  ASM_REWRITE_TAC[]);;

let CF2BAUX_htriple_valid_Letrec = prove
 (CASE_TERM `!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) funs e env H Q.
     ALL_DISTINCT (MAP (\x. match x with (f,_,_) -> f) funs) /\
     htriple_valid p e
       (sem_env_v_fupd (combin_K (build_rec_env funs env (sem_env_v env))) env) H Q ==>
     htriple_valid p (Letrec funs e) env H Q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> MP_TAC th THEN MATCH_MP_TAC(TAUT `(a <=> b) ==> b ==> a`)) THEN
  MATCH_MP_TAC CF2BAUX_htriple_valid_cong THEN
  REWRITE_TAC[evaluate_ck_def; evaluate_def] THEN ASM_REWRITE_TAC[] THEN SIMP[]);;

(* helper: what cf_local gives on a heap satisfying the precondition *)
let CF2BAUX_local_elim = prove
 (`!(HF:hprop->(res->hprop)->bool) H Q h.
     cf_local HF H Q /\ H h ==>
     ?H1 H2 Q1 h1 h2.
       SPLIT h (h1,h2) /\ H1 h1 /\ H2 h2 /\ HF H1 Q1 /\
       (!r h'. DISJOINT h' h2 /\ Q1 r h' ==>
               ?u w. SPLIT (h' UNION h2) (u,w) /\ Q r u /\ cf_GC w)`,
  REWRITE_TAC[cf_local_def] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `h:heap`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `H1:hprop` (X_CHOOSE_THEN `H2:hprop`
    (X_CHOOSE_THEN `Q1:res->hprop` STRIP_ASSUME_TAC))) THEN
  QPAT_X_ASSUM "(H1 STAR H2) h" (MP_TAC o REWRITE_RULE[STAR_def]) THEN
  DISCH_THEN(X_CHOOSE_THEN `h1:heap` (X_CHOOSE_THEN `h2:heap` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`H1:hprop`; `H2:hprop`; `Q1:res->hprop`; `h1:heap`; `h2:heap`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  QPAT_X_ASSUM "SEP_IMPPOST _ _" (MP_TAC o SPECL [`r:res`; `h' UNION h2:heap`] o
    REWRITE_RULE[SEP_IMPPOST_def; STARPOST_def; SEP_IMP_def]) THEN
  REWRITE_TAC[STAR_def] THEN ANTS_TAC THENL
   [MAP_EVERY EXISTS_TAC [`h':heap`; `h2:heap`] THEN ASM_REWRITE_TAC[SPLIT_def];
    MESON_TAC[]]);;

let cf_letrec_sound_aux = prove
 (CASE_TERM `!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) funs e.
     let naryfuns = letrec_pull_params funs in
     (!x. MEM x naryfuns ==> cf_sound p (SND (SND x)) (cf_cf p (SND (SND x)))) ==>
     cf_sound p e (cf_cf p e) ==>
     !fns rest.
       funs = APPEND rest fns ==>
       let naryrest = letrec_pull_params rest in
       let naryfns = letrec_pull_params fns in
       cf_sound p (Letrec funs e)
         (\env H Q.
            let fvs = MAP (\x. match x with (f,_,_) -> naryRecclosure env naryfuns f)
                          naryfuns in
            ALL_DISTINCT (MAP (\x. match x with (f,_,_) -> f) naryfuns) /\
            fun_rec_aux p (MAP (\x. match x with (f,_,_) -> f) naryfuns) fvs
              (MAP (\x. match x with (_,ns,_) -> ns) naryfns)
              (DROP (LENGTH naryrest) fvs)
              (MAP (\x. cf_cf p (SND (SND x))) naryfns)
              (cf_cf p e) env H Q)`,
  REPEAT GEN_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  DISCH_THEN(LABEL_TAC "bodies") THEN DISCH_THEN(LABEL_TAC "sound_e") THEN
  LIST_INDUCT_TAC THENL
   [(* fns = [] *)
    GEN_TAC THEN REWRITE_TAC[APPEND_NIL] THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    REWRITE_TAC[letrec_pull_params_def; MAP; cf_sound_def] THEN
    MAP_EVERY X_GEN_TAC [`env:v sem_env`; `H:hprop`; `Q:res->hprop`] THEN BETA_TAC THEN
    SIMP_TAC[DROP_LENGTH_TOO_LONG; LENGTH_MAP; LE_REFL] THEN
    REWRITE_TAC[fun_rec_aux_def; cf_extend_env_rec_def; letrec_pull_params_names;
    extend_env_rec_build_rec_env] THEN
    STRIP_TAC THEN MATCH_MP_TAC CF2BAUX_htriple_valid_Letrec THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "sound_e" (MATCH_MP_TAC o REWRITE_RULE[cf_sound_def]) THEN ASM_REWRITE_TAC[];
    (* fns = CONS h t *)
    X_GEN_TAC `rest:(mlstring#mlstring#exp)list` THEN DISCH_THEN(LABEL_TAC "funs_eq") THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `APPEND rest [h:mlstring#mlstring#exp]`) THEN
    ANTS_TAC THENL
    [USE_THEN "funs_eq" SUBST1_TAC THEN REWRITE_TAC[GSYM APPEND_ASSOC; APPEND]; ALL_TAC] THEN
    DISCH_THEN(LABEL_TAC "ih") THEN
    SUBGOAL_THEN `?f params inner. !t'. letrec_pull_params (CONS (h:mlstring#mlstring#exp) t') =
    CONS (f,params,inner) (letrec_pull_params t')`
    (X_CHOOSE_THEN `f:mlstring` (X_CHOOSE_THEN `params:mlstring list`
    (X_CHOOSE_THEN `inner:exp` (LABEL_TAC "lpp_h")))) THENL
    [NAMED_CASES_ON "h" ["f n body"] THEN REWRITE_TAC[letrec_pull_params_def] THEN
    QCASES_ON "Fun_body body" THEN CAKE_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
    SUBGOAL_THEN `letrec_pull_params (funs:(mlstring#mlstring#exp)list) =
    APPEND (letrec_pull_params (rest:(mlstring#mlstring#exp)list))
    (CONS (f,params,inner)
    (letrec_pull_params (t:(mlstring#mlstring#exp)list)))`
    (LABEL_TAC "lpp_funs") THENL
    [USE_THEN "funs_eq" SUBST1_TAC THEN ASM_REWRITE_TAC[letrec_pull_params_append];
    ALL_TAC] THEN
    REMOVE_THEN "funs_eq" (K ALL_TAC) THEN
    REWRITE_TAC[cf_sound_def] THEN
    MAP_EVERY X_GEN_TAC [`env:v sem_env`; `H:hprop`; `Q:res->hprop`] THEN BETA_TAC THEN
    STRIP_TAC THEN
    USE_THEN "ih" (MATCH_MP_TAC o REWRITE_RULE[cf_sound_def]) THEN BETA_TAC THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
    (CASE_TERM `DROP (LENGTH (letrec_pull_params (rest:(mlstring#mlstring#exp)list)))
    (MAP (\x. match x with (f,_,_) ->
    naryRecclosure (env:v sem_env) (letrec_pull_params funs) f)
    (letrec_pull_params funs)) =
    CONS (naryRecclosure env (letrec_pull_params funs) f)
    (DROP (LENGTH (letrec_pull_params (APPEND rest [h:mlstring#mlstring#exp])))
    (MAP (\x. match x with (f,_,_) ->
    naryRecclosure env (letrec_pull_params funs) f)
    (letrec_pull_params funs)))`)
    SUBST_ALL_TAC THENL
    [SUBGOAL_THEN `LENGTH (letrec_pull_params (APPEND rest [h:mlstring#mlstring#exp])) =
    SUC (LENGTH (letrec_pull_params (rest:(mlstring#mlstring#exp)list)))`
    SUBST1_TAC THENL
    [REWRITE_TAC[letrec_pull_params_append; LENGTH_APPEND] THEN
    USE_THEN "lpp_h" (fun th -> REWRITE_TAC[th; letrec_pull_params_def; LENGTH]) THEN
    ARITH_TAC;
    ALL_TAC] THEN
    W(fun (_,w) -> MP_TAC(ISPECL [rand(lhs w); lhand(lhs w)] cf_DROP_EL_CONS)) THEN
    ANTS_TAC THENL
    [USE_THEN "lpp_funs" SUBST1_TAC THEN
    REWRITE_TAC[LENGTH_MAP; LENGTH_APPEND; LENGTH] THEN ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[CONS_11] THEN USE_THEN "lpp_funs" SUBST1_TAC THEN
    SIMP_TAC[EL_MAP; LENGTH_APPEND; LENGTH; ARITH_RULE `n < n + SUC m`] THEN
    REWRITE_TAC[EL_APPEND; LT_REFL; SUB_REFL; EL; HD] THEN CAKE_REWRITE_TAC[];
    ALL_TAC] THEN
    USE_THEN "lpp_h" (fun lh ->
    QPAT_X_ASSUM "fun_rec_aux _ _ _ _ _ _ _ _ _ _"
    (MP_TAC o REWRITE_RULE[fun_rec_aux_def] o REWRITE_RULE[lh; MAP])) THEN
    CAKE_REWRITE_TAC[] THEN MATCH_MP_TAC(TAUT `a ==> (a ==> b) ==> b`) THEN
    SUBGOAL_THEN `MEM (f,params,inner) (letrec_pull_params (funs:(mlstring#mlstring#exp)list))`
    ASSUME_TAC THENL
    [USE_THEN "lpp_funs" SUBST1_TAC THEN REWRITE_TAC[MEM_APPEND; MEM]; ALL_TAC] THEN
    REMOVE_THEN "lpp_funs" (K ALL_TAC) THEN
    SUBGOAL_THEN (CASE_TERM `ALL_DISTINCT (MAP (\x. match x with (f,_,_) -> f)
    (funs:(mlstring#mlstring#exp)list))`) ASSUME_TAC THENL
    [FIRST_X_ASSUM(MP_TAC o check (fun th -> try fst(dest_const(rator(concl th))) =
    "ALL_DISTINCT" with _ -> false)) THEN
    REWRITE_TAC[letrec_pull_params_names];
    ALL_TAC] THEN
    SUBGOAL_THEN `find_recfun f (letrec_pull_params (funs:(mlstring#mlstring#exp)list)) =
    SOME (params,inner)` ASSUME_TAC THENL
    [REWRITE_TAC[find_recfun_ALOOKUP] THEN MATCH_MP_TAC ALOOKUP_ALL_DISTINCT_MEM THEN
    REWRITE_TAC[GSYM FST_rw] THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
    CONJ_TAC THENL
    [MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] curried_naryRecclosure) THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] app_rec_of_htriple_valid) THEN
    EXISTS_TAC `params:mlstring list` THEN EXISTS_TAC `inner:exp` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
    [ASM_MESON_TAC[letrec_pull_params_nonnil_params]; ALL_TAC] THEN
    SUBGOAL_THEN `cf_sound (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
    inner (cf_cf p inner)`
    (MP_TAC o REWRITE_RULE[cf_sound_def]) THENL
    [USE_THEN "bodies" (MP_TAC o SPEC `(f,params,inner):mlstring#mlstring list#exp`) THEN
    REWRITE_TAC[SND] THEN DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN MATCH_MP_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
    "cf_cf" with _ -> false)) THEN
    REWRITE_TAC[letrec_pull_params_names]]);;

let cf_letrec_sound = prove
 (CASE_TERM `!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) funs e.
     (!x. MEM x (letrec_pull_params funs) ==>
          cf_sound p (SND (SND x)) (cf_cf p (SND (SND x)))) ==>
     cf_sound p e (cf_cf p e) ==>
     cf_sound p (Letrec funs e)
       (\env H Q.
          let fvs = MAP (\x. match x with (f,_,_) ->
                          naryRecclosure env (letrec_pull_params funs) f) funs in
          ALL_DISTINCT (MAP (\x. match x with (f,_,_) -> f) funs) /\
          fun_rec_aux p (MAP (\x. match x with (f,_,_) -> f) funs) fvs
            (MAP (\x. match x with (_,ns,_) -> ns) (letrec_pull_params funs)) fvs
            (MAP (\x. cf_cf p (SND (SND x))) (letrec_pull_params funs))
            (cf_cf p e) env H Q)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)`;
                `funs:(mlstring#mlstring#exp)list`; `e:exp`] cf_letrec_sound_aux) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`funs:(mlstring#mlstring#exp)list`;
                             `[]:(mlstring#mlstring#exp)list`]) THEN
  REWRITE_TAC[APPEND; letrec_pull_params_def; LENGTH; DROP_0; letrec_pull_params_names]);;

let pmatch_NIL_IMP = prove
 (`(!envC refs p v env.
      ~(pmatch envC [] p v env = Match_type_error) ==>
      pmatch envC refs p v env = pmatch envC [] p v env) /\
   (!envC refs ps vs env.
      ~(pmatch_list envC [] ps vs env = Match_type_error) ==>
      pmatch_list envC refs ps vs env = pmatch_list envC [] ps vs env)`,
  MATCH_MP_TAC pmatch_ind THEN REPEAT STRIP_TAC THEN
  POP_ASSUM MP_TAC THEN ONCE_REWRITE_TAC[pmatch_def] THEN
  REWRITE_TAC[store_lookup_def; LENGTH; LT] THEN CAKE_REWRITE_TAC[] THEN
  REPEAT CASE_TAC THEN FS[]);;

let can_pmatch_all_NIL_IMP = prove
 (`!ps envC v.
     can_pmatch_all envC [] ps v ==> !refs. can_pmatch_all envC refs ps v`,
  REWRITE_TAC[can_pmatch_all_EVERY; GSYM ALL_MEM] THEN
  MESON_TAC[pmatch_NIL_IMP]);;


let cf_cases_evaluate_match = prove
 (CASE_TERM `!v env H Q nomatch_exn rows
     (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) (st:(FFI)state) h_i h_k.
     ALL (\b. cf_sound p (SND b) (cf_cf p (SND b))) rows ==>
     cf_cases v nomatch_exn (MAP (\r. (FST r,cf_cf p (SND r))) rows) env H Q ==>
     SPLIT (st2heap p st) (h_i,h_k) ==> H h_i ==>
     ?r h_f h_g heap.
       can_pmatch_all (sem_env_c env) (state_refs st) (MAP FST rows) v /\
       SPLIT3 heap (h_f,h_k,h_g) /\
       Q r h_f /\
       match r with
         cf_Val v' ->
           (?ck st'.
              evaluate_match (state_clock_fupd (combin_K ck) st) env v rows nomatch_exn =
              (st',Rval [v']) /\
              state_next_type_stamp st' = state_next_type_stamp st /\
              state_next_exn_stamp st' = state_next_exn_stamp st /\
              st2heap p st' = heap)
       | cf_Exn e ->
           (?ck st'.
              evaluate_match (state_clock_fupd (combin_K ck) st) env v rows nomatch_exn =
              (st',Rerr (Rraise e)) /\
              state_next_type_stamp st' = state_next_type_stamp st /\
              state_next_exn_stamp st' = state_next_exn_stamp st /\
              st2heap p st' = heap)
       | cf_FFIDiv name conf bytes ->
           (?ck st'.
              evaluate_match (state_clock_fupd (combin_K ck) st) env v rows nomatch_exn =
              (st',Rerr (Rabort (Rffi_error (Final_event (ExtCall name) conf bytes
                                               FFI_diverged)))) /\
              state_next_type_stamp st' = state_next_type_stamp st /\
              state_next_exn_stamp st' = state_next_exn_stamp st /\
              st2heap p st' = heap)
       | cf_Div io ->
           (!ck. ?st'.
              evaluate_match (state_clock_fupd (combin_K ck) st) env v rows nomatch_exn =
              (st',Rerr (Rabort Rtimeout_error))) /\
           lprefix_lub
             (IMAGE (\ck. llist_fromList (ffi_state_io_events (state_ffi
                (FST (evaluate_match (state_clock_fupd (combin_K ck) st) env v rows
                        nomatch_exn)))))
                    (:num))
             io`,
  HOL4_INDUCT_ON "rows" THENL
   [(* rows = [] *)
    REPEAT GEN_TAC THEN REWRITE_TAC[MAP; ALL; cf_cases_def] THEN REPEAT STRIP_TAC THEN
    QPAT_X_ASSUM "cf_local _ _ _" (fun th -> FIRST_ASSUM(MP_TAC o
    MATCH_MP (MATCH_MP (REWRITE_RULE[IMP_CONJ] CF2BAUX_local_elim) th))) THEN
    BETA_TAC THEN REWRITE_TAC[SEP_IMP_def] THEN
    DISCH_THEN(X_CHOOSE_THEN `H1:hprop` (X_CHOOSE_THEN `H2:hprop`
    (X_CHOOSE_THEN `Q1:res->hprop` (X_CHOOSE_THEN `h1:heap` (X_CHOOSE_THEN `h2:heap`
    STRIP_ASSUME_TAC))))) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`cf_Exn nomatch_exn`; `h1:heap`]) THEN
    ASM_SIMP_TAC[] THEN ANTS_TAC THENL [SPLIT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:heap` (X_CHOOSE_THEN `w:heap` STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`cf_Exn nomatch_exn`; `u:heap`; `w:heap`;
    `st2heap p (st:(FFI)state)`] THEN
    ASM_REWRITE_TAC[can_pmatch_all_def] THEN CAKE_REWRITE_TAC[] THEN CONJ_TAC THENL
    [SPLIT_TAC;
    MAP_EVERY EXISTS_TAC [`state_clock (st:(FFI)state)`; `st:(FFI)state`] THEN
    REWRITE_TAC[with_clock_self; evaluate_match_def]];
    (* rows = CONS (pat,body) rows *)
    REPEAT GEN_TAC THEN NAMED_CASES_ON "h" ["pat body"] THEN
    REWRITE_TAC[MAP; ALL; cf_cases_def; MAP_MAP_o; o_DEF; FST; SND; ETA_AX] THEN
    STRIP_TAC THEN STRIP_TAC THEN REPEAT STRIP_TAC THEN
    QPAT_X_ASSUM "cf_local _ _ _" (fun th -> FIRST_ASSUM(MP_TAC o
    MATCH_MP (MATCH_MP (REWRITE_RULE[IMP_CONJ] CF2BAUX_local_elim) th))) THEN
    BETA_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `H1:hprop` (X_CHOOSE_THEN `H2:hprop`
    (X_CHOOSE_THEN `Q1:res->hprop` (X_CHOOSE_THEN `ha:heap` (X_CHOOSE_THEN `hb:heap`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (LABEL_TAC "inner") (LABEL_TAC "valid"))
    (LABEL_TAC "post")))))))))) THEN
    REMOVE_THEN "valid" (MP_TAC o SPEC `state_refs (st:(FFI)state)`) THEN
    REWRITE_TAC[validate_pat_def; pat_typechecks_def] THEN STRIP_TAC THEN
    SUBGOAL_THEN `SPLIT (st2heap p (st:(FFI)state)) (ha,hb UNION h_k)` ASSUME_TAC THENL
    [SPLIT_TAC; ALL_TAC] THEN
    QCASES_ON "pmatch (sem_env_c env) (state_refs (st:(FFI)state)) pat v []" THENL
    [(* No_match *)
     SUBGOAL_THEN `~(?insts wildcards.
     v_of_pat_norest (sem_env_c (env:v sem_env)) pat insts wildcards = SOME (v:v))`
     ASSUME_TAC THENL
     [STRIP_TAC THEN
     FIRST_X_ASSUM(MP_TAC o SPECL [`state_refs (st:(FFI)state)`; `[]:(mlstring#v)list`] o
     MATCH_MP v_of_pat_norest_pmatch) THEN
     ASM_REWRITE_TAC[distinctness "match_result"];
     ALL_TAC] THEN
     REMOVE_THEN "inner" MP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
     FIRST_X_ASSUM(MP_TAC o SPECL [`v:v`; `env:v sem_env`; `H1:hprop`; `Q1:res->hprop`;
     `nomatch_exn:v`; `p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)`;
     `st:(FFI)state`; `ha:heap`; `hb UNION h_k:heap`]) THEN
     ASM_REWRITE_TAC[] THEN
     DISCH_THEN(X_CHOOSE_THEN `r:res` (X_CHOOSE_THEN `h_f:heap` (X_CHOOSE_THEN `h_g:heap`
     (X_CHOOSE_THEN `heap:heap` STRIP_ASSUME_TAC)))) THEN
     REMOVE_THEN "post" (MP_TAC o SPECL [`r:res`; `h_f:heap`]) THEN ASM_REWRITE_TAC[] THEN
     ANTS_TAC THENL [SPLIT_TAC; ALL_TAC] THEN
     DISCH_THEN(X_CHOOSE_THEN `u:heap` (X_CHOOSE_THEN `w:heap` STRIP_ASSUME_TAC)) THEN
     MAP_EVERY EXISTS_TAC [`r:res`; `u:heap`; `h_g UNION w:heap`; `heap:heap`] THEN
     SUBGOAL_THEN
     `!ck. evaluate_match (state_clock_fupd (combin_K ck) (st:(FFI)state)) (env:v sem_env) v
     (CONS (pat,body:exp) rows) nomatch_exn =
     evaluate_match (state_clock_fupd (combin_K ck) st) env v rows nomatch_exn`
     (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [evaluate_match_def] THEN
     ASM_REWRITE_TAC[] THEN SIMP[] THEN ASM_REWRITE_TAC[] THEN CAKE_REWRITE_TAC[];
     ALL_TAC] THEN
     ASM_REWRITE_TAC[can_pmatch_all_def; distinctness "match_result"] THEN
     SPLIT_TAC;
     (* Match_type_error *)
     RULE_ASSUM_TAC(REWRITE_RULE[]) THEN FIRST_ASSUM CONTR_TAC;
     (* Match *)
     FIRST_ASSUM(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] pmatch_v_of_pat_norest)) THEN
     ASM_REWRITE_TAC[] THEN
     DISCH_THEN(X_CHOOSE_THEN `insts:v list` (X_CHOOSE_THEN `wildcards:v list`
     STRIP_ASSUME_TAC)) THEN
     REMOVE_THEN "inner" MP_TAC THEN COND_CASES_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
     DISCH_THEN(MP_TAC o SPECL [`insts:v list`; `wildcards:v list`]) THEN
     ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
     QPAT_X_ASSUM "cf_sound p body _" (MP_TAC o SPECL
     [`cf_extend_env (REVERSE (pat_bindings pat)) insts (env:v sem_env)`;
     `H1:hprop`; `Q1:res->hprop`] o REWRITE_RULE[cf_sound_def; htriple_valid_def]) THEN
     ASM_REWRITE_TAC[] THEN
     DISCH_THEN(MP_TAC o SPECL [`st:(FFI)state`; `ha:heap`; `hb UNION h_k:heap`]) THEN
     ASM_REWRITE_TAC[] THEN
     DISCH_THEN(X_CHOOSE_THEN `r:res` (X_CHOOSE_THEN `h_f:heap` (X_CHOOSE_THEN `h_g:heap`
     (X_CHOOSE_THEN `heap:heap` STRIP_ASSUME_TAC)))) THEN
     REMOVE_THEN "post" (MP_TAC o SPECL [`r:res`; `h_f:heap`]) THEN ASM_REWRITE_TAC[] THEN
     ANTS_TAC THENL [SPLIT_TAC; ALL_TAC] THEN
     DISCH_THEN(X_CHOOSE_THEN `u:heap` (X_CHOOSE_THEN `w:heap` STRIP_ASSUME_TAC)) THEN
     MAP_EVERY EXISTS_TAC [`r:res`; `u:heap`; `h_g UNION w:heap`; `heap:heap`] THEN
     SUBGOAL_THEN
     `!ck. evaluate_match (state_clock_fupd (combin_K ck) (st:(FFI)state)) (env:v sem_env) v
     (CONS (pat,body:exp) rows) nomatch_exn =
     evaluate_ck ck st (cf_extend_env (REVERSE (pat_bindings pat)) insts env) [body]`
     (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [evaluate_match_def] THEN
     ASM_REWRITE_TAC[] THEN SIMP[] THEN ASM_REWRITE_TAC[] THEN CAKE_REWRITE_TAC[] THEN
     REWRITE_TAC[evaluate_ck_def] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
     REWRITE_TAC[cf_extend_env_def; APPEND_NIL] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
     AP_TERM_TAC THEN
     FIRST_ASSUM(ASSUME_TAC o MATCH_MP v_of_pat_norest_insts_length) THEN
     ASM_SIMP_TAC[extend_env_v_zip; LENGTH_REVERSE; REVERSE_REVERSE];
     ALL_TAC] THEN
     RULE_ASSUM_TAC(REWRITE_RULE[evaluate_to_heap_def]) THEN
     ASM_REWRITE_TAC[can_pmatch_all_def; distinctness "match_result"] THEN
     CONJ_TAC THENL [ASM_MESON_TAC[can_pmatch_all_NIL_IMP]; SPLIT_TAC]]]);;

(* helpers for cf_ffi_sound: the FFI parts after a successful call         *)
let CF2BAUX_parts_ok_update = prove
 (`!p0 p1 (ffi:(FFI)ffi_state) ns u m conf bytes w y.
     parts_ok ffi (p0,p1) /\ MEM (ns,u) p1 /\ MEM m ns /\
     p0 (ffi_state_ffi_state ffi) |++ MAP (\n. (n,w)) ns = p0 y
     ==> parts_ok
           (ffi_state_ffi_state_fupd (combin_K y)
             (ffi_state_io_events_fupd
               (combin_K (APPEND (ffi_state_io_events ffi) [IO_event (ExtCall m) conf bytes]))
               ffi)) (p0,p1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[parts_ok_def] THEN SIMP[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ALL_APPEND; ALL; ffi_has_index_in_def] THEN CONJ_TAC THENL
   [REWRITE_TAC[MEM_FLAT; MEM_MAP] THEN ASM_MESON_TAC[FST]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`ns':mlstring list`; `u':ffi_next`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[cf_FLOOKUP_FUPDATE_LIST] THEN
  ASM_CASES_TAC `?n:mlstring. MEM n ns' /\ MEM n ns` THENL
   [EXISTS_TAC `w:ffi` THEN X_GEN_TAC `n:mlstring` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ns':mlstring list = ns` SUBST_ALL_TAC THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `k:mlstring` STRIP_ASSUME_TAC) THEN
      MATCH_MP_TAC(GEN_ALL cf_ALL_DISTINCT_FLAT_MEM_IMP) THEN
      MAP_EVERY EXISTS_TAC [`MAP FST (p1:((mlstring)list#ffi_next)list)`; `k:mlstring`] THEN
      ASM_REWRITE_TAC[MEM_MAP] THEN ASM_MESON_TAC[FST];
      ASM_REWRITE_TAC[]];
    FIRST_X_ASSUM(MP_TAC o SPECL [`ns':mlstring list`; `u':ffi_next`]) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN ASM_MESON_TAC[]]);;

let CF2BAUX_ffi2heap_update = prove
 (`!p0 p1 (ffi:(FFI)ffi_state) ns u m conf bytes w y s events.
     parts_ok ffi (p0,p1) /\ MEM (ns,u) p1 /\ MEM m ns /\
     p0 (ffi_state_ffi_state ffi) |++ MAP (\n. (n,w)) ns = p0 y /\
     cf_FFI_part s u ns events IN ffi2heap (p0,p1) ffi
     ==> ffi2heap (p0,p1)
           (ffi_state_ffi_state_fupd (combin_K y)
             (ffi_state_io_events_fupd
               (combin_K (APPEND (ffi_state_io_events ffi) [IO_event (ExtCall m) conf bytes]))
               ffi)) =
         cf_FFI_part w u ns (APPEND events [IO_event (ExtCall m) conf bytes]) INSERT
         (ffi2heap (p0,p1) ffi DELETE cf_FFI_part s u ns events)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p0:FFI->(mlstring,ffi)fmap`; `p1:((mlstring)list#ffi_next)list`;
                `ffi:(FFI)ffi_state`; `ns:mlstring list`; `u:ffi_next`; `m:mlstring`;
                `conf:byte list`; `bytes:(byte#byte)list`; `w:ffi`; `y:FFI`]
         CF2BAUX_parts_ok_update) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[CF2BAUX_FFI_part_IN_ffi2heap]) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o check (is_conj o concl))) THEN
  REWRITE_TAC[EXTENSION; IN_INSERT; IN_DELETE] THEN
  X_GEN_TAC `x:heap_part` THEN QCASES_ON "x" THEN
  ASM_REWRITE_TAC[CF2BAUX_FFI_part_IN_ffi2heap; injectivity "heap_part";
                  distinctness "heap_part"] THEN
  REWRITE_TAC[ffi2heap_def] THEN ASM_REWRITE_TAC[IN_INSERT; IN_ELIM_THM;
    distinctness "heap_part"] THEN
  SIMP[] THEN
  QPAT_X_ASSUM "_ |++ _ = p0 y" (SUBST_ALL_TAC o SYM) THEN
  REWRITE_TAC[cf_FLOOKUP_FUPDATE_LIST; FILTER_APPEND; FILTER; ffi_has_index_in_def] THEN
  ASM_CASES_TAC `a2:mlstring list = ns` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[APPEND_NIL] THEN
    SUBGOAL_THEN `MEM (ns,a1) (p1:((mlstring)list#ffi_next)list) <=> a1 = u`
      SUBST1_TAC THENL
     [EQ_TAC THENL [ALL_TAC; DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]] THEN
      DISCH_TAC THEN
      MATCH_MP_TAC(ISPEC `p1:((mlstring)list#ffi_next)list` ALL_DISTINCT_FLAT_FST_IMP) THEN
      EXISTS_TAC `ns:mlstring list` THEN
      RULE_ASSUM_TAC(REWRITE_RULE[parts_ok_def]) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(!n:mlstring. MEM n (ns:mlstring list) ==> SOME (w:ffi) = SOME a0) <=> a0 = w`
      SUBST1_TAC THENL
     [REWRITE_TAC[option_INJ] THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th = `~(ns:mlstring list = [])`)) THEN
      SPEC_TAC(`ns:mlstring list`,`ns:mlstring list`) THEN
      LIST_INDUCT_TAC THEN REWRITE_TAC[NOT_CONS_NIL; MEM] THEN MESON_TAC[];
      ALL_TAC] THEN
    ASM_MESON_TAC[option_INJ];
    ALL_TAC] THEN
  ASM_CASES_TAC `MEM (a2,a1) (p1:((mlstring)list#ffi_next)list)` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!n:mlstring. MEM n (a2:mlstring list) ==> ~MEM n (ns:mlstring list)`
    ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN UNDISCH_TAC `~(a2:mlstring list = ns)` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC(GEN_ALL cf_ALL_DISTINCT_FLAT_MEM_IMP) THEN
    MAP_EVERY EXISTS_TAC [`MAP FST (p1:((mlstring)list#ffi_next)list)`; `n:mlstring`] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[parts_ok_def]) THEN ASM_REWRITE_TAC[MEM_MAP] THEN
    ASM_MESON_TAC[FST];
    ALL_TAC] THEN
  SUBGOAL_THEN `~MEM (m:mlstring) a2` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[APPEND_NIL]);;

(* helper: one evaluation step of a primitive operation on values *)
let CF2BAUX_evaluate_Simple = prove
 (CASE_TERM `!(st:(FFI)state) env op args argsv.
     getOpClass op = Simple /\ exp2v_list env args = SOME argsv ==>
     evaluate st env [App op args] =
     match do_app (state_refs st,state_ffi st) op argsv with
       NONE -> (st,Rerr (Rabort Rtype_error))
     | SOME ((refs,ffi),r) ->
         (state_refs_fupd (combin_K refs) (state_ffi_fupd (combin_K ffi) st),
          list_result r)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[evaluate_def] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP exp2v_list_REVERSE th]) THEN
  REWRITE_TAC[fix_clock_def; LE_REFL; with_clock_self] THEN CAKE_REWRITE_TAC[] THEN
  ASM_REWRITE_TAC[REVERSE_REVERSE] THEN CAKE_REWRITE_TAC[]);;

(* helpers: the cells and FFI parts of st2heap are unique per key *)
let CF2BAUX_Mem_IN_st2heap_unique = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) (st:(FFI)state) y xs ys.
     cf_Mem y xs IN st2heap p st /\ cf_Mem y ys IN st2heap p st ==> xs = ys`,
  REWRITE_TAC[st2heap_def; IN_UNION; Mem_NOT_IN_ffi2heap] THEN
  MESON_TAC[store2heap_IN_unique_key]);;

let CF2BAUX_FFI_part_IN_st2heap_unique = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) (st:(FFI)state)
    s u ns ts s1 u1 ts1.
     cf_FFI_part s u ns ts IN st2heap p st /\ cf_FFI_part s1 u1 ns ts1 IN st2heap p st
     ==> s1 = s /\ u1 = u /\ ts1 = ts`,
  REPEAT GEN_TAC THEN
  PAIR_CASES_ON `p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)` THEN
  REWRITE_TAC[st2heap_def; IN_UNION; cf_FFI_part_NOT_IN_store2heap;
              CF2BAUX_FFI_part_IN_ffi2heap] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `u1:ffi_next = u` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC(ISPEC `p1:((mlstring)list#ffi_next)list` ALL_DISTINCT_FLAT_FST_IMP) THEN
    EXISTS_TAC `ns:mlstring list` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[parts_ok_def]) THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[]] THEN
  MP_TAC(ISPEC `ns:mlstring list` list_CASES) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_MESON_TAC[MEM; option_INJ]);;

(* helpers: heaps of a frame with one more cell, an array, an FFI part *)
let CF2BAUX_SPLIT_SING = prove
 (`!(h:A->bool) u m. SPLIT h (u,{m}) <=> m IN h /\ u = h DELETE m`,
  REWRITE_TAC[SPLIT_SING_2] THEN SET_TAC[]);;

let CF2BAUX_STAR_one = prove
 (`!(P:hprop) x (h:heap). (P STAR set_sep_one x) h <=> x IN h /\ P (h DELETE x)`,
  REWRITE_TAC[STAR_def; set_sep_one_def] THEN REPEAT GEN_TAC THEN EQ_TAC THENL
   [STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[CF2BAUX_SPLIT_SING]) THEN ASM_MESON_TAC[];
    STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`(h:heap) DELETE x`; `{x:heap_part}`] THEN
    ASM_REWRITE_TAC[CF2BAUX_SPLIT_SING]]);;

let CF2BAUX_STAR_W8ARRAY = prove
 (`!(P:hprop) a ws (h:heap).
     (P STAR cf_W8ARRAY a ws) h <=>
     ?l. a = Loc T l /\ cf_Mem l (W8array ws) IN h /\ P (h DELETE cf_Mem l (W8array ws))`,
  SUBGOAL_THEN `!c (Q:hprop). set_sep_cond c STAR Q = \s. c /\ Q s`
    (fun th -> REWRITE_TAC[cf_W8ARRAY_def; cf_cell_def; th]) THENL
   [REWRITE_TAC[FUN_EQ_THM; cond_STAR]; ALL_TAC] THEN
  REWRITE_TAC[STAR_def; SEP_EXISTS_THM; set_sep_one_def] THEN
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[CF2BAUX_SPLIT_SING]) THEN ASM_MESON_TAC[];
    STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`(h:heap) DELETE cf_Mem l (W8array ws)`;
                          `{cf_Mem l (W8array ws)}`] THEN
    ASM_REWRITE_TAC[CF2BAUX_SPLIT_SING] THEN ASM_MESON_TAC[]]);;

(* helper: the precondition shape of app_ffi *)
let CF2BAUX_ffi_pre = prove
 (`!(frame:hprop) a ws x c (h:heap).
     (frame STAR cf_W8ARRAY a ws STAR set_sep_one x STAR set_sep_cond c) h <=>
     c /\ ?hf l. a = Loc T l /\ frame hf /\
                 h = cf_Mem l (W8array ws) INSERT x INSERT hf /\
                 ~(cf_Mem l (W8array ws) IN hf) /\ ~(x IN hf) /\
                 ~(cf_Mem l (W8array ws) = x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cond_STAR; CF2BAUX_STAR_one; CF2BAUX_STAR_W8ARRAY] THEN
  AP_TERM_TAC THEN EQ_TAC THENL
   [STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`(h:heap) DELETE x DELETE cf_Mem l (W8array ws)`; `l:num`] THEN
    ASM_REWRITE_TAC[] THEN RULE_ASSUM_TAC(REWRITE_RULE[IN_DELETE]) THEN
    REWRITE_TAC[IN_DELETE] THEN ASM SET_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `hf:heap` (X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[IN_INSERT; IN_DELETE] THEN EXISTS_TAC `l:num` THEN
    ASM_REWRITE_TAC[IN_INSERT; IN_DELETE] THEN
    SUBGOAL_THEN `(cf_Mem l (W8array ws) INSERT x INSERT hf) DELETE x DELETE
                  cf_Mem l (W8array ws) = hf` (fun th -> ASM_REWRITE_TAC[th]) THEN
    ASM SET_TAC[]]);;

(* helper: do_app of an FFI call *)
let CF2BAUX_do_app_FFI = prove
 (CASE_TERM `do_app (refs,(ffi:(FFI)ffi_state)) (FFI ffi_index) [Litv (StrLit str); Loc T l] =
   match store_lookup l refs with
     SOME (W8array ws) ->
       (match call_FFI ffi (ExtCall ffi_index) (MAP (word o ORD) (explode str)) ws with
          FFI_return t' ws' ->
            (match store_assign l (W8array ws') refs with
               SOME s' -> SOME ((s',t'),Rval (Conv NONE []))
             | NONE -> NONE)
        | FFI_final outcome -> SOME ((refs,ffi),Rerr (Rabort (Rffi_error outcome))))
   | _ -> NONE`,
  REWRITE_TAC[do_app_def] THEN CAKE_REWRITE_TAC[]);;

let cf_ffi_sound = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) ffi_index c r.
     cf_sound p (App (FFI ffi_index) [c; r])
       (\env. cf_local (\H Q.
          ?cv rv. exp2v env r = SOME rv /\ exp2v env c = SOME cv /\
                  app_ffi ffi_index cv rv H Q))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC sound_local THEN
  REWRITE_TAC[cf_sound_def; htriple_valid_def] THEN
  MAP_EVERY X_GEN_TAC [`env:v sem_env`; `H:hprop`; `Q:res->hprop`] THEN
  DISCH_THEN(X_CHOOSE_THEN `cv:v` (X_CHOOSE_THEN `rv:v` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY X_GEN_TAC [`st:(FFI)state`; `h_i:heap`; `h_k:heap`] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `exp2v_list env [c; r] = SOME [cv; rv]` ASSUME_TAC THENL
  [ASM_REWRITE_TAC[exp2v_list_def] THEN CAKE_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
  (CASE_TERM `!ck. evaluate_ck ck (st:(FFI)state) env [App (FFI ffi_index) [c; r]] =
  match do_app (state_refs st,state_ffi st) (FFI ffi_index) [cv; rv] with
  NONE -> (state_clock_fupd (combin_K ck) st,Rerr (Rabort Rtype_error))
  | SOME ((refs,ffi),res) ->
  (state_refs_fupd (combin_K refs)
  (state_ffi_fupd (combin_K ffi) (state_clock_fupd (combin_K ck) st)),
  list_result res)`)
  (LABEL_TAC "eval") THENL
  [GEN_TAC THEN REWRITE_TAC[evaluate_ck_def] THEN
  MP_TAC(ISPECL [`state_clock_fupd (combin_K ck) (st:(FFI)state)`; `env:v sem_env`;
  `FFI ffi_index`; `[c; r]:exp list`; `[cv; rv]:v list`]
  CF2BAUX_evaluate_Simple) THEN
  ASM_REWRITE_TAC[getOpClass_def] THEN CAKE_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN SIMP[];
  ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[app_ffi_def] o
  check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) = "app_ffi"
  with _ -> false)) THEN
  DISCH_THEN(X_CHOOSE_THEN `conf:byte list` (X_CHOOSE_THEN `ws:byte list`
  (X_CHOOSE_THEN `frame:hprop` (X_CHOOSE_THEN `s:ffi` (X_CHOOSE_THEN `u:ffi_next`
  (X_CHOOSE_THEN `ns:mlstring list` (X_CHOOSE_THEN `events:io_event list`
  (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 SUBST_ALL_TAC
  (CONJUNCTS_THEN2 (LABEL_TAC "pre") (LABEL_TAC "post"))))))))))) THEN
  USE_THEN "pre" (MP_TAC o SPEC `h_i:heap` o REWRITE_RULE[SEP_IMP_def]) THEN
  ASM_REWRITE_TAC[CF2BAUX_ffi_pre] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
  (X_CHOOSE_THEN `hf:heap` (X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) && lhs(concl th) = `rv:v`)) THEN
  PAIR_CASES_ON `p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)` THEN
  SUBGOAL_THEN `~(cf_Mem l (W8array ws) IN ffi2heap (p0,p1) (state_ffi (st:(FFI)state)))`
  ASSUME_TAC THENL [REWRITE_TAC[Mem_NOT_IN_ffi2heap]; ALL_TAC] THEN
  SUBGOAL_THEN `cf_Mem l (W8array ws) IN store2heap (state_refs (st:(FFI)state))`
  ASSUME_TAC THENL
  [RULE_ASSUM_TAC(REWRITE_RULE[SPLIT_def; st2heap_def]) THEN ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `cf_FFI_part s u ns events IN ffi2heap (p0,p1) (state_ffi (st:(FFI)state))`
  MP_TAC THENL
  [MATCH_MP_TAC CF2BAUX_SPLIT_st2heap_ffi THEN
  EXISTS_TAC `cf_Mem l (W8array ws) INSERT cf_FFI_part s u ns events INSERT hf` THEN
  EXISTS_TAC `h_k:heap` THEN ASM_REWRITE_TAC[IN_INSERT; cf_FFI_part_NOT_IN_store2heap];
  ALL_TAC] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[CF2BAUX_FFI_part_IN_ffi2heap] th)) THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_eq(concl th) &&
  lhs(concl th) = `events:io_event list`)) THEN
  SUBGOAL_THEN `store_lookup l (state_refs (st:(FFI)state)) = SOME (W8array ws)`
  ASSUME_TAC THENL
  [ASM_MESON_TAC[store_lookup_def; store2heap_IN_LENGTH; store2heap_IN_EL]; ALL_TAC] THEN
  SUBGOAL_THEN `MAP (word o ORD) (explode (implode (MAP (CHR o val) conf))) = conf:byte list`
  ASSUME_TAC THENL
  [REWRITE_TAC[explode_implode; MAP_MAP_o; GSYM o_ASSOC] THEN
  REWRITE_TAC[o_ASSOC; n2w_ORD_CHR_w2n; MAP_I; I_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ExtCall ffi_index = ExtCall (implode ""))` ASSUME_TAC THENL
  [REWRITE_TAC[injectivity "ffiname"] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `FAPPLY ((p0:FFI->(mlstring,ffi)fmap)
  (ffi_state_ffi_state (state_ffi (st:(FFI)state)))) ffi_index = (s:ffi)`
  ASSUME_TAC THENL
  [ASM_MESON_TAC[FLOOKUP_DEF; option_INJ; option_DISTINCT]; ALL_TAC] THEN
  REMOVE_THEN "eval" MP_TAC THEN
  ONCE_REWRITE_TAC[CF2BAUX_do_app_FFI] THEN ASM_REWRITE_TAC[] THEN CAKE_REWRITE_TAC[] THEN
  REWRITE_TAC[call_FFI_def] THEN ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "eval") THEN
  REMOVE_THEN "post" MP_TAC THEN QCASES_ON "u ffi_index conf ws s" THEN
  CAKE_REWRITE_TAC[] THEN RENAME1 "u ffi_index conf ws s = SOME fr" THEN
  QCASES_ON "fr" THEN CAKE_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "post") THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[parts_ok_def] o
  check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) = "parts_ok"
  with _ -> false)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pok1")
  (CONJUNCTS_THEN2 (LABEL_TAC "pok2") (CONJUNCTS_THEN2 (LABEL_TAC "pok3")
  (CONJUNCTS_THEN2 (LABEL_TAC "pok4") (LABEL_TAC "pok5"))))) THENL
   [(* FFIreturn *)
    RENAME1 "u ffi_index conf ws s = SOME (FFIreturn vs s')" THEN
    REMOVE_THEN "pok5" (MP_TAC o SPECL
    [`ffi_state_ffi_state (state_ffi (st:(FFI)state))`; `conf:byte list`; `ws:byte list`;
    `s':ffi`; `vs:byte list`; `ffi_index:mlstring`; `ns:mlstring list`; `u:ffi_next`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `y:FFI` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `l < LENGTH (state_refs (st:(FFI)state)) /\
    EL l (state_refs st) = W8array ws` STRIP_ASSUME_TAC THENL
    [FIRST_X_ASSUM(MP_TAC o check (fun th -> try fst(dest_const(fst(strip_comb(lhs(concl th)))))
    = "store_lookup" with _ -> false)) THEN
    REWRITE_TAC[store_lookup_def] THEN COND_CASES_TAC THEN
    REWRITE_TAC[option_INJ; option_DISTINCT];
    ALL_TAC] THEN
    REMOVE_THEN "eval" (MP_TAC o SPEC `state_clock (st:(FFI)state)`) THEN
    ASM_REWRITE_TAC[store_assign_def; store_v_same_type_def; with_clock_self] THEN
    CAKE_REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN CAKE_REWRITE_TAC[list_result_def] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `!z. z IN h_k \/ z IN hf ==>
    z IN st2heap (p0,p1) (st:(FFI)state) /\ ~(z = cf_Mem l (W8array ws)) /\
    ~(z = cf_FFI_part s u ns events)` (LABEL_TAC "G1") THENL
    [QPAT_ASSUM "SPLIT (st2heap _ _) _" MP_TAC THEN
    QPAT_ASSUM "~(cf_Mem l (W8array ws) IN hf)" MP_TAC THEN
    QPAT_ASSUM "~(cf_FFI_part s u ns events IN hf)" MP_TAC THEN
    REWRITE_TAC[SPLIT_def] THEN SET_TAC[];
    ALL_TAC] THEN
    SUBGOAL_THEN `cf_Mem l (W8array ws) IN st2heap (p0,p1) (st:(FFI)state) /\
    cf_FFI_part s u ns events IN st2heap (p0,p1) st` STRIP_ASSUME_TAC THENL
    [ASM_REWRITE_TAC[st2heap_def; IN_UNION]; ALL_TAC] THEN
    SUBGOAL_THEN `~(cf_Mem l (W8array vs) IN h_k) /\ ~(cf_Mem l (W8array vs) IN hf)`
    STRIP_ASSUME_TAC THENL
    [CONJ_TAC THEN DISCH_TAC THEN
    (USE_THEN "G1" (MP_TAC o SPEC `cf_Mem l (W8array vs)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[injectivity "heap_part"; distinctness "heap_part"] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`(p0,p1):(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)`;
    `st:(FFI)state`; `l:num`; `W8array ws:v store_v`; `W8array vs:v store_v`]
    CF2BAUX_Mem_IN_st2heap_unique) THEN
    ASM_REWRITE_TAC[injectivity "store_v"] THEN ASM_MESON_TAC[]);
    ALL_TAC] THEN
    SUBGOAL_THEN
    `~(cf_FFI_part s' u ns (APPEND events [IO_event (ExtCall ffi_index) conf (ZIP ws vs)])
    IN h_k) /\
    ~(cf_FFI_part s' u ns (APPEND events [IO_event (ExtCall ffi_index) conf (ZIP ws vs)])
    IN hf)` STRIP_ASSUME_TAC THENL
    [CONJ_TAC THEN DISCH_TAC THEN
    (USE_THEN "G1" (MP_TAC o SPEC
    `cf_FFI_part s' u ns (APPEND events [IO_event (ExtCall ffi_index) conf (ZIP ws vs)])`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[injectivity "heap_part"; distinctness "heap_part"] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`(p0,p1):(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)`;
    `st:(FFI)state`; `s:ffi`; `u:ffi_next`; `ns:mlstring list`;
    `events:io_event list`; `s':ffi`; `u:ffi_next`;
    `APPEND events [IO_event (ExtCall ffi_index) conf (ZIP ws vs)]`]
    CF2BAUX_FFI_part_IN_st2heap_unique) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);
    ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
    [`cf_Val (Conv NONE [])`;
    `cf_Mem l (W8array vs) INSERT
    cf_FFI_part s' u ns (APPEND events [IO_event (ExtCall ffi_index) conf (ZIP ws vs)])
    INSERT hf`;
    `{}:heap`;
    `st2heap (p0,p1)
    (state_refs_fupd (combin_K (LUPDATE (W8array vs) l (state_refs st)))
    (state_ffi_fupd
    (combin_K (ffi_state_ffi_state_fupd (combin_K y)
    (ffi_state_io_events_fupd
    (combin_K (APPEND (ffi_state_io_events (state_ffi st))
    [IO_event (ExtCall ffi_index) conf (ZIP ws vs)]))
    (state_ffi st)))) (st:(FFI)state)))`] THEN
    REPEAT CONJ_TAC THENL
    [ALL_TAC;
    USE_THEN "post" (MATCH_MP_TAC o REWRITE_RULE[SEP_IMP_def]) THEN
    ASM_REWRITE_TAC[CF2BAUX_ffi_pre] THEN
    MAP_EVERY EXISTS_TAC [`hf:heap`; `l:num`] THEN
    ASM_REWRITE_TAC[distinctness "heap_part"];
    REWRITE_TAC[evaluate_to_heap_def] THEN CAKE_REWRITE_TAC[] THEN
    EXISTS_TAC `state_clock (st:(FFI)state)` THEN ASM_REWRITE_TAC[] THEN SIMP[]] THEN
    REWRITE_TAC[st2heap_def] THEN SIMP[] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP store2heap_LUPDATE th]) THEN
    MP_TAC(SPECL [`p0:FFI->(mlstring,ffi)fmap`; `p1:((mlstring)list#ffi_next)list`;
    `state_ffi (st:(FFI)state)`; `ns:mlstring list`; `u:ffi_next`;
    `ffi_index:mlstring`; `conf:byte list`; `ZIP (ws:byte list) (vs:byte list)`; `s':ffi`;
    `y:FFI`; `s:ffi`; `events:io_event list`] CF2BAUX_ffi2heap_update) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `~(cf_FFI_part s u ns events IN store2heap (state_refs (st:(FFI)state)))`
    ASSUME_TAC THENL [REWRITE_TAC[cf_FFI_part_NOT_IN_store2heap]; ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[st2heap_def]) THEN SPLIT_TAC;
    (* FFIdiverge *)
    REMOVE_THEN "pok4" (MP_TAC o SPECL
    [`ffi_state_ffi_state (state_ffi (st:(FFI)state))`; `conf:byte list`; `ws:byte list`;
    `ffi_index:mlstring`; `ns:mlstring list`; `u:ffi_next`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    REMOVE_THEN "eval" (MP_TAC o SPEC `state_clock (st:(FFI)state)`) THEN
    ASM_REWRITE_TAC[with_clock_self] THEN CAKE_REWRITE_TAC[list_result_def] THEN
    DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC
    [`cf_FFIDiv ffi_index conf ws`;
    `cf_Mem l (W8array ws) INSERT cf_FFI_part s u ns events INSERT hf`;
    `{}:heap`; `st2heap (p0,p1) (st:(FFI)state)`] THEN
    REPEAT CONJ_TAC THENL
    [MATCH_MP_TAC SPLIT3_of_SPLIT_emp3 THEN ASM_REWRITE_TAC[];
    USE_THEN "post" (MATCH_MP_TAC o REWRITE_RULE[SEP_IMP_def]) THEN
    ASM_REWRITE_TAC[CF2BAUX_ffi_pre] THEN
    MAP_EVERY EXISTS_TAC [`hf:heap`; `l:num`] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[evaluate_to_heap_def] THEN CAKE_REWRITE_TAC[] THEN
    EXISTS_TAC `state_clock (st:(FFI)state)` THEN ASM_REWRITE_TAC[] THEN
    SIMP[state_component_equality] THEN EXISTS_TAC `st:(FFI)state` THEN REWRITE_TAC[]]]);;

let evaluate_add_to_clock_lemma = prove
 (`!extra p (s:(FFI)state) s' r e.
     evaluate s e p = (s',r) ==>
     ~(r = Rerr (Rabort Rtimeout_error)) ==>
     evaluate (state_clock_fupd (combin_K (state_clock s + extra)) s) e p =
     (state_clock_fupd (combin_K (state_clock s' + extra)) s',r)`,
  MESON_TAC[evaluate_add_to_clock]);;


let evaluate_match_add_to_clock_lemma = prove
 (`!extra (s:(FFI)state) env v rows err_v s' r.
     evaluate_match s env v rows err_v = (s',r) ==>
     ~(r = Rerr (Rabort Rtimeout_error)) ==>
     evaluate_match (state_clock_fupd (combin_K (state_clock s + extra)) s) env v rows err_v =
     (state_clock_fupd (combin_K (state_clock s' + extra)) s',r)`,
  MESON_TAC[evaluate_match_add_to_clock]);;


let lprefix_lub_subset = prove
 (`!s t (l:A llist).
     lprefix_lub s l /\ s SUBSET t /\
     (!x. x IN t /\ ~(x IN s) ==> ?y. y IN s /\ LPREFIX x y) ==>
     lprefix_lub t l`,
  REWRITE_TAC[lprefix_lub_def; SUBSET] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (LABEL_TAC "lub1") (LABEL_TAC "lub2"))
                             (CONJUNCTS_THEN2 (LABEL_TAC "sub") (LABEL_TAC "ext"))) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `ll:A llist` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(ll:A llist) IN s` THEN ASM_SIMP_TAC[] THEN
    REMOVE_THEN "ext" (MP_TAC o SPEC `ll:A llist`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:A llist` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC(GEN_ALL LPREFIX_TRANS) THEN EXISTS_TAC `y:A llist` THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `ub:A llist` THEN DISCH_TAC THEN
    USE_THEN "lub2" MATCH_MP_TAC THEN ASM_MESON_TAC[]]);;


let LPREFIX_fromList_fromList = prove
 (`!x y:A list. LPREFIX (llist_fromList x) (llist_fromList y) <=> x <<= y`,
  REWRITE_TAC[LPREFIX_def; from_toList] THEN CAKE_REWRITE_TAC[]);;


let cf_isPREFIX_TRANS = prove
 (`!x y z:A list. x <<= y /\ y <<= z ==> x <<= z`,
  REWRITE_TAC[isPREFIX_TRANS]);;


let IMP_xor_bytes_SOME = prove
 (`!s wd.
     strlen s <= LENGTH wd ==>
     ?xor_res. xor_bytes (MAP (word o ORD) (explode s)) wd = SOME xor_res`,
  GEN_TAC THEN QCASES_ON "s" THEN REWRITE_TAC[strlen_def; explode_implode] THEN
  SPEC_TAC(`a:char list`,`l:char list`) THEN
  LIST_INDUCT_TAC THENL [REWRITE_TAC[MAP; xor_bytes_def] THEN MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[MAP] THEN X_GEN_TAC `wd:byte list` THEN
  STRUCT_CASES_TAC(ISPEC `wd:byte list` list_CASES) THEN
  REWRITE_TAC[LENGTH; LE; NOT_SUC; LE_SUC; xor_bytes_def] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t':byte list`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CAKE_REWRITE_TAC[] THEN MESON_TAC[]);;
