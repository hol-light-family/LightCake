(* ========================================================================= *)
(* cf_p2: part 2 of the port of HOL4 characteristic/cfScript.sml (CakeML     *)
(* v3479), HOL4 lines 1041-2050: the soundness predicate, [app] and          *)
(* [htriple_valid], lemmas for the FFI case, the characteristic formulae     *)
(* (cf_def) and their locality (cf_local).                                   *)
(*                                                                           *)
(* Notation and names as in characteristic/cf_p1.ml.  HOL4's sound, cf and  *)
(* cf_def, cf_ind are cf_sound, cf_cf, cf_cf_def and cf_cf_ind; HOL4's      *)
(* FLOOKUP_FUPDATE_LIST and ALL_DISTINCT_FLAT_MEM_IMP are                    *)
(* cf_FLOOKUP_FUPDATE_LIST and cf_ALL_DISTINCT_FLAT_MEM_IMP (names.tsv).    *)
(* HOL4's variables named F (heap predicates) are HF here; HOL4's Num is    *)
(* num_of_int (every use is guarded by 0 <= i or n >= 0), n2w is word, w2n  *)
(* val, i2w iword, int division and modulus int_div and integer_int_mod,    *)
(* =~v> and =~e> are SEP_IMPPOSTv_inv and SEP_IMPPOSTe_inv, BOOL is         *)
(* ml_BOOL, ZIP (ws,vs) is ZIP ws vs as in ffi's call_FFI.  The cases of    *)
(* cf_def's App clause are written as one match on op, as in HOL4; the      *)
(* variables l and x of HOL4's App patterns are xl and fx where they would  *)
(* clash with the other clauses' variables, and HOL4's Con opt is Con cn.   *)
(* cf_defs is HOL4's ML list of the definitions of cf and its parts.        *)
(* Helper lemmas that are not HOL4 theorems are CF2BAUX_.                    *)
(* ========================================================================= *)

needs "characteristic/cf_p1.ml";;

type_invention_error := true;;
cake_distinct_names ();;

(* ------------------------------------------------------------------------- *)
(* Soundness predicate & lemmas                                              *)
(* ------------------------------------------------------------------------- *)

(* States that a hoare triple {H} e {Q} is valid in environment [env] *)
let htriple_valid_def = cake_def
  `htriple_valid (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) e env
                 (H:hprop) (Q:res->hprop) <=>
     !(st:(FFI)state) h_i h_k.
       SPLIT (st2heap p st) (h_i,h_k) ==>
       H h_i ==>
       ?r h_f h_g heap.
         SPLIT3 heap (h_f,h_k,h_g) /\ Q r h_f /\
         evaluate_to_heap st env e p heap r`;;

(* Not used, but interesting: app_basic as an instance of htriple_valid *)
let app_basic_iff_htriple_valid = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) fv argv H Q env exp.
     do_opapp [fv; argv] = SOME (env,exp) ==>
     (cfApp_app_basic p fv argv H Q <=> htriple_valid p exp env H Q)`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[cfApp_app_basic_def; htriple_valid_def; option_INJ; PAIR_EQ] THEN
  REWRITE_TAC[RIGHT_EXISTS_AND_THM; UNWIND_THM1; LEFT_EXISTS_AND_THM] THEN
  MESON_TAC[]);;

let app_basic_eq_htriple_valid = prove
 (CASE_TERM `!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) (f:v) (x:v) H Q.
     cfApp_app_basic p f x H Q <=>
     match do_opapp [f; x] with
       SOME (env,exp) -> htriple_valid p exp env H Q
     | NONE -> !(st:(FFI)state) h1 h2. SPLIT (st2heap p st) (h1,h2) ==> ~(H h1)`,
  REPEAT GEN_TAC THEN QCASES_ON "do_opapp [f; x]" THEN CAKE_REWRITE_TAC[] THENL
   [ASM_REWRITE_TAC[cfApp_app_basic_def; option_DISTINCT] THEN MESON_TAC[];
    PAIR_CASES_ON `a:v sem_env#exp` THEN CAKE_REWRITE_TAC[] THEN
    MATCH_MP_TAC app_basic_iff_htriple_valid THEN ASM_REWRITE_TAC[]]);;

(* Soundness for relation [R] *)
let cf_sound_def = cake_def
  `cf_sound (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) e
            (R:v sem_env->hprop->(res->hprop)->bool) <=>
     !env H Q. R env H Q ==> htriple_valid p e env H Q`;;

let star_split = prove
 (`!(H1:(A->bool)->bool) H2 (H3:(A->bool)->bool) H4 (h1:A->bool) h2 (h3:A->bool) h4.
     ((H1 STAR H2) (h1 UNION h2) ==> (H3 STAR H4) (h3 UNION h4)) ==>
     DISJOINT h1 h2 ==> H1 h1 ==> H2 h2 ==>
     ?u v. H3 u /\ H4 v /\ SPLIT (h3 UNION h4) (u,v)`,
  REWRITE_TAC[STAR_def] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ANTS_TAC THENL
   [MAP_EVERY EXISTS_TAC [`h1:A->bool`; `h2:A->bool`] THEN ASM_REWRITE_TAC[SPLIT_def];
    MESON_TAC[]]);;

let sound_local = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) e R.
     cf_sound p e R ==> cf_sound p e (\env. cf_local (R env))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cf_sound_def; htriple_valid_def] THEN
  DISCH_TAC THEN MAP_EVERY X_GEN_TAC [`env:v sem_env`; `H:hprop`; `Q:res->hprop`] THEN
  BETA_TAC THEN REWRITE_TAC[cf_local_def] THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`st:(FFI)state`; `h_i:heap`; `h_k:heap`] THEN
  REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `h_i:heap`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `H1:hprop` (X_CHOOSE_THEN `H2:hprop`
    (X_CHOOSE_THEN `Q1:res->hprop` STRIP_ASSUME_TAC))) THEN
  QPAT_X_ASSUM "(H1 STAR H2) h_i" (MP_TAC o REWRITE_RULE[STAR_def]) THEN
  DISCH_THEN(X_CHOOSE_THEN `h1:heap` (X_CHOOSE_THEN `h2:heap` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`env:v sem_env`; `H1:hprop`; `Q1:res->hprop`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`st:(FFI)state`; `h1:heap`; `h_k UNION h2:heap`]) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [SPLIT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:res` (X_CHOOSE_THEN `h_f':heap`
    (X_CHOOSE_THEN `h_g':heap` (X_CHOOSE_THEN `heap:heap` STRIP_ASSUME_TAC)))) THEN
  QPAT_X_ASSUM "SEP_IMPPOST _ _" (MP_TAC o SPECL [`r:res`; `h_f' UNION h2:heap`] o
    REWRITE_RULE[SEP_IMPPOST_def; STARPOST_def; SEP_IMP_def]) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[STAR_def] THEN
    MAP_EVERY EXISTS_TAC [`h_f':heap`; `h2:heap`] THEN ASM_REWRITE_TAC[] THEN
    SPLIT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[STAR_def] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:heap` (X_CHOOSE_THEN `w:heap` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`r:res`; `u:heap`; `h_g' UNION w:heap`; `heap:heap`] THEN
  ASM_REWRITE_TAC[] THEN SPLIT_TAC);;

let sound_false = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) e.
     cf_sound p e (\env H Q. F)`,
  REWRITE_TAC[cf_sound_def]);;

let sound_local_false = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) e.
     cf_sound p e (\env. cf_local (\H Q. F))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)`;
                 `e:exp`; `\(env:v sem_env) (H:hprop) (Q:res->hprop). F`] sound_local) THEN
  REWRITE_TAC[sound_false] THEN BETA_TAC THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Lemmas relating [app], and [htriple_valid] (usually on the expression    *)
(* composing the body of the applied function).                             *)
(* ------------------------------------------------------------------------- *)

let app_basic_of_htriple_valid = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) clos body x env (v:v)
    H Q.
     do_opapp [clos; x] = SOME (env,body) ==>
     htriple_valid p body env H Q ==>
     cfApp_app_basic p clos x H Q`,
  MESON_TAC[app_basic_iff_htriple_valid]);;

(* helper: an application whose body is a function, returning its closure   *)
let CF2BAUX_app_basic_Fun_intro = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) f x H Q env' n' B.
     do_opapp [f; x] = SOME (env',Fun n' B) /\
     (!h. H h ==> Q (cf_Val (Closure env' n' B)) h)
     ==> cfApp_app_basic p f x H Q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[cfApp_app_basic_def] THEN
  MAP_EVERY X_GEN_TAC [`h_i:heap`; `h_k:heap`; `st:(FFI)state`] THEN REPEAT STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`env':v sem_env`; `Fun n' B`; `cf_Val (Closure env' n' B)`;
                        `h_i:heap`; `{}:heap`; `st2heap p (st:(FFI)state)`] THEN
  ASM_SIMP_TAC[SPLIT3_of_SPLIT_emp3; evaluate_to_heap_def] THEN CAKE_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`state_clock (st:(FFI)state)`; `st:(FFI)state`] THEN
  REWRITE_TAC[evaluate_ck_def; evaluate_def; with_clock_self]);;

let app_of_htriple_valid = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) ns xvs env body H Q.
     ~(ns = []) ==>
     LENGTH ns = LENGTH xvs ==>
     htriple_valid p body (cf_extend_env ns xvs env) H Q ==>
     cfApp_app p (naryClosure env ns body) xvs H Q`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[NOT_CONS_NIL] THEN
  POP_ASSUM MP_TAC THEN NAMED_CASES_ON "t" ["";"n' ns'"] THEN REWRITE_TAC[NOT_CONS_NIL] THEN
  TRY DISCH_TAC THEN GEN_TAC THEN NAMED_CASES_ON "xvs" ["";"xv xvs'"] THEN
  REWRITE_TAC[LENGTH; NOT_SUC; GSYM NOT_SUC; SUC_INJ] THEN
  NAMED_CASES_ON "xvs'" ["";"xv' xvs''"] THEN
  REWRITE_TAC[LENGTH; NOT_SUC; GSYM NOT_SUC; SUC_INJ] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[naryClosure_def; naryFun_def; cfApp_app_def] THENL
   [MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] app_basic_of_htriple_valid) THEN
    MAP_EVERY EXISTS_TAC [`body:exp`; `cf_extend_env [h:mlstring] [xv:v] (env:v sem_env)`] THEN
    ASM_REWRITE_TAC[do_opapp_def] THEN CAKE_REWRITE_TAC[] THEN
    REWRITE_TAC[cf_extend_env_def; cf_extend_env_v_def];
    MATCH_MP_TAC CF2BAUX_app_basic_Fun_intro THEN
    MAP_EVERY EXISTS_TAC
      [`sem_env_v_fupd (combin_K (nsBind (h:mlstring) (xv:v) (sem_env_v (env:v sem_env)))) env`;
       `n':mlstring`; `naryFun ns' (body:exp)`] THEN
    REWRITE_TAC[do_opapp_def] THEN CAKE_REWRITE_TAC[] THEN
    REWRITE_TAC[POSTv_Val; SEP_EXISTS_THM; cond_STAR] THEN
    X_GEN_TAC `hh:heap` THEN DISCH_TAC THEN EXISTS_TAC `H:hprop` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM naryClosure_def] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[IMP_IMP]) THEN
    ASM_REWRITE_TAC[LENGTH] THEN
    QPAT_X_ASSUM "htriple_valid _ _ _ _ _" MP_TAC THEN
    REWRITE_TAC[cf_extend_env_def; cf_extend_env_v_def] THEN SIMP[]]);;

(* helper: an empty extension of an environment *)
let CF2BAUX_extend_env_nil = prove
 (`!env:V sem_env. cf_extend_env [] [] env = env`,
  REWRITE_TAC[cf_extend_env_def; cf_extend_env_v_def; sem_env_component_equality] THEN
  SIMP[]);;

(* helper: the environment of the body of a recursive closure *)
let CF2BAUX_extend_env_rec_eq = prove
 (CASE_TERM `!funs env n ps xv xs.
     cf_extend_env_rec
       (MAP (\x. match x with (f,_,_) -> f) (letrec_pull_params funs))
       (MAP (\x. match x with (f,_,_) -> naryRecclosure env (letrec_pull_params funs) f)
            (letrec_pull_params funs))
       (CONS n ps) (CONS xv xs) env =
     cf_extend_env ps xs
       (sem_env_v_fupd (combin_K (nsBind n xv (build_rec_env funs env (sem_env_v env)))) env)`,
  REWRITE_TAC[letrec_pull_params_names] THEN
  REWRITE_TAC[cf_extend_env_rec_def; cf_extend_env_v_rec_def; cf_extend_env_v_def;
              build_rec_env_zip; cf_extend_env_def] THEN
  SIMP[]);;

let app_rec_of_htriple_valid_aux = prove
 (CASE_TERM `!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) f body params
    xvs funs naryfuns env H Q fvs.
     ~(params = []) ==>
     LENGTH params = LENGTH xvs ==>
     naryfuns = letrec_pull_params funs ==>
     ALL_DISTINCT (MAP (\x. match x with (f,_,_) -> f) naryfuns) ==>
     find_recfun f naryfuns = SOME (params,body) ==>
     htriple_valid p body
       (cf_extend_env_rec (MAP (\x. match x with (f,_,_) -> f) naryfuns) fvs params xvs env)
       H Q ==>
     fvs = MAP (\x. match x with (f,_,_) -> naryRecclosure env naryfuns f) naryfuns ==>
     cfApp_app p (naryRecclosure env naryfuns f) xvs H Q`,
  REPEAT GEN_TAC THEN NAMED_CASES_ON "params" ["";"n params'"] THEN
   REWRITE_TAC[NOT_CONS_NIL] THEN NAMED_CASES_ON "xvs" ["";"xv xvs'"] THEN
   REWRITE_TAC[LENGTH; NOT_SUC; GSYM NOT_SUC; SUC_INJ] THEN
   REPEAT DISCH_TAC THEN
   REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
   RULE_ASSUM_TAC(REWRITE_RULE[CF2BAUX_extend_env_rec_eq]) THEN
   FIRST_ASSUM(ASSUME_TAC o MATCH_MP do_opapp_naryRecclosure) THEN
   RULE_ASSUM_TAC(REWRITE_RULE[letrec_pull_params_names]) THEN
   NAMED_CASES_ON "params'" ["";"n' params''"] THEN
   NAMED_CASES_ON "xvs'" ["";"xv' xvs''"] THEN
   RULE_ASSUM_TAC(REWRITE_RULE[LENGTH; NOT_SUC; GSYM NOT_SUC; SUC_INJ]) THEN
   TRY(FIRST_ASSUM CONTR_TAC) THEN REWRITE_TAC[cfApp_app_def] THENL
   [MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] app_basic_of_htriple_valid) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[CF2BAUX_extend_env_nil; naryFun_def]) THEN
    ASM_MESON_TAC[];
    MATCH_MP_TAC CF2BAUX_app_basic_Fun_intro THEN
    MAP_EVERY EXISTS_TAC
     [`sem_env_v_fupd (combin_K (nsBind (n:mlstring) (xv:v)
         (build_rec_env funs env (sem_env_v (env:v sem_env))))) env`;
      `n':mlstring`; `naryFun params'' (body:exp)`] THEN
    ASM_REWRITE_TAC[naryFun_def] THEN
    REWRITE_TAC[POSTv_Val; SEP_EXISTS_THM; cond_STAR] THEN
    X_GEN_TAC `hh:heap` THEN DISCH_TAC THEN EXISTS_TAC `H:hprop` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM naryClosure_def] THEN
    MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] app_of_htriple_valid) THEN
    ASM_REWRITE_TAC[NOT_CONS_NIL; LENGTH]]);;

let app_rec_of_htriple_valid = prove
 (CASE_TERM `!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) f params body
    funs xvs env H Q.
     ~(params = []) ==>
     LENGTH params = LENGTH xvs ==>
     ALL_DISTINCT (MAP (\x. match x with (f,_,_) -> f) funs) ==>
     find_recfun f (letrec_pull_params funs) = SOME (params,body) ==>
     htriple_valid p body
       (cf_extend_env_rec
          (MAP (\x. match x with (f,_,_) -> f) funs)
          (MAP (\x. match x with (f,_,_) -> naryRecclosure env (letrec_pull_params funs) f)
               funs)
          params xvs env)
       H Q ==>
     cfApp_app p (naryRecclosure env (letrec_pull_params funs) f) xvs H Q`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] app_rec_of_htriple_valid_aux) THEN
  MAP_EVERY EXISTS_TAC [`body:exp`; `params:mlstring list`; `funs:(mlstring#mlstring#exp)list`;
    CASE_TERM `MAP (\x. match x with (f,_,_) -> naryRecclosure env (letrec_pull_params funs) f)
                   (letrec_pull_params (funs:(mlstring#mlstring#exp)list))`] THEN
  ASM_REWRITE_TAC[letrec_pull_params_names]);;

(* ------------------------------------------------------------------------- *)
(* Lemmas used in the soundness proof of FFI                                 *)
(* ------------------------------------------------------------------------- *)

let SPLIT_SING_2 = prove
 (`!(s:A->bool) x y. SPLIT s (x,{y}) <=> s = y INSERT x /\ ~(y IN x)`,
  REWRITE_TAC[SPLIT_def] THEN SET_TAC[]);;

let SUBSET_IN = prove
 (`!(s:A->bool) t x. s SUBSET t /\ x IN s ==> x IN t`,
  SET_TAC[]);;

(* helper: the FFI parts of ffi2heap *)
let CF2BAUX_FFI_part_IN_ffi2heap = prove
 (`!proj parts (st:(FFI)ffi_state) s u ns ts.
     cf_FFI_part s u ns ts IN ffi2heap (proj,parts) st <=>
     parts_ok st (proj,parts) /\ MEM (ns,u) parts /\ ~(ns = []) /\
     ts = FILTER (ffi_has_index_in ns) (ffi_state_io_events st) /\
     !n. MEM n ns ==> FLOOKUP (proj (ffi_state_ffi_state st)) n = SOME s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ffi2heap_def] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[IN_INSERT; IN_ELIM_THM; IN_SING; injectivity "heap_part";
                  distinctness "heap_part"] THEN
  MESON_TAC[]);;

(* helper: a member of a SPLIT of st2heap that is not a store cell is in   *)
(* ffi2heap                                                                  *)
let CF2BAUX_SPLIT_st2heap_ffi = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) (st:(FFI)state) u v x.
     SPLIT (st2heap p st) (u,v) /\ (x IN u \/ x IN v) /\ ~(x IN store2heap (state_refs st))
     ==> x IN ffi2heap p (state_ffi st)`,
  REWRITE_TAC[SPLIT_def; st2heap_def] THEN SET_TAC[]);;

let SPLIT_FFI_SET_IMP_DISJOINT = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) (st:(FFI)state)
    c s u ns ts.
     SPLIT (st2heap p st) (c,{cf_FFI_part s u ns ts}) ==>
     !s1 ts1. ~(cf_FFI_part s1 u ns ts1 IN c)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)`;
                 `st:(FFI)state`; `c:heap`; `{cf_FFI_part s u ns ts}`]
                CF2BAUX_SPLIT_st2heap_ffi) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MP_TAC(SPEC `cf_FFI_part s u ns ts` th) THEN
                       MP_TAC(SPEC `cf_FFI_part s1 u ns ts1` th)) THEN
  ASM_REWRITE_TAC[IN_SING; cf_FFI_part_NOT_IN_store2heap] THEN
  PAIR_CASES_ON `p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)` THEN
  REWRITE_TAC[CF2BAUX_FFI_part_IN_ffi2heap] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `s1:ffi = s` SUBST_ALL_TAC THENL
   [MP_TAC(ISPEC `ns:mlstring list` list_CASES) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_MESON_TAC[MEM; option_INJ];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SPLIT_def]) THEN ASM SET_TAC[]);;

let SPLIT_IMP_Mem_NOT_IN = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) (st:(FFI)state) y xs c.
     SPLIT (st2heap p st) ({cf_Mem y xs},c) ==>
     !ys. ~(cf_Mem y ys IN c)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `cf_Mem y xs IN store2heap (state_refs (st:(FFI)state)) /\
                cf_Mem y ys IN store2heap (state_refs st)` MP_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[SPLIT_def; st2heap_def]) THEN
    MP_TAC(ISPECL [`y:num`; `xs:v store_v`; `p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)`;
                   `state_ffi (st:(FFI)state)`] (GEN_ALL Mem_NOT_IN_ffi2heap)) THEN
    MP_TAC(ISPECL [`y:num`; `ys:v store_v`; `p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)`;
                   `state_ffi (st:(FFI)state)`] (GEN_ALL Mem_NOT_IN_ffi2heap)) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> MP_TAC(MATCH_MP store2heap_IN_unique_key (CONJUNCT1 th)) THEN
                       MP_TAC(CONJUNCT2 th)) THEN
  REPEAT STRIP_TAC THEN RES_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SPLIT_def]) THEN ASM SET_TAC[]);;

let cf_FLOOKUP_FUPDATE_LIST = prove
 (`!ns (f:(A,B)fmap) (s:B) m.
     FLOOKUP (f |++ MAP (\n. (n,s)) ns) m =
     if MEM m ns then SOME s else FLOOKUP f m`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[MAP; FUPDATE_LIST_THM; MEM; FLOOKUP_UPDATE] THEN
  REPEAT GEN_TAC THEN ASM_CASES_TAC `MEM (m:A) t` THEN ASM_REWRITE_TAC[] THEN
  MESON_TAC[]);;

let cf_ALL_DISTINCT_FLAT_MEM_IMP = prove
 (`!p2 ns ns' (m:A).
     ALL_DISTINCT (FLAT p2) /\ MEM ns' p2 /\ MEM ns p2 /\ MEM m ns' /\ MEM m ns ==>
     ns = ns'`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[FLAT; MEM; ALL_DISTINCT_APPEND] THEN
  ASM_MESON_TAC[MEM_FLAT]);;

let ALL_DISTINCT_FLAT_FST_IMP = prove
 (`!p2 (ns:A list) (u:B) u'.
     ALL_DISTINCT (FLAT (MAP FST p2)) /\ MEM (ns,u') p2 /\ MEM (ns,u) p2 /\ ~(ns = []) ==>
     u = u'`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MAP; FLAT; MEM; ALL_DISTINCT_APPEND] THEN
  PAIR_CASES_ON `h:A list#B` THEN REWRITE_TAC[FST; PAIR_EQ] THEN
  REPEAT GEN_TAC THEN QCASES_ON "ns" THEN REWRITE_TAC[NOT_CONS_NIL] THEN
  STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  ASM_MESON_TAC[MEM; MEM_FLAT; MEM_MAP; FST]);;

(* ------------------------------------------------------------------------- *)
(* Definition of the [cf] functions, that generates the characteristic      *)
(* formula of a cakeml expression                                            *)
(* ------------------------------------------------------------------------- *)

let app_ref_def = cake_def
  `app_ref (x:v) (H:hprop) (Q:res->hprop) <=>
     !r. H STAR r ~~> x ==>> Q (cf_Val r)`;;

let app_assign_def = cake_def
  `app_assign r (x:v) (H:hprop) (Q:res->hprop) <=>
     ?x' HF. (H ==>> HF STAR r ~~> x') /\
             (HF STAR r ~~> x ==>> Q (cf_Val (Conv NONE [])))`;;

let app_deref_def = cake_def
  `app_deref r (H:hprop) (Q:res->hprop) <=>
     ?x HF. (H ==>> HF STAR r ~~> x) /\
            (H ==>> Q (cf_Val x))`;;

let app_aalloc_def = cake_def
  `app_aalloc (n:int) (v:v) (H:hprop) (Q:res->hprop) <=>
     !a. n >= &0 /\
         (H STAR cf_ARRAY a (REPLICATE (num_of_int n) v) ==>> Q (cf_Val a))`;;

let app_asub_def = cake_def
  `app_asub a (i:int) (H:hprop) (Q:res->hprop) <=>
     ?vs HF. &0 <= i /\ num_of_int i < LENGTH vs /\
             (H ==>> HF STAR cf_ARRAY a vs) /\
             (H ==>> Q (cf_Val (EL (num_of_int i) vs)))`;;

let app_alength_def = cake_def
  `app_alength a (H:hprop) (Q:res->hprop) <=>
     ?vs HF. (H ==>> HF STAR cf_ARRAY a vs) /\
             (H ==>> Q (cf_Val (Litv (IntLit (&(LENGTH vs))))))`;;

let app_aupdate_def = cake_def
  `app_aupdate a (i:int) (v:v) (H:hprop) (Q:res->hprop) <=>
     ?vs HF. &0 <= i /\ num_of_int i < LENGTH vs /\
             (H ==>> HF STAR cf_ARRAY a vs) /\
             (HF STAR cf_ARRAY a (LUPDATE v (num_of_int i) vs) ==>>
              Q (cf_Val (Conv NONE [])))`;;

let app_aw8alloc_def = cake_def
  `app_aw8alloc (n:int) (w:byte) (H:hprop) (Q:res->hprop) <=>
     !a. n >= &0 /\
         (H STAR cf_W8ARRAY a (REPLICATE (num_of_int n) w) ==>> Q (cf_Val a))`;;

let app_aw8sub_def = cake_def
  `app_aw8sub a (i:int) (H:hprop) (Q:res->hprop) <=>
     ?ws HF. &0 <= i /\ num_of_int i < LENGTH ws /\
             (H ==>> HF STAR cf_W8ARRAY a ws) /\
             (H ==>> Q (cf_Val (Litv (Word8 (EL (num_of_int i) ws)))))`;;

let app_aw8length_def = cake_def
  `app_aw8length a (H:hprop) (Q:res->hprop) <=>
     ?ws HF. (H ==>> HF STAR cf_W8ARRAY a ws) /\
             (H ==>> Q (cf_Val (Litv (IntLit (&(LENGTH ws))))))`;;

let app_aw8update_def = cake_def
  `app_aw8update a (i:int) (w:byte) (H:hprop) (Q:res->hprop) <=>
     ?ws HF. &0 <= i /\ num_of_int i < LENGTH ws /\
             (H ==>> HF STAR cf_W8ARRAY a ws) /\
             (HF STAR cf_W8ARRAY a (LUPDATE w (num_of_int i) ws) ==>>
              Q (cf_Val (Conv NONE [])))`;;

let app_copyaw8aw8_def = cake_def
  `app_copyaw8aw8 s (so:int) (l:int) d (do':int) (H:hprop) (Q:res->hprop) <=>
     ?ws wd HF.
       &0 <= do' /\ &0 <= so /\ &0 <= l /\
       num_of_int do' + num_of_int l <= LENGTH wd /\
       num_of_int so + num_of_int l <= LENGTH ws /\
       (H ==>> HF STAR cf_W8ARRAY s ws STAR cf_W8ARRAY d wd) /\
       (HF STAR cf_W8ARRAY s ws STAR
          cf_W8ARRAY d (APPEND (APPEND (TAKE (num_of_int do') wd)
                                       (TAKE (num_of_int l) (DROP (num_of_int so) ws)))
                               (DROP (num_of_int do' + num_of_int l) wd))
        ==>> Q (cf_Val (Conv NONE [])))`;;

let app_copystraw8_def = cake_def
  `app_copystraw8 s (so:int) (l:int) d (do':int) (H:hprop) (Q:res->hprop) <=>
     ?wd HF.
       &0 <= do' /\ &0 <= so /\ &0 <= l /\
       num_of_int do' + num_of_int l <= LENGTH wd /\
       num_of_int so + num_of_int l <= strlen s /\
       (H ==>> HF STAR cf_W8ARRAY d wd) /\
       (HF STAR cf_W8ARRAY d
          (APPEND (APPEND (TAKE (num_of_int do') wd)
                          (MAP (word o ORD)
                               (TAKE (num_of_int l) (DROP (num_of_int so) (explode s)))))
                  (DROP (num_of_int do' + num_of_int l) wd))
        ==>> Q (cf_Val (Conv NONE [])))`;;

let app_copyaw8str_def = cake_def
  `app_copyaw8str s (so:int) (l:int) (H:hprop) (Q:res->hprop) <=>
     ?ws HF.
       &0 <= so /\ &0 <= l /\
       num_of_int so + num_of_int l <= LENGTH ws /\
       (H ==>> HF STAR cf_W8ARRAY s ws) /\
       (HF STAR cf_W8ARRAY s ws
        ==>> Q (cf_Val (Litv (StrLit (implode (MAP (CHR o val)
                 (TAKE (num_of_int l) (DROP (num_of_int so) ws))))))))`;;

let app_xoraw8str_def = cake_def
  `app_xoraw8str s d (H:hprop) (Q:res->hprop) <=>
     ?wd HF.
       strlen s <= LENGTH wd /\
       (H ==>> HF STAR cf_W8ARRAY d wd) /\
       (HF STAR cf_W8ARRAY d (THE (xor_bytes (MAP (word o ORD) (explode s)) wd))
        ==>> Q (cf_Val (Conv NONE [])))`;;

let app_wordFromInt_W8_def = cake_def
  `app_wordFromInt_W8 (i:int) (H:hprop) (Q:res->hprop) <=>
     H ==>> Q (cf_Val (Litv (Word8 (iword i))))`;;

let app_wordFromInt_W64_def = cake_def
  `app_wordFromInt_W64 (i:int) (H:hprop) (Q:res->hprop) <=>
     H ==>> Q (cf_Val (Litv (Word64 (iword i))))`;;

let app_wordToInt_def = cake_def
  `app_wordToInt (w:N word) (H:hprop) (Q:res->hprop) <=>
     H ==>> Q (cf_Val (Litv (IntLit (&(val w)))))`;;

let app_arith_def = cake_def
  `app_arith arith (i1:int) i2 (H:hprop) (Q:res->hprop) <=>
     (if arith = Div \/ arith = Mod then ~(i2 = &0) else T) /\
     MEM arith [Add; Sub; Mul; Div; Mod] /\
     H ==>> Q (cf_Val (Litv (IntLit (match arith with
                                       Add -> i1 + i2
                                     | Sub -> i1 - i2
                                     | Mul -> i1 * i2
                                     | Div -> int_div i1 i2
                                     | Mod -> integer_int_mod i1 i2
                                     | _ -> &0)))) /\
     SEP_IMPPOSTv_inv Q POST_F`;;

let app_int_cmp_def = cake_def
  `app_int_cmp cmp (i1:int) i2 (H:hprop) (Q:res->hprop) <=>
     H ==>> Q (cf_Val (Boolv (int_cmp cmp i1 i2)))`;;

let app_equality_def = cake_def
  `app_equality (v1:v) v2 (H:hprop) (Q:res->hprop) <=>
     no_closures v1 /\ no_closures v2 /\
     types_match v1 v2 /\
     H ==>> Q (cf_Val (Boolv (v1 = v2)))`;;

let cf_lit_def = cake_def
  `cf_lit l = \env:v sem_env. cf_local (\(H:hprop) (Q:res->hprop).
     H ==>> Q (cf_Val (Litv l)))`;;

let cf_con_def = cake_def
  `cf_con cn args = \env:v sem_env. cf_local (\(H:hprop) (Q:res->hprop).
     ?argsv cv.
       do_con_check (sem_env_c env) cn (LENGTH args) /\
       build_conv (sem_env_c env) cn argsv = SOME cv /\
       exp2v_list env args = SOME argsv /\
       H ==>> Q (cf_Val cv))`;;

let cf_var_def = cake_def
  `cf_var name = \env:v sem_env. cf_local (\(H:hprop) (Q:res->hprop).
     ?v. nsLookup (sem_env_v env) name = SOME v /\
         H ==>> Q (cf_Val v))`;;

let cf_let_def = cake_def
  `cf_let n (F1:v sem_env->hprop->(res->hprop)->bool) F2 =
     \env:v sem_env. cf_local (\(H:hprop) (Q:res->hprop).
       ?Q'. (F1 env H Q' /\ SEP_IMPPOSTv_inv Q' Q) /\
            (!xv. F2 (sem_env_v_fupd (combin_K (nsOptBind n xv (sem_env_v env))) env)
                     (Q' (cf_Val xv)) Q))`;;

let cf_arith_def = cake_def
  `cf_arith arith x1 x2 = \env:v sem_env. cf_local (\(H:hprop) (Q:res->hprop).
     ?i1 i2.
       exp2v env x1 = SOME (Litv (IntLit i1)) /\
       exp2v env x2 = SOME (Litv (IntLit i2)) /\
       app_arith arith i1 i2 H Q)`;;

let cf_int_cmp_def = cake_def
  `cf_int_cmp cmp x1 x2 = \env:v sem_env. cf_local (\(H:hprop) (Q:res->hprop).
     ?i1 i2.
       exp2v env x1 = SOME (Litv (IntLit i1)) /\
       exp2v env x2 = SOME (Litv (IntLit i2)) /\
       app_int_cmp cmp i1 i2 H Q)`;;

let cf_equality_def = cake_def
  `cf_equality x1 x2 = \env:v sem_env. cf_local (\(H:hprop) (Q:res->hprop).
     ?v1 v2.
       exp2v env x1 = SOME v1 /\
       exp2v env x2 = SOME v2 /\
       app_equality v1 v2 H Q)`;;

let cf_app_def = cake_def
  `cf_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) f args =
     \env:v sem_env. cf_local (\(H:hprop) (Q:res->hprop).
       ?fv argsv.
         exp2v env f = SOME fv /\
         exp2v_list env args = SOME argsv /\
         cfApp_app p fv argsv H Q)`;;

let cf_fun_def = cake_def
  `cf_fun (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) f ns
          (F1:v sem_env->hprop->(res->hprop)->bool) F2 =
     \env:v sem_env. cf_local (\(H:hprop) (Q:res->hprop).
       !fv. cf_curried p (LENGTH ns) fv /\
            (!xvs H' Q'.
               LENGTH xvs = LENGTH ns ==>
               F1 (cf_extend_env ns xvs env) H' Q' ==>
               cfApp_app p fv xvs H' Q')
            ==> F2 (sem_env_v_fupd (combin_K (nsBind f fv (sem_env_v env))) env) H Q)`;;

let fun_rec_aux_def = cake_def
  `(fun_rec_aux (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) fs fvs
                [] [] ([]:(v sem_env->hprop->(res->hprop)->bool)list)
                (F2:v sem_env->hprop->(res->hprop)->bool) env H Q <=>
      F2 (cf_extend_env_rec fs fvs [] [] env) H Q) /\
   (fun_rec_aux p fs fvs (CONS ns ns_acc) (CONS fv fv_acc) (CONS Fbody Fs) F2 env H Q <=>
      (cf_curried p (LENGTH ns) fv /\
       (!xvs H' Q'.
          LENGTH xvs = LENGTH ns ==>
          Fbody (cf_extend_env_rec fs fvs ns xvs env) H' Q' ==>
          cfApp_app p fv xvs H' Q')
       ==> fun_rec_aux p fs fvs ns_acc fv_acc Fs F2 env H Q)) /\
   (fun_rec_aux _ _ _ _ _ _ _ _ _ _ <=> F)`;;

let cf_fun_rec_def = cake_def
  `cf_fun_rec (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
              (fs_Fs:((mlstring#mlstring list#exp)#
                      (v sem_env->hprop->(res->hprop)->bool))list) F2 =
     \env:v sem_env. cf_local (\(H:hprop) (Q:res->hprop).
       let fs = MAP (\x. match x with (f,_) -> f) fs_Fs in
       let Fs = MAP (\x. match x with (_,HF) -> HF) fs_Fs in
       let f_names = MAP (\x. match x with (f,_,_) -> f) fs in
       let f_args = MAP (\x. match x with (_,ns,_) -> ns) fs in
       !(fvs:v list).
         LENGTH fvs = LENGTH fs ==>
         ALL_DISTINCT f_names /\
         fun_rec_aux p f_names fvs f_args fvs Fs F2 env H Q)`;;

let cf_ref_def = cake_def
  `cf_ref x = \env:v sem_env. cf_local (\(H:hprop) (Q:res->hprop).
     ?xv. exp2v env x = SOME xv /\ app_ref xv H Q)`;;

let cf_assign_def = cake_def
  `cf_assign r x = \env:v sem_env. cf_local (\(H:hprop) (Q:res->hprop).
     ?rv xv.
       exp2v env r = SOME rv /\
       exp2v env x = SOME xv /\
       app_assign rv xv H Q)`;;

let cf_deref_def = cake_def
  `cf_deref r = \env:v sem_env. cf_local (\(H:hprop) (Q:res->hprop).
     ?rv. exp2v env r = SOME rv /\ app_deref rv H Q)`;;

let cf_aalloc_def = cake_def
  `cf_aalloc xn xv = \env:v sem_env. cf_local (\(H:hprop) (Q:res->hprop).
     ?n v.
       exp2v env xn = SOME (Litv (IntLit n)) /\
       exp2v env xv = SOME v /\
       app_aalloc n v H Q)`;;

let cf_aalloc_empty_def = cake_def
  `cf_aalloc_empty xu = \env:v sem_env. cf_local (\(H:hprop) (Q:res->hprop).
     exp2v env xu = SOME (Conv NONE []) /\
     app_aalloc (&0) (Litv (IntLit (&0))) H Q)`;;

let cf_asub_def = cake_def
  `cf_asub xa xi = \env:v sem_env. cf_local (\(H:hprop) (Q:res->hprop).
     ?a i.
       exp2v env xa = SOME a /\
       exp2v env xi = SOME (Litv (IntLit i)) /\
       app_asub a i H Q)`;;

let cf_alength_def = cake_def
  `cf_alength xa = \env:v sem_env. cf_local (\(H:hprop) (Q:res->hprop).
     ?a. exp2v env xa = SOME a /\ app_alength a H Q)`;;

let cf_aupdate_def = cake_def
  `cf_aupdate xa xi xv = \env:v sem_env. cf_local (\(H:hprop) (Q:res->hprop).
     ?a i v.
       exp2v env xa = SOME a /\
       exp2v env xi = SOME (Litv (IntLit i)) /\
       exp2v env xv = SOME v /\
       app_aupdate a i v H Q)`;;

let cf_aw8alloc_def = cake_def
  `cf_aw8alloc xn xw = \env:v sem_env. cf_local (\(H:hprop) (Q:res->hprop).
     ?n w.
       exp2v env xn = SOME (Litv (IntLit n)) /\
       exp2v env xw = SOME (Litv (Word8 w)) /\
       app_aw8alloc n w H Q)`;;

let cf_aw8sub_def = cake_def
  `cf_aw8sub xa xi = \env:v sem_env. cf_local (\(H:hprop) (Q:res->hprop).
     ?a i.
       exp2v env xa = SOME a /\
       exp2v env xi = SOME (Litv (IntLit i)) /\
       app_aw8sub a i H Q)`;;

let cf_aw8length_def = cake_def
  `cf_aw8length xa = \env:v sem_env. cf_local (\(H:hprop) (Q:res->hprop).
     ?a. exp2v env xa = SOME a /\ app_aw8length a H Q)`;;

let cf_aw8update_def = cake_def
  `cf_aw8update xa xi xw = \env:v sem_env. cf_local (\(H:hprop) (Q:res->hprop).
     ?a i w.
       exp2v env xa = SOME a /\
       exp2v env xi = SOME (Litv (IntLit i)) /\
       exp2v env xw = SOME (Litv (Word8 w)) /\
       app_aw8update a i w H Q)`;;

let cf_copyaw8aw8_def = cake_def
  `cf_copyaw8aw8 xs xso xl xd xdo = \env:v sem_env. cf_local (\(H:hprop) (Q:res->hprop).
     ?s so l d do'.
       exp2v env xs = SOME s /\
       exp2v env xd = SOME d /\
       exp2v env xl = SOME (Litv (IntLit l)) /\
       exp2v env xso = SOME (Litv (IntLit so)) /\
       exp2v env xdo = SOME (Litv (IntLit do')) /\
       app_copyaw8aw8 s so l d do' H Q)`;;

let cf_copystraw8_def = cake_def
  `cf_copystraw8 xs xso xl xd xdo = \env:v sem_env. cf_local (\(H:hprop) (Q:res->hprop).
     ?s so l d do'.
       exp2v env xs = SOME (Litv (StrLit s)) /\
       exp2v env xd = SOME d /\
       exp2v env xl = SOME (Litv (IntLit l)) /\
       exp2v env xso = SOME (Litv (IntLit so)) /\
       exp2v env xdo = SOME (Litv (IntLit do')) /\
       app_copystraw8 s so l d do' H Q)`;;

let cf_copyaw8str_def = cake_def
  `cf_copyaw8str xs xso xl = \env:v sem_env. cf_local (\(H:hprop) (Q:res->hprop).
     ?s so l.
       exp2v env xs = SOME s /\
       exp2v env xso = SOME (Litv (IntLit so)) /\
       exp2v env xl = SOME (Litv (IntLit l)) /\
       app_copyaw8str s so l H Q)`;;

let cf_xoraw8str_def = cake_def
  `cf_xoraw8str xs xd = \env:v sem_env. cf_local (\(H:hprop) (Q:res->hprop).
     ?s d.
       exp2v env xs = SOME (Litv (StrLit s)) /\
       exp2v env xd = SOME d /\
       app_xoraw8str s d H Q)`;;

let cf_wordFromInt_W8_def = cake_def
  `cf_wordFromInt_W8 xi = \env:v sem_env. cf_local (\(H:hprop) (Q:res->hprop).
     ?i. exp2v env xi = SOME (Litv (IntLit i)) /\ app_wordFromInt_W8 i H Q)`;;

let cf_wordFromInt_W64_def = cake_def
  `cf_wordFromInt_W64 xi = \env:v sem_env. cf_local (\(H:hprop) (Q:res->hprop).
     ?i. exp2v env xi = SOME (Litv (IntLit i)) /\ app_wordFromInt_W64 i H Q)`;;

let cf_wordToInt_W8_def = cake_def
  `cf_wordToInt_W8 xw = \env:v sem_env. cf_local (\(H:hprop) (Q:res->hprop).
     ?w. exp2v env xw = SOME (Litv (Word8 w)) /\ app_wordToInt w H Q)`;;

let cf_wordToInt_W64_def = cake_def
  `cf_wordToInt_W64 xw = \env:v sem_env. cf_local (\(H:hprop) (Q:res->hprop).
     ?w. exp2v env xw = SOME (Litv (Word64 w)) /\ app_wordToInt w H Q)`;;

let app_fptoword_def = cake_def
  `app_fptoword fp (H:hprop) (Q:res->hprop) <=>
     H ==>> Q (cf_Val (Litv (Word64 fp)))`;;

let cf_fptoword_def = cake_def
  `cf_fptoword xd = \env:v sem_env. cf_local (\(H:hprop) (Q:res->hprop).
     ?fp. exp2v env xd = SOME (Litv (Float64 fp)) /\ app_fptoword fp H Q)`;;

let app_fpfromword_def = cake_def
  `app_fpfromword w (H:hprop) (Q:res->hprop) <=>
     H ==>> Q (cf_Val (Litv (Float64 w)))`;;

let cf_fpfromword_def = cake_def
  `cf_fpfromword xw = \env:v sem_env. cf_local (\(H:hprop) (Q:res->hprop).
     ?w. exp2v env xw = SOME (Litv (Word64 w)) /\ app_fpfromword w H Q)`;;

let app_ffi_def = cake_def
  `app_ffi ffi_index c a (H:hprop) (Q:res->hprop) <=>
     ?conf ws frame s u ns events.
       MEM ffi_index ns /\
       c = Litv (StrLit (implode (MAP (CHR o val) conf))) /\
       (H ==>> frame STAR cf_W8ARRAY a ws STAR set_sep_one (cf_FFI_part s u ns events) STAR
               set_sep_cond (~MEM (implode "") ns)) /\
       (match u ffi_index conf ws s with
          SOME (FFIreturn vs s') ->
            (frame STAR cf_W8ARRAY a vs STAR
             set_sep_one (cf_FFI_part s' u ns
               (APPEND events [IO_event (ExtCall ffi_index) conf (ZIP ws vs)])) STAR
             set_sep_cond (~MEM (implode "") ns)) ==>> Q (cf_Val (Conv NONE []))
        | SOME FFIdiverge ->
            (frame STAR cf_W8ARRAY a ws STAR set_sep_one (cf_FFI_part s u ns events) STAR
             set_sep_cond (~MEM (implode "") ns)) ==>> Q (cf_FFIDiv ffi_index conf ws)
        | NONE -> F)`;;

let cf_ffi_def = cake_def
  `cf_ffi ffi_index c r = \env:v sem_env. cf_local (\(H:hprop) (Q:res->hprop).
     ?conf rv.
       exp2v env r = SOME rv /\
       exp2v env c = SOME conf /\
       app_ffi ffi_index conf rv H Q)`;;

let cf_log_def = cake_def
  `cf_log lop e1 (cf2:v sem_env->hprop->(res->hprop)->bool) =
     \env:v sem_env. cf_local (\(H:hprop) (Q:res->hprop).
       ?v b.
         exp2v env e1 = SOME v /\
         ml_BOOL b v /\
         (match (lop,b) with
            (Andalso,T) -> cf2 env H Q
          | (Orelse,F) -> cf2 env H Q
          | (Orelse,T) -> (H ==>> Q (cf_Val v))
          | (Andalso,F) -> (H ==>> Q (cf_Val v))))`;;

let cf_if_def = cake_def
  `cf_if cond (cf1:v sem_env->hprop->(res->hprop)->bool) cf2 =
     \env:v sem_env. cf_local (\(H:hprop) (Q:res->hprop).
       ?condv b.
         exp2v env cond = SOME condv /\
         ml_BOOL b condv /\
         (b = T ==> cf1 env H Q) /\
         (b = F ==> cf2 env H Q))`;;

let cf_match_def = cake_def
  `cf_match e rows = \env:v sem_env. cf_local (\(H:hprop) (Q:res->hprop).
     ?v. exp2v env e = SOME v /\ cf_cases v bind_exn_v rows env H Q)`;;

let cf_raise_def = cake_def
  `cf_raise e = \env:v sem_env. cf_local (\(H:hprop) (Q:res->hprop).
     ?v. exp2v env e = SOME v /\ H ==>> Q (cf_Exn v))`;;

let cf_handle_def = cake_def
  `cf_handle (Fe:v sem_env->hprop->(res->hprop)->bool) rows =
     \env:v sem_env. cf_local (\(H:hprop) (Q:res->hprop).
       ?Q'. (Fe env H Q' /\ SEP_IMPPOSTe_inv Q' Q) /\
            (!ev. cf_cases ev ev rows env (Q' (cf_Exn ev)) Q))`;;

(* helpers: the termination conditions of cf_cf *)

let CF2BAUX_Let_Fun_body_size = prove
 (`!opt e1 e2 body.
     is_bound_Fun opt e1 /\ Fun_body e1 = SOME body ==>
     exp_size body < exp_size (Let opt e1 e2)`,
  REPEAT STRIP_TAC THEN IMP_RES_TAC cf_Fun_body_exp_size THEN
  REWRITE_TAC[type_size_def "exp"] THEN ASM_ARITH_TAC);;

let CF2BAUX_letrec_pull_params_size = prove
 (`!funs e x.
     MEM x (letrec_pull_params funs) ==> exp_size (SND (SND x)) < exp_size (Letrec funs e)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[letrec_pull_params_def; MEM] THEN
  PAIR_CASES_ON `h:mlstring#mlstring#exp` THEN
  REWRITE_TAC[letrec_pull_params_def; MEM] THEN REPEAT STRIP_TAC THENL
   [ALL_TAC;
    FIRST_X_ASSUM(MP_TAC o SPECL [`e:exp`; `x:mlstring#mlstring list#exp`]) THEN
    ASM_REWRITE_TAC[type_size_def "exp"] THEN ARITH_TAC] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN QCASES_ON "Fun_body h2" THEN
  CAKE_REWRITE_TAC[] THEN REWRITE_TAC[type_size_def "exp"] THENL
   [ARITH_TAC;
    FIRST_ASSUM(MP_TAC o MATCH_MP cf_Fun_body_exp_size) THEN ARITH_TAC]);;

let CF2BAUX_branches_size = prove
 (`!branches (y:pat#exp). MEM y branches ==>
     exp_size (SND y) < list_size (pair_size ast_pat_size exp_size) branches`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM; list_size_def] THEN
  GEN_TAC THEN STRIP_TAC THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN PAIR_CASES_ON `h:pat#exp` THEN
    REWRITE_TAC[pair_size_def; SND] THEN ARITH_TAC;
    RES_TAC THEN ASM_ARITH_TAC]);;

let CF2BAUX_Mat_size = prove
 (`!branches e y. MEM y branches ==>
     exp_size (SND y) < exp_size (Mat e branches) /\
     exp_size (SND y) < exp_size (Handle e branches)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP CF2BAUX_branches_size) THEN
  REWRITE_TAC[type_size_def "exp"] THEN REWRITE_TAC(size_aux_eqs "exp") THEN ARITH_TAC);;

(* HOL4: cf_def *)
let cf_cf_def = cake_def_wf
  `MEASURE (\x:((FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))#exp.
              exp_size (SND x))`
  (REWRITE_TAC[MEASURE] THEN CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[SND] THEN
   REPEAT STRIP_TAC THEN
   FIRST [MATCH_MP_TAC CF2BAUX_letrec_pull_params_size THEN ASM_REWRITE_TAC[];
          MATCH_MP_TAC CF2BAUX_Let_Fun_body_size THEN ASM_MESON_TAC[];
          FIRST_ASSUM(MP_TAC o MATCH_MP CF2BAUX_Mat_size) THEN SIMP_TAC[];
          TERM_TAC])
  `(cf_cf (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) (Lit l) = cf_lit l) /\
   (cf_cf p (Con cn args) = cf_con cn args) /\
   (cf_cf p (Var name) = cf_var name) /\
   (cf_cf p (Let opt e1 e2) =
      if is_bound_Fun opt e1 then
        (match Fun_body e1 with
           SOME body ->
             cf_fun p (THE opt) (Fun_params e1) (cf_cf p body) (cf_cf p e2)
         | NONE -> cf_bottom)
      else cf_let opt (cf_cf p e1) (cf_cf p e2)) /\
   (cf_cf p (Letrec funs e) =
      cf_fun_rec p (MAP (\fx. (fx, cf_cf p (SND (SND fx)))) (letrec_pull_params funs))
        (cf_cf p e)) /\
   (cf_cf p (App op args) =
      match op with
        Arith arith IntT ->
          (match args with [x1; x2] -> cf_arith arith x1 x2 | _ -> cf_bottom)
      | Test (Compare cmp) IntT ->
          (match args with [x1; x2] -> cf_int_cmp cmp x1 x2 | _ -> cf_bottom)
      | Equality ->
          (match args with [x1; x2] -> cf_equality x1 x2 | _ -> cf_bottom)
      | Opapp ->
          (match dest_opapp (App op args) with
             SOME (f,xs) -> cf_app p f xs
           | NONE -> cf_bottom)
      | Opref -> (match args with [x] -> cf_ref x | _ -> cf_bottom)
      | Opassign -> (match args with [r; x] -> cf_assign r x | _ -> cf_bottom)
      | Opderef -> (match args with [r] -> cf_deref r | _ -> cf_bottom)
      | Aalloc -> (match args with [n; v] -> cf_aalloc n v | _ -> cf_bottom)
      | AallocEmpty -> (match args with [u] -> cf_aalloc_empty u | _ -> cf_bottom)
      | Asub -> (match args with [xl; n] -> cf_asub xl n | _ -> cf_bottom)
      | Asub_unsafe -> (match args with [xl; n] -> cf_asub xl n | _ -> cf_bottom)
      | Alength -> (match args with [xl] -> cf_alength xl | _ -> cf_bottom)
      | Aupdate -> (match args with [xl; n; v] -> cf_aupdate xl n v | _ -> cf_bottom)
      | Aupdate_unsafe ->
          (match args with [xl; n; v] -> cf_aupdate xl n v | _ -> cf_bottom)
      | Aw8alloc -> (match args with [n; w] -> cf_aw8alloc n w | _ -> cf_bottom)
      | Aw8sub -> (match args with [xl; n] -> cf_aw8sub xl n | _ -> cf_bottom)
      | Aw8sub_unsafe -> (match args with [xl; n] -> cf_aw8sub xl n | _ -> cf_bottom)
      | Aw8length -> (match args with [xl] -> cf_aw8length xl | _ -> cf_bottom)
      | Aw8update -> (match args with [xl; n; w] -> cf_aw8update xl n w | _ -> cf_bottom)
      | Aw8update_unsafe ->
          (match args with [xl; n; w] -> cf_aw8update xl n w | _ -> cf_bottom)
      | CopyAw8Aw8 ->
          (match args with
             [s; so; xl; d; do'] -> cf_copyaw8aw8 s so xl d do'
           | _ -> cf_bottom)
      | CopyStrAw8 ->
          (match args with
             [s; so; xl; d; do'] -> cf_copystraw8 s so xl d do'
           | _ -> cf_bottom)
      | CopyAw8Str ->
          (match args with [s; so; xl] -> cf_copyaw8str s so xl | _ -> cf_bottom)
      | XorAw8Str_unsafe ->
          (match args with [d; s] -> cf_xoraw8str s d | _ -> cf_bottom)
      | FromTo IntT (WordT W8) ->
          (match args with [i] -> cf_wordFromInt_W8 i | _ -> cf_bottom)
      | FromTo IntT (WordT W64) ->
          (match args with [i] -> cf_wordFromInt_W64 i | _ -> cf_bottom)
      | FromTo (WordT W8) IntT ->
          (match args with [w] -> cf_wordToInt_W8 w | _ -> cf_bottom)
      | FromTo (WordT W64) IntT ->
          (match args with [w] -> cf_wordToInt_W64 w | _ -> cf_bottom)
      | FFI ffi_index ->
          (match args with [c; w] -> cf_ffi ffi_index c w | _ -> cf_bottom)
      | FromTo (WordT W64) Float64T ->
          (match args with [w] -> cf_fpfromword w | _ -> cf_bottom)
      | FromTo Float64T (WordT W64) ->
          (match args with [w] -> cf_fptoword w | _ -> cf_bottom)
      | _ -> cf_bottom) /\
   (cf_cf p (Log lop e1 e2) = cf_log lop e1 (cf_cf p e2)) /\
   (cf_cf p (If cond e1 e2) = cf_if cond (cf_cf p e1) (cf_cf p e2)) /\
   (cf_cf p (Mat e branches) =
      cf_match e (MAP (\b. (FST b, cf_cf p (SND b))) branches)) /\
   (cf_cf p (Raise e) = cf_raise e) /\
   (cf_cf p (Handle e branches) =
      cf_handle (cf_cf p e) (MAP (\b. (FST b, cf_cf p (SND b))) branches)) /\
   (cf_cf p (Lannot e _) = cf_cf p e) /\
   (cf_cf p (Tannot e _) = cf_cf p e) /\
   (cf_cf _ _ = cf_bottom)`;;

let cf_cf_ind = cake_ind "cf_cf";;

let cf_defs = [
  cf_cf_def;
  cf_lit_def;
  cf_con_def;
  cf_var_def;
  cf_fun_def;
  cf_let_def;
  cf_arith_def;
  cf_int_cmp_def;
  cf_equality_def;
  cf_aalloc_def;
  cf_aalloc_empty_def;
  cf_asub_def;
  cf_alength_def;
  cf_aupdate_def;
  cf_aw8alloc_def;
  cf_aw8sub_def;
  cf_aw8length_def;
  cf_aw8update_def;
  cf_copyaw8aw8_def;
  cf_copystraw8_def;
  cf_copyaw8str_def;
  cf_xoraw8str_def;
  cf_wordFromInt_W8_def;
  cf_wordFromInt_W64_def;
  cf_wordToInt_W8_def;
  cf_wordToInt_W64_def;
  cf_fpfromword_def;
  cf_fptoword_def;
  cf_app_def;
  cf_ref_def;
  cf_assign_def;
  cf_deref_def;
  cf_fun_rec_def;
  cf_bottom_def;
  cf_log_def;
  cf_if_def;
  cf_match_def;
  cf_ffi_def;
  cf_raise_def;
  cf_handle_def
];;


(* ------------------------------------------------------------------------- *)
(* Properties about [cf].  The main result is the proof of soundness,       *)
(* [cf_sound], in characteristic/cf_p4.ml                                     *)
(* ------------------------------------------------------------------------- *)

let cf_local = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) e env.
     cf_is_local (cf_cf p e env)`,
  REC_IND_TAC cf_cf_ind THEN REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[cf_cf_def] THEN ASM_REWRITE_TAC[] THEN
  TRY COND_CASES_TAC THEN REPEAT TOP_CASE_TAC THEN
  REWRITE_TAC(tl cf_defs) THEN REWRITE_TAC[local_is_local]);;
