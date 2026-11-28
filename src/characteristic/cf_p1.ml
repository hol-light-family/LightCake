(* ========================================================================= *)
(* cf_p1: part 1 of the port of HOL4 characteristic/cfScript.sml (CakeML     *)
(* v3479), HOL4 lines 1-1040: n-ary functions and closures, environments,    *)
(* the patterns that cf supports, cf_cases.                                  *)
(*                                                                           *)
(* Notation as in characteristic/cfHeapsBase.ml (STAR for HOL4's star,       *)
(* set_sep_cond for its ampersand, set_sep_one for one, ==>> and ==+> for    *)
(* SEP_IMP and SEP_IMPPOST, star-plus for STARPOST); HOL4's local and        *)
(* is_local are cf_local and cf_is_local; HOL4's 'ffi ffi_proj is written    *)
(* out as (FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list) and      *)
(* 'ffi semanticPrimitives$state as (FFI)state.  HOL4's paired lambdas over  *)
(* the triples of a Letrec, such as MAP (\ (f,_,_). f) funs, are written as  *)
(* matches, MAP (\x. match x with (f,_,_) -> f) funs, as in do_opapp_def.    *)
(* Names (doc/names.tsv): Fun_body_def, Fun_body_exp_size and                *)
(* Fun_params_def are cf_Fun_body_def, cf_Fun_body_exp_size and              *)
(* cf_Fun_params_def (OCaml cannot bind the HOL4 names), the induction       *)
(* theorem of Fun_body is cf_Fun_body_ind; extend_env_v, extend_env,         *)
(* extend_env_v_rec and extend_env_rec are cf_extend_env_v, cf_extend_env,   *)
(* cf_extend_env_v_rec and cf_extend_env_rec.  HOL4's SPLIT_TAC is the one   *)
(* of characteristic/cfHeapsBaseLib.ml; HOL4's progress and instantiate      *)
(* steps are written as explicit MATCH_MP, SPECL and EXISTS_TAC steps.       *)
(* Helper lemmas that are not HOL4 theorems are CF2BAUX_.  New variables of  *)
(* case splits get distinct names (cake_distinct_names).                     *)
(* ========================================================================= *)

needs "characteristic/cfHeapsBase.ml";;
needs "characteristic/cfHeaps.ml";;
needs "characteristic/cfStore.ml";;
needs "characteristic/cfNormalise.ml";;
needs "characteristic/cfApp.ml";;
needs "characteristic/cfHeapsBaseLib.ml";;
needs "characteristic/cfTacticsBaseLib.ml";;
needs "translator/ml_translator.ml";;
needs "hol4/set_sep.ml";;
needs "hol4/lprefix_lub.ml";;
needs "semantics/semanticPrimitives.ml";;
needs "semantics/fpSem.ml";;
needs "semantics/evaluate.ml";;
needs "semantics/proofs/namespaceProps.ml";;
needs "semantics/proofs/semanticPrimitivesProps.ml";;
needs "semantics/proofs/evaluateProps.ml";;

type_invention_error := true;;
cake_distinct_names ();;

(* ------------------------------------------------------------------------- *)
(* Characteristic formula for not-implemented or impossible cases            *)
(* ------------------------------------------------------------------------- *)

let cf_bottom_def = cake_def
  `cf_bottom = \env:A. cf_local (\(H:hprop) (Q:res->hprop). F)`;;

(* ------------------------------------------------------------------------- *)
(* Machinery for dealing with n-ary applications/functions in cf.            *)
(* Applications and ((mutually) recursive) functions are unary in CakeML's   *)
(* AST.  Some machinery is therefore needed to walk down the AST and extract *)
(* multiple arguments (for an application), or multiple parameters and the   *)
(* final function body (for functions).                                      *)
(* ------------------------------------------------------------------------- *)

(* 1) n-ary applications *)

let dest_opapp_not_empty_arglist = prove
 (`!e f args. dest_opapp e = SOME (f,args) ==> ~(args = [])`,
  GEN_TAC THEN GEN_REWRITE_TAC (BINDER_CONV o BINDER_CONV o LAND_CONV o LAND_CONV)
    [CF2AAUX_dest_opapp_match] THEN
  REPEAT GEN_TAC THEN GVS(all_case_eqs()) THEN REPEAT STRIP_TAC THEN RVEQ_TAC THEN
  FS[NOT_CONS_NIL; APPEND_EQ_NIL]);;

(* 2) n-ary single non-recursive functions *)

(* An auxiliary definition *)
let is_bound_Fun_def = cake_def
  `(is_bound_Fun (SOME (_:mlstring)) (Fun _ _) = T) /\
   (is_bound_Fun _ _ = F)`;;

(* [Fun_body]: walk down successive lambdas and return the inner function   *)
(* body                                                                      *)
let cf_Fun_body_def = cake_def
  `(Fun_body (Fun _ body) =
      match Fun_body body with
        NONE -> SOME body
      | SOME body' -> SOME body') /\
   (Fun_body _ = NONE)`;;

let cf_Fun_body_ind = cake_ind "Fun_body";;

let cf_Fun_body_exp_size = prove
 (`!e e'. Fun_body e = SOME e' ==> exp_size e' < exp_size e`,
  REC_IND_TAC cf_Fun_body_ind THEN REWRITE_TAC[cf_Fun_body_def] THEN
  REPEAT STRIP_TAC THEN FS[] THEN EVERY_CASE_TAC THEN GVS[type_size_def "exp"] THEN
  RES_TAC THEN ASM_ARITH_TAC);;

let is_bound_Fun_unfold = prove
 (`!opt e. is_bound_Fun opt e ==> (?n body. e = Fun n body)`,
  GEN_TAC THEN GEN_TAC THEN QCASES_ON "opt" THEN QCASES_ON "e" THEN
  REWRITE_TAC[is_bound_Fun_def] THEN MESON_TAC[]);;

(* [Fun_params]: walk down successive lambdas and return the list of        *)
(* parameters                                                                *)
let cf_Fun_params_def = cake_def
  `(Fun_params (Fun n body) = CONS n (Fun_params body)) /\
   (Fun_params _ = [])`;;

let Fun_params_Fun_body_NONE = prove
 (`!e. Fun_body e = NONE ==> Fun_params e = []`,
  GEN_TAC THEN QCASES_ON "e" THEN
  REWRITE_TAC[cf_Fun_body_def; cf_Fun_params_def] THEN
  TOP_CASE_TAC THEN REWRITE_TAC[option_DISTINCT]);;

(* [naryFun]: build the AST for a n-ary function *)
let naryFun_def = cake_def
  `(naryFun [] body = body) /\
   (naryFun (CONS n ns) body = Fun n (naryFun ns body))`;;

let Fun_params_Fun_body_repack = prove
 (`!e e'. Fun_body e = SOME e' ==> naryFun (Fun_params e) e' = e`,
  REC_IND_TAC cf_Fun_body_ind THEN
  REWRITE_TAC[cf_Fun_body_def; cf_Fun_params_def; option_DISTINCT] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN TOP_CASE_TAC THEN
  REWRITE_TAC[option_INJ] THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  ASM_SIMP_TAC[naryFun_def; Fun_params_Fun_body_NONE] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a:exp`) THEN SIMP_TAC[]);;

(* 3) n-ary (mutually) recursive functions *)

(* Mutually recursive definitions (and closures) use a list of tuples        *)
(* (function name, parameter name, body). [letrec_pull_params] returns the   *)
(* "n-ary" version of this list, that is, a list of tuples (function name,   *)
(* parameters names, inner body)                                             *)
let letrec_pull_params_def = cake_def
  `(letrec_pull_params [] = []) /\
   (letrec_pull_params (CONS ((f:A),n,body) funs) =
      CONS (match Fun_body body with
              NONE -> (f,[n],body)
            | SOME body' -> (f,CONS n (Fun_params body),body'))
           (letrec_pull_params funs))`;;

let CF2BAUX_LPP_CASES_TAC =
  REWRITE_TAC[letrec_pull_params_def] THEN TOP_CASE_TAC THEN
  ASM_REWRITE_TAC[MAP; CONS_11; APPEND; LENGTH];;

let letrec_pull_params_names = prove
 (CASE_TERM `!funs (P:A->B).
     MAP (\x. match x with (f,_,_) -> P f) (letrec_pull_params funs) =
     MAP (\x. match x with (f,_,_) -> P f) funs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[letrec_pull_params_def; MAP] THEN
  PAIR_CASES_ON `h:A#mlstring#exp` THEN GEN_TAC THEN
  CF2BAUX_LPP_CASES_TAC THEN CAKE_REWRITE_TAC[]);;

let letrec_pull_params_LENGTH = prove
 (`!funs:(A#mlstring#exp)list. LENGTH (letrec_pull_params funs) = LENGTH funs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[letrec_pull_params_def; LENGTH] THEN
  PAIR_CASES_ON `h:A#mlstring#exp` THEN
  ASM_REWRITE_TAC[letrec_pull_params_def; LENGTH]);;

let letrec_pull_params_append = prove
 (`!l l':(A#mlstring#exp)list.
     letrec_pull_params (APPEND l l') =
     APPEND (letrec_pull_params l) (letrec_pull_params l')`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[letrec_pull_params_def; APPEND] THEN
  PAIR_CASES_ON `h:A#mlstring#exp` THEN
  ASM_REWRITE_TAC[letrec_pull_params_def; APPEND]);;

let letrec_pull_params_cancel = prove
 (CASE_TERM `!funs:(A#mlstring#exp)list.
     MAP (\x. match x with (f,ns,body) -> (f,HD ns,naryFun (TL ns) body))
         (letrec_pull_params funs) =
     funs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[letrec_pull_params_def; MAP] THEN
  PAIR_CASES_ON `h:A#mlstring#exp` THEN CF2BAUX_LPP_CASES_TAC THEN
  CAKE_REWRITE_TAC[HD; TL; naryFun_def; PAIR_EQ] THEN
  ASM_SIMP_TAC[Fun_params_Fun_body_repack]);;

let letrec_pull_params_nonnil_params = prove
 (`!funs (f:A) ns body.
     MEM (f,ns,body) (letrec_pull_params funs) ==> ~(ns = [])`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[letrec_pull_params_def; MEM] THEN
  PAIR_CASES_ON `h:A#mlstring#exp` THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[letrec_pull_params_def; MEM] THEN TOP_CASE_TAC THEN
  REWRITE_TAC[PAIR_EQ] THEN STRIP_TAC THEN ASM_MESON_TAC[NOT_CONS_NIL]);;

(* helper: find_recfun_def unfolded on [] and on CONS *)
let CF2BAUX_find_recfun_thm = prove
 (`(!n:mlstring. find_recfun n ([]:(mlstring#A#B)list) = NONE) /\
   (!n f (x:A) (e:B) funs. find_recfun n (CONS (f,x,e) funs) =
      if f = n then SOME (x,e) else find_recfun n funs)`,
  CONJ_TAC THEN REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [find_recfun_def] THEN CAKE_REWRITE_TAC[]);;

let find_recfun_letrec_pull_params = prove
 (`!funs f (n:mlstring) ns body.
     find_recfun f (letrec_pull_params funs) = SOME (CONS n ns,body) ==>
     find_recfun f funs = SOME (n,naryFun ns body)`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[letrec_pull_params_def; CF2BAUX_find_recfun_thm; option_DISTINCT] THEN
  PAIR_CASES_ON `h:mlstring#mlstring#exp` THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[letrec_pull_params_def] THEN QCASES_ON "Fun_body h2" THEN
  CAKE_REWRITE_TAC[CF2BAUX_find_recfun_thm] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[option_INJ; PAIR_EQ; CONS_11; naryFun_def] THEN
  STRIP_TAC THEN RVEQ_TAC THEN ASM_SIMP_TAC[Fun_params_Fun_body_repack; naryFun_def]);;

(* ------------------------------------------------------------------------- *)
(* The semantic counterpart of n-ary functions: n-ary closures.  Also,       *)
(* dealing with environments.                                                *)
(* ------------------------------------------------------------------------- *)

(* [naryClosure] *)
let naryClosure_def = cake_def
  `naryClosure env (CONS n ns) body = Closure env n (naryFun ns body)`;;

(* Properties of [naryClosure] *)
let with_clock_clock = prove
 (`!(s:(FFI)state) k. state_clock (state_clock_fupd (combin_K k) s) = k`,
  SIMP[]);;

let with_clock_with_clock = prove
 (`!(s:(FFI)state) k1 k2.
     state_clock_fupd (combin_K k2) (state_clock_fupd (combin_K k1) s) =
     state_clock_fupd (combin_K k2) s`,
  SIMP[]);;

let with_clock_self = prove
 (`!(s:(FFI)state). state_clock_fupd (combin_K (state_clock s)) s = s`,
  SIMP[state_component_equality]);;

let with_clock_self_eq = prove
 (`!(s:(FFI)state) ck. state_clock_fupd (combin_K ck) s = s <=> ck = state_clock s`,
  SIMP[state_component_equality] THEN MESON_TAC[]);;

let evaluate_to_heap_with_clock = prove
 (`!(st:(FFI)state) ck.
     evaluate_to_heap (state_clock_fupd (combin_K ck) st) = evaluate_to_heap st`,
  REWRITE_TAC[FUN_EQ_THM; evaluate_to_heap_def; evaluate_ck_def] THEN
  SIMP[with_clock_with_clock]);;

(* helper: an app_basic whose heap splitting is chosen per state *)
let CF2BAUX_app_basic_frame_state = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) f x H Q.
     (!h_i h_k (st:(FFI)state).
        SPLIT (st2heap p st) (h_i,h_k) /\ H h_i ==>
        ?H' h_f h_g. SPLIT3 (st2heap p st) (h_f,h_k,h_g) /\ H' h_f /\
                     cfApp_app_basic p f x H' Q)
     ==> cfApp_app_basic p f x H Q`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[cfApp_app_basic_def] THEN
  MAP_EVERY X_GEN_TAC [`h_i:heap`; `h_k:heap`; `st:(FFI)state`] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`h_i:heap`; `h_k:heap`; `st:(FFI)state`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `H':hprop` (X_CHOOSE_THEN `h_f:heap`
    (X_CHOOSE_THEN `h_g:heap` STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`h_f:heap`; `h_k UNION h_g:heap`; `st:(FFI)state`] o
    REWRITE_RULE[cfApp_app_basic_def]) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [SPLIT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `env:v sem_env` (X_CHOOSE_THEN `exp:exp`
    (X_CHOOSE_THEN `r:res` (X_CHOOSE_THEN `h_f':heap` (X_CHOOSE_THEN `h_g':heap`
    (X_CHOOSE_THEN `heap:heap` STRIP_ASSUME_TAC)))))) THEN
  MAP_EVERY EXISTS_TAC [`env:v sem_env`; `exp:exp`; `r:res`; `h_f':heap`;
                        `h_g UNION h_g':heap`; `heap:heap`] THEN
  ASM_REWRITE_TAC[] THEN SPLIT_TAC);;

(* helper: the same for app on a non-empty argument list *)
let CF2BAUX_app_frame_state = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) f xs H Q.
     ~(xs = []) /\
     (!h_i h_k (st:(FFI)state).
        SPLIT (st2heap p st) (h_i,h_k) /\ H h_i ==>
        ?H' h_f h_g. SPLIT3 (st2heap p st) (h_f,h_k,h_g) /\ H' h_f /\
                     cfApp_app p f xs H' Q)
     ==> cfApp_app p f xs H Q`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[NOT_CONS_NIL] THEN
  QCASES_ON "t" THEN REWRITE_TAC[cfApp_app_def] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CF2BAUX_app_basic_frame_state THEN
  ASM_REWRITE_TAC[]);;

(* helper: an application whose body is a function returns its closure;  *)
(* the rest of the arguments are then applied to that closure           *)
let CF2BAUX_app_Fun_next = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) f x xs H Q env' n' B.
     ~(xs = []) /\
     (!env exp. do_opapp [f; x] = SOME (env,exp) ==> env = env' /\ exp = Fun n' B) /\
     cfApp_app p f (CONS x xs) H Q
     ==> cfApp_app p (Closure env' n' B) xs H Q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC CF2BAUX_app_frame_state THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`h_i:heap`; `h_k:heap`; `st:(FFI)state`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`h_i:heap`; `h_k:heap`; `st:(FFI)state`] o
    REWRITE_RULE[cfApp_app_basic_def] o
    REWRITE_RULE[MATCH_MP (REWRITE_RULE[IMP_CONJ] app_ge_2_unfold)
                   (ASSUME `~(xs:v list = [])`)]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `env:v sem_env` (X_CHOOSE_THEN `exp:exp`
    (X_CHOOSE_THEN `r:res` (X_CHOOSE_THEN `h_f:heap` (X_CHOOSE_THEN `h_g:heap`
    (X_CHOOSE_THEN `heap:heap` STRIP_ASSUME_TAC)))))) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`env:v sem_env`; `exp:exp`]) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  QCASES_ON "r" THEN
  GVS[POSTv_Val; POSTv_Exn; POSTv_FFIDiv; POSTv_Div; SEP_EXISTS_THM; cond_STAR] THEN
  GVS[set_sep_cond_def; evaluate_to_heap_def; evaluate_ck_def; evaluate_def;
      st2heap_clock] THEN
  ASM_MESON_TAC[]);;

let app_one_naryClosure = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) env n ns x xs body H Q.
     ~(ns = []) ==> ~(xs = []) ==>
     cfApp_app p (naryClosure env (CONS n ns) body) (CONS x xs) H Q ==>
     cfApp_app p (naryClosure (sem_env_v_fupd (combin_K (nsBind n x (sem_env_v env))) env)
                    ns body) xs H Q`,
  REPEAT GEN_TAC THEN QCASES_ON "ns" THEN REWRITE_TAC[NOT_CONS_NIL] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[naryClosure_def] THEN
  MATCH_MP_TAC CF2BAUX_app_Fun_next THEN
  MAP_EVERY EXISTS_TAC [`Closure env n (naryFun (CONS a0 a1) body)`; `x:v`] THEN
  ASM_REWRITE_TAC[GSYM naryClosure_def] THEN
  REWRITE_TAC[naryClosure_def; naryFun_def; do_opapp_def] THEN CAKE_REWRITE_TAC[] THEN
  MESON_TAC[]);;

let CF2BAUX_curried_naryClosure = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) ns env body.
     ~(ns = []) ==> cf_curried p (LENGTH ns) (naryClosure env ns body)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[NOT_CONS_NIL] THEN
  POP_ASSUM MP_TAC THEN QCASES_ON "t" THEN REWRITE_TAC[NOT_CONS_NIL; LENGTH] THENL
   [REPEAT GEN_TAC THEN GEN_REWRITE_TAC I [cf_curried_def] THEN CAKE_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN REPEAT GEN_TAC THEN GEN_REWRITE_TAC I [cf_curried_def] THEN
  CAKE_REWRITE_TAC[NOT_SUC] THEN X_GEN_TAC `x:v` THEN
  REWRITE_TAC[naryClosure_def] THEN REWRITE_TAC[naryFun_def; cfApp_app_basic_def] THEN
  MAP_EVERY X_GEN_TAC [`h_i:heap`; `h_k:heap`; `st:(FFI)state`] THEN
  REWRITE_TAC[set_sep_emp_def] THEN REPEAT STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
    [`sem_env_v_fupd (combin_K (nsBind (h:mlstring) (x:v) (sem_env_v (env:v sem_env)))) env`;
     `Fun (a0:mlstring) (naryFun a1 (body:exp))`;
     `cf_Val (Closure (sem_env_v_fupd (combin_K (nsBind (h:mlstring) (x:v)
                         (sem_env_v (env:v sem_env)))) env)
                (a0:mlstring) (naryFun a1 (body:exp)))`;
     `{}:heap`; `{}:heap`; `st2heap p (st:(FFI)state)`] THEN
  REWRITE_TAC[do_opapp_def] THEN CAKE_REWRITE_TAC[] THEN
  REWRITE_TAC[POSTv_Val; set_sep_cond_def; evaluate_to_heap_def] THEN CAKE_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [SPLIT_TAC;
    QPAT_X_ASSUM "!env body. cf_curried _ _ _" (MP_TAC o REWRITE_RULE[naryClosure_def]) THEN
    SIMP_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC CF2BAUX_app_Fun_next THEN
    MAP_EVERY EXISTS_TAC [`Closure env h (Fun a0 (naryFun a1 body))`; `x:v`] THEN
    ASM_REWRITE_TAC[GSYM LENGTH_EQ_NIL; NOT_SUC; do_opapp_def] THEN CAKE_REWRITE_TAC[] THEN
    MESON_TAC[];
    MAP_EVERY EXISTS_TAC [`state_clock (st:(FFI)state)`; `st:(FFI)state`] THEN
    REWRITE_TAC[evaluate_ck_def; evaluate_def; with_clock_self]]);;

let curried_naryClosure = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) env len ns body.
     ~(ns = []) ==> len = LENGTH ns ==> cf_curried p len (naryClosure env ns body)`,
  SIMP_TAC[CF2BAUX_curried_naryClosure]);;

(* [naryRecclosure] *)
let naryRecclosure_def = cake_def
  `naryRecclosure env naryfuns f =
     Recclosure env
       (MAP (\x. match x with (f,ns,body) -> (f,HD ns,naryFun (TL ns) body))
            naryfuns)
       f`;;

(* Properties of [naryRecclosure] *)
let do_opapp_naryRecclosure = prove
 (CASE_TERM `!funs f n ns body x env env' exp.
     find_recfun f (letrec_pull_params funs) = SOME (CONS n ns,body) ==>
     (do_opapp [naryRecclosure env (letrec_pull_params funs) f; x] =
      SOME (env',exp) <=>
      ALL_DISTINCT (MAP (\x. match x with (f,_,_) -> f) funs) /\
      env' = sem_env_v_fupd (combin_K (nsBind n x (build_rec_env funs env
                                                    (sem_env_v env)))) env /\
      exp = naryFun ns body)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP find_recfun_letrec_pull_params) THEN
  REWRITE_TAC[naryRecclosure_def; letrec_pull_params_cancel; do_opapp_def] THEN
  CAKE_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[option_DISTINCT] THEN
  CAKE_REWRITE_TAC[option_INJ; PAIR_EQ] THEN MESON_TAC[]);;

let app_one_naryRecclosure = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) funs f n ns body x xs
    env H Q.
     ~(ns = []) ==> ~(xs = []) ==>
     find_recfun f (letrec_pull_params funs) = SOME (CONS n ns,body) ==>
     cfApp_app p (naryRecclosure env (letrec_pull_params funs) f) (CONS x xs) H Q ==>
     cfApp_app p
       (naryClosure
          (sem_env_v_fupd (combin_K (nsBind n x (build_rec_env funs env (sem_env_v env))))
             env) ns body) xs H Q`,
  REPEAT GEN_TAC THEN QCASES_ON "ns" THEN REWRITE_TAC[NOT_CONS_NIL] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[naryClosure_def] THEN
  MATCH_MP_TAC CF2BAUX_app_Fun_next THEN
  MAP_EVERY EXISTS_TAC [`naryRecclosure env (letrec_pull_params funs) f`; `x:v`] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP do_opapp_naryRecclosure th]) THEN
  SIMP_TAC[naryFun_def]);;

let curried_naryRecclosure = prove
 (CASE_TERM `!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) env funs f len
    ns body.
     ALL_DISTINCT (MAP (\x. match x with (f,_,_) -> f) funs) ==>
     find_recfun f (letrec_pull_params funs) = SOME (ns,body) ==>
     len = LENGTH ns ==>
     cf_curried p len (naryRecclosure env (letrec_pull_params funs) f)`,
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  QCASES_ON "ns" THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP ALOOKUP_MEM o REWRITE_RULE[find_recfun_ALOOKUP]) THEN
    MESON_TAC[letrec_pull_params_nonnil_params];
    ALL_TAC] THEN
  QCASES_ON "a1" THEN REWRITE_TAC[LENGTH] THENL
   [GEN_REWRITE_TAC I [cf_curried_def] THEN CAKE_REWRITE_TAC[]; ALL_TAC] THEN
  GEN_REWRITE_TAC I [cf_curried_def] THEN CAKE_REWRITE_TAC[NOT_SUC] THEN
  X_GEN_TAC `x:v` THEN REWRITE_TAC[cfApp_app_basic_def] THEN
  MAP_EVERY X_GEN_TAC [`h_i:heap`; `h_k:heap`; `st:(FFI)state`] THEN
  REWRITE_TAC[set_sep_emp_def] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP do_opapp_naryRecclosure th]) THEN
  ASM_REWRITE_TAC[naryFun_def] THEN
  MAP_EVERY EXISTS_TAC
   [`sem_env_v_fupd (combin_K (nsBind (a0:mlstring) (x:v)
       (build_rec_env funs env (sem_env_v (env:v sem_env))))) env`;
    `Fun a0' (naryFun a1' (body:exp))`;
    `cf_Val (naryClosure (sem_env_v_fupd (combin_K (nsBind (a0:mlstring) (x:v)
       (build_rec_env funs env (sem_env_v (env:v sem_env))))) env)
       (CONS a0' a1') (body:exp))`] THEN
  MAP_EVERY EXISTS_TAC [`{}:heap`; `{}:heap`; `st2heap p (st:(FFI)state)`] THEN
  REWRITE_TAC[POSTv_Val; set_sep_cond_def; evaluate_to_heap_def] THEN CAKE_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [SPLIT_TAC;
    MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] curried_naryClosure) THEN
    REWRITE_TAC[NOT_CONS_NIL; LENGTH];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] app_one_naryRecclosure) THEN
    ASM_REWRITE_TAC[NOT_CONS_NIL; GSYM LENGTH_EQ_NIL; NOT_SUC] THEN ASM_MESON_TAC[];
    MAP_EVERY EXISTS_TAC [`state_clock (st:(FFI)state)`; `st:(FFI)state`] THEN
    REWRITE_TAC[evaluate_ck_def; evaluate_def; with_clock_self; naryClosure_def]]);;

let letrec_pull_params_repack = prove
 (`!funs f env.
     naryRecclosure env (letrec_pull_params funs) f = Recclosure env funs f`,
  REWRITE_TAC[naryRecclosure_def; letrec_pull_params_cancel]);;

(* Extending environments *)

let cf_extend_env_v_def = cake_def
  `(cf_extend_env_v ([]:N list) ([]:V list) (env_v:(M,N,V)namespace) = env_v) /\
   (cf_extend_env_v (CONS n ns) (CONS xv xvs) env_v =
      cf_extend_env_v ns xvs (nsBind n xv env_v))`;;

let cf_extend_env_def = cake_def
  `cf_extend_env ns xvs (env:V sem_env) =
     sem_env_v_fupd (combin_K (cf_extend_env_v ns xvs (sem_env_v env))) env`;;

let extend_env_v_rcons = prove
 (`!ns xvs (n:N) (xv:V) (env_v:(M,N,V)namespace).
     LENGTH ns = LENGTH xvs ==>
     cf_extend_env_v (APPEND ns [n]) (APPEND xvs [xv]) env_v =
     nsBind n xv (cf_extend_env_v ns xvs env_v)`,
  LIST_INDUCT_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[LENGTH; NOT_SUC; GSYM NOT_SUC; SUC_INJ; APPEND; cf_extend_env_v_def] THEN
  ASM_SIMP_TAC[]);;

let extend_env_v_zip = prove
 (`!ns xvs (env_v:(M,N,V)namespace).
     LENGTH ns = LENGTH xvs ==>
     cf_extend_env_v ns xvs env_v =
     nsAppend (alist_to_ns (ZIP (REVERSE ns) (REVERSE xvs))) env_v`,
  LIST_INDUCT_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[LENGTH; NOT_SUC; GSYM NOT_SUC; SUC_INJ; cf_extend_env_v_def] THENL
  [GEN_TAC THEN QCASES_ON "env_v" THEN
   REWRITE_TAC[REVERSE; ZIP; alist_to_ns_def; nsAppend_def; APPEND];
   ALL_TAC] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[REVERSE] THEN
  ASM_SIMP_TAC[GSYM ZIP_APPEND; LENGTH_REVERSE; LENGTH] THEN
  QCASES_ON "env_v" THEN
  REWRITE_TAC[ZIP; alist_to_ns_def; nsAppend_def; nsBind_def; APPEND; GSYM APPEND_ASSOC]);;

let build_rec_env_aux_def = cake_def
  `build_rec_env_aux funs (fs:(mlstring#mlstring#exp)list) env
                     (add_to_env:(M,mlstring,v)namespace) =
     ITLIST (\fxe env'. match fxe with
                          (f,x,e) -> nsBind f (Recclosure env funs f) env')
            fs add_to_env`;;

let build_rec_env_zip_aux = prove
 (CASE_TERM `!(fs:(mlstring#mlstring#exp)list) funs env (env_v:(M,mlstring,v)namespace).
     nsAppend
       (alist_to_ns
         (ZIP (MAP (\x. match x with (f,_,_) -> f) fs)
              (MAP (\x. match x with (f,_,_) ->
                     naryRecclosure env (letrec_pull_params funs) f) fs)))
       env_v =
     ITLIST (\fxe env'. match fxe with
                          (f,x,e) -> nsBind f (Recclosure env funs f) env')
            fs env_v`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MAP; ZIP; ITLIST] THENL
  [REPEAT GEN_TAC THEN QCASES_ON "env_v" THEN
   REWRITE_TAC[alist_to_ns_def; nsAppend_def; APPEND];
   ALL_TAC] THEN
  PAIR_CASES_ON `h:mlstring#mlstring#exp` THEN REPEAT GEN_TAC THEN
  CAKE_REWRITE_TAC[alist_to_ns_cons; nsAppend_nsBind; letrec_pull_params_repack] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[letrec_pull_params_repack]) THEN ASM_REWRITE_TAC[]);;

let build_rec_env_zip = prove
 (CASE_TERM `!funs env env_v.
     nsAppend
       (alist_to_ns
         (ZIP (MAP (\x. match x with (f,_,_) -> f) funs)
              (MAP (\x. match x with (f,_,_) ->
                     naryRecclosure env (letrec_pull_params funs) f) funs)))
       env_v =
     build_rec_env funs env env_v`,
  REWRITE_TAC[build_rec_env_def; build_rec_env_zip_aux]);;

let cf_extend_env_v_rec_def = cake_def
  `cf_extend_env_v_rec rec_ns rec_xvs ns xvs (env_v:(M,N,V)namespace) =
     cf_extend_env_v ns xvs (nsAppend (alist_to_ns (ZIP rec_ns rec_xvs)) env_v)`;;

let cf_extend_env_rec_def = cake_def
  `cf_extend_env_rec rec_ns rec_xvs ns xvs (env:V sem_env) =
     sem_env_v_fupd
       (combin_K (cf_extend_env_v_rec rec_ns rec_xvs ns xvs (sem_env_v env))) env`;;

let extend_env_rec_build_rec_env = prove
 (CASE_TERM `!funs env env_v.
     cf_extend_env_v_rec
       (MAP (\x. match x with (f,_,_) -> f) funs)
       (MAP (\x. match x with (f,_,_) ->
               naryRecclosure env (letrec_pull_params funs) f) funs)
       [] [] env_v =
     build_rec_env funs env env_v`,
  REWRITE_TAC[cf_extend_env_v_rec_def; cf_extend_env_v_def; build_rec_env_zip]);;

(* ------------------------------------------------------------------------- *)
(* Pattern matching.  Restrictions: the CakeML pattern-matching must        *)
(* "typecheck" (does not raise Match_type_error); patterns that use [Pref]  *)
(* are not currently supported.                                              *)
(* ------------------------------------------------------------------------- *)

(* [pat_wildcards]: computes the number of wildcards a pattern contains. *)

let pat_wildcards_def = cake_def
  `(pat_wildcards Pany = 1) /\
   (pat_wildcards (Pvar _) = 0) /\
   (pat_wildcards (Plit _) = 0) /\
   (pat_wildcards (Pref _) = 0) /\
   (pat_wildcards (Pcon _ args) = pats_wildcards args) /\
   (pat_wildcards (Ptannot p _) = pat_wildcards p) /\
   (pat_wildcards (Pas p _) = pat_wildcards p) /\
   (pats_wildcards [] = 0) /\
   (pats_wildcards (CONS p ps) = pat_wildcards p + pats_wildcards ps)`;;
let pat_wildcards_ind = cake_ind "pat_wildcards";;

(* [v_of_pat]: from a pattern and a list of instantiations for the pattern  *)
(* variables, produce a semantic value.  The catch-all clauses of HOL4 for  *)
(* v_of_pat and v_of_pat_list are left out: no constructor reaches them.    *)

let v_of_matching_pat_aux_measure_def = cake_def
  `v_of_matching_pat_aux_measure (x:(A#pat#B#C)+(D#(pat)list#E#G)) =
     sum_CASE x (\y. match y with (_,p,_,_) -> ast_pat_size p)
                (\y. match y with (_,ps,_,_) -> list_size ast_pat_size ps)`;;

let v_of_pat_def = cake_def_wf `MEASURE (v_of_matching_pat_aux_measure:
    (((mlstring,mlstring,num#stamp)namespace)#pat#(v)list#(v)list) +
    (((mlstring,mlstring,num#stamp)namespace)#(pat)list#(v)list#(v)list)->num)`
  (REWRITE_TAC[MEASURE; v_of_matching_pat_aux_measure_def] THEN CAKE_REWRITE_TAC[] THEN
   TERM_TAC)
  `(v_of_pat envC (Pvar x) insts (wildcards:v list) =
      match insts with
        CONS xv rest -> SOME (xv,rest,wildcards)
      | _ -> NONE) /\
   (v_of_pat envC (Pas p x) insts wildcards = NONE) /\
   (v_of_pat envC Pany insts wildcards =
      match wildcards with
        CONS xv rest -> SOME (xv,insts,rest)
      | _ -> NONE) /\
   (v_of_pat envC (Plit l) insts wildcards = SOME (Litv l,insts,wildcards)) /\
   (v_of_pat envC (Pcon c args) insts wildcards =
      match v_of_pat_list envC args insts wildcards with
        SOME (argsv,insts_rest,wildcards_rest) ->
          (match c with
             NONE -> SOME (Conv NONE argsv,insts_rest,wildcards_rest)
           | SOME id ->
               (match nsLookup envC id with
                  NONE -> NONE
                | SOME (len,t) ->
                    if len = LENGTH argsv then
                      SOME (Conv (SOME t) argsv,insts_rest,wildcards_rest)
                    else NONE))
      | NONE -> NONE) /\
   (v_of_pat _ (Pref pat) _ _ = NONE) /\
   (v_of_pat envC (Ptannot p _) insts wildcards = v_of_pat envC p insts wildcards) /\
   (v_of_pat_list _ [] insts wildcards = SOME ([],insts,wildcards)) /\
   (v_of_pat_list envC (CONS p argspat) insts wildcards =
      match v_of_pat envC p insts wildcards with
        SOME (v,insts_rest,wildcards_rest) ->
          (match v_of_pat_list envC argspat insts_rest wildcards_rest with
             SOME (vs,insts_rest',wildcards_rest') ->
               SOME (CONS v vs,insts_rest',wildcards_rest')
           | NONE -> NONE)
      | NONE -> NONE)`;;
let v_of_pat_ind = cake_ind "v_of_pat";;

let v_of_pat_list_length = prove
 (`!envC pats insts wildcards vs rest (wrest:v list).
     v_of_pat_list envC pats insts wildcards = SOME (vs,rest,wrest) ==>
     LENGTH pats = LENGTH vs`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[v_of_pat_def] THEN
  REPEAT GEN_TAC THEN GVS(all_case_eqs()) THEN STRIP_TAC THEN
  GVS[LENGTH] THEN ASM_MESON_TAC[]);;

let v_of_pat_insts_length = prove
 (`(!envC pat insts wildcards v insts_rest (wildcards_rest:v list).
      v_of_pat envC pat insts wildcards = SOME (v,insts_rest,wildcards_rest) ==>
      LENGTH insts = LENGTH (pat_bindings pat) + LENGTH insts_rest) /\
   (!envC pats insts wildcards vs insts_rest (wildcards_rest:v list).
      v_of_pat_list envC pats insts wildcards = SOME (vs,insts_rest,wildcards_rest) ==>
      LENGTH insts = LENGTH (pats_bindings pats) + LENGTH insts_rest)`,
  MATCH_MP_TAC v_of_pat_ind THEN REWRITE_TAC[v_of_pat_def; pat_bindings_def] THEN
  REPEAT STRIP_TAC THEN GVS(all_case_eqs()) THEN
  RES_TAC THEN ASM_REWRITE_TAC[LENGTH; LENGTH_APPEND] THEN ASM_ARITH_TAC);;

let v_of_pat_wildcards_count = prove
 (`(!envC pat insts wildcards v insts_rest (wildcards_rest:v list).
      v_of_pat envC pat insts wildcards = SOME (v,insts_rest,wildcards_rest) ==>
      LENGTH wildcards = pat_wildcards pat + LENGTH wildcards_rest) /\
   (!envC pats insts wildcards vs insts_rest (wildcards_rest:v list).
      v_of_pat_list envC pats insts wildcards = SOME (vs,insts_rest,wildcards_rest) ==>
      LENGTH wildcards = pats_wildcards pats + LENGTH wildcards_rest)`,
  MATCH_MP_TAC v_of_pat_ind THEN REWRITE_TAC[v_of_pat_def; pat_wildcards_def] THEN
  REPEAT STRIP_TAC THEN GVS(all_case_eqs()) THEN
  RES_TAC THEN ASM_REWRITE_TAC[LENGTH; LENGTH_APPEND] THEN ASM_ARITH_TAC);;

let v_of_pat_extend_insts = prove
 (`(!envC pat insts wildcards v rest (wildcards_rest:v list) insts'.
      v_of_pat envC pat insts wildcards = SOME (v,rest,wildcards_rest) ==>
      v_of_pat envC pat (APPEND insts insts') wildcards =
      SOME (v,APPEND rest insts',wildcards_rest)) /\
   (!envC pats insts wildcards vs rest (wildcards_rest:v list) insts'.
      v_of_pat_list envC pats insts wildcards = SOME (vs,rest,wildcards_rest) ==>
      v_of_pat_list envC pats (APPEND insts insts') wildcards =
      SOME (vs,APPEND rest insts',wildcards_rest))`,
  MATCH_MP_TAC v_of_pat_ind THEN REWRITE_TAC[v_of_pat_def] THEN
  REPEAT STRIP_TAC THEN GVS(all_case_eqs()) THEN RES_TAC THEN
  ASM_REWRITE_TAC[APPEND] THEN CAKE_REWRITE_TAC[] THEN ASM_REWRITE_TAC[]);;

let v_of_pat_extend_wildcards = prove
 (`(!envC pat insts wildcards v rest (wildcards_rest:v list) wildcards'.
      v_of_pat envC pat insts wildcards = SOME (v,rest,wildcards_rest) ==>
      v_of_pat envC pat insts (APPEND wildcards wildcards') =
      SOME (v,rest,APPEND wildcards_rest wildcards')) /\
   (!envC pats insts wildcards vs rest (wildcards_rest:v list) wildcards'.
      v_of_pat_list envC pats insts wildcards = SOME (vs,rest,wildcards_rest) ==>
      v_of_pat_list envC pats insts (APPEND wildcards wildcards') =
      SOME (vs,rest,APPEND wildcards_rest wildcards'))`,
  MATCH_MP_TAC v_of_pat_ind THEN REWRITE_TAC[v_of_pat_def] THEN
  REPEAT STRIP_TAC THEN GVS(all_case_eqs()) THEN RES_TAC THEN
  ASM_REWRITE_TAC[APPEND] THEN CAKE_REWRITE_TAC[] THEN ASM_REWRITE_TAC[]);;

let v_of_pat_NONE_extend_insts = prove
 (`(!envC pat insts wildcards (insts':v list).
      v_of_pat envC pat insts wildcards = NONE ==>
      LENGTH insts >= LENGTH (pat_bindings pat) ==>
      LENGTH wildcards >= pat_wildcards pat ==>
      v_of_pat envC pat (APPEND insts insts') wildcards = NONE) /\
   (!envC pats insts wildcards (insts':v list).
      v_of_pat_list envC pats insts wildcards = NONE ==>
      LENGTH insts >= LENGTH (pats_bindings pats) ==>
      LENGTH wildcards >= pats_wildcards pats ==>
      v_of_pat_list envC pats (APPEND insts insts') wildcards = NONE)`,
  MATCH_MP_TAC v_of_pat_ind THEN
  REWRITE_TAC[v_of_pat_def; pat_bindings_def; pat_wildcards_def] THEN
  REPEAT STRIP_TAC THEN GVS(all_case_eqs()) THEN
  IMP_RES_TAC (CONJUNCT1 v_of_pat_insts_length) THEN
  IMP_RES_TAC (CONJUNCT1 v_of_pat_wildcards_count) THEN
  IMP_RES_TAC v_of_pat_extend_insts THEN
  ASM_REWRITE_TAC[option_INJ; option_DISTINCT; PAIR_EQ; EXISTS_PAIR_THM;
                  UNWIND_THM1; RIGHT_EXISTS_AND_THM; GSYM CONJ_ASSOC] THEN
  TRY DISJ1_TAC THEN TRY (FIRST_X_ASSUM (MATCH_MP_TAC o REWRITE_RULE[IMP_IMP])) THEN
  TRY ASM_ARITH_TAC THEN MESON_TAC[]);;

let v_of_pat_remove_rest_insts = prove
 (`(!pat envC insts wildcards v rest (wildcards_rest:v list).
      v_of_pat envC pat insts wildcards = SOME (v,rest,wildcards_rest) ==>
      ?insts'. insts = APPEND insts' rest /\
               LENGTH insts' = LENGTH (pat_bindings pat) /\
               v_of_pat envC pat insts' wildcards = SOME (v,[],wildcards_rest)) /\
   (!pats envC insts wildcards vs rest (wildcards_rest:v list).
      v_of_pat_list envC pats insts wildcards = SOME (vs,rest,wildcards_rest) ==>
      ?insts'. insts = APPEND insts' rest /\
               LENGTH insts' = LENGTH (pats_bindings pats) /\
               v_of_pat_list envC pats insts' wildcards = SOME (vs,[],wildcards_rest))`,
  MATCH_MP_TAC pat_INDUCT THEN
  REWRITE_TAC[v_of_pat_def; pat_bindings_def] THEN
  REPEAT STRIP_TAC THEN GVS(all_case_eqs()) THEN
  QPAT_X_ASSUM "v_of_pat_list _ _ _ _ = SOME _"
    (fun th -> FIRST_X_ASSUM (X_CHOOSE_THEN `i2:v list` STRIP_ASSUME_TAC o C MATCH_MP th)) THEN
  QPAT_X_ASSUM "v_of_pat _ _ _ _ = SOME _"
    (fun th -> FIRST_X_ASSUM (X_CHOOSE_THEN `i1:v list` STRIP_ASSUME_TAC o C MATCH_MP th)) THEN
  EXISTS_TAC `APPEND i1 i2:v list` THEN
  FIRST_ASSUM(MP_TAC o SPEC `i2:v list` o MATCH_MP (CONJUNCT1 v_of_pat_extend_insts)) THEN
  ASM_REWRITE_TAC[APPEND; APPEND_ASSOC; LENGTH_APPEND] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[option_INJ; EXISTS_PAIR_THM; PAIR_EQ; UNWIND_THM1;
                  RIGHT_EXISTS_AND_THM; GSYM CONJ_ASSOC] THEN
  ARITH_TAC);;

let v_of_pat_insts_unique = prove
 (`(!envC pat insts wildcards rest wildcards_rest (v:v).
      v_of_pat envC pat insts wildcards = SOME (v,rest,wildcards_rest) ==>
      (!insts' wildcards'.
         v_of_pat envC pat insts' wildcards' = SOME (v,rest,wildcards_rest) <=>
         insts' = insts /\ wildcards' = wildcards)) /\
   (!envC pats insts wildcards rest wildcards_rest (vs:v list).
      v_of_pat_list envC pats insts wildcards = SOME (vs,rest,wildcards_rest) ==>
      (!insts' wildcards'.
         v_of_pat_list envC pats insts' wildcards' = SOME (vs,rest,wildcards_rest) <=>
         insts' = insts /\ wildcards' = wildcards))`,
  MATCH_MP_TAC v_of_pat_ind THEN REWRITE_TAC[v_of_pat_def] THEN
  REPEAT STRIP_TAC THEN GVS(all_case_eqs()) THEN MESON_TAC[]);;

(* [v_of_pat_norest]: Wrapper that checks that there are no remaining      *)
(* instantiations and wildcards instantiations                              *)

let v_of_pat_norest_def = cake_def
  `v_of_pat_norest envC pat insts wildcards =
     match v_of_pat envC pat insts wildcards with
       SOME (v,[],[]) -> SOME v
     | _ -> NONE`;;

let v_of_pat_norest_insts_length = prove
 (`!envC pat insts wildcards v.
     v_of_pat_norest envC pat insts wildcards = SOME v ==>
     LENGTH insts = LENGTH (pat_bindings pat)`,
  REWRITE_TAC[v_of_pat_norest_def] THEN REPEAT STRIP_TAC THEN
  GVS(all_case_eqs()) THEN IMP_RES_TAC (CONJUNCT1 v_of_pat_insts_length) THEN
  ASM_REWRITE_TAC[LENGTH; ADD_CLAUSES]);;

let v_of_pat_norest_wildcards_count = prove
 (`!envC pat insts wildcards v.
     v_of_pat_norest envC pat insts wildcards = SOME v ==>
     LENGTH wildcards = pat_wildcards pat`,
  REWRITE_TAC[v_of_pat_norest_def] THEN REPEAT STRIP_TAC THEN
  GVS(all_case_eqs()) THEN IMP_RES_TAC (CONJUNCT1 v_of_pat_wildcards_count) THEN
  ASM_REWRITE_TAC[LENGTH; ADD_CLAUSES]);;

let v_of_pat_norest_insts_unique = prove
 (`!envC pat insts wildcards v.
     v_of_pat_norest envC pat insts wildcards = SOME v ==>
     (!insts' wildcards'.
        v_of_pat_norest envC pat insts' wildcards' = SOME v <=>
        insts' = insts /\ wildcards' = wildcards)`,
  REWRITE_TAC[v_of_pat_norest_def] THEN REPEAT STRIP_TAC THEN
  GVS(all_case_eqs()) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP (CONJUNCT1 v_of_pat_insts_unique)) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

(* Predicates that discriminate the patterns we want to deal with.          *)
(* [validate_pat] packs them all up.                                         *)

(* might be wrong *)
let pat_typechecks_def = cake_def
  `pat_typechecks envC s pat v <=> ~(pmatch envC s pat v [] = Match_type_error)`;;

let pat_without_Pref_Pas_def = cake_def
  `(pat_without_Pref_Pas (Pcon _ args) <=> ALL pat_without_Pref_Pas args) /\
   (pat_without_Pref_Pas (Pref _) <=> F) /\
   (pat_without_Pref_Pas (Ptannot p _) <=> pat_without_Pref_Pas p) /\
   (pat_without_Pref_Pas (Pas p _) <=> F) /\
   (pat_without_Pref_Pas _ <=> T)`;;

let pat_without_Pref_Pas_ind = cake_ind "pat_without_Pref_Pas";;

let validate_pat_def = cake_def
  `validate_pat envC s pat v (env:A) <=>
     pat_typechecks envC s pat v /\
     pat_without_Pref_Pas pat /\
     ALL_DISTINCT (pat_bindings pat)`;;

(* Lemmas that relate [v_of_pat] and [pmatch], the pattern-matching         *)
(* function from the semantics.                                              *)

let same_type_EQ_same_ctor = prove
 (`!r. same_type r r <=> same_ctor r r`,
  GEN_TAC THEN QCASES_ON "r" THEN REWRITE_TAC[same_type_def; same_ctor_def]);;

let same_ctor_REFL = prove
 (`!r. same_ctor r r`,
  REWRITE_TAC[same_ctor_def]);;
let _ = cake_add_simps [same_type_EQ_same_ctor; same_ctor_REFL];;

(* helper: the step of v_of_pat_pmatch for a pattern list CONS p ps *)
let CF2BAUX_pmatch_list_cons = prove
 (`!envC s p ps (v:v) vs env insts wildcards (wildcards_rest:v list) x' y'.
     (!insts wildcards (wildcards_rest:v list).
        v_of_pat envC p insts wildcards = SOME (v,[],wildcards_rest) ==>
        pmatch envC s p v env = Match (APPEND (ZIP (pat_bindings p) (REVERSE insts)) env)) /\
     (!env'. pmatch envC s p v env = Match env' ==>
        !insts wildcards (wildcards_rest:v list).
          v_of_pat_list envC ps insts wildcards = SOME (vs,[],wildcards_rest) ==>
          pmatch_list envC s ps vs env' =
          Match (APPEND (ZIP (pats_bindings ps) (REVERSE insts)) env')) /\
     v_of_pat envC p insts wildcards = SOME (v,x',y') /\
     v_of_pat_list envC ps x' y' = SOME (vs,[],wildcards_rest)
     ==> pmatch_list envC s (CONS p ps) (CONS v vs) env =
         Match (APPEND (ZIP (APPEND (pats_bindings ps) (pat_bindings p)) (REVERSE insts)) env)`,
  REPEAT STRIP_TAC THEN
   FIRST_ASSUM(X_CHOOSE_THEN `i1:v list` STRIP_ASSUME_TAC o
               MATCH_MP (CONJUNCT1 v_of_pat_remove_rest_insts)) THEN
   FIRST_X_ASSUM(MP_TAC o SPECL [`i1:v list`; `wildcards:v list`; `y':v list`]) THEN
   ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
   FIRST_X_ASSUM(MP_TAC o SPECL [`APPEND (ZIP (pat_bindings p) (REVERSE (i1:v list))) (env:(mlstring#v)list)`]) THEN
   ASM_REWRITE_TAC[] THEN
   DISCH_THEN(MP_TAC o SPECL [`x':v list`; `y':v list`; `wildcards_rest:v list`]) THEN
   ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
   ONCE_REWRITE_TAC[pmatch_def] THEN CAKE_REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
   CAKE_REWRITE_TAC[] THEN
   FIRST_ASSUM(ASSUME_TAC o MATCH_MP (CONJUNCT2 v_of_pat_insts_length)) THEN
   ASM_REWRITE_TAC[REVERSE_APPEND; APPEND_ASSOC] THEN
   AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
   MATCH_MP_TAC ZIP_APPEND THEN ASM_REWRITE_TAC[LENGTH_REVERSE; LENGTH; ADD_CLAUSES]);;

let v_of_pat_pmatch = prove
 (`(!envC s pat v env_v insts wildcards (wildcards_rest:v list).
      v_of_pat envC pat insts wildcards = SOME (v,[],wildcards_rest) ==>
      pmatch envC s pat v env_v =
      Match (APPEND (ZIP (pat_bindings pat) (REVERSE insts)) env_v)) /\
   (!envC s pats vs env_v insts wildcards (wildcards_rest:v list).
      v_of_pat_list envC pats insts wildcards = SOME (vs,[],wildcards_rest) ==>
      pmatch_list envC s pats vs env_v =
      Match (APPEND (ZIP (pats_bindings pats) (REVERSE insts)) env_v))`,
  MATCH_MP_TAC pmatch_ind THEN REWRITE_TAC[v_of_pat_def; pat_bindings_def] THEN
  REPEAT STRIP_TAC THEN GVS(all_case_eqs()) THEN
  FIRST [MATCH_MP_TAC CF2BAUX_pmatch_list_cons THEN ASM_MESON_TAC[];
         ONCE_REWRITE_TAC[pmatch_def] THEN IMP_RES_TAC v_of_pat_list_length THEN
         ASM_REWRITE_TAC[] THEN CAKE_REWRITE_TAC[same_type_EQ_same_ctor; same_ctor_REFL] THEN
         ASM_MESON_TAC[]]);;

let v_of_pat_norest_pmatch = prove
 (`!envC s pat v env_v insts wildcards.
     v_of_pat_norest envC pat insts wildcards = SOME v ==>
     pmatch envC s pat v env_v =
     Match (APPEND (ZIP (pat_bindings pat) (REVERSE insts)) env_v)`,
  REWRITE_TAC[v_of_pat_norest_def] THEN REPEAT STRIP_TAC THEN
  GVS(all_case_eqs()) THEN MATCH_MP_TAC (CONJUNCT1 v_of_pat_pmatch) THEN
  ASM_MESON_TAC[]);;

let pmatch_v_of_pat = prove
 (`(!envC s pat v env_v env_v'.
      pmatch envC s pat v env_v = Match env_v' ==>
      pat_without_Pref_Pas pat ==>
      ?insts wildcards.
        env_v' = APPEND (ZIP (pat_bindings pat) (REVERSE insts)) env_v /\
        v_of_pat envC pat insts wildcards = SOME (v,[],[])) /\
   (!envC s pats vs env_v env_v'.
      pmatch_list envC s pats vs env_v = Match env_v' ==>
      ALL (\pat. pat_without_Pref_Pas pat) pats ==>
      ?insts wildcards.
        env_v' = APPEND (ZIP (pats_bindings pats) (REVERSE insts)) env_v /\
        v_of_pat_list envC pats insts wildcards = SOME (vs,[],[]))`,
  MATCH_MP_TAC pmatch_ind THEN
  REWRITE_TAC[pat_without_Pref_Pas_def; ALL; ETA_AX] THEN
  REPEAT STRIP_TAC THEN GVS(pmatch_def :: all_case_eqs()) THEN
  REWRITE_TAC[pat_bindings_def; v_of_pat_def] THEN CAKE_REWRITE_TAC[] THEN
  ASM_REWRITE_TAC[] THEN CAKE_REWRITE_TAC[] THENL
  [(* Pany *)
   QEXISTS_TAC "[]:v list" THEN QEXISTS_TAC "[v']" THEN
   REWRITE_TAC[REVERSE; ZIP; APPEND] THEN CAKE_REWRITE_TAC[];
   (* Pvar *)
   QEXISTS_TAC "[v']" THEN QEXISTS_TAC "[]:v list" THEN
   REWRITE_TAC[REVERSE; ZIP; APPEND] THEN CAKE_REWRITE_TAC[];
   (* Plit *)
   MAP_EVERY EXISTS_TAC [`[]:v list`; `[]:v list`] THEN REWRITE_TAC[REVERSE; ZIP; APPEND];
   (* Pcon SOME *)
   QEXISTS_TAC "insts" THEN QEXISTS_TAC "wildcards" THEN
   RULE_ASSUM_TAC(REWRITE_RULE[same_ctor_def]) THEN ASM_REWRITE_TAC[] THEN
   CAKE_REWRITE_TAC[] THEN ASM_REWRITE_TAC[];
   (* Pcon NONE *)
   QEXISTS_TAC "insts" THEN QEXISTS_TAC "wildcards" THEN ASM_REWRITE_TAC[] THEN
   CAKE_REWRITE_TAC[];
   (* Ptannot *)
   ASM_MESON_TAC[];
   (* [] *)
   MAP_EVERY EXISTS_TAC [`[]:v list`; `[]:v list`] THEN REWRITE_TAC[REVERSE; ZIP; APPEND];
   (* CONS *)
   QEXISTS_TAC "APPEND insts insts'" THEN QEXISTS_TAC "APPEND wildcards wildcards'" THEN
   FIRST_ASSUM(MP_TAC o SPEC `insts':v list` o MATCH_MP (CONJUNCT1 v_of_pat_extend_insts)) THEN
   REWRITE_TAC[APPEND] THEN
   DISCH_THEN(MP_TAC o SPEC `wildcards':v list` o
              MATCH_MP (CONJUNCT1 v_of_pat_extend_wildcards)) THEN
   REWRITE_TAC[APPEND] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN CAKE_REWRITE_TAC[] THEN
   ASM_REWRITE_TAC[] THEN CAKE_REWRITE_TAC[REVERSE_APPEND] THEN
   MATCH_MP_TAC ZIP_APPEND THEN
   FIRST_ASSUM(ASSUME_TAC o MATCH_MP (CONJUNCT2 v_of_pat_insts_length)) THEN
   QPAT_ASSUM "v_of_pat _ _ insts _ = _" (ASSUME_TAC o MATCH_MP (CONJUNCT1 v_of_pat_insts_length)) THEN
   RULE_ASSUM_TAC(REWRITE_RULE[LENGTH; ADD_CLAUSES]) THEN
   ASM_REWRITE_TAC[LENGTH_REVERSE]]);;

let pmatch_v_of_pat_norest = prove
 (`!envC s pat v env_v env_v'.
     pmatch envC s pat v env_v = Match env_v' ==>
     pat_without_Pref_Pas pat ==>
     ?insts wildcards.
       env_v' = APPEND (ZIP (pat_bindings pat) (REVERSE insts)) env_v /\
       v_of_pat_norest envC pat insts wildcards = SOME v`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP (CONJUNCT1 pmatch_v_of_pat)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`insts:v list`; `wildcards:v list`] THEN
  ASM_REWRITE_TAC[v_of_pat_norest_def] THEN CAKE_REWRITE_TAC[]);;

(* The nested ifs corresponding to a list of patterns *)

let cf_cases_def = cake_def
  `(cf_cases (v:v) (nomatch_exn:v) [] (env:v sem_env) (H:hprop) (Q:res->hprop) <=>
      cf_local (\H Q. H ==>> Q (cf_Exn nomatch_exn)) H Q) /\
   (cf_cases v nomatch_exn (CONS (pat,row_cf) rows) env H Q <=>
      cf_local (\H Q.
        ((if (?insts wildcards.
                v_of_pat_norest (sem_env_c env) pat insts wildcards = SOME v)
          then (!insts wildcards.
                  v_of_pat_norest (sem_env_c env) pat insts wildcards = SOME v ==>
                  can_pmatch_all (sem_env_c env) [] (MAP FST rows) v /\
                  row_cf (cf_extend_env (REVERSE (pat_bindings pat)) insts env) H Q)
          else cf_cases v nomatch_exn rows env H Q) /\
         (!s. validate_pat (sem_env_c env) s pat v (sem_env_v env)))) H Q)`;;

let cf_cases_local = prove
 (`!v nomatch_exn rows env. cf_is_local (cf_cases v nomatch_exn rows env)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `cf_cases v nomatch_exn rows env =
    (\(H:hprop) (Q:res->hprop). cf_cases v nomatch_exn rows env H Q)`
  SUBST1_TAC THENL [REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
  QCASES_ON "rows" THENL
   [ALL_TAC; PAIR_CASES_ON `a0:pat#(v sem_env->hprop->(res->hprop)->bool)`] THEN
  REWRITE_TAC[cf_cases_def] THEN REWRITE_TAC[ETA_AX; local_is_local]);;
