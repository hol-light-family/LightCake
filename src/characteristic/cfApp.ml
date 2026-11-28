(* ========================================================================= *)
(* cfApp: port of HOL4 characteristic/cfAppScript.sml (CakeML v3479).        *)
(* App: [app] is used to give a specification for the application of a      *)
(* value to one or multiple value arguments.  It is in particular used in   *)
(* cf to abstract from the concrete representation of closures.             *)
(*                                                                           *)
(* Notation as in characteristic/cfHeapsBase.ml (STAR for HOL4's star,       *)
(* set_sep_cond for its ampersand and cond, set_sep_emp for emp, star-plus, *)
(* ==>> and ==+> as in HOL4, POSTv a binder); HOL4's ffi_proj is written as *)
(* (FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list) and            *)
(* 'ffi semanticPrimitives$state as (FFI)state.  Names (names.tsv): app and *)
(* app_basic are cfApp_app and cfApp_app_basic (cf defines cf_app), curried *)
(* and spec are cf_curried and cf_spec; HOL4's Arrow and AppReturns are      *)
(* ml_Arrow and ml_AppReturns, its empty_state ml_empty_state, fromList      *)
(* llist_fromList, set set_of_list, EVERY ALL, isPREFIX the infix <<=.       *)
(* HOL4's hpull, hsimpl and instantiate steps are written as plain           *)
(* separation-logic steps; SPLIT_TAC is characteristic/cfHeapsBaseLib.ml's   *)
(* (set reasoning on the SPLIT and SPLIT3 facts among the assumptions).      *)
(* Helpers that are not HOL4 theorems are CF2AAUX_.                          *)
(* ========================================================================= *)

needs "characteristic/cfHeapsBase.ml";;
needs "characteristic/cfHeaps.ml";;
needs "characteristic/cfStore.ml";;
needs "characteristic/cfNormalise.ml";;
needs "hol4/set_sep.ml";;
needs "hol4/llist.ml";;
needs "hol4/lprefix_lub.ml";;
needs "semantics/semanticPrimitives.ml";;
needs "semantics/evaluate.ml";;
needs "semantics/proofs/evaluateProps.ml";;
needs "translator/ml_prog.ml";;
needs "translator/ml_translator.ml";;
needs "characteristic/cfHeapsBaseLib.ml";;

type_invention_error := true;;

(* HOL4: Type state = 'ffi semanticPrimitives$state (cf_state in names.tsv).  HOL Light's *)
(* type abbreviations cannot have type parameters: written out as (FFI)state.            *)

let evaluate_ck_def = cake_def
  `evaluate_ck ck (st:(FFI)state) = evaluate (state_clock_fupd (combin_K ck) st)`;;

let io_prefix_def = cake_def
  `io_prefix (s1:(FFI)state) (s2:(FFI)state) <=>
     ffi_state_io_events (state_ffi s1) <<= ffi_state_io_events (state_ffi s2)`;;

(* in the case cf_Div io: all clocks produce timeout, and io is the limit of the  *)
(* io_events of all states                                                         *)
let evaluate_to_heap_def = cake_def
  `evaluate_to_heap (st:(FFI)state) env exp
      (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) heap (r:res) <=>
     match r with
       cf_Val v ->
         (?ck st'. evaluate_ck ck st env [exp] = (st', Rval [v]) /\
                   state_next_type_stamp st' = state_next_type_stamp st /\
                   state_next_exn_stamp st' = state_next_exn_stamp st /\
                   st2heap p st' = heap)
     | cf_Exn e ->
         (?ck st'. evaluate_ck ck st env [exp] = (st', Rerr (Rraise e)) /\
                   state_next_type_stamp st' = state_next_type_stamp st /\
                   state_next_exn_stamp st' = state_next_exn_stamp st /\
                   st2heap p st' = heap)
     | cf_FFIDiv name conf bytes ->
         (?ck st'.
            evaluate_ck ck st env [exp] =
            (st', Rerr (Rabort (Rffi_error (Final_event (ExtCall name) conf bytes
                                              FFI_diverged)))) /\
            state_next_type_stamp st' = state_next_type_stamp st /\
            state_next_exn_stamp st' = state_next_exn_stamp st /\
            st2heap p st' = heap)
     | cf_Div io ->
         (!ck. ?st'. evaluate_ck ck st env [exp] = (st', Rerr (Rabort Rtimeout_error))) /\
         lprefix_lub
           (IMAGE (\ck. llist_fromList
                          (ffi_state_io_events (state_ffi (FST (evaluate_ck ck st env [exp])))))
                  (:num))
           io`;;

(* [app_basic]: application with one argument *)
let cfApp_app_basic_def = cake_def
  `cfApp_app_basic (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
                   (f:v) (x:v) (H:hprop) (Q:res->hprop) <=>
     !(h_i:heap) (h_k:heap) (st:(FFI)state).
       SPLIT (st2heap p st) (h_i, h_k) ==> H h_i ==>
       ?env exp (r:res) (h_f:heap) (h_g:heap) heap.
         SPLIT3 heap (h_f, h_k, h_g) /\
         do_opapp [f; x] = SOME (env, exp) /\
         Q r h_f /\ evaluate_to_heap st env exp p heap r`;;

let app_basic_local = prove
 (`!f x. cf_is_local
           (cfApp_app_basic (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) f x)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC is_local_prove THEN
  MAP_EVERY X_GEN_TAC [`H:hprop`; `Q:res->hprop`] THEN EQ_TAC THEN
  REWRITE_TAC[local_elim] THEN REWRITE_TAC[cf_local_def] THEN DISCH_TAC THEN
  REWRITE_TAC[cfApp_app_basic_def] THEN
  MAP_EVERY X_GEN_TAC [`h_i:heap`; `h_k:heap`; `st:(FFI)state`] THEN
  REPEAT DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `h_i:heap`) THEN
  ASM_REWRITE_TAC[STAR_def] THEN
  DISCH_THEN(X_CHOOSE_THEN `H1:hprop` (X_CHOOSE_THEN `H2:hprop`
    (X_CHOOSE_THEN `Q1:res->hprop` (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `h_i_1:heap` (X_CHOOSE_THEN `h_i_2:heap` STRIP_ASSUME_TAC))
      STRIP_ASSUME_TAC)))) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`h_i_1:heap`; `h_k UNION h_i_2:heap`; `st:(FFI)state`] o
    REWRITE_RULE[cfApp_app_basic_def]) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [SPLIT_TAC; ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`env:v sem_env`; `exp:exp`; `r:res`; `h_f:heap`; `h_g:heap`;
                       `heap:heap`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`r:res`; `h_f UNION h_i_2:heap`] o
    REWRITE_RULE[SEP_IMPPOST_def; STARPOST_def; SEP_IMP_def]) THEN
  REWRITE_TAC[STAR_def] THEN ANTS_TAC THENL
   [MAP_EVERY EXISTS_TAC [`h_f:heap`; `h_i_2:heap`] THEN ASM_REWRITE_TAC[] THEN
    SPLIT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`h_f':heap`; `h_g':heap`] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`env:v sem_env`; `exp:exp`; `r:res`; `h_f':heap`;
                        `h_g' UNION h_g:heap`; `heap:heap`] THEN
  ASM_REWRITE_TAC[] THEN SPLIT_TAC);;

(* [app]: n-ary application *)
let cfApp_app_def = cake_def
  `(cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) (f:v) ([]:v list)
              (H:hprop) (Q:res->hprop) <=> F) /\
   (cfApp_app p f [x] H Q <=> cfApp_app_basic p f x H Q) /\
   (cfApp_app p f (CONS x xs) H Q <=>
      cfApp_app_basic p f x H
        (POSTv g. SEP_EXISTS H'. H' STAR set_sep_cond (cfApp_app p g xs H' Q)))`;;

let app_alt_ind = prove
 (`!f xs x H Q.
     ~(xs = []) ==>
     (cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) f
                (APPEND xs [x]) H Q <=>
      cfApp_app p f xs H
        (POSTv g. SEP_EXISTS H'. H' STAR set_sep_cond (cfApp_app_basic p g x H' Q)))`,
  HOL4_INDUCT_ON "xs" THEN FS[] THEN REPEAT STRIP_TAC THEN
  QCASES_ON "xs" THEN FS[cfApp_app_def; APPEND]);;

let app_alt_ind_w = prove
 (`!f xs x H Q.
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) f
               (APPEND xs [x]) H Q ==>
     ~(xs = []) ==>
     cfApp_app p f xs H
       (POSTv g. SEP_EXISTS H'. H' STAR set_sep_cond (cfApp_app_basic p g x H' Q))`,
  REPEAT STRIP_TAC THEN RFS[app_alt_ind]);;

let app_ge_2_unfold = prove
 (`!f x xs H Q.
     ~(xs = []) ==>
     (cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) f
                (CONS x xs) H Q <=>
      cfApp_app_basic p f x H
        (POSTv g. SEP_EXISTS H'. H' STAR set_sep_cond (cfApp_app p g xs H' Q)))`,
  REPEAT STRIP_TAC THEN QCASES_ON "xs" THEN FS[cfApp_app_def]);;

let app_ge_2_unfold_extens = prove
 (`!f x xs.
     ~(xs = []) ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) f (CONS x xs) =
     \H Q. cfApp_app_basic p f x H
             (POSTv g. SEP_EXISTS H'. H' STAR set_sep_cond (cfApp_app p g xs H' Q))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN ASM_SIMP_TAC[app_ge_2_unfold]);;

(* Weaken-frame-gc for [app]; auxiliary lemma for [app_local] *)

(* helper: the frame H2 moves into an existential precondition with a pure part *)
let CF2AAUX_SEP_EXISTS_cond_frame = prove
 (`!(P:hprop->bool) (Q:hprop->bool) (H2:hprop).
     (!H'. P H' ==> Q (H' STAR H2)) ==>
     (SEP_EXISTS H'. H' STAR set_sep_cond (P H')) STAR H2 ==>>
     (SEP_EXISTS H'. H' STAR set_sep_cond (Q H'))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!(H':hprop) c. (H' STAR set_sep_cond c) STAR H2 =
                               (H' STAR H2) STAR set_sep_cond c` ASSUME_TAC THENL
   [MESON_TAC[STAR_ASSOC; STAR_COMM]; ALL_TAC] THEN
  ASM_REWRITE_TAC[SEP_CLAUSES; SEP_IMP_def; SEP_EXISTS_THM; cond_STAR] THEN
  ASM_MESON_TAC[]);;

let app_wgframe = prove
 (`!f xs H H1 H2 Q1 Q.
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) f xs H1 Q1 ==>
     H ==>> H1 STAR H2 ==>
     Q1 *+ H2 ==+> Q *+ cf_GC ==>
     cfApp_app p f xs H Q`,
  HOL4_INDUCT_ON "xs" THENL [REWRITE_TAC[cfApp_app_def]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `xs:v list = []` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[cfApp_app_def]) THEN
    REWRITE_TAC[cfApp_app_def] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] local_frame_gc) THEN
    MAP_EVERY EXISTS_TAC [`H1:hprop`; `H2:hprop`; `Q1:res->hprop`] THEN
    ASM_REWRITE_TAC[app_basic_local];
    ALL_TAC] THEN
  QPAT_X_ASSUM "cfApp_app p f (CONS h xs) H1 Q1" MP_TAC THEN
  SIMP_TAC[app_ge_2_unfold; ASSUME `~(xs:v list = [])`] THEN DISCH_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] local_frame) THEN
  QEXISTS_TAC "H1" THEN QEXISTS_TAC "H2" THEN
  QEXISTS_TAC "POSTv g. SEP_EXISTS H'. H' STAR set_sep_cond (cfApp_app p g xs H' Q1)" THEN
  ASM_REWRITE_TAC[app_basic_local] THEN
  REWRITE_TAC[SEP_IMPPOST_def; STARPOST_def] THEN X_GEN_TAC `r:res` THEN
  QCASES_ON "r" THEN SIMP[] THEN
  TRY(SIMP[SEP_CLAUSES; SEP_IMP_def; SEP_F_def] THEN NO_TAC) THEN
  MATCH_MP_TAC CF2AAUX_SEP_EXISTS_cond_frame THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(QSPECL_THEN ["a"; "H' STAR H2"; "H'"; "H2"; "Q1"; "Q"] MP_TAC) THEN
  ASM_REWRITE_TAC[SEP_IMP_REFL]);;

let app_weaken = prove
 (`!f xs H Q Q'.
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) f xs H Q ==>
     Q ==+> Q' ==>
     cfApp_app p f xs H Q'`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`f:v`; `xs:v list`; `H:hprop`; `H:hprop`; `set_sep_emp:hprop`;
                `Q:res->hprop`; `Q':res->hprop`] app_wgframe) THEN
  ASM_REWRITE_TAC[SEP_CLAUSES; SEP_IMP_REFL; STARPOST_emp] THEN DISCH_THEN MATCH_MP_TAC THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[SEP_IMPPOST_def; STARPOST_def] THEN
  MESON_TAC[SEP_IMP_TRANS; SEP_IMP_frame_single_l; hsimpl_gc; STAR_COMM]);;

let app_local = prove
 (`!f xs. ~(xs = []) ==>
          cf_is_local
            (cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) f xs)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC is_local_prove THEN
  MAP_EVERY X_GEN_TAC [`H:hprop`; `Q:res->hprop`] THEN
  QCASES_ON "xs" THEN FS[] THEN RENAME1 "CONS x1 xs" THEN QCASES_ON "xs" THENL
   [SUBGOAL_THEN
      `!x. cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) f [x] =
           cfApp_app_basic p f x`
      (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[FUN_EQ_THM; cfApp_app_def]; ALL_TAC] THEN
    MP_TAC(SPECL [`f:v`; `x1:v`] app_basic_local) THEN REWRITE_TAC[cf_is_local_def] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RATOR_CONV) [th]) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  RENAME1 "CONS x1 (CONS x2 xs)" THEN
  SIMP_TAC[app_ge_2_unfold_extens; NOT_CONS_NIL] THEN EQ_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC local_elim THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`f:v`; `x1:v`] app_basic_local) THEN REWRITE_TAC[cf_is_local_def] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (RAND_CONV o RATOR_CONV o RATOR_CONV) [th]) THEN
  REWRITE_TAC[cf_local_def] THEN DISCH_TAC THEN X_GEN_TAC `h:heap` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `h:heap`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `H1:hprop` (X_CHOOSE_THEN `H2:hprop`
    (X_CHOOSE_THEN `Q1:res->hprop` STRIP_ASSUME_TAC))) THEN
  QEXISTS_TAC "H1" THEN QEXISTS_TAC "H2" THEN
  QEXISTS_TAC "POSTv g. SEP_EXISTS H'. H' STAR set_sep_cond (cfApp_app p g (CONS x2 xs) H' Q1)" THEN
  ASM_REWRITE_TAC[SEP_IMPPOST_def; STARPOST_def] THEN X_GEN_TAC `r:res` THEN
  QCASES_ON "r" THEN SIMP[] THEN
  TRY(SIMP[SEP_CLAUSES; SEP_IMP_def; SEP_F_def] THEN NO_TAC) THEN
  MATCH_MP_TAC(MESON[SEP_IMP_TRANS; SEP_IMP_frame_single_l; hsimpl_gc; STAR_COMM]
    `!X Y:hprop. X ==>> Y ==> X ==>> Y STAR cf_GC`) THEN
  MATCH_MP_TAC CF2AAUX_SEP_EXISTS_cond_frame THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:v`; `CONS x2 xs:v list`; `H' STAR H2:hprop`; `H':hprop`; `H2:hprop`;
                `Q1:res->hprop`; `Q:res->hprop`] app_wgframe) THEN
  ASM_REWRITE_TAC[SEP_IMP_REFL]);;

(* [curried (p:'ffi ffi_proj) n f] states that [f] is curried [n] times *)
let cf_curried_def = cake_def
  `cf_curried (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) (n:num) (f:v) <=>
     match n with
       0 -> F
     | SUC 0 -> T
     | SUC n ->
         !x. cfApp_app_basic p f x set_sep_emp
               (POSTv g. set_sep_cond (cf_curried p n g /\
                  !xs H Q.
                    LENGTH xs = n ==>
                    cfApp_app p f (CONS x xs) H Q ==>
                    cfApp_app p g xs H Q))`;;

let curried_ge_2_unfold = prove
 (`!n f.
     n > 1 ==>
     (cf_curried (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) n f <=>
      !x. cfApp_app_basic p f x set_sep_emp
            (POSTv g. set_sep_cond (cf_curried p (PRE n) g /\
                 !xs H Q.
                   LENGTH xs = PRE n ==>
                   cfApp_app p f (CONS x xs) H Q ==> cfApp_app p g xs H Q)))`,
  INDUCT_TAC THENL [ARITH_TAC; ALL_TAC] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [cf_curried_def] THEN SIMP[PRE]);;

let app_basic_SEP_EXISTS = prove
 (`cfApp_app_basic (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) f h
                   (SEP_EXISTS x. (P:A->hprop) x) q <=>
   !x. cfApp_app_basic p f h (P x) q`,
  REWRITE_TAC[cfApp_app_basic_def; SEP_EXISTS_THM; LEFT_IMP_EXISTS_THM] THEN MESON_TAC[]);;

(* HOL4's proof is by complete induction on the length; the case analysis suffices *)
let app_SEP_EXISTS = prove
 (`!args (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) f q (P:A->hprop).
     cfApp_app p f args (SEP_EXISTS x. P x) q <=> !x. cfApp_app p f args (P x) q`,
  GEN_TAC THEN QCASES_ON "args" THEN REWRITE_TAC[cfApp_app_def] THEN
  RENAME1 "CONS x0 t" THEN QCASES_ON "t" THEN
  REWRITE_TAC[cfApp_app_def; app_basic_SEP_EXISTS]);;

(* app_over_app / app_over_take: HOL4's app_partial is inside a comment (not ported) *)

(* ------------------------------------------------------------------------- *)
(* Packaging                                                                 *)
(* ------------------------------------------------------------------------- *)

(* [spec (p:'ffi ffi_proj) f n P] asserts that [curried (p:'ffi ffi_proj) f n] is true *)
(* and that [P] is a valid specification for [f].  Useful for conciseness and tactics. *)
let cf_spec_def = cake_def
  `cf_spec (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) f n P <=>
     cf_curried p n f /\ P`;;

(* ------------------------------------------------------------------------- *)
(* Relating [app] to [_ --> _] from the translator                           *)
(* ------------------------------------------------------------------------- *)

let app_basic_weaken = prove
 (`(!(x:res) (v:heap). P x v ==> Q x v) ==>
   (cfApp_app_basic (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) (v:v) v1
                    (x:hprop) P ==>
    cfApp_app_basic p v v1 x Q)`,
  REWRITE_TAC[cfApp_app_basic_def] THEN MESON_TAC[]);;

(* HOL4: FFI_part_NOT_IN_store2heap (a cfStore theorem has that name too) *)
let cfApp_FFI_part_NOT_IN_store2heap = prove
 (`~(cf_FFI_part x1 x2 x3 x4 IN store2heap refs)`,
  REWRITE_TAC[store2heap_def; FFI_part_NOT_IN_store2heap_aux]);;

let FFI_full_NOT_IN_store2heap = prove
 (`~(cf_FFI_full x1 IN store2heap refs)`,
  REWRITE_TAC[store2heap_def; FFI_full_NOT_IN_store2heap_aux]);;

let FFI_split_NOT_IN_store2heap = prove
 (`~(cf_FFI_split IN store2heap refs)`,
  REWRITE_TAC[store2heap_def; FFI_split_NOT_IN_store2heap_aux]);;

let store2heap_aux_MAPi = prove
 (`!n s. store2heap_aux n s = set_of_list (MAPi (\i v. cf_Mem (n + i) v) s)`,
  HOL4_INDUCT_ON "s" THEN RW[store2heap_aux_def; MAPi_DEF; o_DEF; ADD1] THEN
  REWRITE_TAC[ARITH_RULE `(n + 1) + i = (n + i) + 1`]);;

let store2heap_MAPi = prove
 (`store2heap s = set_of_list (MAPi cf_Mem s)`,
  REWRITE_TAC[store2heap_def; store2heap_aux_MAPi; ADD_CLAUSES; ETA_AX]);;

let store2heap_aux_append_many = prove
 (`!s n x.
     store2heap_aux n (APPEND s x) =
     store2heap_aux (n + LENGTH s) x UNION store2heap_aux n s`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[store2heap_aux_def; APPEND; LENGTH; ADD_CLAUSES; UNION_EMPTY] THEN
  REWRITE_TAC[ARITH_RULE `(n + 1) + l = SUC (n + l)`] THEN SET_TAC[]);;

let store2heap_append_many = prove
 (`!s x. store2heap (APPEND s x) = store2heap s UNION store2heap_aux (LENGTH s) x`,
  REWRITE_TAC[store2heap_def; store2heap_aux_append_many; ADD_CLAUSES; UNION_COMM]);;

let st2heap_with_refs_append = prove
 (`st2heap (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
           (state_refs_fupd (combin_K (APPEND r1 r2)) st) =
   st2heap p (state_refs_fupd (combin_K r1) st) UNION store2heap_aux (LENGTH r1) r2`,
  SIMP[st2heap_def; store2heap_append_many] THEN SET_TAC[]);;

let POSTv_cond = prove
 (`(POSTv v. set_sep_cond (f v)) r h <=> ?v. r = cf_Val v /\ f v /\ h = {}`,
  QCASES_ON "r" THEN SIMP[set_sep_cond_def] THEN MESON_TAC[]);;

(* HOL4 rebinds dec_clock_def (evaluate) and evaluate_empty_state_IMP (ml_translator) *)
(* here; both have those names already.                                               *)

(* helper: the store part and the ffi part of a heap are disjoint *)
let CF2AAUX_store2heap_ffi2heap_DISJOINT = prove
 (`!l (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) f.
     DISJOINT (store2heap l) (ffi2heap p f)`,
  REWRITE_TAC[IN_DISJOINT; NOT_EXISTS_THM] THEN REPEAT GEN_TAC THEN QCASES_ON "x" THEN
  REWRITE_TAC[Mem_NOT_IN_ffi2heap; cfApp_FFI_part_NOT_IN_store2heap;
              FFI_full_NOT_IN_store2heap; FFI_split_NOT_IN_store2heap]);;

let SPLIT_st2heap_length_leq = prove
 (`SPLIT (st2heap (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) s')
         (st2heap p s, h_g) /\
   LENGTH (state_refs s) <= LENGTH (state_refs s') /\ state_ffi s' = state_ffi s ==>
   state_refs s <<= state_refs s'`,
  REWRITE_TAC[SPLIT_def; st2heap_def] THEN STRIP_TAC THEN
  SUBGOAL_THEN `store2heap (state_refs (s':(FFI)state)) =
                store2heap (state_refs (s:(FFI)state)) UNION h_g` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`state_refs (s:(FFI)state)`;
                   `p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)`;
                   `state_ffi (s:(FFI)state)`] CF2AAUX_store2heap_ffi2heap_DISJOINT) THEN
    MP_TAC(ISPECL [`state_refs (s':(FFI)state)`;
                   `p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)`;
                   `state_ffi (s:(FFI)state)`] CF2AAUX_store2heap_ffi2heap_DISJOINT) THEN
    REPEAT(POP_ASSUM MP_TAC) THEN SET_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IS_PREFIX_APPEND] THEN
  EXISTS_TAC `DROP (LENGTH (state_refs (s:(FFI)state))) (state_refs (s':(FFI)state))` THEN
  REWRITE_TAC[LIST_EQ_REWRITE; LENGTH_APPEND; LENGTH_DROP] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `n < LENGTH (state_refs (s:(FFI)state))` THENL
   [ASM_SIMP_TAC[EL_APPEND1] THEN
    MATCH_MP_TAC store2heap_IN_EL THEN ASM_REWRITE_TAC[IN_UNION] THEN DISJ1_TAC THEN
    REWRITE_TAC[store2heap_MAPi; IN_SET_OF_LIST; MEM_MAPi] THEN ASM_MESON_TAC[];
    ASM_SIMP_TAC[EL_APPEND2; GSYM NOT_LT] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) EL_DROP o rand o snd) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN DISCH_THEN SUBST1_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC]);;

let forall_cases = prove
 (`(!x. P x) <=>
   (!x1 x2. P (cf_Mem x1 x2)) /\
   P cf_FFI_split /\
   (!x3 x4 x2 x1. P (cf_FFI_part x1 x2 x3 x4)) /\
   (!x1. P (cf_FFI_full x1))`,
  EQ_TAC THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN QCASES_ON "x" THEN
  ASM_REWRITE_TAC[]);;

let SPLIT_UNION_IMP_SUBSET = prove
 (`SPLIT (x:A->bool) (y UNION y1,y2) ==> y1 SUBSET x`,
  REWRITE_TAC[SPLIT_def] THEN SET_TAC[]);;

let FILTER_ffi_has_index_in_EQ_NIL = prove
 (`~(MEM n xs) /\ ALL (ffi_has_index_in xs) ys ==>
   FILTER (ffi_has_index_in [n]) ys = []`,
  REWRITE_TAC[FILTER_EQ_NIL; GSYM ALL_MEM] THEN STRIP_TAC THEN
  X_GEN_TAC `e:io_event` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:io_event`) THEN ASM_REWRITE_TAC[] THEN
  QCASES_ON "e" THEN RENAME1 "IO_event f conf ws" THEN QCASES_ON "f" THEN
  REWRITE_TAC[ffi_has_index_in_def; MEM] THEN ASM_MESON_TAC[]);;

(* HOL4's proof is by induction on ys; here FILTER (ffi_has_index_in [x]) l is      *)
(* FILTER (ffi_has_index_in [x]) (FILTER (ffi_has_index_in xs) l) when MEM x xs.     *)
let FILTER_ffi_has_index_in_MEM = prove
 (`!ys zs xs x.
     MEM x xs /\
     FILTER (ffi_has_index_in xs) ys = FILTER (ffi_has_index_in xs) zs ==>
     FILTER (ffi_has_index_in [x]) ys = FILTER (ffi_has_index_in [x]) zs`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!l. FILTER (ffi_has_index_in [x]) l =
                    FILTER (ffi_has_index_in [x]) (FILTER (ffi_has_index_in xs) l)`
    (fun th -> ONCE_REWRITE_TAC[th] THEN ASM_REWRITE_TAC[]) THEN
  GEN_TAC THEN REWRITE_TAC[FILTER_FILTER] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `e:io_event` THEN
  QCASES_ON "e" THEN RENAME1 "IO_event f conf ws" THEN QCASES_ON "f" THEN
  REWRITE_TAC[ffi_has_index_in_def; MEM] THEN ASM_MESON_TAC[]);;

let LENGTH_FILTER_EQ_IMP_EMPTY = prove
 (`!xs l.
     (!io_ev. MEM io_ev l ==> ?s bs bs'. io_ev = IO_event (ExtCall s) bs bs') /\
     (!n. LENGTH (FILTER (ffi_has_index_in [n]) (APPEND xs l)) =
          LENGTH (FILTER (ffi_has_index_in [n]) xs)) ==>
     l = []`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[FILTER_APPEND; LENGTH_APPEND; ARITH_RULE `a + b = a <=> b = 0`;
              LENGTH_EQ_NIL; FILTER_EQ_NIL; GSYM ALL_MEM] THEN
  QCASES_ON "l" THEN REWRITE_TAC[MEM; NOT_CONS_NIL] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPEC `a0:io_event`) ASSUME_TAC) THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`s:mlstring`; `IO_event (ExtCall s) bs bs'`]) THEN
  REWRITE_TAC[ffi_has_index_in_def; MEM]);;

let IN_DISJOINT_LEMMA1 = prove
 (`!s. (x:A) IN h_g /\ DISJOINT s h_g ==> ~(x IN s)`,
  SET_TAC[]);;

let FFI_part_EXISTS = prove
 (`parts_ok s1 ((p0:FFI->(mlstring,ffi)fmap),(p1:((mlstring)list#ffi_next)list)) /\
   parts_ok s2 (p0,p1) /\
   cf_FFI_part x1 x2 x3 x4 IN ffi2heap (p0,p1) s1 ==>
   ?y1 y2 y4. cf_FFI_part y1 y2 x3 y4 IN ffi2heap (p0,p1) s2`,
  STRIP_TAC THEN FS[ffi2heap_def; IN_INSERT; IN_ELIM_THM] THEN
  QPAT_X_ASSUM "parts_ok s2 _" (MP_TAC o REWRITE_RULE[parts_ok_def]) THEN
  ASM_MESON_TAC[]);;

(* helper: the members of a list of FST names occur in the flattened names *)
let CF2AAUX_FLAT_MAP_FST_MEM = prove
 (`!t (x:A list) (y:B) e. MEM (x,y) t /\ MEM e x ==> MEM e (FLAT (MAP FST t))`,
  REWRITE_TAC[MEM_FLAT; MEM_MAP] THEN MESON_TAC[FST]);;

(* HOL4: ALL_DISTINCT_FLAT_MEM_IMP (cf has a theorem of that name too) *)
let cfApp_ALL_DISTINCT_FLAT_MEM_IMP = prove
 (`!p1 (x:A list) (x2:B) y2.
     ALL_DISTINCT (FLAT (MAP FST p1)) /\ ~(x = []) /\
     MEM (x,x2) p1 /\ MEM (x,y2) p1 ==> x2 = y2`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM; MAP; FLAT; ALL_DISTINCT_APPEND] THEN
  REPEAT GEN_TAC THEN PAIR_CASES_ON `h:A list#B` THEN
  REWRITE_TAC[FST; PAIR_EQ] THEN QCASES_ON "x" THEN REWRITE_TAC[NOT_CONS_NIL] THEN
  STRIP_TAC THEN ASM_MESON_TAC[CF2AAUX_FLAT_MAP_FST_MEM; MEM; NOT_CONS_NIL]);;

let FFI_part_11 = prove
 (`parts_ok s1 ((p0:FFI->(mlstring,ffi)fmap),(p1:((mlstring)list#ffi_next)list)) /\
   parts_ok s2 (p0,p1) /\
   cf_FFI_part x1 x2 x3 x4 IN ffi2heap (p0,p1) s1 /\
   cf_FFI_part y1 y2 x3 y4 IN ffi2heap (p0,p1) s1 ==>
   x1 = y1 /\ x2 = y2 /\ x4 = y4`,
  STRIP_TAC THEN FS[ffi2heap_def; IN_INSERT; IN_ELIM_THM] THEN
  QPAT_X_ASSUM "parts_ok s1 _" (STRIP_ASSUME_TAC o REWRITE_RULE[parts_ok_def]) THEN
  CONJ_TAC THENL
   [QCASES_ON "x3" THEN FS[MEM] THEN ASM_MESON_TAC[option_INJ];
    ASM_MESON_TAC[cfApp_ALL_DISTINCT_FLAT_MEM_IMP]]);;
(* helper: when the ffi part of one heap is included in the ffi part of another, the  *)
(* io events of every port are the same                                              *)
let CF2AAUX_ffi2heap_SUBSET_FILTER = prove
 (`!p0 p1 (f:(FFI)ffi_state) f'.
     (!x. x IN ffi2heap ((p0:FFI->(mlstring,ffi)fmap),(p1:((mlstring)list#ffi_next)list)) f ==>
          x IN ffi2heap (p0,p1) f') ==>
     !n. FILTER (ffi_has_index_in [n]) (ffi_state_io_events f') =
         FILTER (ffi_has_index_in [n]) (ffi_state_io_events f)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ffi2heap_def] THEN
  ASM_CASES_TAC `parts_ok (f:(FFI)ffi_state)
                   ((p0:FFI->(mlstring,ffi)fmap),(p1:((mlstring)list#ffi_next)list))` THEN
  ASM_CASES_TAC `parts_ok (f':(FFI)ffi_state)
                   ((p0:FFI->(mlstring,ffi)fmap),(p1:((mlstring)list#ffi_next)list))` THEN
  ASM_REWRITE_TAC[] THENL
   [ALL_TAC;
    DISCH_THEN(MP_TAC o SPEC `cf_FFI_split`) THEN
    REWRITE_TAC[IN_INSERT; IN_SING; distinctness "heap_part"];
    DISCH_THEN(MP_TAC o SPEC `cf_FFI_full (ffi_state_io_events (f:(FFI)ffi_state))`) THEN
    REWRITE_TAC[IN_INSERT; IN_SING; IN_ELIM_THM; distinctness "heap_part"];
    DISCH_THEN(MP_TAC o SPEC `cf_FFI_full (ffi_state_io_events (f:(FFI)ffi_state))`) THEN
    REWRITE_TAC[IN_SING; injectivity "heap_part"] THEN SIMP_TAC[]] THEN
  DISCH_TAC THEN X_GEN_TAC `n:mlstring` THEN
  ASM_CASES_TAC `MEM (n:mlstring) (FLAT (MAP FST (p1:((mlstring)list#ffi_next)list)))` THENL
   [ALL_TAC;
    MATCH_MP_TAC(MESON[] `a = [] /\ b = [] ==> a = (b:io_event list)`) THEN CONJ_TAC THEN
    MATCH_MP_TAC(GEN_ALL FILTER_ffi_has_index_in_EQ_NIL) THEN
    EXISTS_TAC `FLAT (MAP FST (p1:((mlstring)list#ffi_next)list))` THEN
    ASM_MESON_TAC[parts_ok_def]] THEN
  SUBGOAL_THEN `?ns u. MEM (ns,u) (p1:((mlstring)list#ffi_next)list) /\ MEM (n:mlstring) ns`
    STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[MEM_FLAT; MEM_MAP; EXISTS_PAIR_THM]) THEN
    REWRITE_TAC[FST] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?s. !m. MEM m ns ==>
                        FLOOKUP ((p0:FFI->(mlstring,ffi)fmap)
                                   (ffi_state_ffi_state (f:(FFI)ffi_state))) m =
                        SOME (s:ffi)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[parts_ok_def]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `cf_FFI_part s u ns
                   (FILTER (ffi_has_index_in ns) (ffi_state_io_events (f:(FFI)ffi_state)))`) THEN
  REWRITE_TAC[IN_INSERT; IN_ELIM_THM; distinctness "heap_part"; injectivity "heap_part"] THEN
  ANTS_TAC THENL
   [MAP_EVERY EXISTS_TAC [`s:ffi`; `u:ffi_next`; `ns:mlstring list`;
      `FILTER (ffi_has_index_in ns) (ffi_state_io_events (f:(FFI)ffi_state))`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[MEM];
    ALL_TAC] THEN
  STRIP_TAC THEN MATCH_MP_TAC FILTER_ffi_has_index_in_MEM THEN
  EXISTS_TAC `ns:mlstring list` THEN ASM_MESON_TAC[]);;

(* HOL4's proof shows that both heaps have the same FFI parts (FFI_part_EXISTS,      *)
(* FFI_part_11); the inclusion of the ffi part of st in that of st' suffices here.  *)
let SPLIT_st2heap_ffi = prove
 (`SPLIT (st2heap (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) st')
         (st2heap p st, h_g) ==>
   !n. FILTER (ffi_has_index_in [n]) (ffi_state_io_events (state_ffi st')) =
       FILTER (ffi_has_index_in [n]) (ffi_state_io_events (state_ffi st))`,
  PAIR_CASES_ON `p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)` THEN
  REWRITE_TAC[SPLIT_def; st2heap_def] THEN STRIP_TAC THEN
  MATCH_MP_TAC CF2AAUX_ffi2heap_SUBSET_FILTER THEN
  QEXISTS_TAC "p0" THEN QEXISTS_TAC "p1" THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~((x:heap_part) IN store2heap (state_refs (st':(FFI)state)))` ASSUME_TAC THENL
   [QCASES_ON "x" THEN
    REWRITE_TAC[cfApp_FFI_part_NOT_IN_store2heap; FFI_full_NOT_IN_store2heap;
                FFI_split_NOT_IN_store2heap] THEN
    ASM_MESON_TAC[Mem_NOT_IN_ffi2heap];
    ASM SET_TAC[]]);;

(* helper: the references allocated after the store of st are not in st2heap p st *)
let CF2AAUX_st2heap_store2heap_aux_DISJOINT = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) (st:(FFI)state) l.
     DISJOINT (st2heap p st) (store2heap_aux (LENGTH (state_refs st)) l)`,
  REWRITE_TAC[IN_DISJOINT; NOT_EXISTS_THM; st2heap_def; IN_UNION] THEN
  REPEAT GEN_TAC THEN QCASES_ON "x" THEN
  REWRITE_TAC[FFI_split_NOT_IN_store2heap_aux; FFI_part_NOT_IN_store2heap_aux;
              FFI_full_NOT_IN_store2heap_aux; Mem_NOT_IN_ffi2heap] THEN
  STRIP_TAC THEN IMP_RES_TAC store2heap_IN_LENGTH THEN
  IMP_RES_TAC store2heap_aux_IN_bound THEN ASM_ARITH_TAC);;

let Arrow_IMP_app_basic = prove
 (`ml_Arrow (a:A->v->bool) (b:B->v->bool) f v ==>
   !x v1. a x v1 ==>
     cfApp_app_basic (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) v v1
       set_sep_emp (POSTv v. set_sep_cond (b (f x) v))`,
  REWRITE_TAC[ml_Arrow_def; ml_AppReturns_def; cfApp_app_basic_def; set_sep_emp_def] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SPLIT_emp1]) THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:A`; `v1:v`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `state_refs (st:(FFI)state)`) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`env:v sem_env`; `exp:exp`; `refs':(v store_v)list`; `u:v`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP evaluate_empty_state_IMP) THEN
  REWRITE_TAC[eval_rel_def] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
    [`env:v sem_env`; `exp:exp`; `cf_Val u`; `{}:heap`;
     `store2heap_aux (LENGTH (state_refs (st:(FFI)state))) refs'`;
     `st2heap (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
        (state_clock_fupd (combin_K ck2)
          (state_refs_fupd (combin_K (APPEND (state_refs st) refs')) (st:(FFI)state)))`] THEN
  SUBGOAL_THEN `state_refs_fupd (combin_K (state_refs st)) (st:(FFI)state) = st` ASSUME_TAC THENL
   [SIMP[RECORD_SELFID_ss]; ALL_TAC] THEN
  ASM_REWRITE_TAC[SPLIT3_emp1; st2heap_clock; st2heap_with_refs_append] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SPLIT_def; CF2AAUX_st2heap_store2heap_aux_DISJOINT];
    SIMP[set_sep_cond_def];
    REWRITE_TAC[evaluate_to_heap_def; evaluate_ck_def] THEN SIMP[] THEN
    QEXISTS_TAC "ck1" THEN ASM_REWRITE_TAC[] THEN
    SIMP[st2heap_clock; st2heap_with_refs_append]]);;

(* HOL4's proof splits do_app into all its cases; do_app_ffi_changed (semanticPrimitives- *)
(* Props) gives the one case that changes the ffi state.                                  *)
let do_app_io_events_ExtCall = prove
 (`do_app (refs,(ffi:(FFI)ffi_state)) op vs = SOME ((refs',ffi'),r) ==>
   ?l. ffi_state_io_events ffi' = APPEND (ffi_state_io_events ffi) l /\
       !io_ev. MEM io_ev l ==> ?s bs bs'. io_ev = IO_event (ExtCall s) bs bs'`,
  STRIP_TAC THEN ASM_CASES_TAC `ffi:(FFI)ffi_state = ffi'` THENL
   [EXISTS_TAC `[]:io_event list` THEN ASM_REWRITE_TAC[APPEND_NIL; MEM];
    MP_TAC(ISPECL [`refs:(v store_v)list`; `ffi:(FFI)ffi_state`; `op:op`; `vs:v list`;
                   `refs':(v store_v)list`; `ffi':(FFI)ffi_state`; `r:(v,v)result`]
                  do_app_ffi_changed) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `[IO_event (ExtCall s) (MAP (\c. word (ORD c)) (explode conf)) (ZIP ws ws')]` THEN
    REWRITE_TAC[MEM] THEN MESON_TAC[]]);;

(* HOL4 proves evaluate_ExtCall by an induction on evaluate in that form.  Here the       *)
(* induction shows that evaluation leaves the events that are not ExtCall events as they  *)
(* are (the FILTER below), with evaluateProps' tactics for such inductions (those of      *)
(* evaluate_call_FFI_rel); evaluate_ExtCall follows.                                       *)

(* helper: do_app adds ExtCall events only: the other events stay the same *)
let CF2AAUX_do_app_FILTER_ExtCall = prove
 (`do_app (refs,(ffi:(FFI)ffi_state)) op vs = SOME ((refs',ffi'),r) ==>
   FILTER (\ev. ~(?n bs bs'. ev = IO_event (ExtCall n) bs bs')) (ffi_state_io_events ffi') =
   FILTER (\ev. ~(?n bs bs'. ev = IO_event (ExtCall n) bs bs')) (ffi_state_io_events ffi)`,
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP do_app_io_events_ExtCall) THEN
  ASM_REWRITE_TAC[FILTER_APPEND] THEN GEN_REWRITE_TAC RAND_CONV [GSYM APPEND_NIL] THEN
  REWRITE_TAC[APPEND_LCANCEL; FILTER_EQ_NIL; GSYM ALL_MEM] THEN ASM_MESON_TAC[]);;

(* helper: so does evaluation *)
let CF2AAUX_evaluate_FILTER_ExtCall = prove
 (`(!(s:(FFI)state) e p s' r. evaluate s e p = (s',r) ==>
      FILTER (\ev. ~(?n bs bs'. ev = IO_event (ExtCall n) bs bs'))
        (ffi_state_io_events (state_ffi s')) =
      FILTER (\ev. ~(?n bs bs'. ev = IO_event (ExtCall n) bs bs'))
        (ffi_state_io_events (state_ffi s))) /\
   (!(s:(FFI)state) e v pes errv s' r. evaluate_match s e v pes errv = (s',r) ==>
      FILTER (\ev. ~(?n bs bs'. ev = IO_event (ExtCall n) bs bs'))
        (ffi_state_io_events (state_ffi s')) =
      FILTER (\ev. ~(?n bs bs'. ev = IO_event (ExtCall n) bs bs'))
        (ffi_state_io_events (state_ffi s))) /\
   (!(s:(FFI)state) e p s' r. evaluate_decs s e p = (s',r) ==>
      FILTER (\ev. ~(?n bs bs'. ev = IO_event (ExtCall n) bs bs'))
        (ffi_state_io_events (state_ffi s')) =
      FILTER (\ev. ~(?n bs bs'. ev = IO_event (ExtCall n) bs bs'))
        (ffi_state_io_events (state_ffi s)))`,
  MATCH_MP_TAC full_evaluate_ind THEN REPEAT CONJ_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN
  EVPROPSAUX_HYP_SPLIT2_TAC [dec_clock_def] THEN EVPROPSAUX_DO_EVAL_RES_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE EVPROPSAUX_REC_RW) THEN
  REPEAT(FIRST_X_ASSUM(ASSUME_TAC o MATCH_MP CF2AAUX_do_app_FILTER_ExtCall)) THEN
  ASM_REWRITE_TAC EVPROPSAUX_REC_RW);;

(* helper: the events l appended to a are ExtCall events when the other events of a ++ l *)
(* are those of a                                                                        *)
let CF2AAUX_FILTER_ExtCall_APPEND = prove
 (`!a l io_ev.
     FILTER (\ev. ~(?n bs bs'. ev = IO_event (ExtCall n) bs bs')) (APPEND a l) =
     FILTER (\ev. ~(?n bs bs'. ev = IO_event (ExtCall n) bs bs')) a /\ MEM io_ev l ==>
     ?s bs bs'. io_ev = IO_event (ExtCall s) bs bs'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FILTER_APPEND] THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV) [GSYM APPEND_NIL] THEN
  REWRITE_TAC[APPEND_LCANCEL; FILTER_EQ_NIL; GSYM ALL_MEM] THEN MESON_TAC[]);;

let evaluate_ExtCall = prove
 (`(!(st:(FFI)state) env exp l io_ev.
      !st' res. evaluate st env exp = (st',res) /\
        ffi_state_io_events (state_ffi st') = APPEND (ffi_state_io_events (state_ffi st)) l /\
        MEM io_ev l ==>
        ?s bs bs'. io_ev = IO_event (ExtCall s) bs bs') /\
   (!(st:(FFI)state) env v pes err_v st' res l io_ev.
      evaluate_match st env v pes err_v = (st',res) /\
      ffi_state_io_events (state_ffi st') = APPEND (ffi_state_io_events (state_ffi st)) l /\
      MEM io_ev l ==>
      ?s bs bs'. io_ev = IO_event (ExtCall s) bs bs') /\
   (!(st:(FFI)state) env d st' res l io_ev.
      evaluate_decs st env d = (st',res) /\
      ffi_state_io_events (state_ffi st') = APPEND (ffi_state_io_events (state_ffi st)) l /\
      MEM io_ev l ==>
      ?s bs bs'. io_ev = IO_event (ExtCall s) bs bs')`,
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC CF2AAUX_FILTER_ExtCall_APPEND THEN
  MAP_EVERY EXISTS_TAC [`ffi_state_io_events (state_ffi (st:(FFI)state))`; `l:io_event list`] THEN
  FIRST_X_ASSUM(fun th -> ASM_REWRITE_TAC[SYM th]) THEN
  ASM_MESON_TAC[CF2AAUX_evaluate_FILTER_ExtCall]);;

(* HOL4 instantiates st with empty_state with <| refs := refs; ffi := ffi_st_x |>, a     *)
(* record update that changes the type of the ffi state; here it is the record          *)
(* state_REC 0 refs ffi_st_x 0 0 NONE (clock, refs, ffi, the two stamps, eval_state)    *)
(* of the field values of that update.                                                 *)
let app_basic_IMP_Arrow = prove
 (`(!x v1. a x v1 ==>
      cfApp_app_basic (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) v v1
        set_sep_emp (POSTv v. set_sep_cond (b (f x) v))) ==>
   ml_Arrow (a:A->v->bool) (b:B->v->bool) f v`,
  REWRITE_TAC[ml_Arrow_def; ml_AppReturns_def] THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `v1:v`] THEN DISCH_TAC THEN
  X_GEN_TAC `refs:(v store_v)list` THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:A`; `v1:v`]) THEN
  ASM_REWRITE_TAC[cfApp_app_basic_def; set_sep_emp_def] THEN
  DISCH_THEN(MP_TAC o SPECL
    [`{}:heap`;
     `st2heap (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
        (state_REC 0 refs ffi_st_x 0 0 NONE)`;
     `state_REC 0 refs (ffi_st_x:(FFI)ffi_state) 0 0 NONE`]) THEN
  REWRITE_TAC[SPLIT_emp1; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`env:v sem_env`; `exp:exp`; `r:res`; `h_f:heap`; `h_g:heap`;
                       `heap:heap`] THEN
  REWRITE_TAC[POSTv_cond] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`env:v sem_env`; `exp:exp`] THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[evaluate_to_heap_def; evaluate_ck_def]) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  RULE_ASSUM_TAC(CAKE_REWRITE_RULE[SPLIT3_emp1]) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `ck:num` (X_CHOOSE_THEN `st1:(FFI)state` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  (* the run does no ffi call: its new events would be ExtCall events of a port of the  *)
  (* heap, whose events SPLIT_st2heap_ffi shows to be unchanged                          *)
  SUBGOAL_THEN `state_ffi (st1:(FFI)state) = ffi_st_x` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP (CONJUNCT1 evaluate_io_events_mono_imp)) THEN
    SIMP[io_events_mono_def] THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `l:io_event list` ASSUME_TAC o
                  REWRITE_RULE[IS_PREFIX_APPEND]) THEN
    ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM APPEND_NIL] THEN REWRITE_TAC[APPEND_LCANCEL] THEN
    MATCH_MP_TAC LENGTH_FILTER_EQ_IMP_EMPTY THEN
    EXISTS_TAC `ffi_state_io_events (ffi_st_x:(FFI)ffi_state)` THEN CONJ_TAC THENL
     [SUBGOAL_THEN `state_ffi (state_clock_fupd (combin_K ck)
                      (state_REC 0 refs (ffi_st_x:(FFI)ffi_state) 0 0 NONE)) = ffi_st_x`
        ASSUME_TAC THENL [SIMP[]; ALL_TAC] THEN
      ASM_MESON_TAC[evaluate_ExtCall];
      FIRST_ASSUM(MP_TAC o MATCH_MP SPLIT_st2heap_ffi) THEN SIMP[]];
    ALL_TAC] THEN
  (* the store of the run extends the initial one *)
  SUBGOAL_THEN `?refs1. state_refs (st1:(FFI)state) = APPEND refs refs1` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM IS_PREFIX_APPEND] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] SPLIT_st2heap_length_leq)) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP (CONJUNCT1 evaluate_refs_length_mono)) THEN
    SIMP[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
    [`state_clock_fupd (combin_K ck) (state_REC 0 refs (ffi_st_x:(FFI)ffi_state) 0 0 NONE)`;
     `env:v sem_env`; `[exp:exp]`; `st1:(FFI)state`; `Rval [v']:(v list,v)result`;
     `state_refs_fupd (combin_K refs) ml_empty_state`] evaluate_ffi_etc_intro) THEN
  ASM_REWRITE_TAC[distinctness "result"] THEN SIMP[TR2AUX_ml_empty_state_accessors] THEN
  STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`refs1:(v store_v)list`; `v':v`] THEN
  ASM_REWRITE_TAC[eval_rel_def] THEN SIMP[] THEN
  MAP_EVERY EXISTS_TAC [`ck1:num`; `ck2:num`] THEN ASM_REWRITE_TAC[]);;

(* HOL4: Arrow_eq_app_basic *)
let cf_Arrow_eq_app_basic = prove
 (`ml_Arrow (a:A->v->bool) (b:B->v->bool) f fv <=>
   (!x xv. a x xv ==>
      cfApp_app_basic (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) fv xv
        set_sep_emp (POSTv v'. set_sep_cond (b (f x) v')))`,
  MESON_TAC[Arrow_IMP_app_basic; app_basic_IMP_Arrow]);;
