(* ========================================================================= *)
(* cfDiv_part2_p2: part 2 of the theory part of HOL4                         *)
(* characteristic/cfDivScript.sml (CakeML v3479), HOL4 lines 2467-4821, in   *)
(* HOL4's order, with HOL4's statements and names (doc/names.tsv):           *)
(* the repeat closures (make_stepfun_closure, make_repeat_closure), their    *)
(* soundness and repeat_POSTd0, the FFI_part versions, repeat_POSTd and      *)
(* repeat_POSTe for the repeat function of characteristic/cfDiv.ml, and the  *)
(* llist lemmas LLIST_BISIM_UPTO .. LFLATTEN_LGENLIST_REPEAT with            *)
(* IMP_app_POSTd_one_FFI_part_FLATTEN.  characteristic/cfDiv_part2.ml loads  *)
(* both theory parts.  The proofs follow HOL4's tactic steps with the kit's  *)
(* tactics (cake_hol4_case_names); every local step has a comment.           *)
(* Vocabulary: HOL4's app and app_basic are cfApp_app and cfApp_app_basic,   *)
(* st.clock is state_clock st, st with clock := c is                         *)
(* state_clock_fupd (combin_K c) st, env.v is sem_env_v env, the mlstring    *)
(* literal of x is implode "x", HOL4's separation star, one and & are STAR,  *)
(* set_sep_one and set_sep_cond, GENLIST is list_of_seq, fromList is         *)
(* llist_fromList, [||] is LNIL, LEAST is minimal, EVERY is ALL; HOL4's fs   *)
(* is RFS and its rfs is FS (doc/CONVENTIONS.md, Proofs).  HOL4's            *)
(* ^repeat_clos and ^repeat_body are the terms cfDiv_repeat_clos and         *)
(* cfDiv_repeat_body of cfDiv_part2_p1.ml.  Helpers that are not HOL4's:     *)
(* DIV2AUX_ theorems and cfDiv_ ML values.  Local workarounds of kit         *)
(* differences from HOL4: HOL4_INDUCT_TAC frees a                            *)
(* list head (PAIR_CASES_ON), or fails with a variable free elsewhere        *)
(* (LIST_INDUCT_TAC); SIMP with do_opapp_def and find_recfun_def loops       *)
(* (ONCE find_recfun_def); SIMPR of ==> simplifies the antecedent (DISCH_TAC *)
(* then SIMP); RFS does not use an assumption made by ASSUME_TAC of a closed *)
(* theorem as HOL4's fs (MP_TAC then DISCH_TAC); HOL4 pred_set [simp]        *)
(* theorems missing from the kit's simpset (cfDiv_pred_set_simps,            *)
(* DIV2AUX_IMAGE_applied); HOL4 tactics missing from the kit                 *)
(* (cfDiv_CONJ_ASM2_TAC, cfDiv_IMPL_KEEP_TAC, cfDiv_SPOSE_NOT_THEN); HOL4's  *)
(* metis_tac calls that METIS and MESON do not finish (the facts first, then *)
(* IMP_RES_TAC).                                                             *)
(* ========================================================================= *)

needs "characteristic/cfDiv_part2_p1.ml";;
needs "characteristic/cfDiv.ml";;
needs "characteristic/cf.ml";;
needs "characteristic/cfTacticsLib.ml";;
needs "hol4/llist_part2.ml";;

type_invention_error := true;;

cake_hol4_case_names ();;

(* HOL4: temp_delsimps ["NORMEQ_CONV"] (cfDiv_part2_p1.ml): the kit has no  *)
(* NORMEQ_ss (documented difference), so it is a no-op here as well.        *)

(* HOL4's ^repeat_clos and ^repeat_body (cfDiv_part2_p1.ml binds the terms  *)
(* cfDiv_repeat_clos and cfDiv_repeat_body): the variables repeat_clos and   *)
(* repeat_body of a quotation replaced by them                              *)
let cfDiv_repeat_subst tm =
  vsubst [cfDiv_repeat_clos, `repeat_clos:(mlstring#mlstring#exp)list`;
          cfDiv_repeat_body, `repeat_body:exp`] tm;;

let make_stepfun_closure_def = cake_def
  `make_stepfun_closure env fname farg fbody =
     OPTION_BIND (make_single_app (SOME fname) T fbody) (\gbody.
     SOME (let benv = build_rec_env [(fname,farg,fbody)] env (sem_env_v env) in
           Closure (sem_env_v_fupd (combin_K benv) env) farg gbody))`;;

let make_repeat_closure_def = cake_def (cfDiv_repeat_subst
  `(make_repeat_closure (Recclosure env [(fname,farg,fbody)] name2) =
      OPTION_BIND (make_stepfun_closure env fname farg fbody) (\gclosure.
      SOME (Closure (sem_env_v_fupd (combin_K (nsBind fname gclosure (sem_env_v env))) env) farg
             (App Opapp
                [App Opapp
                   [Letrec repeat_clos (Var (Short (implode "repeat")));
                    Var (Short fname)];
                 Var (Short farg)])))) /\
   (make_repeat_closure _ = NONE)`);;

(* HOL4 [local] *)
let make_single_app_F_unchanged_gen = prove
 (`(!fname allow_fname e e'. make_single_app fname allow_fname e = SOME e'
               /\ allow_fname = F ==> e = e') /\
   (!fname es es'. make_single_apps fname es = SOME es'
               ==> es = es') /\
   (!fname allow_fname pes pes'. make_single_appps fname allow_fname pes = SOME pes'
               /\ allow_fname = F ==> pes = pes') /\
   (!fname recfuns recfuns'. make_single_appr fname recfuns = SOME recfuns'
               ==> recfuns = recfuns')`,
  MATCH_MP_TAC make_single_app_ind THEN
  RW[make_single_app_def] THEN RFS[] THEN
  EVERY_CASE_TAC THEN RFS[] THEN FS[] THEN
  FIRST_X_ASSUM DRULE THEN SIMP[] THEN
  IMP_RES_TAC dest_opapp_eq_single_IMP THEN RFS[]);;

(* HOL4: SIMP_RULE std_ss [] make_single_app_F_unchanged_gen *)
let make_single_app_F_unchanged = prove
 (`(!fname e e'. make_single_app fname F e = SOME e' ==> e = e') /\
   (!fname es es'. make_single_apps fname es = SOME es' ==> es = es') /\
   (!fname pes pes'. make_single_appps fname F pes = SOME pes' ==> pes = pes') /\
   (!fname recfuns recfuns'. make_single_appr fname recfuns = SOME recfuns' ==>
      recfuns = recfuns')`,
  MESON_TAC[make_single_app_F_unchanged_gen]);;

(* HOL4's mk_tyerr_res is polymorphic in the type of the values (A to C)    *)
let mk_tyerr_res_def = cake_def
  `(mk_tyerr_res (Rerr e:(A,B)result) = (Rerr e:(C,B)result)) /\
   (mk_tyerr_res (r:(A,B)result) = (Rerr (Rabort Rtype_error):(C,B)result))`;;

let evaluate_then_tyerr = prove
 (CASE_TERM
  `evaluate (st:(FFI)state) env [then_tyerr e] =
   match evaluate st env [e] with (st,res) -> (st,mk_tyerr_res res)`,
  RFS[evaluate_def; then_tyerr_def] THEN
  EVERY_CASE_TAC THEN RFS[mk_tyerr_res_def]);;
let _ = cake_add_simps [evaluate_then_tyerr];;

let dest_opapp_not_NIL = prove
 (`~(dest_opapp f = SOME (x,[]))`,
  QCASES_ON "f" THEN RFS[dest_opapp_def] THEN
  RENAME_TAC ["App op"] THEN QCASES_ON "op" THEN RFS[dest_opapp_def] THEN
  RFS[list_case_eq; option_case_eq; pair_case_eq]);;
let _ = cake_add_simps [dest_opapp_not_NIL];;

(* kit difference: HOL4's Induct leaves the step goal !h. P (h::pes), which *)
(* FORALL_PROD splits; HOL4_INDUCT_TAC frees h, split by PAIR_CASES_ON      *)
let make_single_appps_MAP_FST = prove
 (`!pes x b pes'.
     make_single_appps x b pes = SOME pes' ==>
     MAP FST pes = MAP FST pes'`,
  HOL4_INDUCT_TAC THENL [ALL_TAC; PAIR_CASES_ON `h:pat#exp`] THEN
  RFS[make_single_app_def; FORALL_PAIR_THM] THEN
  RW[] THEN RFS[] THEN RES_TAC THEN RFS[]);;

(* HOL4's srw_ss has LIST_EQ_ss; the kit's is opt-in: given where HOL4's fs *)
(* needs it (APPEND y [a0'] = [a])                                          *)
let make_single_app_NONE_evaluate = prove
 (CASE_TERM
  `(!fname allow_fname e e' (st:(FFI)state) env.
      make_single_app fname allow_fname e = SOME e' /\ allow_fname
      /\ fname = NONE
      ==> evaluate st env [e']
                = match evaluate st env [e] with
                  (st',res) -> (st', mk_tyerr_res res)) /\
   (!fname es es'.
      make_single_apps fname es = SOME es'
      ==> T) /\
   (!fname allow_fname pes pes' (st:(FFI)state) env v err_v.
      make_single_appps fname allow_fname pes = SOME pes' /\ allow_fname
      /\ fname = NONE
      ==> evaluate_match st env v pes' err_v
                = match evaluate_match st env v pes err_v with
                  (st',res) -> (st', mk_tyerr_res res)) /\
   (!fname recfuns recfuns'.
      make_single_appr fname recfuns = SOME recfuns'
      ==> T)`,
  MATCH_MP_TAC make_single_app_ind THEN REPEAT CONJ_TAC THEN SIMP[] THEN
  TRY (RW[make_single_app_def] THEN RFS[] THEN CASE_TAC THEN RFS[] THEN
       IMP_RES_TAC make_single_app_F_unchanged THEN RFS[] THEN
       RFS[evaluate_def; mk_tyerr_res_def] THEN NO_TAC) THENL
   [RW[make_single_app_def] THEN RFS[] THEN RENAME_TAC ["Raise e2"] THEN
    CASE_TAC THEN RFS[] THEN
    IMP_RES_TAC make_single_app_F_unchanged THEN RFS[] THEN
    RFS[evaluate_def; mk_tyerr_res_def] THEN
    EVERY_CASE_TAC THEN RFS[] THEN HOL4_RVEQ_TAC THEN RFS[mk_tyerr_res_def];
    RW[make_single_app_def] THEN RFS[] THEN RENAME_TAC ["Handle _ _"] THEN
    CASE_TAC THEN RFS[] THEN
    IMP_RES_TAC make_single_app_F_unchanged THEN RFS[] THEN HOL4_RVEQ_TAC THEN
    RFS[evaluate_def; mk_tyerr_res_def] THEN
    EVERY_CASE_TAC THEN RFS[] THEN HOL4_RVEQ_TAC THEN RFS[mk_tyerr_res_def] THEN
    HOL4_RVEQ_TAC THEN
    IMP_RES_TAC make_single_appps_MAP_FST THEN RFS[];
    RW[make_single_app_def] THEN RFS[] THEN RENAME_TAC ["If _ _ _"] THEN
    CASE_TAC THEN RFS[] THEN
    IMP_RES_TAC make_single_app_F_unchanged THEN RFS[] THEN HOL4_RVEQ_TAC THEN
    RFS[evaluate_def; mk_tyerr_res_def] THEN
    EVERY_CASE_TAC THEN RFS[] THEN HOL4_RVEQ_TAC THEN RFS[mk_tyerr_res_def] THEN
    HOL4_RVEQ_TAC THEN
    FS[] THEN
    RFS[do_if_def; COND_CASE_EQ] THEN RFS[] THEN HOL4_RVEQ_TAC THEN
    RENAME_TAC ["evaluate st2"] THEN
    FIRST_X_ASSUM (QSPECL_THEN ["st2"; "env"] STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM (QSPECL_THEN ["st2"; "env"] STRIP_ASSUME_TAC) THEN
    FS[];
    RW[make_single_app_def] THEN RFS[] THEN RENAME_TAC ["Mat _ _"] THEN
    CASE_TAC THEN RFS[] THEN
    IMP_RES_TAC make_single_app_F_unchanged THEN RFS[] THEN HOL4_RVEQ_TAC THEN
    RFS[evaluate_def; mk_tyerr_res_def] THEN
    EVERY_CASE_TAC THEN RFS[] THEN HOL4_RVEQ_TAC THEN RFS[mk_tyerr_res_def] THEN
    HOL4_RVEQ_TAC THEN
    IMP_RES_TAC make_single_appps_MAP_FST THEN RFS[] THEN
    RENAME_TAC ["evaluate_match st2"] THEN
    FIRST_X_ASSUM (QSPECL_THEN ["st2"; "env"; "HD a"; "bind_exn_v"]
      STRIP_ASSUME_TAC) THEN
    FS[];
    RW[make_single_app_def] THEN RFS[] THEN RENAME_TAC ["Let NONE _ _"] THEN
    CASE_TAC THEN RFS[] THEN
    IMP_RES_TAC make_single_app_F_unchanged THEN RFS[] THEN HOL4_RVEQ_TAC THEN
    RFS[evaluate_def; mk_tyerr_res_def] THEN
    EVERY_CASE_TAC THEN RFS[] THEN HOL4_RVEQ_TAC THEN RFS[mk_tyerr_res_def] THEN
    HOL4_RVEQ_TAC THEN
    POP_ASSUM (K ALL_TAC) THEN
    RENAME_TAC ["evaluate st2"] THEN
    RFS[nsOptBind_def] THEN
    FIRST_X_ASSUM (QSPECL_THEN ["st2"; "env"] STRIP_ASSUME_TAC) THEN
    FS[];
    RW[make_single_app_def] THEN RFS[] THEN RENAME_TAC ["Let (SOME _) _ _"] THEN
    CASE_TAC THEN RFS[] THEN
    IMP_RES_TAC make_single_app_F_unchanged THEN RFS[] THEN HOL4_RVEQ_TAC THEN
    RFS[evaluate_def; mk_tyerr_res_def] THEN
    EVERY_CASE_TAC THEN RFS[] THEN HOL4_RVEQ_TAC THEN RFS[mk_tyerr_res_def] THEN
    HOL4_RVEQ_TAC THEN
    POP_ASSUM (K ALL_TAC) THEN
    RENAME_TAC ["evaluate st2"] THEN
    RFS[nsOptBind_def] THEN
    FIRST_X_ASSUM (QSPECL_THEN
      ["st2"; "sem_env_v_fupd (combin_K (nsBind x (HD a) (sem_env_v env))) env"]
      STRIP_ASSUME_TAC) THEN
    FS[];
    RW[make_single_app_def] THEN RFS[] THEN RENAME_TAC ["Letrec _ _"] THEN
    RFS[evaluate_def; mk_tyerr_res_def] THEN
    IMP_RES_TAC make_single_app_F_unchanged THEN RFS[] THEN HOL4_RVEQ_TAC THEN
    CASE_TAC THEN RFS[mk_tyerr_res_def] THEN
    CASE_TAC THEN RFS[mk_tyerr_res_def] THEN HOL4_RVEQ_TAC THEN RFS[];
    RW[] THEN RENAME_TAC ["App _ _"] THEN
    QCASES_ON "dest_opapp (App op es)" THENL
     [RFS[make_single_app_def] THEN HOL4_RVEQ_TAC THEN RFS[] THEN
      IMP_RES_TAC make_single_app_F_unchanged THEN RFS[] THEN HOL4_RVEQ_TAC;
      ALL_TAC] THEN
    QCASES_ON "?f a. x = (Var(Short f),[a])" THEN
    RFS[] THEN HOL4_RVEQ_TAC THEN RFS[make_single_app_def] THEN HOL4_RVEQ_TAC THEN
    RFS[] THEN
    IMP_RES_TAC make_single_app_F_unchanged THEN RFS[] THEN HOL4_RVEQ_TAC THENL
     [QSUFF_TAC "es = [Var (Short f); a]" THEN RFS[] THEN
      QCASES_ON "op" THEN RFS[dest_opapp_def; list_case_eq; option_case_eq] THEN
      RFS[LIST_EQ_ss; pair_case_eq] THEN HOL4_RVEQ_TAC THEN RFS[LIST_EQ_ss];
      ALL_TAC] THEN
    QCASES_ON "x" THEN RFS[] THEN HOL4_RVEQ_TAC THEN RFS[] THEN
    QCASES_ON "q" THEN RFS[] THEN HOL4_RVEQ_TAC THEN RFS[] THEN
    IMP_RES_TAC make_single_app_F_unchanged THEN RFS[] THEN HOL4_RVEQ_TAC THEN
    QCASES_ON "i" THEN RFS[] THEN HOL4_RVEQ_TAC THEN RFS[] THEN
    IMP_RES_TAC make_single_app_F_unchanged THEN RFS[] THEN HOL4_RVEQ_TAC THEN
    RFS[list_case_eq] THEN HOL4_RVEQ_TAC THEN RFS[] THEN
    IMP_RES_TAC make_single_app_F_unchanged THEN RFS[] THEN HOL4_RVEQ_TAC;
    RW[make_single_app_def] THEN RFS[] THEN RENAME_TAC ["CONS (p,_) _"] THEN
    CASE_TAC THEN RFS[] THEN
    RFS[evaluate_def; mk_tyerr_res_def] THEN
    COND_CASES_TAC THEN RFS[] THEN HOL4_RVEQ_TAC THEN RFS[mk_tyerr_res_def] THEN
    CASE_TAC THEN RFS[] THEN HOL4_RVEQ_TAC THEN RFS[mk_tyerr_res_def] THEN
    CASE_TAC THEN RFS[] THEN HOL4_RVEQ_TAC THEN RFS[mk_tyerr_res_def];
    RFS[evaluate_def; mk_tyerr_res_def; make_single_app_def]]);;

(* HOL4: val make_single_app_NONE_evaluate_exp = ... |> SIMP_RULE std_ss [] *)
let make_single_app_NONE_evaluate_exp =
  CONV_RULE (CAKE_SIMPLIFY_CONV std_ss []) (CONJUNCT1 make_single_app_NONE_evaluate);;

let part_evaluates_to_def = cake_def
  `part_evaluates_to fv env (st:(FFI)state) (e1,e2) =
     match evaluate st env [e1] with
       (st',Rval v1) ->
         (?st'' res. evaluate st env [e2] = (st'',res) /\
             match do_opapp [fv; HD v1] with
               SOME (env',e3) ->
                  if state_clock st' = 0
                  then st'' = st' /\ res = Rerr (Rabort Rtimeout_error)
                  else evaluate (dec_clock st') env' [e3] = (st'',res)
             | NONE -> res = Rerr (Rabort Rtype_error))
     | (st',Rerr (Rabort Rtype_error)) ->
         (?res. evaluate st env [e2] = (st',res))
     | (st',Rerr err) -> evaluate st env [e2] = (st',Rerr err)`;;

let part_evaluates_to_match_def = cake_def
  `part_evaluates_to_match fv mv err_v env (st:(FFI)state) (pr1,pr2) =
     match evaluate_match st env mv pr1 err_v with
       (st',Rval v1) ->
         (?st'' res. evaluate_match st env mv pr2 err_v = (st'',res) /\
             match do_opapp [fv; HD v1] with
               SOME (env',e3) ->
                  if state_clock st' = 0
                  then (st'' = st' /\ res = Rerr (Rabort Rtimeout_error))
                  else evaluate (dec_clock st') env' [e3] = (st'',res)
             | NONE -> res = Rerr (Rabort Rtype_error))
     | (st',Rerr (Rabort Rtype_error)) ->
         (?res. evaluate_match st env mv pr2 err_v = (st',res))
     | (st',Rerr err) -> evaluate_match st env mv pr2 err_v = (st',Rerr err)`;;

(* Local steps: LIST_EQ_ss as in make_single_app_NONE_evaluate; in the       *)
(* Letrec case HOL4_INDUCT_TAC refuses a bound recfuns that is also free in *)
(* the assumptions (HOL4's Induct takes it), so LIST_INDUCT_TAC; in the     *)
(* last case the kit's RFS leaves the induction hypotheses in another order *)
(* than HOL4's fs, so HOL4's last_x_assum drule (the hypothesis for pes) is  *)
(* FIRST_X_ASSUM DRULE here                                                  *)
let make_single_app_SOME_evaluate = prove
 (`(!fname allow_fname e e' (st:(FFI)state) env f fv.
      make_single_app fname allow_fname e = SOME e' /\ allow_fname
      /\ fname = SOME f /\ nsLookup (sem_env_v env) (Short f) = SOME fv
      ==> part_evaluates_to fv env st (e',e)) /\
   (!fname es es'.
      make_single_apps fname es = SOME es'
      ==> T) /\
   (!fname allow_fname pes pes' (st:(FFI)state) env v err_v f fv.
      make_single_appps fname allow_fname pes = SOME pes' /\ allow_fname
      /\ fname = SOME f /\ nsLookup (sem_env_v env) (Short f) = SOME fv
      ==> part_evaluates_to_match fv v err_v env st (pes',pes)) /\
   (!fname recfuns recfuns'.
      make_single_appr fname recfuns = SOME recfuns'
      ==> T)`,
  MATCH_MP_TAC make_single_app_ind THEN REPEAT CONJ_TAC THEN SIMP[] THENL
   [(* Raise *)
    RW[make_single_app_def] THEN RFS[] THEN RENAME_TAC ["Raise e2"] THEN
    IMP_RES_TAC make_single_app_F_unchanged THEN RFS[] THEN HOL4_RVEQ_TAC THEN RFS[] THEN
    RFS[part_evaluates_to_def] THEN
    CASE_TAC THEN RFS[] THEN
    RFS[evaluate_def; mk_tyerr_res_def] THEN
    EVERY_CASE_TAC THEN RFS[];
    (* Handle *)
    RW[make_single_app_def] THEN RFS[] THEN RENAME_TAC ["Handle _ _"] THEN
    HOL4_RVEQ_TAC THEN RFS[] THEN
    IMP_RES_TAC make_single_app_F_unchanged THEN RFS[] THEN HOL4_RVEQ_TAC THEN
    RFS[part_evaluates_to_def] THEN
    RFS[evaluate_def; mk_tyerr_res_def] THEN
    CASE_TAC THEN RFS[] THEN
    QCASES_ON "r" THEN RFS[mk_tyerr_res_def] THEN FS[] THEN
    REVERSE_TAC CASE_TAC THEN RFS[] THENL
     [EVERY_CASE_TAC THEN RFS[]; ALL_TAC] THEN
    IMP_RES_TAC make_single_appps_MAP_FST THEN RFS[] THEN
    COND_CASES_TAC THEN RFS[] THEN
    FIRST_X_ASSUM DRULE THEN
    RENAME_TAC ["evaluate_match st2"] THEN
    DISCH_THEN (QSPECL_THEN ["st2"; "a"; "a"] STRIP_ASSUME_TAC) THEN
    RFS[part_evaluates_to_match_def];
    (* Lit *)
    RW[make_single_app_def] THEN RFS[] THEN RENAME_TAC ["Lit _"] THEN
    RFS[part_evaluates_to_def] THEN
    RFS[evaluate_def; mk_tyerr_res_def];
    (* Con *)
    RW[make_single_app_def] THEN RFS[] THEN RENAME_TAC ["Con _ _"] THEN
    IMP_RES_TAC make_single_app_F_unchanged THEN RFS[] THEN HOL4_RVEQ_TAC THEN
    RFS[part_evaluates_to_def] THEN
    RFS[evaluate_def; mk_tyerr_res_def] THEN
    COND_CASES_TAC THEN RFS[mk_tyerr_res_def] THEN
    CASE_TAC THEN RFS[] THEN
    REVERSE_TAC CASE_TAC THEN RFS[mk_tyerr_res_def] THENL
     [EVERY_CASE_TAC THEN RFS[]; ALL_TAC] THEN
    CASE_TAC THEN RFS[mk_tyerr_res_def];
    (* Var (Short v) *)
    RW[make_single_app_def] THEN RFS[] THEN RENAME_TAC ["Var _"] THEN
    RFS[part_evaluates_to_def] THEN
    RFS[evaluate_def; mk_tyerr_res_def] THEN
    REVERSE_TAC CASE_TAC THEN RFS[mk_tyerr_res_def];
    (* Var (Long _ _) *)
    RW[make_single_app_def] THEN RFS[] THEN RENAME_TAC ["Var _"] THEN
    RFS[part_evaluates_to_def] THEN
    RFS[evaluate_def; mk_tyerr_res_def] THEN
    REVERSE_TAC CASE_TAC THEN RFS[mk_tyerr_res_def];
    (* Fun *)
    RW[make_single_app_def] THEN RFS[] THEN RENAME_TAC ["Fun _ _"] THEN
    RFS[part_evaluates_to_def] THEN
    RFS[evaluate_def; mk_tyerr_res_def];
    (* Log *)
    RW[make_single_app_def] THEN RFS[] THEN RENAME_TAC ["Log _ _ _"] THEN
    RFS[part_evaluates_to_def] THEN
    RFS[evaluate_def; mk_tyerr_res_def] THEN
    IMP_RES_TAC make_single_app_F_unchanged THEN RFS[] THEN HOL4_RVEQ_TAC THEN
    CASE_TAC THEN RFS[] THEN
    REVERSE_TAC CASE_TAC THEN RFS[mk_tyerr_res_def] THENL
     [EVERY_CASE_TAC THEN RFS[]; ALL_TAC] THEN
    REVERSE_TAC CASE_TAC THEN RFS[mk_tyerr_res_def] THEN
    REVERSE_TAC CASE_TAC THEN RFS[mk_tyerr_res_def] THEN
    REVERSE_TAC CASE_TAC THEN RFS[mk_tyerr_res_def] THEN
    QCASES_ON "r" THEN RFS[mk_tyerr_res_def] THEN
    EVERY_CASE_TAC THEN RFS[];
    (* If *)
    RW[make_single_app_def] THEN RFS[] THEN RENAME_TAC ["If _ _ _"] THEN FS[] THEN
    IMP_RES_TAC make_single_app_F_unchanged THEN RFS[] THEN HOL4_RVEQ_TAC THEN
    RFS[part_evaluates_to_def] THEN
    RFS[evaluate_def; mk_tyerr_res_def] THEN
    RES_TAC THEN
    CASE_TAC THEN RFS[] THEN
    REVERSE_TAC (QCASES_ON "r") THEN RFS[] THENL
     [EVERY_CASE_TAC THEN RFS[]; ALL_TAC] THEN
    RFS[do_if_def] THEN
    COND_CASES_TAC THEN RFS[] THEN
    COND_CASES_TAC THEN RFS[];
    (* Mat *)
    RW[make_single_app_def] THEN RFS[] THEN RENAME_TAC ["Mat _ _"] THEN
    HOL4_RVEQ_TAC THEN RFS[] THEN FS[] THEN
    IMP_RES_TAC make_single_app_F_unchanged THEN RFS[] THEN HOL4_RVEQ_TAC THEN
    RES_TAC THEN
    RFS[part_evaluates_to_def] THEN
    RFS[evaluate_def; mk_tyerr_res_def] THEN
    CASE_TAC THEN RFS[] THEN
    REVERSE_TAC (QCASES_ON "r") THEN RFS[mk_tyerr_res_def] THEN FS[] THENL
     [EVERY_CASE_TAC THEN RFS[]; ALL_TAC] THEN
    IMP_RES_TAC make_single_appps_MAP_FST THEN RFS[] THEN
    COND_CASES_TAC THEN RFS[] THEN
    RENAME_TAC ["evaluate_match st2"] THEN
    REVERSE_TAC CASE_TAC THEN RFS[] THEN
    FIRST_X_ASSUM DRULE THEN
    DISCH_THEN (QSPECL_THEN ["st2"; "HD a"; "bind_exn_v"] STRIP_ASSUME_TAC) THEN
    RFS[part_evaluates_to_match_def] THEN FS[];
    (* Tannot *)
    RW[make_single_app_def] THEN RFS[] THEN RENAME_TAC ["Tannot _ _"] THEN
    IMP_RES_TAC make_single_app_F_unchanged THEN RFS[] THEN HOL4_RVEQ_TAC THEN
    RFS[part_evaluates_to_def] THEN
    RFS[evaluate_def; mk_tyerr_res_def];
    (* Lannot *)
    RW[make_single_app_def] THEN RFS[] THEN RENAME_TAC ["Lannot _ _"] THEN
    IMP_RES_TAC make_single_app_F_unchanged THEN RFS[] THEN HOL4_RVEQ_TAC THEN
    RFS[part_evaluates_to_def] THEN
    RFS[evaluate_def; mk_tyerr_res_def];
    (* Let NONE *)
    RW[make_single_app_def] THEN RFS[] THEN RENAME_TAC ["Let NONE _ _"] THEN
    HOL4_RVEQ_TAC THEN RFS[] THEN
    IMP_RES_TAC make_single_app_F_unchanged THEN RFS[] THEN HOL4_RVEQ_TAC THEN FS[] THEN
    RFS[part_evaluates_to_def] THEN
    RFS[evaluate_def; mk_tyerr_res_def] THEN
    CASE_TAC THEN RFS[] THEN
    REVERSE_TAC (QCASES_ON "r") THEN RFS[mk_tyerr_res_def] THEN FS[] THENL
     [EVERY_CASE_TAC THEN RFS[]; ALL_TAC] THEN
    RENAME_TAC ["evaluate st2"] THEN
    RFS[nsOptBind_def] THEN
    FIRST_X_ASSUM (QSPECL_THEN ["st2"; "env"; "fv"] STRIP_ASSUME_TAC) THEN FS[];
    (* Let (SOME _) *)
    RW[make_single_app_def] THEN RFS[] THEN RENAME_TAC ["Let (SOME _) _ _"] THEN
    HOL4_RVEQ_TAC THEN RFS[] THEN
    IMP_RES_TAC make_single_app_F_unchanged THEN RFS[] THEN HOL4_RVEQ_TAC THEN FS[] THEN
    RFS[part_evaluates_to_def] THEN
    RFS[evaluate_def; mk_tyerr_res_def] THEN
    CASE_TAC THEN RFS[] THENL
     [REVERSE_TAC (QCASES_ON "r") THEN RFS[mk_tyerr_res_def] THEN FS[] THENL
       [EVERY_CASE_TAC THEN RFS[]; ALL_TAC] THEN
      RENAME_TAC ["evaluate st2"] THEN
      RFS[nsOptBind_def] THEN
      DRULE make_single_app_NONE_evaluate_exp THEN RFS[] THEN
      CASE_TAC THEN QCASES_ON "r" THEN RFS[mk_tyerr_res_def] THEN
      RENAME_TAC ["Rerr err"] THEN
      EVERY_CASE_TAC THEN RFS[];
      REVERSE_TAC (QCASES_ON "r") THEN RFS[mk_tyerr_res_def] THEN FS[] THENL
       [EVERY_CASE_TAC THEN RFS[]; ALL_TAC] THEN
      RENAME_TAC ["evaluate st2"] THEN
      RFS[nsOptBind_def]];
    (* Letrec *)
    RW[make_single_app_def] THEN RFS[] THEN RENAME_TAC ["Letrec _ _"] THEN
    IMP_RES_TAC make_single_app_F_unchanged THEN RFS[] THEN HOL4_RVEQ_TAC THEN FS[] THEN
    HOL4_RVEQ_TAC THEN RFS[] THEN RFS[part_evaluates_to_def] THEN
    RFS[evaluate_def; mk_tyerr_res_def] THENL
     [COND_CASES_TAC THEN RFS[] THEN
      DRULE make_single_app_NONE_evaluate_exp THEN RFS[] THEN
      CASE_TAC THEN RFS[mk_tyerr_res_def] THEN
      QCASES_ON "r" THEN RFS[mk_tyerr_res_def] THEN
      EVERY_CASE_TAC THEN RFS[];
      ALL_TAC] THEN
    COND_CASES_TAC THEN RFS[] THEN
    MATCH_GOALSUB_ABBREV_TAC "evaluate st env1" THEN
    FIRST_X_ASSUM (QSPECL_THEN ["st"; "env1"; "fv"] MP_TAC) THEN
    REVERSE_TAC ANTS_TAC THENL [RFS[]; ALL_TAC] THEN
    RFS[ABBR "env1"] THEN
    QPAT_X_ASSUM "_ = SOME fv" (fun th -> RFS[GSYM th]) THEN
    MATCH_MP_TAC nsLookup_build_rec_env_fresh THEN
    LAST_X_ASSUM MP_TAC THEN
    SPEC_TAC (`recfuns:(mlstring#mlstring#exp)list`,
              `recfuns:(mlstring#mlstring#exp)list`) THEN
    LIST_INDUCT_TAC THEN RFS[];
    (* App *)
    RW[] THEN RENAME_TAC ["App _ _"] THEN
    QCASES_ON "dest_opapp (App op es)" THENL
     [RFS[make_single_app_def] THEN HOL4_RVEQ_TAC THEN RFS[] THEN
      RFS[part_evaluates_to_def] THEN CASE_TAC THEN RFS[] THEN
      IMP_RES_TAC make_single_app_F_unchanged THEN RFS[] THEN HOL4_RVEQ_TAC THEN
      QCASES_ON "r" THEN RFS[mk_tyerr_res_def] THEN
      EVERY_CASE_TAC THEN RFS[];
      ALL_TAC] THEN
    QCASES_ON "?a fn. x = (Var (Short fn),[a])" THENL
     [RFS[] THEN HOL4_RVEQ_TAC THEN RFS[make_single_app_def] THEN HOL4_RVEQ_TAC THEN
      RFS[] THEN
      QCASES_ON "op" THEN
      RFS[LIST_EQ_ss; dest_opapp_def; list_case_eq; option_case_eq; pair_case_eq] THEN
      HOL4_RVEQ_TAC THEN RFS[] THEN QCASES_ON "fn = f" THEN RFS[] THEN
      IMP_RES_TAC make_single_app_F_unchanged THEN RFS[] THEN HOL4_RVEQ_TAC THENL
       [RFS[part_evaluates_to_def] THEN
        RFS[evaluate_def; mk_tyerr_res_def] THEN
        CASE_TAC THEN RFS[] THEN
        REVERSE_TAC (QCASES_ON "r") THEN RFS[] THENL
         [EVERY_CASE_TAC THEN RFS[]; ALL_TAC] THEN
        CASE_TAC THEN RFS[] THEN
        CASE_TAC THEN RFS[] THEN
        CASE_TAC THEN RFS[] THEN
        ASM_METIS_TAC[PAIR];
        ALL_TAC] THEN
      RFS[part_evaluates_to_def] THEN
      RFS[evaluate_def; mk_tyerr_res_def] THEN
      QCASES_ON "evaluate st env [a]" THEN RFS[] THEN
      REVERSE_TAC (QCASES_ON "r") THEN RFS[mk_tyerr_res_def] THENL
       [EVERY_CASE_TAC THEN RFS[]; ALL_TAC] THEN
      CASE_TAC THEN RFS[mk_tyerr_res_def] THEN
      CASE_TAC THEN RFS[mk_tyerr_res_def] THEN
      CASE_TAC THEN RFS[mk_tyerr_res_def] THEN
      CASE_TAC THEN RFS[mk_tyerr_res_def] THEN
      CASE_TAC THEN RFS[mk_tyerr_res_def] THEN
      RENAME_TAC ["mk_tyerr_res r2"] THEN QCASES_ON "r2" THEN RFS[mk_tyerr_res_def] THEN
      EVERY_CASE_TAC THEN RFS[];
      ALL_TAC] THEN
    RFS[] THEN HOL4_RVEQ_TAC THEN RFS[make_single_app_def] THEN HOL4_RVEQ_TAC THEN RFS[] THEN
    PAIR_CASES_ON `x:exp#(exp)list` THEN QCASES_ON "x0" THEN RFS[] THEN
    HOL4_RVEQ_TAC THEN RFS[] THEN
    IMP_RES_TAC make_single_app_F_unchanged THEN RFS[] THEN HOL4_RVEQ_TAC THEN
    RFS[part_evaluates_to_def] THEN
    CASE_TAC THEN RFS[mk_tyerr_res_def] THEN
    CASE_TAC THEN RFS[mk_tyerr_res_def] THEN
    TRY (QCASES_ON "i" THEN RFS[list_case_eq] THEN
         HOL4_RVEQ_TAC THEN RFS[pair_case_eq] THEN
         HOL4_RVEQ_TAC THEN RFS[pair_case_eq]) THEN
    IMP_RES_TAC make_single_app_F_unchanged THEN RFS[] THEN HOL4_RVEQ_TAC THEN RFS[] THEN
    RFS[pair_case_eq] THEN HOL4_RVEQ_TAC THEN RFS[] THEN
    RENAME_TAC ["mk_tyerr_res r2"] THEN QCASES_ON "r2" THEN RFS[mk_tyerr_res_def] THEN
    EVERY_CASE_TAC THEN RFS[];
    (* (p,_)::_ *)
    RW[make_single_app_def] THEN RFS[] THEN RENAME_TAC ["CONS (p,_) _"] THEN
    IMP_RES_TAC make_single_app_F_unchanged THEN RFS[] THEN HOL4_RVEQ_TAC THEN FS[] THEN
    HOL4_RVEQ_TAC THEN RFS[] THEN RFS[part_evaluates_to_def] THEN
    RFS[evaluate_def; mk_tyerr_res_def] THENL
     [DRULE make_single_app_NONE_evaluate_exp THEN
      SIMP[part_evaluates_to_match_def; evaluate_def] THEN
      REVERSE_TAC COND_CASES_TAC THEN RFS[] THEN
      REVERSE_TAC CASE_TAC THEN RFS[] THENL
       [CASE_TAC THEN RFS[mk_tyerr_res_def] THEN
        QCASES_ON "r" THEN RFS[mk_tyerr_res_def] THEN
        EVERY_CASE_TAC THEN RFS[];
        ALL_TAC] THEN
      RES_TAC THEN RFS[part_evaluates_to_match_def];
      ALL_TAC] THEN
    FIRST_X_ASSUM DRULE THEN STRIP_TAC THEN
    SIMP[part_evaluates_to_match_def; evaluate_def] THEN
    REVERSE_TAC COND_CASES_TAC THEN RFS[] THEN
    CASE_TAC THEN RFS[] THENL
     [RFS[part_evaluates_to_match_def; evaluate_def]; ALL_TAC] THEN
    MATCH_GOALSUB_ABBREV_TAC "evaluate st env1" THEN
    LAST_X_ASSUM (QSPECL_THEN ["st"; "env1"; "fv"] MP_TAC) THEN
    REVERSE_TAC ANTS_TAC THENL [RFS[]; ALL_TAC] THEN
    RFS[ABBR "env1"] THEN
    RFS[nsLookup_nsAppend_Short; option_case_eq] THEN
    DISJ1_TAC THEN
    MATCH_MP_TAC nsLookup_alist_to_ns_fresh THEN
    IMP_RES_TAC pmatch_extend THEN
    HOL4_RVEQ_TAC THEN RFS[] THEN
    LAST_X_ASSUM MP_TAC THEN
    SPEC_TAC (`pat_bindings p`,`xs:(mlstring)list`) THEN
    HOL4_INDUCT_TAC THEN RFS[];
    RFS[make_single_app_def; part_evaluates_to_match_def] THEN
    RFS[evaluate_def; mk_tyerr_res_def]]);;

(* HOL4: val make_single_app_SOME_evaluate_exp = ... |> SIMP_RULE std_ss [] *)
let make_single_app_SOME_evaluate_exp =
  CONV_RULE (CAKE_SIMPLIFY_CONV std_ss []) (CONJUNCT1 make_single_app_SOME_evaluate);;

(* HOL4 [local] *)
let make_single_app_unroll_lemma = prove
 (`!fname fbody gbody (st:(FFI)state) st' ck1 env farg ck2 x v.
     make_single_app (SOME fname) T fbody = SOME gbody /\
     evaluate (state_clock_fupd (combin_K ck1) st)
       (sem_env_v_fupd (combin_K (nsBind farg x
          (nsBind fname (Recclosure env [(fname,farg,fbody)] fname) (sem_env_v env)))) env)
       [gbody] =
       (state_clock_fupd (combin_K 0) st',Rval [v]) /\
     ~(fname = farg)
     ==>
     evaluate (state_clock_fupd (combin_K (ck1 + ck2 + 1)) st)
       (sem_env_v_fupd (combin_K (nsBind farg x
          (nsBind fname (Recclosure env [(fname,farg,fbody)] fname) (sem_env_v env)))) env)
       [fbody] =
     evaluate (state_clock_fupd (combin_K ck2) st')
       (sem_env_v_fupd (combin_K (nsBind farg v
          (nsBind fname (Recclosure env [(fname,farg,fbody)] fname) (sem_env_v env)))) env)
       [fbody]`,
  REPEAT STRIP_TAC THEN
  DRULE make_single_app_SOME_evaluate_exp THEN
  DISCH_THEN(QSPECL_THEN ["state_clock_fupd (combin_K (ck1 + ck2 + 1)) st";
    "sem_env_v_fupd (combin_K (nsBind farg x (nsBind fname
       (Recclosure env [(fname,farg,fbody)] fname) (sem_env_v env)))) env"] MP_TAC) THEN
  SIMP[part_evaluates_to_def] THEN
  DRULE evaluate_add_to_clock THEN
  DISCH_THEN(QSPEC_THEN "ck2 + 1" MP_TAC) THEN
  SIMP[dec_clock_def; do_opapp_def; ONCE find_recfun_def] THEN
  REPEAT STRIP_TAC THEN
  SIMP[] THEN RFS[build_rec_env_def]);;

(* HOL4 [local].  Local steps: HOL4's fs turns the assumption ~?ck'. .. into  *)
(* !ck'. .. (NOT_EXISTS_THM): the kit's NOT_ss is opt-in; ONCE               *)
(* find_recfun_def where HOL4 writes find_recfun_def with do_opapp_def (the  *)
(* kit's simplifier loops in do_opapp_def's case branches); HOL4's simp     *)
(* normalises the clock arithmetic (ARITH_ss); HOL4's fs[LESS_EQ,            *)
(* LESS_EQ_EXISTS] on ck1 < ck is done on that assumption alone (the kit's   *)
(* arithmetic rewrites turn SUC ck1 <= ck back into ck1 < ck); the bound     *)
(* ck2 < ck1 + ck2 + 1 by ARITH_TAC (HOL4: metis_tac[ADD_SYM,ADD_ASSOC])     *)
let evaluate_repeat_diverge_lemma =
  let env_v = "sem_env_v_fupd (combin_K (nsBind farg v (nsBind fname \
    (Recclosure env [(fname,farg,fbody)] fname) (sem_env_v env)))) env" in
  prove (cfDiv_repeat_subst
 `!ck fbody gbody env env' (st:(FFI)state) farg x v fname.
   make_single_app (SOME fname) T fbody = SOME gbody /\
   ~(fname = farg) /\
   (!ck. ?st'. evaluate_ck ck st
     (sem_env_v_fupd (combin_K
        (nsBind (implode "x") v
          (nsBind (implode "f")
             (Closure
                (sem_env_v_fupd (combin_K
                   (nsBind fname (Recclosure env [(fname,farg,fbody)] fname)
                     (sem_env_v env))) env) farg gbody)
             (build_rec_env
                repeat_clos
                (sem_env_v_fupd (combin_K
                   (nsBind farg x
                     (nsBind fname
                        (Closure
                           (sem_env_v_fupd (combin_K
                              (nsBind fname
                                (Recclosure env [(fname,farg,fbody)] fname)
                                (sem_env_v env))) env) farg gbody) (sem_env_v env)))) env)
                env')))) env)
     [repeat_body] = (st',Rerr(Rabort Rtimeout_error))) ==>
   ?st' (res2:A).
       evaluate_ck ck st
         (sem_env_v_fupd (combin_K
            (nsBind farg v (build_rec_env [(fname,farg,fbody)] env (sem_env_v env)))) env)
         [fbody] = (st',Rerr(Rabort Rtimeout_error))`,
  MATCH_MP_TAC num_WF THEN RW[evaluate_ck_def] THEN
  POP_ASSUM MP_TAC THEN
  REPLICATE_TAC 5 (SIMP[ONCE evaluate_def]) THEN
  SIMP[build_rec_env_def; do_opapp_def; ONCE find_recfun_def] THEN
  SIMP[GSYM LEFT_EXISTS_IMP_THM] THEN
  QREFINE_TAC "SUC ck'" THEN
  SIMP[dec_clock_def] THEN
  REVERSE_TAC (QCASES_ON ("?ck'. ~(SND (evaluate (state_clock_fupd (combin_K ck') st) (" ^
    env_v ^ ") [gbody]) = Rerr(Rabort(Rtimeout_error)))")) THENL
   [RFS[NOT_ss] THEN
    FIRST_X_ASSUM(QSPEC_THEN "ck" ASSUME_TAC) THEN
    QCASES_ON ("evaluate (state_clock_fupd (combin_K ck) st) (" ^ env_v ^ ") [gbody]") THEN
    RFS[] THEN HOL4_RVEQ_TAC THEN
    DRULE make_single_app_SOME_evaluate_exp THEN
    DISCH_THEN(QSPECL_THEN ["state_clock_fupd (combin_K ck) st"; env_v] MP_TAC) THEN
    RFS[] THEN SIMP[part_evaluates_to_def];
    ALL_TAC] THEN
  RFS[] THEN
  QCASES_ON ("evaluate (state_clock_fupd (combin_K ck') st) (" ^ env_v ^ ") [gbody]") THEN
  RFS[] THEN
  DRULE evaluate_set_clock THEN
  SIMP[] THEN DISCH_THEN(QSPEC_THEN "0" MP_TAC) THEN
  SIMP[] THEN STRIP_TAC THEN
  DRULE evaluate_add_to_clock THEN
  SIMP[] THEN STRIP_TAC THEN
  QREFINE_TAC "ck1 + extra" THEN
  SIMP[] THEN FIRST_X_ASSUM (K ALL_TAC) THEN
  TOP_CASE_TAC THEN RFS[] THEN HOL4_RVEQ_TAC THEN
  RFS[LEFT_EXISTS_IMP_THM] THEN
  DRULE make_single_app_SOME_evaluate_exp THEN
  DISCH_THEN(QSPECL_THEN ["state_clock_fupd (combin_K ck1) st"; env_v] MP_TAC) THEN RFS[] THEN
  SIMP[part_evaluates_to_def] THEN
  STRIP_TAC THEN
  RFS[do_opapp_def; ONCE find_recfun_def] THEN
  HOL4_RVEQ_TAC THEN
  REVERSE_TAC (QCASES_ON "ck1 < ck") THENL
   [DISCH_THEN (K ALL_TAC) THEN
    REFUTE_THEN STRIP_ASSUME_TAC THEN
    RFS[NOT_LESS; LESS_EQ_EXISTS] THEN
    RENAME1 "ck1 = ck + ck2" THEN
    QCASES_ON ("evaluate (state_clock_fupd (combin_K ck) st) (" ^ env_v ^ ") [fbody]") THEN
    DRULE evaluate_add_to_clock THEN
    DISCH_THEN(QSPEC_THEN "ck2" MP_TAC) THEN
    ANTS_TAC THENL [RFS[PAIR_EQ]; ALL_TAC] THEN
    RFS[];
    ALL_TAC] THEN
  IMP_RES_TAC evaluate_length THEN
  RFS[LIST_LENGTH_1] THEN
  HOL4_RVEQ_TAC THEN RFS[] THEN HOL4_RVEQ_TAC THEN
  REPLICATE_TAC 2 (SIMP[ONCE evaluate_def]) THEN
  SIMP[nsOptBind_def; nsLookup_nsBind_compute] THEN
  SIMP[ONCE evaluate_def] THEN
  IMP_RES_TAC build_conv_check_IMP_nsLookup THEN
  SIMP[pat_bindings_def; pmatch_def; same_type_def; same_ctor_def] THEN
  REPLICATE_TAC 4 (SIMP[ONCE evaluate_def]) THEN
  SIMP[do_opapp_def; ONCE find_recfun_def] THEN
  SIMP[GSYM LEFT_EXISTS_IMP_THM] THEN
  QREFINE_TAC "extra + 2" THEN
  SIMP[LEFT_EXISTS_IMP_THM] THEN
  SIMP[ARITH_ss; dec_clock_def] THEN
  SIMP[ARITH_ss; ONCE evaluate_def] THEN
  RFS[ARITH_ss; do_opapp_def] THEN
  MATCH_GOALSUB_ABBREV_TAC
    "evaluate (state_clock_fupd (combin_K _) ast) (sem_env_v_fupd (combin_K \
     (nsBind _ argv (nsBind _ funv (build_rec_env _ (sem_env_v_fupd (combin_K \
     (nsBind _ argx _)) _) aenv')))) aenv)" THEN
  QPAT_X_ASSUM "ck1 < ck" (STRIP_ASSUME_TAC o REWRITE_RULE[LESS_EQ; LESS_EQ_EXISTS]) THEN
  RENAME1 "ck = SUC ck1 + ck2" THEN RFS[ADD1] THEN
  DRULE make_single_app_unroll_lemma THEN
  DISCH_THEN DRULE THEN
  SIMP[ARITH_ss] THEN
  DISCH_THEN (K ALL_TAC) THEN
  STRIP_TAC THEN
  LAST_X_ASSUM(QSPEC_THEN "ck2" MP_TAC) THEN
  ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN DRULE THEN
  DISCH_THEN(QSPECL_THEN ["aenv"; "aenv'"; "ast"; "farg"; "argx"; "argv"] MP_TAC) THEN
  SIMP[] THEN SIMP[build_rec_env_def]);;

(* HOL4 [local].  Local steps: ARITH_ss where HOL4's simp and fs use        *)
(* ck > 0, the clock bounds and ~(ack = 0) arithmetically; ONCE              *)
(* find_recfun_def with do_opapp_def (as above)                              *)
let evaluate_repeat_div_ind_lemma = prove (cfDiv_repeat_subst
 `!ck fbody gbody env env' (st:(FFI)state) farg x v fname st' (res:A).
   make_single_app (SOME fname) T fbody = SOME gbody /\
   ~(fname = farg) /\
   ck > 0 /\
   evaluate_ck ck st
     (sem_env_v_fupd (combin_K
        (nsBind (implode "x") v
          (nsBind (implode "f")
             (Closure
                (sem_env_v_fupd (combin_K
                   (nsBind fname (Recclosure env [(fname,farg,fbody)] fname)
                     (sem_env_v env))) env) farg gbody)
             (build_rec_env
                repeat_clos
                (sem_env_v_fupd (combin_K
                   (nsBind farg x
                     (nsBind fname
                        (Closure
                           (sem_env_v_fupd (combin_K
                              (nsBind fname
                                (Recclosure env [(fname,farg,fbody)] fname)
                                (sem_env_v env))) env) farg gbody) (sem_env_v env)))) env)
                env')))) env)
     [repeat_body] = (st',Rerr(Rabort(Rtimeout_error))) ==>
   ?ck'.
       evaluate_ck ck' st
         (sem_env_v_fupd (combin_K
            (nsBind farg v (build_rec_env [(fname,farg,fbody)] env (sem_env_v env)))) env)
         [fbody] = (st',Rerr(Rabort Rtimeout_error))`,
  MATCH_MP_TAC num_WF THEN RW[evaluate_ck_def] THEN
  POP_ASSUM MP_TAC THEN
  REPLICATE_TAC 5 (SIMP[ONCE evaluate_def]) THEN
  SIMP[build_rec_env_def; do_opapp_def; ONCE find_recfun_def] THEN
  SIMP[ARITH_ss; dec_clock_def] THEN
  DRULE make_single_app_SOME_evaluate_exp THEN
  MATCH_GOALSUB_ABBREV_TAC "evaluate ast aenv" THEN
  DISCH_THEN(QSPECL_THEN ["ast"; "aenv"] MP_TAC) THEN
  UNABBREV_ALL_TAC THEN SIMP[nsLookup_nsBind_compute] THEN
  SIMP[build_rec_env_def; part_evaluates_to_def] THEN
  MATCH_GOALSUB_ABBREV_TAC "evaluate ast aenv" THEN
  QCASES_ON "evaluate ast aenv [gbody]" THEN
  REVERSE_TAC (QCASES_ON "r") THENL
   [(* Rerror *)
    RFS[] THEN REPEAT STRIP_TAC THEN HOL4_RVEQ_TAC THEN
    QEXISTS_TAC "state_clock ast" THEN
    SIMP[ABBR "ast"] THEN RFS[];
    ALL_TAC] THEN
  RFS[] THEN SIMP[] THEN
  STRIP_TAC THEN
  IMP_RES_TAC evaluate_length THEN
  RFS[LIST_LENGTH_1] THEN
  HOL4_RVEQ_TAC THEN
  RFS[] THEN HOL4_RVEQ_TAC THEN
  REPLICATE_TAC 2 (SIMP[ONCE evaluate_def]) THEN
  SIMP[nsOptBind_def] THEN
  SIMP[ONCE evaluate_def] THEN
  SIMP[pat_bindings_def] THEN
  SIMP[pmatch_def] THEN
  IMP_RES_TAC build_conv_check_IMP_nsLookup THEN
  SIMP[same_type_def; same_ctor_def] THEN
  SIMP[ONCE evaluate_def] THEN
  SIMP[pat_bindings_def] THEN
  SIMP[pmatch_def] THEN
  SIMP[evaluate_def] THEN
  SIMP[do_opapp_def; ONCE find_recfun_def] THEN
  COND_CASES_TAC THENL
   [STRIP_TAC THEN RFS[ABBR "ast"; do_opapp_def; ONCE find_recfun_def] THEN
    ASM_EXISTS_TAC THEN SIMP[];
    ALL_TAC] THEN
  SIMP[ONCE evaluate_def] THEN
  QPAT_X_ASSUM "evaluate _ _ [gbody] = _" ASSUME_TAC THEN
  DRULE evaluate_set_clock THEN
  SIMP[] THEN
  DISCH_THEN(QSPEC_THEN "0" STRIP_ASSUME_TAC) THEN
  DRULE make_single_app_SOME_evaluate_exp THEN
  DISCH_THEN(QSPECL_THEN ["state_clock_fupd (combin_K ck1) ast"; "aenv"] MP_TAC) THEN
  UNABBREV_ALL_TAC THEN SIMP[] THEN
  SIMP[build_rec_env_def; part_evaluates_to_def] THEN
  SIMP[do_opapp_def; ONCE find_recfun_def] THEN STRIP_TAC THEN
  FS[] THEN
  COND_CASES_TAC THENL
   [RFS[dec_clock_def] THEN
    STRIP_TAC THEN HOL4_RVEQ_TAC THEN
    QEXISTS_TAC "ck1" THEN
    SIMP[state_component_equality];
    ALL_TAC] THEN
  SIMP[dec_clock_def] THEN
  MATCH_GOALSUB_ABBREV_TAC "state_clock_fupd (combin_K ack) _" THEN
  QCASES_ON "ack = 0" THENL
   [HOL4_RVEQ_TAC THEN SIMP[evaluate_def; do_opapp_def] THEN
    STRIP_TAC THEN HOL4_RVEQ_TAC THEN QEXISTS_TAC "ck1" THEN
    SIMP[state_component_equality];
    ALL_TAC] THEN
  QBY "ack < ck" (IMP_RES_TAC evaluate_clock THEN RFS[ARITH_ss; ABBR "ack"]) THEN
  STRIP_TAC THEN
  DRULE make_single_app_unroll_lemma THEN SIMP[] THEN
  DISCH_THEN DRULE THEN
  SIMP[] THEN
  STRIP_TAC THEN
  QREFINE_TAC "ck1 + (more_clock + 1)" THEN
  SIMP[] THEN POP_ASSUM (K ALL_TAC) THEN
  FIRST_X_ASSUM DRULE THEN
  DISCH_THEN DRULE THEN
  SIMP[build_rec_env_def] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  SIMP[ARITH_ss] THEN
  ASM_EXISTS_TAC THEN FIRST_X_ASSUM ACCEPT_TAC);;

(* HOL4 [local].  Local steps: ARITH_ss for HOL4's clock arithmetic; ONCE    *)
(* find_recfun_def with do_opapp_def (as above); HOL4's fs [EVAL of        *)
(* do_opapp [Recclosure ..; e1]] is RFS[do_opapp_def; ONCE find_recfun_def];*)
(* HOL4's HINT_EXISTS_TAC (not in the kit) takes the witness                 *)
(* state_clock q - 1 from the assumption evaluate (q with clock := ..) ..   *)
let evaluate_repeat_div_ind_lemma2 = prove (cfDiv_repeat_subst
 `!ck fbody gbody env env' (st:(FFI)state) farg x v fname st' (res:A).
   make_single_app (SOME fname) T fbody = SOME gbody /\
   ~(fname = farg) /\
   evaluate_ck ck st
         (sem_env_v_fupd (combin_K
            (nsBind farg v (build_rec_env [(fname,farg,fbody)] env (sem_env_v env)))) env)
         [fbody] = (st',Rerr(Rabort(Rtimeout_error))) ==>
   ?ck res2. evaluate_ck ck st
     (sem_env_v_fupd (combin_K
        (nsBind (implode "x") v
          (nsBind (implode "f")
             (Closure
                (sem_env_v_fupd (combin_K
                   (nsBind fname (Recclosure env [(fname,farg,fbody)] fname)
                     (sem_env_v env))) env) farg gbody)
             (build_rec_env
                repeat_clos
                (sem_env_v_fupd (combin_K
                   (nsBind farg x
                     (nsBind fname
                        (Closure
                           (sem_env_v_fupd (combin_K
                              (nsBind fname
                                (Recclosure env [(fname,farg,fbody)] fname)
                                (sem_env_v env))) env) farg gbody) (sem_env_v env)))) env)
                env')))) env)
     [repeat_body] = (st',Rerr(Rabort res2)) /\
     (~(res2 = Rtimeout_error) ==> res2 = Rtype_error)`,
  MATCH_MP_TAC num_WF THEN RW[evaluate_ck_def] THEN
  QREFINE_TAC "ck' + 1" THEN
  REPLICATE_TAC 5 (SIMP[ONCE evaluate_def]) THEN
  SIMP[build_rec_env_def; do_opapp_def; ONCE find_recfun_def] THEN
  SIMP[ARITH_ss; dec_clock_def] THEN
  POP_ASSUM MP_TAC THEN
  DRULE make_single_app_SOME_evaluate_exp THEN
  MATCH_GOALSUB_ABBREV_TAC "evaluate ast aenv" THEN
  DISCH_THEN(QSPECL_THEN ["ast"; "aenv"] MP_TAC) THEN
  UNABBREV_ALL_TAC THEN SIMP[nsLookup_nsBind_compute] THEN
  SIMP[build_rec_env_def; part_evaluates_to_def] THEN
  MATCH_GOALSUB_ABBREV_TAC "evaluate ast aenv" THEN
  REPLICATE_TAC 2 STRIP_TAC THEN RFS[] THEN
  QCASES_ON "evaluate ast aenv [gbody]" THEN RFS[] THEN
  REVERSE_TAC (QCASES_ON "r") THENL
   [(* Rerror *)
    RFS[] THEN REPEAT STRIP_TAC THEN HOL4_RVEQ_TAC THEN
    QEXISTS_TAC "state_clock ast" THEN
    SIMP[ABBR "ast"] THEN
    QCASES_ON "e" THEN RFS[] THEN
    QCASES_ON "a" THEN RFS[];
    ALL_TAC] THEN
  RFS[] THEN
  IMP_RES_TAC evaluate_length THEN
  RFS[LIST_LENGTH_1] THEN
  HOL4_RVEQ_TAC THEN
  QPAT_X_ASSUM "evaluate _ _ [gbody] = _" ASSUME_TAC THEN
  DRULE evaluate_set_clock THEN
  DISCH_THEN(QSPEC_THEN "0" MP_TAC) THEN
  ANTS_TAC THENL [SIMP[]; ALL_TAC] THEN
  STRIP_TAC THEN
  QREFINE_TAC "ck1 + extra" THEN
  QUNABBREV_TAC "ast" THEN
  DRULE evaluate_add_to_clock THEN
  SIMP[] THEN DISCH_THEN (K ALL_TAC) THEN
  REPLICATE_TAC 2 (SIMP[ONCE evaluate_def]) THEN
  SIMP[nsOptBind_def] THEN
  SIMP[ONCE evaluate_def] THEN
  QREFINE_TAC "extra + 2" THEN
  SIMP[ONCE evaluate_def] THEN
  SIMP[evaluate_def] THEN
  SIMP[do_opapp_def; ONCE find_recfun_def] THEN
  SIMP[ONCE evaluate_def] THEN
  SIMP[ARITH_ss; dec_clock_def] THEN RFS[] THEN
  RFS[do_opapp_def; ONCE find_recfun_def] THEN
  QCASES_ON "state_clock q = 0" THEN RFS[] THEN HOL4_RVEQ_TAC THEN RFS[] THENL
   [QEXISTS_TAC "0" THEN RFS[] THEN
    REPLICATE_TAC 5 (SIMP[ONCE evaluate_def]) THEN
    RFS[do_opapp_def; dec_clock_def] THEN
    RFS[state_component_equality];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MP_CANON) THEN
  RFS[dec_clock_def; build_rec_env_def] THEN
  QEXISTS_TAC "state_clock q - 1" THEN SIMP[] THEN
  IMP_RES_TAC evaluate_clock THEN RFS[ARITH_ss]);;

(* Local steps: HOL4's three asm_exists_tac are two here (the kit's          *)
(* ASM_EXISTS_TAC and RFS leave no existential for the third);               *)
(* conj_asm1_tac is MATCH_MP_TAC (a /\ (a ==> b) ==> a /\ b); ARITH_ss for    *)
(* HOL4's clock arithmetic; ONCE find_recfun_def with do_opapp_def (kit's    *)
(* simplifier loops otherwise); HOL4's metis_tac by ASM_MESON_TAC (METIS is   *)
(* much slower here); HOL4's simp[SimpR of ==>, lprefix_lub_def] >>          *)
(* strip_tac is DISCH_TAC THEN SIMP[lprefix_lub_def] (the kit's SIMPR does   *)
(* not keep the antecedent); the kit's DRULE leaves the lprefix_lub_unskip   *)
(* instance quantified as !g l (HOL4: !l g); the clock instantiations take   *)
(* the existing ck before UNABBREV_ALL_TAC, and ck + 1 for HOL4's i + 1     *)
(* (the kit tidies the variable abbreviation Abbrev (ck = i) to ck)          *)
let make_repeat_closure_sound_basic = prove
 (`!fv env.
     make_repeat_closure(Recclosure env [(fname,farg,fbody)] fname) = SOME fv
     /\ ~(fname = farg)
     /\ cfApp_app_basic (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) fv x H
          ((POSTd) Q)
     ==> cfApp_app_basic p (Recclosure env [(fname,farg,fbody)] fname) x H ((POSTd) Q)`,
  RW[make_repeat_closure_def; make_stepfun_closure_def; cfApp_app_basic_def] THEN
  FIRST_X_ASSUM DRULE THEN
  DISCH_THEN DRULE THEN
  STRIP_TAC THEN
  ASM_EXISTS_TAC THEN RFS[do_opapp_def] THEN
  SIMP[find_recfun_def] THEN
  ASM_EXISTS_TAC THEN
  SIMP[] THEN HOL4_RVEQ_TAC THEN QCASES_ON "r" THEN
  RFS[POSTd_def; POST_def; set_sep_cond_def] THEN HOL4_RVEQ_TAC THEN RFS[] THEN
  RFS[evaluate_to_heap_def] THEN
  MATCH_MP_TAC(TAUT `!a b. a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [STRIP_TAC THEN
    QPAT_X_ASSUM "!ck. ?st. _" MP_TAC THEN
    SIMP[GSYM LEFT_EXISTS_IMP_THM] THEN
    QREFINE_TAC "ck1 + 2" THEN
    SIMP[LEFT_EXISTS_IMP_THM] THEN
    SIMP[evaluate_ck_def] THEN
    REPLICATE_TAC 8 (SIMP[ONCE evaluate_def]) THEN
    SIMP[build_rec_env_def; nsLookup_nsBind_compute; do_opapp_def; ONCE find_recfun_def] THEN
    SIMP[ONCE dec_clock_def] THEN
    SIMP[ONCE evaluate_def] THEN
    SIMP[ARITH_ss; dec_clock_def] THEN
    STRIP_TAC THEN
    MATCH_MP_TAC (CONV_RULE (CAKE_SIMPLIFY_CONV (srw_ss ())
                               [build_rec_env_def; evaluate_ck_def])
                    evaluate_repeat_diverge_lemma) THEN
    ASM_EXISTS_TAC THEN SIMP[] THEN
    ASM_MESON_TAC[];
    DISCH_TAC] THEN
  MATCH_ASMSUB_ABBREV_TAC "lprefix_lub (IMAGE f _)" THEN
  QBY "!i. LPREFIX(f i) (f (i + 1))"
    (RW[ABBR "f"; LPREFIX_fromList; from_toList] THEN
     SIMP[evaluate_ck_def] THEN
     QBY "state_clock_fupd (combin_K (i + 1)) st =
          state_clock_fupd (combin_K (state_clock (state_clock_fupd (combin_K i) st) + 1))
            (state_clock_fupd (combin_K i) st)"
       (SIMP[state_component_equality]) THEN
     ASM_MESON_TAC[io_events_mono_def; evaluate_add_to_clock_io_events_mono]) THEN
  DRULE(GEN_ALL lprefix_lub_unskip) THEN
  DISCH_TAC THEN SIMP[lprefix_lub_def] THEN
  CONJ_TAC THENL
   [POP_ASSUM(QSPECL_THEN ["\\ck. ck + 2"; "l"] MP_TAC) THEN
    SIMP[] THEN
    ANTS_TAC THENL [SIMP[ETA_THM]; ALL_TAC] THEN
    QPAT_X_ASSUM "lprefix_lub _ _" (K ALL_TAC) THEN STRIP_TAC THEN
    QUNABBREV_TAC "f" THEN
    REPEAT STRIP_TAC THEN
    RFS[lprefix_lub_def] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    HOL4_RVEQ_TAC THEN
    MATCH_GOALSUB_ABBREV_TAC "evaluate_ck ck ast aenv aexp" THEN
    QCASES_ON "evaluate_ck ck ast aenv aexp" THEN
    SIMP[evaluate_ck_def] THEN
    REPLICATE_TAC 8 (SIMP[ONCE evaluate_def]) THEN
    SIMP[ARITH_ss; build_rec_env_def; do_opapp_def; ONCE find_recfun_def; dec_clock_def] THEN
    SIMP[ONCE evaluate_def] THEN
    DRULE evaluate_repeat_div_ind_lemma2 THEN
    REPEAT(DISCH_THEN DRULE) THEN
    DISCH_THEN(QSPEC_THEN "ck" MP_TAC) THEN SIMP[ABBR "aexp"] THEN
    QPAT_X_ASSUM "!ck. ?st. evaluate_ck _ _ _ _ = _" (QSPEC_THEN "ck" ASSUME_TAC) THEN
    UNABBREV_ALL_TAC THEN
    RFS[] THEN HOL4_RVEQ_TAC THEN DISCH_THEN DRULE THEN
    SIMP[evaluate_ck_def; build_rec_env_def] THEN
    ASM_MESON_TAC[FST];
    ALL_TAC] THEN
  POP_ASSUM(QSPECL_THEN ["\\ck. ck + 3"; "l"] MP_TAC) THEN
  SIMP[] THEN
  ANTS_TAC THENL [SIMP[ETA_THM]; ALL_TAC] THEN
  QPAT_X_ASSUM "lprefix_lub _ _" (K ALL_TAC) THEN STRIP_TAC THEN
  QUNABBREV_TAC "f" THEN
  RFS[lprefix_lub_def] THEN
  REPEAT STRIP_TAC THEN LAST_X_ASSUM MATCH_MP_TAC THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  HOL4_RVEQ_TAC THEN
  RENAME1 "evaluate_ck (i + 3) _ _ _" THEN
  MATCH_GOALSUB_ABBREV_TAC "evaluate_ck (ck + 3) ast aenv aexp" THEN
  QCASES_ON "evaluate_ck (ck + 3) ast aenv aexp" THEN
  QPAT_ASSUM "!ck. ?st'. evaluate_ck ck ast aenv aexp = _"
    (QSPEC_THEN "ck + 3" STRIP_ASSUME_TAC) THEN
  RFS[] THEN HOL4_RVEQ_TAC THEN
  POP_ASSUM MP_TAC THEN UNABBREV_ALL_TAC THEN
  SIMP[evaluate_ck_def] THEN
  REPLICATE_TAC 8 (SIMP[ONCE evaluate_def]) THEN
  SIMP[ARITH_ss; build_rec_env_def; do_opapp_def; ONCE find_recfun_def; dec_clock_def] THEN
  SIMP[ARITH_ss; ONCE evaluate_def] THEN
  STRIP_TAC THEN
  DRULE evaluate_repeat_div_ind_lemma THEN
  REPEAT(DISCH_THEN DRULE) THEN
  DISCH_THEN(QSPEC_THEN "ck + 1" MP_TAC) THEN SIMP[ARITH_ss] THEN
  SIMP[build_rec_env_def] THEN
  SIMP[evaluate_ck_def] THEN
  DISCH_THEN DRULE THEN
  STRIP_TAC THEN
  RENAME1 "evaluate (state_clock_fupd (combin_K newclock) _)" THEN
  QEXISTS_TAC "newclock" THEN
  SIMP[]);;

let make_repeat_closure_sound = prove
 (`!fv env.
     make_repeat_closure(Recclosure env [(fname,farg,fbody)] fname) = SOME fv
     /\ ~(fname = farg)
     /\ cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) fv [x] H
          ((POSTd) Q)
     ==> cfApp_app p (Recclosure env [(fname,farg,fbody)] fname) [x] H ((POSTd) Q)`,
  ASM_METIS_TAC[make_repeat_closure_sound_basic; cfApp_app_def]);;

let some_repeat_clos_def = cake_def (cfDiv_repeat_subst
  `some_repeat_clos env = Recclosure env repeat_clos (implode "repeat")`);;

(* HOL4's ML functions of the script: rename_conv s renames the bound        *)
(* variable of an abstraction to s; let_a is the body of the repeat          *)
(* function (the same term as cfDiv_repeat_body)                             *)
let cfDiv_rename_conv s tm =
  let v,_ = dest_abs tm in ALPHA_CONV (mk_var(s,type_of v)) tm;;

let cfDiv_let_a = rand (rand (rand (rand (rator cfDiv_repeat_clos))));;

(* Local steps: EXCLUDED_MIDDLE (both forms) and NOT_ss where HOL4's fs uses  *)
(* them (not in the kit's default simpset); goal_assum (first_assum o        *)
(* mp_then Any mp_tac) is FIRST_ASSUM (IRULE_AT Any); AC UNION_COMM          *)
(* UNION_ASSOC is UNION_ACI; ARITH_ss for HOL4's clock arithmetic; HOL4's    *)
(* fs [FORALL_PROD] >> metis_tac [] by ASM_MESON_TAC; HOL4's pop_assum        *)
(* mp_tac >> simp [Once LESS_EQ_EXISTS] is done on the assumption SUC i <= n  *)
(* (the kit's ONCE rewrites the consequent first); METIS_PROVE is MESON;     *)
(* the function equation's bound variable is renamed ck as in HOL4; the      *)
(* kit's RFS rewrites the folded abbreviations, FS finishes                   *)
let repeat_POSTd0 = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) env fv xv H Q.
     (?Hs events vs io.
        vs 0 = xv /\ H ==>> Hs 0 /\
        (!i. ?P. Hs i = P STAR set_sep_one (cf_FFI_full (events i))) /\
        (!i.
           (cfApp_app p fv [vs i] (Hs i)
              (POSTv v'. set_sep_cond (v' = vs (SUC i)) STAR Hs (SUC i)))) /\
        lprefix_lub (IMAGE (llist_fromList o events) (:num)) io /\
        Q io)
     ==>
     cfApp_app p (some_repeat_clos env) [fv; xv] H ((POSTd) Q)`,
  REPEAT STRIP_TAC THEN
  RW[cfApp_app_def; cfApp_app_basic_def] THEN
  RFS[some_repeat_clos_def; do_opapp_def; ONCE find_recfun_def] THEN
  RFS[POSTv_eq; PULL_EXISTS; SEP_EXISTS_THM; cond_STAR] THEN
  REWRITE_TAC[CONJ_ASSOC] THEN
  ONCE_REWRITE_TAC[CONJ_SYM] THEN
  SIMP[ONCE evaluate_to_heap_def] THEN
  RFS[evaluate_ck_def; evaluate_def; PULL_EXISTS; st2heap_clock] THEN
  QBY "SPLIT3 (st2heap p st) (h_i,h_k,EMPTY)" (RFS[SPLIT3_def; SPLIT_def]) THEN
  ASM_EXISTS_TAC THEN RFS[] THEN
  FIRST_ASSUM (fun th -> IRULE_AT Any th) THEN
  REPEAT STRIP_TAC THEN
  RENAME_TAC ["SPLIT (st2heap p st1) (h_j,h_l)"] THEN
  QEXISTS_TAC "cf_Div io" THEN
  RFS[POSTd_eq] THEN RFS[set_sep_emp_def] THEN
  QEXISTS_TAC "UNIV DIFF h_l" THEN
  QEXISTS_TAC "UNIV" THEN
  CONJ_TAC THENL
   [RFS[NOT_ss; SPLIT3_def; IN_DISJOINT; EXTENSION; EXCLUDED_MIDDLE; TAUT `!t. ~t \/ t`];
    ALL_TAC] THEN
  RFS[evaluate_to_heap_def] THEN
  RFS[cfApp_app_def; cfApp_app_basic_def; POSTv_eq; PULL_EXISTS] THEN
  RFS[evaluate_to_heap_def; PULL_EXISTS; cond_STAR] THEN
  QABBREV_TAC "assert_Hs = \\i st. ?h_i h_k. SPLIT (st2heap p st) (h_i,h_k) /\\ Hs i h_i" THEN
  QBY "!i st0. assert_Hs i st0 ==>
         ?env exp ck st1.
           assert_Hs (i+1) st1 /\\
           do_opapp [fv; vs i] = SOME (env,exp) /\\
           evaluate_ck ck st0 env [exp] = (st1,Rval [vs (i+1)]) /\\
           state_clock st1 = 0"
    (RFS[ABBR "assert_Hs"; PULL_EXISTS] THEN REPEAT STRIP_TAC THEN
     FIRST_ASSUM DRULE THEN DISCH_THEN DRULE THEN
     STRIP_TAC THEN RFS[ADD1] THEN
     RFS[evaluate_ck_def] THEN
     DRULE evaluate_set_clock THEN
     DISCH_THEN (QSPEC_THEN "0" MP_TAC) THEN STRIP_TAC THEN RFS[] THEN
     QEXISTS_TAC "ck1" THEN RFS[st2heap_clock] THEN
     RENAME_TAC ["SPLIT3 (st2heap p st4) (h1,h2,h3)"] THEN
     QEXISTS_TAC "h1" THEN RFS[] THEN
     QEXISTS_TAC "h2 UNION h3" THEN RFS[] THEN
     RFS[SPLIT3_def; SPLIT_def; IN_DISJOINT; UNION_ACI] THEN
     ASM_MESON_TAC[]) THEN
  QBY "!x. ?ck st1. let (i,st0) = x in
          assert_Hs i st0 ==>
          ?env exp.
            assert_Hs (i+1) st1 /\\
            do_opapp [fv; vs i] = SOME (env,exp) /\\
            evaluate_ck ck st0 env [exp] = (st1,Rval [vs (i+1)]) /\\
            state_clock st1 = 0" (RFS[FORALL_PAIR_THM] THEN ASM_MESON_TAC[]) THEN
  POP_ASSUM MP_TAC THEN
  CONV_TAC (RATOR_CONV (CAKE_SIMPLIFY_CONV std_ss [SKOLEM_THM])) THEN
  SIMP[] THEN
  RFS[FORALL_PAIR_THM] THEN
  CONV_TAC ((RATOR_CONV o PATH_CONV "rr") (cfDiv_rename_conv "clocks")) THEN
  CONV_TAC ((RATOR_CONV o PATH_CONV "rrar") (cfDiv_rename_conv "states")) THEN
  CONV_TAC ((RATOR_CONV o PATH_CONV "rrarar") (cfDiv_rename_conv "i")) THEN
  CONV_TAC ((RATOR_CONV o PATH_CONV "rrararar") (cfDiv_rename_conv "st0")) THEN
  STRIP_TAC THEN
  QABBREV_TAC "get_i = get_index st1 states" THEN
  QABBREV_TAC "cks = clocks o get_i" THEN
  QABBREV_TAC "sts = \\i. if i = 0 then st1 else states (get_index st1 states (i-1))" THEN
  QBY "!i. ?env exp.
          do_opapp [fv; vs i] = SOME (env,exp) /\\
          evaluate_ck (cks i) (sts i) env [exp] = (sts (i+1),Rval [vs (i + 1)]) /\\
          state_clock (sts (i+1)) = 0 /\\
          assert_Hs i (sts i) /\\ assert_Hs (i+1) (sts (i+1))"
    (HOL4_INDUCT_TAC THENL
      [RFS[ABBR "sts"; ABBR "cks"; ABBR "get_i"] THEN
       QBY "assert_Hs 0 st1"
         (RFS[ABBR "assert_Hs"] THEN ASM_EXISTS_TAC THEN RFS[SEP_IMP_def]) THEN
       RFS[] THEN ONCE_REWRITE_TAC[get_index_def] THEN RFS[] THEN
       FIRST_X_ASSUM DRULE THEN STRIP_TAC THEN RFS[];
       ALL_TAC] THEN
     RFS[ARITH_ss; ADD1] THEN
     FIRST_X_ASSUM DRULE THEN
     STRIP_TAC THEN RFS[] THEN
     QBY "(states (i + 1,sts (i + 1))) = sts (i+2)"
       (RFS[ABBR "sts"; ABBR "cks"; ABBR "get_i"] THEN
        ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN
        SIMP[ARITH_ss; ONCE get_index_def]) THEN
     QBY "clocks (i + 1,sts (i + 1)) = cks (i+1)"
       (RFS[ABBR "sts"; ABBR "cks"; ABBR "get_i"] THEN
        ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN
        SIMP[ARITH_ss; ONCE get_index_def]) THEN
     RFS[ARITH_ss]) THEN
  QABBREV_TAC "cks_sum = \\i. SUM (list_of_seq cks i) + 3 * i" THEN
  QABBREV_TAC (string_of_term (cfDiv_repeat_subst
    `nth_env = \i. (sem_env_v_fupd (combin_K (nsBind (implode "x") ((vs:num->v) i)
       (nsBind (implode "f") (fv:v) (build_rec_env repeat_clos (env:v sem_env)
       (sem_env_v env))))) env)`)) THEN
  QBY (string_of_term (cfDiv_repeat_subst
    `(sem_env_v_fupd (combin_K (nsBind (implode "x") ((vs:num->v) 0)
       (nsBind (implode "f") (fv:v) (build_rec_env repeat_clos (env:v sem_env)
       (sem_env_v env))))) env) = nth_env 0`)) (RFS[ABBR "nth_env"]) THEN
  RFS[] THEN POP_ASSUM (K ALL_TAC) THEN
  QABBREV_TAC ("body = " ^ string_of_term cfDiv_let_a) THEN
  QBY "!i n.
         i <= n ==>
         ?st'.
            evaluate_ck (cks_sum n - cks_sum i) (sts i) (nth_env i) [body] =
              (st',Rerr (Rabort Rtimeout_error)) /\\
            ffi_state_io_events (state_ffi st') = events n"
   (COMPLETE_INDUCT_ON "n - i" THEN RW[] THEN
    RFS[PULL_FORALL] THEN QCASES_ON "n = i" THEN RFS[] THEN HOL4_RVEQ_TAC THENL
     [SIMP[ONCE evaluate_def; ABBR "body"; evaluate_ck_def] THEN
      SIMP[ONCE evaluate_def; ABBR "nth_env"] THEN
      REPLICATE_TAC 4 (SIMP[ONCE evaluate_def]) THEN
      FIRST_X_ASSUM (QSPEC_THEN "i" MP_TAC) THEN RW[] THEN RFS[] THEN
      QUNABBREV_TAC "assert_Hs" THEN RFS[] THEN
      LAST_X_ASSUM (QSPEC_THEN "i" MP_TAC) THEN
      RW[] THEN RFS[] THEN RFS[STAR_def; set_sep_one_def; SPLIT_def; EXTENSION] THEN
      MATCH_MP_TAC FFI_full_IN_st2heap_IMP THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    SIMP[ONCE evaluate_def; ABBR "body"; evaluate_ck_def] THEN
    SIMP[ONCE evaluate_def; ABBR "nth_env"] THEN
    REPLICATE_TAC 3 (SIMP[ONCE evaluate_def]) THEN
    QPAT_X_ASSUM "!i. ?x. _" (QSPEC_THEN "i" MP_TAC) THEN RW[] THEN RFS[] THEN
    QBY "cks_sum i + 3 + cks i <= cks_sum n"
      (RFS[ABBR "cks_sum"] THEN
       QBY "SUC i <= n" (RFS[ARITH_ss]) THEN
       POP_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[LESS_EQ_EXISTS]) THEN
       RW[ADD1; LEFT_ADD_DISTRIB] THEN RFS[] THEN
       QSUFF_TAC "SUM (list_of_seq cks i) + cks i <= SUM (list_of_seq cks ((i + d) + 1))" THENL
        [RFS[ARITH_ss]; ALL_TAC] THEN
       GEN_REWRITE_TAC LAND_CONV [ADD_SYM] THEN
       RFS[GSYM SUM_GENLIST_SUC] THEN
       MATCH_MP_TAC SUM_GENLIST_LESS_EQ THEN RFS[ARITH_ss]) THEN
    SIMP[ARITH_ss; dec_clock_def; nsOptBind_def] THEN
    RFS[evaluate_ck_def] THEN
    DRULE evaluate_add_to_clock THEN RFS[] THEN
    DISCH_THEN (QSPEC_THEN "(cks_sum n - (cks_sum i + 1)) - cks i" MP_TAC) THEN
    QBY "cks_sum n - (cks_sum i + 1) - cks i + cks i = cks_sum n - (cks_sum i + 1)"
      (RFS[ARITH_ss]) THEN
    RFS[ARITH_ss] THEN
    DISCH_THEN (K ALL_TAC) THEN
    REPLICATE_TAC 3 (SIMP[ONCE evaluate_def]) THEN
    RFS[pat_bindings_def] THEN
    RFS[pmatch_def; same_ctor_def; same_type_def] THEN
    RFS[build_rec_env_def] THEN
    REPLICATE_TAC 3 (SIMP[ARITH_ss; ONCE evaluate_def]) THEN
    REPLICATE_TAC 3 (SIMP[ARITH_ss; ONCE evaluate_def]) THEN
    SIMP[ARITH_ss; ONCE evaluate_def] THEN
    SIMP[ARITH_ss; do_opapp_def; ONCE find_recfun_def] THEN
    SIMP[ARITH_ss; ONCE evaluate_def] THEN
    RFS[ARITH_ss; dec_clock_def] THEN
    QBY "cks i + (cks_sum i + 3) = cks_sum (i+1)"
      (RFS[ABBR "cks_sum"; GSYM ADD1] THEN RFS[GENLIST] THEN
       RFS[ARITH_ss; SNOC_APPEND; SUM_APPEND]) THEN
    RFS[ARITH_ss; AND_IMP_INTRO; build_rec_env_def]) THEN
  POP_ASSUM (QSPEC_THEN "0" MP_TAC) THEN
  RFS[ABBR "sts"] THEN STRIP_TAC THEN
  QBY "cks_sum 0 = 0" (RFS[ABBR "cks_sum"]) THEN RFS[] THEN
  CONJ_TAC THENL
   [RW[] THEN FIRST_ASSUM (QSPEC_THEN "ck" MP_TAC) THEN
    STRIP_TAC THEN IMP_RES_TAC evaluate_ck_timeout_error_IMP THEN
    POP_ASSUM MATCH_MP_TAC THEN
    UNABBREV_ALL_TAC THEN RFS[ARITH_ss; GENLIST_CONS];
    ALL_TAC] THEN
  MATCH_MP_TAC (GEN_ALL lprefix_lub_skip) THEN
  QEXISTS_TAC "cks_sum" THEN
  RFS[LPREFIX_fromList; from_toList] THEN
  RW[] THENL
   [RFS[evaluate_ck_def] THEN
    QSPECL_THEN ["state_clock_fupd (combin_K ck) st1"; "nth_env 0"; "[body]"; "1"] MP_TAC
      (CONJUNCT1 evaluate_add_to_clock_io_events_mono) THEN
    RFS[io_events_mono_def];
    RFS[ABBR "cks_sum"] THEN
    QSUFF_TAC "SUM (list_of_seq cks ck) <= SUM (list_of_seq cks (ck + 1))" THENL
     [RFS[ARITH_ss]; ALL_TAC] THEN
    MATCH_MP_TAC SUM_GENLIST_LESS_EQ THEN RFS[ARITH_ss];
    ALL_TAC] THEN
  QPAT_X_ASSUM "lprefix_lub _ io" MP_TAC THEN
  MATCH_MP_TAC (MESON[] `!(x:num->(io_event)llist) y u io.
     x = y ==> lprefix_lub (IMAGE x u) io ==> lprefix_lub (IMAGE y u) io`) THEN
  RFS[FUN_EQ_THM] THEN RW[] THEN
  RENAME1 "SUM (list_of_seq cks ck)" THEN
  FIRST_X_ASSUM (QSPEC_THEN "ck" STRIP_ASSUME_TAC) THEN RFS[] THEN FS[]);;

let IMP_app_POSTd = prove
 (`make_stepfun_closure env fname farg fbody = SOME stepv /\
   ~(fname = farg) /\
   (?Hs events vs io.
      vs 0 = xv /\ H ==>> Hs 0 STAR set_sep_one (cf_FFI_full (events 0)) /\
      (!i.
         cfApp_app p stepv [vs i] (Hs i STAR set_sep_one (cf_FFI_full (events i)))
           (POSTv v'. set_sep_cond (v' = vs (SUC i)) STAR
                      Hs (SUC i) STAR set_sep_one (cf_FFI_full (events (SUC i))))) /\
      lprefix_lub (IMAGE (llist_fromList o events) (:num)) io /\ Q io) ==>
   cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
     (Recclosure env [(fname,farg,fbody)] fname) [xv] H ((POSTd) Q)`,
  STRIP_TAC THEN
  MATCH_MP_TAC make_repeat_closure_sound THEN RFS[] THEN
  RFS[make_repeat_closure_def] THEN
  HOL4_RVEQ_TAC THEN RFS[] THEN HOL4_RVEQ_TAC THEN RFS[] THEN
  MATCH_MP_TAC app_opapp_intro THEN
  RFS[evaluate_def; build_rec_env_def] THEN
  RFS[GSYM some_repeat_clos_def] THEN
  MATCH_MP_TAC (GEN_ALL repeat_POSTd0) THEN RFS[] THEN
  QEXISTS_TAC "\\i. Hs i STAR set_sep_one (cf_FFI_full (events i))" THEN
  QEXISTS_TAC "events" THEN
  QEXISTS_TAC "vs" THEN
  QEXISTS_TAC "io" THEN
  RFS[] THEN CONJ_TAC THENL
   [RW[] THEN QEXISTS_TAC "Hs i" THEN RFS[]; ALL_TAC] THEN
  RW[] THEN RFS[STAR_ASSOC]);;

(* -- FFI_part -- *)

let limited_parts_def = cake_def
  `limited_parts ns ((proj:FFI->(mlstring,ffi)fmap),
                     (parts:((mlstring)list#ffi_next)list)) <=>
     ns = FLAT (MAP FST parts)`;;

let FFI_part_IN_st2heap_IMP = prove
 (`cf_FFI_part s u ns events IN
     st2heap (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) (st:(FFI)state)
   ==> FILTER (ffi_has_index_in ns) (ffi_state_io_events (state_ffi st)) = events`,
  STRIP_TAC THEN RFS[st2heap_def] THENL
   [RFS[store2heap_def; FFI_part_NOT_IN_store2heap_aux]; ALL_TAC] THEN
  QCASES_ON "p" THEN RFS[ffi2heap_def] THEN
  QCASES_ON "parts_ok (state_ffi st) (q,r)" THEN RFS[]);;

let limited_FFI_part_IN_st2heap_IMP = prove
 (`limited_parts ns (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) ==>
   cf_FFI_part s u ns events IN st2heap p (st:(FFI)state) ==>
   ffi_state_io_events (state_ffi st) = events`,
  REPEAT STRIP_TAC THEN
  RFS[st2heap_def] THENL
   [RFS[store2heap_def; FFI_part_NOT_IN_store2heap_aux]; ALL_TAC] THEN
  QCASES_ON "p" THEN RFS[ffi2heap_def] THEN
  QCASES_ON "parts_ok (state_ffi st) (q,r)" THEN RFS[] THEN
  IRULE((snd o EQ_IMP_RULE o SPEC_ALL) EQ_SYM_EQ) THEN
  IRULE((snd o EQ_IMP_RULE o SPEC_ALL) FILTER_EQ_ID) THEN
  RFS[parts_ok_def; limited_parts_def]);;

(* Local steps as in repeat_POSTd0; in addition, HOL4's irule                 *)
(* limited_FFI_part_IN_st2heap_IMP is followed by qexists_tac for ns p s u:  *)
(* the kit's IRULE orders the existentials s u ns p                          *)
let repeat_POSTd_one_FFI_part = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) env fv xv H Q ns.
     limited_parts ns p /\
     (?Hs events vs ss u io.
        vs 0 xv /\ H ==>> Hs 0 /\
        (!i. ?P. Hs i = P STAR set_sep_one (cf_FFI_part (ss i) u ns (events i))) /\
        (!i xv. vs i xv ==>
           (cfApp_app p fv [xv] (Hs i)
              (POSTv v'. set_sep_cond (vs (SUC i) v') STAR Hs (SUC i)))) /\
        lprefix_lub (IMAGE (llist_fromList o events) (:num)) io /\
        Q io)
     ==>
     cfApp_app p (some_repeat_clos env) [fv; xv] H ((POSTd) Q)`,
  REPEAT STRIP_TAC THEN
  RW[cfApp_app_def; cfApp_app_basic_def] THEN
  RFS[some_repeat_clos_def; do_opapp_def; ONCE find_recfun_def] THEN
  RFS[POSTv_eq; PULL_EXISTS; SEP_EXISTS_THM; cond_STAR] THEN
  REWRITE_TAC[CONJ_ASSOC] THEN
  ONCE_REWRITE_TAC[CONJ_SYM] THEN
  SIMP[ONCE evaluate_to_heap_def] THEN
  RFS[evaluate_ck_def; evaluate_def; PULL_EXISTS; st2heap_clock] THEN
  QBY "SPLIT3 (st2heap p st) (h_i,h_k,EMPTY)" (RFS[SPLIT3_def; SPLIT_def]) THEN
  ASM_EXISTS_TAC THEN RFS[] THEN
  FIRST_ASSUM (fun th -> IRULE_AT Any th) THEN
  REPEAT STRIP_TAC THEN
  RENAME_TAC ["SPLIT (st2heap p st1) (h_j,h_l)"] THEN
  QEXISTS_TAC "cf_Div io" THEN
  RFS[POSTd_eq] THEN RFS[set_sep_emp_def] THEN
  QEXISTS_TAC "UNIV DIFF h_l" THEN
  QEXISTS_TAC "UNIV" THEN
  CONJ_TAC THENL
   [RFS[NOT_ss; SPLIT3_def; IN_DISJOINT; EXTENSION; EXCLUDED_MIDDLE; TAUT `!t. ~t \/ t`];
    ALL_TAC] THEN
  RFS[evaluate_to_heap_def] THEN
  RFS[cfApp_app_def; cfApp_app_basic_def; POSTv_eq; PULL_EXISTS] THEN
  RFS[evaluate_to_heap_def; PULL_EXISTS; cond_STAR] THEN
  QABBREV_TAC "assert_Hs = \\i st. ?h_i h_k. SPLIT (st2heap p st) (h_i,h_k) /\\ Hs i h_i" THEN
  QBY "!i xv st0.
        assert_Hs i st0 /\\ vs i xv ==>
        ?env exp ck st1 xv'.
          assert_Hs (i+1) st1 /\\
          do_opapp [fv; xv] = SOME (env,exp) /\\
          evaluate_ck ck st0 env [exp] = (st1,Rval [xv']) /\\
          vs (i+1) xv' /\\
          state_clock st1 = 0"
    (RFS[ABBR "assert_Hs"; PULL_EXISTS] THEN REPEAT STRIP_TAC THEN
   FIRST_ASSUM DRULE THEN DISCH_THEN DRULE THEN
   DISCH_THEN DRULE THEN
   STRIP_TAC THEN RFS[ADD1] THEN
   DRULE SPLIT_of_SPLIT3_2u3 THEN
   STRIP_TAC THEN
     CONV_TAC SWAP_EXISTS_CONV THEN
   QEXISTS_TAC "state_clock_fupd (combin_K 0) st'" THEN
   SIMP[st2heap_clock] THEN
   ASM_EXISTS_TAC THEN SIMP[] THEN
   PURE_ONCE_REWRITE_TAC[CONJ_SYM] THEN
   ASM_EXISTS_TAC THEN SIMP[] THEN
   RFS[evaluate_ck_def] THEN
   DRULE evaluate_set_clock THEN
   DISCH_THEN (QSPEC_THEN "0" MP_TAC) THEN STRIP_TAC THEN RFS[] THEN
   QEXISTS_TAC "ck1" THEN RFS[st2heap_clock]) THEN
  QBY "!x. ?ck st1 xv'. let (i,st0,xv) = x in
          assert_Hs i st0 /\\ vs i xv ==>
          ?env exp.
            assert_Hs (i+1) st1 /\\
            do_opapp [fv; xv] = SOME (env,exp) /\\
            evaluate_ck ck st0 env [exp] = (st1,Rval [xv']) /\\
            vs (i+1) xv' /\\
            state_clock st1 = 0" (RFS[FORALL_PAIR_THM] THEN ASM_MESON_TAC[]) THEN
   POP_ASSUM MP_TAC THEN
   CONV_TAC (RATOR_CONV (CAKE_SIMPLIFY_CONV std_ss [SKOLEM_THM])) THEN
   SIMP[] THEN
   RFS[FORALL_PAIR_THM] THEN
   CONV_TAC ((RATOR_CONV o PATH_CONV "rr") (cfDiv_rename_conv "clocks")) THEN
   CONV_TAC ((RATOR_CONV o PATH_CONV "rrar") (cfDiv_rename_conv "states")) THEN
   CONV_TAC ((RATOR_CONV o PATH_CONV "rrarar") (cfDiv_rename_conv "values")) THEN
   CONV_TAC ((RATOR_CONV o PATH_CONV "rrararar") (cfDiv_rename_conv "i")) THEN
   CONV_TAC ((RATOR_CONV o PATH_CONV "rrarararar") (cfDiv_rename_conv "st0")) THEN
   STRIP_TAC THEN
  QABBREV_TAC "svpairs = (\\x. states x, values x)" THEN
   QABBREV_TAC "get_i = get_index (st1,xv) svpairs" THEN
   QABBREV_TAC "cks = clocks o get_i" THEN
   QABBREV_TAC "sts = \\i. if i = 0 then st1 else states (get_index (st1,xv) svpairs (i-1))" THEN
   QABBREV_TAC "vls = \\i. if i = 0 then xv else values (get_index (st1,xv) svpairs (i-1))" THEN
   QBY "!i. ?env exp.
          do_opapp [fv; vls i] = SOME (env,exp) /\\
          evaluate_ck (cks i) (sts i) env [exp] = (sts (i+1),Rval [vls (i + 1)]) /\\
          state_clock (sts (i+1)) = 0 /\\
          assert_Hs i (sts i) /\\ assert_Hs (i+1) (sts (i+1)) /\\
          vs (i+1) (vls (i+1))"
    (HOL4_INDUCT_TAC THENL
      [RFS[ABBR "sts"; ABBR "cks"; ABBR "get_i"; ABBR "svpairs"; ABBR "vls"] THEN
       QBY "assert_Hs 0 st1"
         (RFS[ABBR "assert_Hs"] THEN ASM_EXISTS_TAC THEN RFS[SEP_IMP_def]) THEN
       QBY "vs 0 xv" (SIMP[]) THEN
       RFS[] THEN ONCE_REWRITE_TAC[get_index_def] THEN RFS[] THEN
       FIRST_X_ASSUM DRULE THEN DISCH_THEN DRULE THEN STRIP_TAC THEN RFS[];
       ALL_TAC] THEN
     RFS[ARITH_ss; ADD1] THEN
     FIRST_X_ASSUM DRULE THEN DISCH_THEN DRULE THEN
     STRIP_TAC THEN RFS[] THEN
     QBY "(states (i + 1,sts (i + 1),vls(i+1))) = sts (i+2)"
       (RFS[ABBR "sts"; ABBR "cks"; ABBR "get_i"; ABBR "vls"; ABBR "svpairs"] THEN
        ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN
        SIMP[ARITH_ss; ONCE get_index_def]) THEN
     QBY "(values (i + 1,sts (i + 1),vls(i+1))) = vls (i+2)"
       (RFS[ABBR "sts"; ABBR "cks"; ABBR "get_i"; ABBR "vls"; ABBR "svpairs"] THEN
        ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN
        SIMP[ARITH_ss; ONCE get_index_def]) THEN
     QBY "clocks (i + 1,sts (i + 1),vls(i+1)) = cks (i+1)"
       (RFS[ABBR "sts"; ABBR "cks"; ABBR "get_i"; ABBR "vls"; ABBR "svpairs"] THEN
        ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN
        SIMP[ARITH_ss; ONCE get_index_def]) THEN
     RFS[ARITH_ss]) THEN
  QABBREV_TAC "cks_sum = \\i. SUM (list_of_seq cks i) + 3 * i" THEN
  QABBREV_TAC (string_of_term (cfDiv_repeat_subst
    `nth_env = \i. (sem_env_v_fupd (combin_K (nsBind (implode "x") ((vls:num->v) i)
       (nsBind (implode "f") (fv:v) (build_rec_env repeat_clos (env:v sem_env)
       (sem_env_v env))))) env)`)) THEN
  QBY (string_of_term (cfDiv_repeat_subst
    `(sem_env_v_fupd (combin_K (nsBind (implode "x") ((vls:num->v) 0)
       (nsBind (implode "f") (fv:v) (build_rec_env repeat_clos (env:v sem_env)
       (sem_env_v env))))) env) = nth_env 0`)) (RFS[ABBR "nth_env"]) THEN
  RFS[] THEN POP_ASSUM (K ALL_TAC) THEN
  QABBREV_TAC ("body = " ^ string_of_term cfDiv_let_a) THEN
  QBY "!i n.
         i <= n ==>
         ?st'.
            evaluate_ck (cks_sum n - cks_sum i) (sts i) (nth_env i) [body] =
              (st',Rerr (Rabort Rtimeout_error)) /\\
            ffi_state_io_events (state_ffi st') = events n"
   (COMPLETE_INDUCT_ON "n - i" THEN RW[] THEN
    RFS[PULL_FORALL] THEN QCASES_ON "n = i" THEN RFS[] THEN HOL4_RVEQ_TAC THENL
     [SIMP[ONCE evaluate_def; ABBR "body"; evaluate_ck_def] THEN
      SIMP[ONCE evaluate_def; ABBR "nth_env"] THEN
      REPLICATE_TAC 4 (SIMP[ONCE evaluate_def]) THEN
      FIRST_X_ASSUM (QSPEC_THEN "i" MP_TAC) THEN RW[] THEN RFS[] THEN
      QUNABBREV_TAC "assert_Hs" THEN RFS[] THEN
      LAST_X_ASSUM (QSPEC_THEN "i" MP_TAC) THEN
      RW[] THEN RFS[] THEN RFS[STAR_def; set_sep_one_def; SPLIT_def; EXTENSION] THEN
      IRULE limited_FFI_part_IN_st2heap_IMP THEN
      MAP_EVERY QEXISTS_TAC ["ss i"; "u"; "ns"; "p"] THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    SIMP[ONCE evaluate_def; ABBR "body"; evaluate_ck_def] THEN
    SIMP[ONCE evaluate_def; ABBR "nth_env"] THEN
    REPLICATE_TAC 3 (SIMP[ONCE evaluate_def]) THEN
    QPAT_X_ASSUM "!i. ?x. _" (QSPEC_THEN "i" MP_TAC) THEN RW[] THEN RFS[] THEN
    QBY "cks_sum i + 3 + cks i <= cks_sum n"
      (RFS[ABBR "cks_sum"] THEN
       QBY "SUC i <= n" (RFS[ARITH_ss]) THEN
       POP_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[LESS_EQ_EXISTS]) THEN
       RW[ADD1; LEFT_ADD_DISTRIB] THEN RFS[] THEN
       QSUFF_TAC "SUM (list_of_seq cks i) + cks i <= SUM (list_of_seq cks ((i + d) + 1))" THENL
        [RFS[ARITH_ss]; ALL_TAC] THEN
       GEN_REWRITE_TAC LAND_CONV [ADD_SYM] THEN
       RFS[GSYM SUM_GENLIST_SUC] THEN
       MATCH_MP_TAC SUM_GENLIST_LESS_EQ THEN RFS[ARITH_ss]) THEN
    SIMP[ARITH_ss; dec_clock_def; nsOptBind_def] THEN
    RFS[evaluate_ck_def] THEN
    DRULE evaluate_add_to_clock THEN RFS[] THEN
    DISCH_THEN (QSPEC_THEN "(cks_sum n - (cks_sum i + 1)) - cks i" MP_TAC) THEN
    QBY "cks_sum n - (cks_sum i + 1) - cks i + cks i = cks_sum n - (cks_sum i + 1)"
      (RFS[ARITH_ss]) THEN
    RFS[ARITH_ss] THEN
    DISCH_THEN (K ALL_TAC) THEN
    REPLICATE_TAC 3 (SIMP[ONCE evaluate_def]) THEN
    RFS[pat_bindings_def] THEN
    RFS[pmatch_def; same_ctor_def; same_type_def] THEN
    RFS[build_rec_env_def] THEN
    REPLICATE_TAC 3 (SIMP[ARITH_ss; ONCE evaluate_def]) THEN
    REPLICATE_TAC 3 (SIMP[ARITH_ss; ONCE evaluate_def]) THEN
    SIMP[ARITH_ss; ONCE evaluate_def] THEN
    SIMP[ARITH_ss; do_opapp_def; ONCE find_recfun_def] THEN
    SIMP[ARITH_ss; ONCE evaluate_def] THEN
    RFS[ARITH_ss; dec_clock_def] THEN
    QBY "cks i + (cks_sum i + 3) = cks_sum (i+1)"
      (RFS[ABBR "cks_sum"; GSYM ADD1] THEN RFS[GENLIST] THEN
       RFS[ARITH_ss; SNOC_APPEND; SUM_APPEND]) THEN
    RFS[ARITH_ss; AND_IMP_INTRO; build_rec_env_def]) THEN
  POP_ASSUM (QSPEC_THEN "0" MP_TAC) THEN
   RFS[ABBR "sts"] THEN STRIP_TAC THEN
   QBY "cks_sum 0 = 0" (RFS[ABBR "cks_sum"]) THEN RFS[] THEN
   CONJ_TAC THENL
    [RW[] THEN FIRST_ASSUM (QSPEC_THEN "ck" MP_TAC) THEN
     STRIP_TAC THEN IMP_RES_TAC evaluate_ck_timeout_error_IMP THEN
     QBY "ck <= cks_sum ck" (UNABBREV_ALL_TAC THEN RFS[ARITH_ss]) THEN
     FIRST_X_ASSUM DRULE THEN
     UNABBREV_ALL_TAC THEN RFS[GENLIST_CONS];
     ALL_TAC] THEN
  MATCH_MP_TAC (GEN_ALL lprefix_lub_skip) THEN
   QEXISTS_TAC "cks_sum" THEN
   RFS[LPREFIX_fromList; from_toList] THEN
   RW[] THENL
    [RFS[evaluate_ck_def] THEN
     QSPECL_THEN ["state_clock_fupd (combin_K ck) st1"; "nth_env 0"; "[body]"; "1"] MP_TAC
       (CONJUNCT1 evaluate_add_to_clock_io_events_mono) THEN
     RFS[ABBR "nth_env"; ABBR "vls"; io_events_mono_def];
     RFS[ABBR "cks_sum"] THEN
     QSUFF_TAC "SUM (list_of_seq cks ck) <= SUM (list_of_seq cks (ck + 1))" THENL
      [RFS[ARITH_ss]; ALL_TAC] THEN
     MATCH_MP_TAC SUM_GENLIST_LESS_EQ THEN RFS[ARITH_ss];
     ALL_TAC] THEN
   QPAT_X_ASSUM "lprefix_lub _ io" MP_TAC THEN
   MATCH_MP_TAC (MESON[] `!(x:num->(io_event)llist) y u io.
      x = y ==> lprefix_lub (IMAGE x u) io ==> lprefix_lub (IMAGE y u) io`) THEN
   RFS[FUN_EQ_THM] THEN RW[] THEN
   RENAME1 "SUM (list_of_seq cks ck)" THEN
   FIRST_X_ASSUM (QSPEC_THEN "ck" STRIP_ASSUME_TAC) THEN
   UNABBREV_ALL_TAC THEN RFS[] THEN FS[]);;
let IMP_app_POSTd_one_FFI_part = prove
 (`make_stepfun_closure env fname farg fbody = SOME stepv /\
   ~(fname = farg) /\
   limited_parts ns (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) /\
   (?Hs events vs ss u io.
      vs 0 xv /\ H ==>> Hs 0 STAR set_sep_one (cf_FFI_part (ss 0) u ns (events 0)) /\
      (!i xv'.
         vs i xv' ==>
         cfApp_app p stepv [xv'] (Hs i STAR set_sep_one (cf_FFI_part (ss i) u ns (events i)))
           (POSTv v'. set_sep_cond (vs (SUC i) v') STAR
              Hs (SUC i) STAR set_sep_one (cf_FFI_part (ss (SUC i)) u ns (events (SUC i))))) /\
      lprefix_lub (IMAGE (llist_fromList o events) (:num)) io /\ Q io) ==>
   cfApp_app p (Recclosure env [(fname,farg,fbody)] fname) [xv] H ((POSTd) Q)`,
  STRIP_TAC THEN
  MATCH_MP_TAC make_repeat_closure_sound THEN RFS[] THEN
  RFS[make_repeat_closure_def] THEN
  HOL4_RVEQ_TAC THEN RFS[] THEN HOL4_RVEQ_TAC THEN RFS[] THEN
  MATCH_MP_TAC app_opapp_intro THEN
  RFS[evaluate_def; build_rec_env_def] THEN
  RFS[GSYM some_repeat_clos_def] THEN
  MATCH_MP_TAC (GEN_ALL repeat_POSTd_one_FFI_part) THEN RFS[] THEN
  QEXISTS_TAC "ns" THEN RFS[] THEN
  QEXISTS_TAC "\\i. Hs i STAR set_sep_one (cf_FFI_part (ss i) u ns (events i))" THEN
  MAP_EVERY QEXISTS_TAC ["events"; "vs"; "ss"; "u"; "io"] THEN
  RFS[] THEN CONJ_TAC THENL
   [RW[] THEN QEXISTS_TAC "Hs i" THEN RFS[]; ALL_TAC] THEN
  RW[] THEN RFS[STAR_ASSOC]);;
(* -- old repeat approach -- *)

(* HOL4 appends the declaration fun repeat f x = repeat f (f x); to the     *)
(* translation here and fetches repeat_v_def: both are in                    *)
(* characteristic/cfDiv.ml (the code part of cfDiv, decision D2); HOL4's st *)
(* (get_ml_prog_state ()) is cfDiv's translation state, which xcf "repeat"  *)
(* below takes from the translation "cfDiv"                                  *)

(* HOL4 [local] *)
let evaluate_IMP_io_events_mono = prove
 (`evaluate (s:(FFI)state) e exp = (t,res) ==> io_events_mono (state_ffi s) (state_ffi t)`,
  ASM_METIS_TAC[evaluate_io_events_mono; FST]);;

(* Local steps as in repeat_POSTd0 *)
let repeat_POSTd = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) fv xv H Q.
     (?Hs events vs io.
        vs 0 = xv /\ H ==>> Hs 0 /\
        (!i. ?P. Hs i = P STAR set_sep_one (cf_FFI_full (events i))) /\
        (!i.
           (cfApp_app p fv [vs i] (Hs i)
              (POSTv v'. set_sep_cond (v' = vs (SUC i)) STAR Hs (SUC i)))) /\
        lprefix_lub (IMAGE (llist_fromList o events) (:num)) io /\
        Q io)
     ==>
     cfApp_app p repeat_v [fv; xv] H ((POSTd) Q)`,
  REPEAT STRIP_TAC THEN
  RW[cfApp_app_def; cfApp_app_basic_def] THEN
  RFS[repeat_v_def; do_opapp_def; ONCE find_recfun_def] THEN
  RFS[POSTv_eq; PULL_EXISTS; SEP_EXISTS_THM; cond_STAR] THEN
  REWRITE_TAC[CONJ_ASSOC] THEN
  ONCE_REWRITE_TAC[CONJ_SYM] THEN
  SIMP[ONCE evaluate_to_heap_def] THEN
  RFS[evaluate_ck_def; evaluate_def; PULL_EXISTS; st2heap_clock] THEN
  QBY "SPLIT3 (st2heap p st) (h_i,h_k,EMPTY)" (RFS[SPLIT3_def; SPLIT_def]) THEN
  ASM_EXISTS_TAC THEN RFS[] THEN
  FIRST_ASSUM (fun th -> IRULE_AT Any th) THEN
  REPEAT STRIP_TAC THEN
  RENAME_TAC ["SPLIT (st2heap p st1) (h_j,h_l)"] THEN
  QEXISTS_TAC "cf_Div io" THEN
  RFS[POSTd_eq] THEN RFS[set_sep_emp_def] THEN
  QEXISTS_TAC "UNIV DIFF h_l" THEN
  QEXISTS_TAC "UNIV" THEN
  CONJ_TAC THENL
   [RFS[NOT_ss; SPLIT3_def; IN_DISJOINT; EXTENSION; EXCLUDED_MIDDLE; TAUT `!t. ~t \/ t`];
    ALL_TAC] THEN
  RFS[evaluate_to_heap_def] THEN
  RFS[cfApp_app_def; cfApp_app_basic_def; POSTv_eq; PULL_EXISTS] THEN
  RFS[evaluate_to_heap_def; PULL_EXISTS; cond_STAR] THEN
  QABBREV_TAC "assert_Hs = \\i st. ?h_i h_k. SPLIT (st2heap p st) (h_i,h_k) /\\ Hs i h_i" THEN
  QBY "!i st0. assert_Hs i st0 ==>
         ?env exp ck st1.
           assert_Hs (i+1) st1 /\\
           do_opapp [fv; vs i] = SOME (env,exp) /\\
           evaluate_ck ck st0 env [exp] = (st1,Rval [vs (i+1)]) /\\
           state_clock st1 = 0"
    (RFS[ABBR "assert_Hs"; PULL_EXISTS] THEN REPEAT STRIP_TAC THEN
     FIRST_ASSUM DRULE THEN DISCH_THEN DRULE THEN
     STRIP_TAC THEN RFS[ADD1] THEN
     RFS[evaluate_ck_def] THEN
     DRULE evaluate_set_clock THEN
     DISCH_THEN (QSPEC_THEN "0" MP_TAC) THEN STRIP_TAC THEN RFS[] THEN
     QEXISTS_TAC "ck1" THEN RFS[st2heap_clock] THEN
     RENAME_TAC ["SPLIT3 (st2heap p st4) (h1,h2,h3)"] THEN
     QEXISTS_TAC "h1" THEN RFS[] THEN
     QEXISTS_TAC "h2 UNION h3" THEN RFS[] THEN
     RFS[SPLIT3_def; SPLIT_def; IN_DISJOINT; UNION_ACI] THEN
     ASM_MESON_TAC[]) THEN
  QBY "!x. ?ck st1. let (i,st0) = x in
          assert_Hs i st0 ==>
          ?env exp.
            assert_Hs (i+1) st1 /\\
            do_opapp [fv; vs i] = SOME (env,exp) /\\
            evaluate_ck ck st0 env [exp] = (st1,Rval [vs (i+1)]) /\\
            state_clock st1 = 0" (RFS[FORALL_PAIR_THM] THEN ASM_MESON_TAC[]) THEN
  POP_ASSUM MP_TAC THEN
  CONV_TAC (RATOR_CONV (CAKE_SIMPLIFY_CONV std_ss [SKOLEM_THM])) THEN
  SIMP[] THEN
  RFS[FORALL_PAIR_THM] THEN
  CONV_TAC ((RATOR_CONV o PATH_CONV "rr") (cfDiv_rename_conv "clocks")) THEN
  CONV_TAC ((RATOR_CONV o PATH_CONV "rrar") (cfDiv_rename_conv "states")) THEN
  CONV_TAC ((RATOR_CONV o PATH_CONV "rrarar") (cfDiv_rename_conv "i")) THEN
  CONV_TAC ((RATOR_CONV o PATH_CONV "rrararar") (cfDiv_rename_conv "st0")) THEN
  STRIP_TAC THEN
  QABBREV_TAC "get_i = get_index st1 states" THEN
  QABBREV_TAC "cks = clocks o get_i" THEN
  QABBREV_TAC "sts = \\i. if i = 0 then st1 else states (get_index st1 states (i-1))" THEN
  QBY "!i. ?env exp.
          do_opapp [fv; vs i] = SOME (env,exp) /\\
          evaluate_ck (cks i) (sts i) env [exp] = (sts (i+1),Rval [vs (i + 1)]) /\\
          state_clock (sts (i+1)) = 0 /\\
          assert_Hs i (sts i) /\\ assert_Hs (i+1) (sts (i+1))"
    (HOL4_INDUCT_TAC THENL
      [RFS[ABBR "sts"; ABBR "cks"; ABBR "get_i"] THEN
       QBY "assert_Hs 0 st1"
         (RFS[ABBR "assert_Hs"] THEN ASM_EXISTS_TAC THEN RFS[SEP_IMP_def]) THEN
       RFS[] THEN ONCE_REWRITE_TAC[get_index_def] THEN RFS[] THEN
       FIRST_X_ASSUM DRULE THEN STRIP_TAC THEN RFS[];
       ALL_TAC] THEN
     RFS[ARITH_ss; ADD1] THEN
     FIRST_X_ASSUM DRULE THEN
     STRIP_TAC THEN RFS[] THEN
     QBY "(states (i + 1,sts (i + 1))) = sts (i+2)"
       (RFS[ABBR "sts"; ABBR "cks"; ABBR "get_i"] THEN
        ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN
        SIMP[ARITH_ss; ONCE get_index_def]) THEN
     QBY "clocks (i + 1,sts (i + 1)) = cks (i+1)"
       (RFS[ABBR "sts"; ABBR "cks"; ABBR "get_i"] THEN
        ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN
        SIMP[ARITH_ss; ONCE get_index_def]) THEN
     RFS[ARITH_ss]) THEN
  QABBREV_TAC "cks_sum = \\i. SUM (list_of_seq cks i) + 3 * i" THEN
   QPAT_ABBREV_TAC "the_env = nsBind (implode \"f\") fv _" THEN
   QPAT_ABBREV_TAC "other_env = merge_env _ _" THEN
   QABBREV_TAC "nth_env = \\i. (sem_env_v_fupd (combin_K (nsBind (implode \"x\") (vs i) the_env))
     other_env)" THEN
   QBY "(sem_env_v_fupd (combin_K (nsBind (implode \"x\") (vs 0) the_env)) other_env) = nth_env 0"
     (RFS[ABBR "nth_env"]) THEN RFS[] THEN
   POP_ASSUM (K ALL_TAC) THEN
   RFS[ABBR "the_env"; ABBR "other_env"] THEN
   QPAT_ABBREV_TAC "body = Let _ _ _" THEN
  QBY "!i n.
         i <= n ==>
         ?st'.
            evaluate_ck (cks_sum n - cks_sum i) (sts i) (nth_env i) [body] =
              (st',Rerr (Rabort Rtimeout_error)) /\\
            ffi_state_io_events (state_ffi st') = events n"
   (COMPLETE_INDUCT_ON "n - i" THEN RW[] THEN
    RFS[PULL_FORALL] THEN QCASES_ON "n = i" THEN RFS[] THEN HOL4_RVEQ_TAC THENL
     [SIMP[ONCE evaluate_def; ABBR "body"; evaluate_ck_def] THEN
      SIMP[ONCE evaluate_def; ABBR "nth_env"] THEN
      REPLICATE_TAC 4 (SIMP[ONCE evaluate_def]) THEN
      FIRST_X_ASSUM (QSPEC_THEN "i" MP_TAC) THEN RW[] THEN RFS[] THEN
      QUNABBREV_TAC "assert_Hs" THEN RFS[] THEN
      LAST_X_ASSUM (QSPEC_THEN "i" MP_TAC) THEN
      RW[] THEN RFS[] THEN RFS[STAR_def; set_sep_one_def; SPLIT_def; EXTENSION] THEN
      MATCH_MP_TAC FFI_full_IN_st2heap_IMP THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    SIMP[ONCE evaluate_def; ABBR "body"; evaluate_ck_def] THEN
    SIMP[ONCE evaluate_def; ABBR "nth_env"] THEN
    REPLICATE_TAC 3 (SIMP[ONCE evaluate_def]) THEN
    QPAT_X_ASSUM "!i. ?x. _" (QSPEC_THEN "i" MP_TAC) THEN RW[] THEN RFS[] THEN
    QBY "cks_sum i + 3 + cks i <= cks_sum n"
      (RFS[ABBR "cks_sum"] THEN
       QBY "SUC i <= n" (RFS[ARITH_ss]) THEN
       POP_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[LESS_EQ_EXISTS]) THEN
       RW[ADD1; LEFT_ADD_DISTRIB] THEN RFS[] THEN
       QSUFF_TAC "SUM (list_of_seq cks i) + cks i <= SUM (list_of_seq cks ((i + d) + 1))" THENL
        [RFS[ARITH_ss]; ALL_TAC] THEN
       GEN_REWRITE_TAC LAND_CONV [ADD_SYM] THEN
       RFS[GSYM SUM_GENLIST_SUC] THEN
       MATCH_MP_TAC SUM_GENLIST_LESS_EQ THEN RFS[ARITH_ss]) THEN
    SIMP[ARITH_ss; dec_clock_def; nsOptBind_def] THEN
    RFS[evaluate_ck_def] THEN
    DRULE evaluate_add_to_clock THEN RFS[] THEN
    DISCH_THEN (QSPEC_THEN "(cks_sum n - (cks_sum i + 1)) - cks i" MP_TAC) THEN
    QBY "cks_sum n - (cks_sum i + 1) - cks i + cks i = cks_sum n - (cks_sum i + 1)"
      (RFS[ARITH_ss]) THEN
    RFS[ARITH_ss] THEN
    DISCH_THEN (K ALL_TAC) THEN
    REPLICATE_TAC 3 (SIMP[ONCE evaluate_def]) THEN
    RFS[build_rec_env_def] THEN
    REPLICATE_TAC 3 (SIMP[ARITH_ss; ONCE evaluate_def]) THEN
    REPLICATE_TAC 3 (SIMP[ARITH_ss; ONCE evaluate_def]) THEN
    SIMP[ARITH_ss; do_opapp_def; ONCE find_recfun_def] THEN
    SIMP[ARITH_ss; ONCE evaluate_def] THEN
    RFS[ARITH_ss; dec_clock_def] THEN
    QBY "cks i + (cks_sum i + 3) = cks_sum (i+1)"
      (RFS[ABBR "cks_sum"; GSYM ADD1] THEN RFS[GENLIST] THEN
       RFS[ARITH_ss; SNOC_APPEND; SUM_APPEND]) THEN
    RFS[ARITH_ss; AND_IMP_INTRO; build_rec_env_def]) THEN
  POP_ASSUM (QSPEC_THEN "0" MP_TAC) THEN
  RFS[ABBR "sts"] THEN STRIP_TAC THEN
  QBY "cks_sum 0 = 0" (RFS[ABBR "cks_sum"]) THEN RFS[] THEN
  CONJ_TAC THENL
   [RW[] THEN FIRST_ASSUM (QSPEC_THEN "ck" MP_TAC) THEN
    STRIP_TAC THEN IMP_RES_TAC evaluate_ck_timeout_error_IMP THEN
    POP_ASSUM MATCH_MP_TAC THEN
    UNABBREV_ALL_TAC THEN RFS[ARITH_ss; GENLIST_CONS];
    ALL_TAC] THEN
  MATCH_MP_TAC (GEN_ALL lprefix_lub_skip) THEN
  QEXISTS_TAC "cks_sum" THEN
  RFS[LPREFIX_fromList; from_toList] THEN
  RW[] THENL
   [RFS[evaluate_ck_def] THEN
    QSPECL_THEN ["state_clock_fupd (combin_K ck) st1"; "nth_env 0"; "[body]"; "1"] MP_TAC
      (CONJUNCT1 evaluate_add_to_clock_io_events_mono) THEN
    RFS[io_events_mono_def];
    RFS[ABBR "cks_sum"] THEN
    QSUFF_TAC "SUM (list_of_seq cks ck) <= SUM (list_of_seq cks (ck + 1))" THENL
     [RFS[ARITH_ss]; ALL_TAC] THEN
    MATCH_MP_TAC SUM_GENLIST_LESS_EQ THEN RFS[ARITH_ss];
    ALL_TAC] THEN
  QPAT_X_ASSUM "lprefix_lub _ io" MP_TAC THEN
  MATCH_MP_TAC (MESON[] `!(x:num->(io_event)llist) y u io.
     x = y ==> lprefix_lub (IMAGE x u) io ==> lprefix_lub (IMAGE y u) io`) THEN
  RFS[FUN_EQ_THM] THEN RW[] THEN
  RENAME1 "SUM (list_of_seq cks ck)" THEN
  FIRST_X_ASSUM (QSPEC_THEN "ck" STRIP_ASSUME_TAC) THEN RFS[] THEN FS[]);;

(* HOL4's st (the program state after the repeat declaration, which is in  *)
(* characteristic/cfDiv.ml): the state of cfDiv's translation, for xcf     *)
translation_extends "cfDiv";;

(* Local steps: HOL4's rw (bossLib, with arithmetic) is RW[ARITH_ss] where it *)
(* needs v = j - SUC i from SUC v = j - i                                    *)
let repeat_POSTe = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) fv xv H Q.
     (?Hs vs j.
        vs 0 = xv /\ H ==>> Hs 0 /\
        (!i. i < j ==>
           cfApp_app p fv [vs i] (Hs i)
             (POSTv v. set_sep_cond (v = vs (SUC i)) STAR Hs (SUC i))) /\
        cfApp_app p fv [vs j] (Hs j) ((POSTe) Q)) ==>
     cfApp_app p repeat_v [fv; xv] H ((POSTe) Q)`,
  REPEAT STRIP_TAC THEN
  QBY "!i. i <= j ==> cfApp_app p repeat_v [fv; vs i] (Hs i) ((POSTe) Q)"
   (REPEAT STRIP_TAC THEN QINDUCT_ON_TERM "j - i" THENL
     [REPEAT STRIP_TAC THEN
      xcf "repeat" (get_ml_prog_state ()) THEN
      QBY "i = j" DECIDE_TAC THEN HOL4_RVEQ_TAC THEN
      xlet "(POSTe) Q" THENL [xapp; ALL_TAC] THEN
      xsimpl;
      ALL_TAC] THEN
    REPEAT STRIP_TAC THEN
    xcf "repeat" (get_ml_prog_state ()) THEN
    QBY "i < j" DECIDE_TAC THEN
    xlet "POSTv v. set_sep_cond (v = vs (SUC i)) STAR Hs (SUC i)" THENL
     [QBY "cfApp_app p fv [vs i] (Hs i)
             (POSTv v. set_sep_cond (v = vs (SUC i)) STAR Hs (SUC i))"
        (FIRST_ASSUM IRULE THEN RW[]) THEN
      xapp;
      ALL_TAC] THEN
    HOL4_RVEQ_TAC THEN
    QBY "cfApp_app p repeat_v [fv; vs (SUC i)] (Hs (SUC i)) ((POSTe) Q)"
      (FIRST_ASSUM IRULE THEN QEXISTS_TAC "j" THEN RW[ARITH_ss]) THEN
    xapp) THEN
  QBY "cfApp_app p repeat_v [fv; vs 0] (Hs 0) ((POSTe) Q)"
    (FIRST_ASSUM IRULE THEN RW[]) THEN
  HOL4_RVEQ_TAC THEN xapp THEN
  QEXISTS_TAC "set_sep_emp" THEN
  xsimpl);;

(* TODO: up-to techniques duplicated from divTheory; should go elsewhere     *)
(* (llistTheory?)  other stuff can probably be moved to llistTheory, various *)
(* other cf theories, evaluateProps etc. (HOL4's comment)                    *)
let llist_upto_rules,llist_upto_ind,llist_upto_cases,llist_upto_strongind =
  cake_inductive
  `(!x. llist_upto (R:A llist->A llist->bool) x x) /\
   (!x y. R x y ==> llist_upto R x y) /\
   (!x y z. llist_upto R x y /\ llist_upto R y z ==> llist_upto R x z) /\
   (!x y z. llist_upto R x y ==> llist_upto R (LAPPEND z x) (LAPPEND z y))`;;

let llist_upto_eq,llist_upto_rel,llist_upto_trans,llist_upto_context =
  match map GEN_ALL (CONJUNCTS (SPEC_ALL llist_upto_rules)) with
    [a;b;c;d] -> a,b,c,d | _ -> failwith "llist_upto_rules";;

(* Local steps: the goals of the induction name HOL4's ll3 and ll4 x and y;  *)
(* HOL4's rw already leaves only the LHD-equal case of the transitivity      *)
(* goal, without the LHD conjunct, so match_mp_tac OR_INTRO_THM2 >> conj_tac  *)
(* >- simp[] is DISJ2_TAC; metis_tac is ASM_METIS_TAC                        *)
let LLIST_BISIM_UPTO = prove
 (`!ll1 ll2 (R:A llist->A llist->bool).
     R ll1 ll2 /\
     (!ll3 ll4.
       R ll3 ll4 ==>
       ll3 = LNIL /\ ll4 = LNIL \/
       LHD ll3 = LHD ll4 /\
       llist_upto R (THE (LTL ll3)) (THE (LTL ll4)))
   ==> ll1 = ll2`,
  REPEAT STRIP_TAC THEN
  PURE_ONCE_REWRITE_TAC[LLIST_BISIMULATION] THEN
  QEXISTS_TAC "llist_upto R" THEN
  CONJ_TAC THENL [RW[llist_upto_rules]; ALL_TAC] THEN
  MATCH_MP_TAC llist_upto_ind THEN
  REPEAT CONJ_TAC THENL
   [RW[llist_upto_rules];
    FIRST_X_ASSUM ACCEPT_TAC;
    RW[] THEN DISJ2_TAC THEN ASM_METIS_TAC[llist_upto_rules];
    RW[llist_upto_rules] THEN
    ASM_CASES_TAC `x:A llist = LNIL` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN QCASES_ON "y" THEN RFS[llist_upto_rules];
      ALL_TAC] THEN
    DISJ2_TAC THEN CONJ_TAC THENL [QCASES_ON "z" THEN SIMP[]; ALL_TAC] THEN
    QCASES_ON "z" THENL [SIMP[]; ALL_TAC] THEN
    SIMP[] THEN QCASES_ON "x" THEN QCASES_ON "y" THEN RFS[] THEN HOL4_RVEQ_TAC THEN
    CONV_TAC(RAND_CONV(RAND_CONV(RAND_CONV(PURE_ONCE_REWRITE_CONV [GSYM(CONJUNCT1 LAPPEND)])))) THEN
    CONV_TAC(RATOR_CONV(RAND_CONV(RAND_CONV(RAND_CONV(
      PURE_ONCE_REWRITE_CONV [GSYM(CONJUNCT1 LAPPEND)]))))) THEN
    PURE_ONCE_REWRITE_TAC[GSYM(CONJUNCT2 LAPPEND)] THEN
    SIMP[GSYM LAPPEND_ASSOC] THEN
    ASM_METIS_TAC[llist_upto_rules]]);;

let LFLATTEN_fromList = prove
 (`!l:(A list)list.
     LFLATTEN(llist_fromList(MAP llist_fromList l)) = llist_fromList(FLAT l)`,
  HOL4_INDUCT_TAC THEN RW[LAPPEND_fromList]);;

let parts_ok_remove_events = prove
 (`parts_ok (state_ffi (st:(FFI)state)) (q,r)
   ==> parts_ok (ffi_state_io_events_fupd (combin_K []) (state_ffi st)) (q,r)`,
  RW[parts_ok_def] THEN ASM_METIS_TAC[]);;

let evaluate_ck_history_irrelevance = prove
 (`(!(st:(FFI)state) env ck exp st' res l.
      evaluate_ck ck (state_ffi_fupd (combin_K
         (ffi_state_io_events_fupd (combin_K l) (state_ffi st))) st) env exp = (st',res)
      ==> evaluate_ck ck st env exp =
          (state_ffi_fupd (combin_K (ffi_state_io_events_fupd (combin_K
             (APPEND (ffi_state_io_events (state_ffi st))
                (DROP (LENGTH l) (ffi_state_io_events (state_ffi st'))))) (state_ffi st'))) st',
           res))`,
  RW[evaluate_ck_def] THEN
  IMP_RES_TAC evaluate_history_irrelevance THEN
  RFS[DROP_APPEND2] THEN
  FIRST_X_ASSUM (fun t -> SIMP[GSYM t] THEN AP_THM_TAC) THEN
  REPEAT AP_THM_TAC THEN AP_TERM_TAC THEN
  SIMP[state_component_equality; ffi_state_component_equality]);;

(* Local step: HOL4's FUN_EQ_THM with the applied-set simp rules of pred_set *)
(* (UNION_applied, IMAGE_applied, ..) is EXTENSION here (the same cases)     *)
let remove_events_IMAGE = prove
 (CASE_TERM
  `parts_ok (state_ffi (st:(FFI)state)) p ==>
   st2heap (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
     (state_ffi_fupd (combin_K (ffi_state_io_events_fupd (combin_K []) (state_ffi st))) st) =
   IMAGE (\x. match x with cf_FFI_part s u ns l -> cf_FFI_part s u ns []
                    | _ -> x) (st2heap p st)`,
  QCASES_ON "p" THEN
  RW[st2heap_def; EXTENSION; EQ_IMP_THM; ffi2heap_def] THEN RFS[parts_ok_remove_events] THENL
   [QEXISTS_TAC "x" THEN EVERY_CASE_TAC THEN RFS[cfApp_FFI_part_NOT_IN_store2heap];
    QEXISTS_TAC "cf_FFI_split" THEN SIMP[];
    QEXISTS_TAC "cf_FFI_part s u ns (FILTER (ffi_has_index_in ns)
                   (ffi_state_io_events (state_ffi st)))" THEN
    EVERY_CASE_TAC THEN RFS[] THEN HOL4_RVEQ_TAC THEN RFS[];
    EVERY_CASE_TAC THEN RFS[cfApp_FFI_part_NOT_IN_store2heap]]);;

let parts_ok_swap_events = prove
 (`parts_ok (state_ffi (st:(FFI)state)) p /\
   ALL (ffi_has_index_in (FLAT (MAP FST (SND p)))) es ==>
   parts_ok (ffi_state_io_events_fupd (combin_K es) (state_ffi st))
     (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))`,
  QCASES_ON "p" THEN RW[parts_ok_def] THEN ASM_METIS_TAC[]);;

let FFI_part_has_index_in = prove
 (`cf_FFI_part s u ns es IN
     st2heap (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) (st':(FFI)state)
   ==>
   ALL (ffi_has_index_in (FLAT (MAP FST (SND p)))) es`,
  QCASES_ON "p" THEN
  RW[st2heap_def; ffi2heap_def; cfApp_FFI_part_NOT_IN_store2heap] THEN
  RFS[parts_ok_def] THEN
  ASM_METIS_TAC[EVERY_FILTER_IMP]);;

(* Local step: EXTENSION for HOL4's FUN_EQ_THM, as in remove_events_IMAGE   *)
let remove_events_IMAGE2 = prove
 (CASE_TERM
  `parts_ok (state_ffi (st:(FFI)state)) p /\
   parts_ok (ffi_state_io_events_fupd (combin_K es) (state_ffi st)) p
   ==>
   st2heap (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
     (state_ffi_fupd (combin_K (ffi_state_io_events_fupd (combin_K es) (state_ffi st))) st) =
   IMAGE (\x. match x with cf_FFI_part s u ns l ->
                             cf_FFI_part s u ns (FILTER (ffi_has_index_in ns) es)
                    | _ -> x) (st2heap p st)`,
  QCASES_ON "p" THEN
  RW[st2heap_def; EXTENSION; EQ_IMP_THM; ffi2heap_def] THEN RFS[parts_ok_remove_events] THENL
   [QEXISTS_TAC "x" THEN EVERY_CASE_TAC THEN RFS[cfApp_FFI_part_NOT_IN_store2heap];
    QEXISTS_TAC "cf_FFI_split" THEN SIMP[];
    QEXISTS_TAC "cf_FFI_part s u ns (FILTER (ffi_has_index_in ns)
                   (ffi_state_io_events (state_ffi st)))" THEN
    EVERY_CASE_TAC THEN RFS[] THEN HOL4_RVEQ_TAC THEN RFS[];
    EVERY_CASE_TAC THEN RFS[cfApp_FFI_part_NOT_IN_store2heap]]);;

(* TODO: move every_LNTH (HOL4's comment); HOL4's every_LNTH is          *)
(* cf_every_LNTH (doc/names.tsv: hol4/llist.ml has every_LNTH)               *)
let cf_every_LNTH = prove
 (`!(P:A->bool) ll. llist_every P ll <=> !n e. LNTH n ll = SOME e ==> P e`,
  FS[llist_every_def; exists_LNTH] THEN ASM_METIS_TAC[]);;

let LNTH_LUNFOLD_SOME = prove
 (`!n (f:A->A) (g:A->B) x.
     LNTH n (LUNFOLD (\x. SOME(f x, g x)) x) = SOME(g(ITER n f x))`,
  HOL4_INDUCT_TAC THEN SIMP[LNTH_LUNFOLD; FUNPOW]);;

(* HOL4 [local] *)
let every_LGENLIST = prove
 (`llist_every (P:A->bool) (LGENLIST f NONE) <=> !x. P(f x)`,
  RW[cf_every_LNTH; LNTH_LGENLIST; EQ_IMP_THM]);;

let LFLATTEN_LAPPEND_fromList = prove
 (`!(l1:(A llist)list) ll2.
     LFLATTEN(LAPPEND (llist_fromList l1) ll2) =
     LAPPEND (LFLATTEN(llist_fromList l1)) (LFLATTEN ll2)`,
  HOL4_INDUCT_TAC THEN RW[LAPPEND_ASSOC]);;

(* HOL4's simp normalises 1 + y2 = y2 + 1 (ARITH_ss) *)
let LGENLIST_NONE_UNFOLD = prove
 (`LGENLIST (f:num->A) NONE = LCONS (f 0) (LGENLIST(f o (+) 1) NONE)`,
  RW[LGENLIST_def; ONCE LUNFOLD; LUNFOLD_BISIMULATION] THEN
  QEXISTS_TAC "\\x y. x = y + 1" THEN SIMP[ARITH_ss]);;

let LAPPEND_fromList_EQ = prove
 (`!(l:A list) ll ll'.
     LAPPEND (llist_fromList l) ll = LAPPEND (llist_fromList l) ll' ==> ll = ll'`,
  HOL4_INDUCT_TAC THEN RW[]);;

let LFLATTEN_NOT_NIL_IMP = prove
 (`~(LFLATTEN ll = (LNIL:A llist))
   ==> ?n ll2. LNTH n ll = SOME ll2 /\ ~(ll2 = LNIL)`,
  RW[LFLATTEN_EQ_NIL; cf_every_LNTH] THEN ASM_METIS_TAC[]);;

(* HOL4's Cases (on the leading !n) is GEN_TAC THEN QCASES_ON; qid_spec_tac *)
(* is SPEC_TAC; HOL Light's GEN_ALL quantifies f first; in the kit, an      *)
(* assumption from ASSUME_TAC of a closed theorem is not used by RFS as by  *)
(* HOL4's fs, so it is added with MP_TAC .. DISCH_TAC; HOL4's simp has      *)
(* ARITH_ss (kit opt-in)                                                    *)
let LFINITE_LFLATTEN_LGENERATE = prove
 (`LFINITE(LFLATTEN(LGENLIST (f:num->(A)llist) NONE))
   ==> ?n. LFLATTEN(LGENLIST (f o (+) n) NONE) = LNIL`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LFINITE_HAS_LENGTH) THEN
  POP_ASSUM MP_TAC THEN
  MAP_EVERY (fun t -> SPEC_TAC(t,t)) [`f:num->(A)llist`; `n:num`] THEN
  MATCH_MP_TAC num_WF THEN
  GEN_TAC THEN QCASES_ON "n" THENL
   [RW[] THEN QEXISTS_TAC "0" THEN SIMP[]; ALL_TAC] THEN
  RW[] THEN
  QBY "~(LFLATTEN(LGENLIST f NONE) = LNIL)" (CCONTR_TAC THEN RFS[]) THEN
  DXRULE LFLATTEN_NOT_NIL_IMP THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[LEAST_EXISTS]) THEN
  MATCH_ASMSUB_ABBREV_TAC "LNTH a1" THEN
  QSPECL_THEN ["f"; "a1"] MP_TAC (GEN_ALL LGENLIST_CHUNK_GENLIST) THEN
  DISCH_TAC THEN
  RFS[] THEN
  RFS[LFLATTEN_LAPPEND_fromList] THEN
  QBY "list_of_seq f a1 = REPLICATE a1 LNIL"
    (MATCH_MP_TAC list_LIST_EQ THEN
     RW[EL_REPLICATE] THEN
     FIRST_X_ASSUM DRULE THEN
     SIMP[LNTH_LAPPEND; LNTH_fromList]) THEN
  RFS[LNTH_LAPPEND] THEN
  QBY "LFLATTEN (llist_fromList (REPLICATE a1 (LNIL:A llist))) = LNIL"
    (RW[LFLATTEN_EQ_NIL; cf_every_LNTH; LNTH_fromList; EL_REPLICATE]) THEN
  RFS[] THEN
  QPAT_X_ASSUM "LLENGTH _ = SOME _"
    (MP_TAC o ONCE_REWRITE_RULE [LGENLIST_NONE_UNFOLD]) THEN
  RFS[LLENGTH_LGENLIST] THEN
  RFS[] THEN
  RW[LLENGTH_APPEND] THEN
  RFS[LNTH_LGENLIST] THEN
  IMP_RES_TAC LFINITE_LLENGTH THEN
  RENAME1 "LLENGTH (f a1) = SOME m" THEN
  QBY "m > 0" (QCASES_ON "f a1" THEN RFS[]) THEN
  RFS[] THEN
  LAST_X_ASSUM(QSPEC_THEN "n" MP_TAC) THEN
  ANTS_TAC THENL [RFS[ARITH_ss]; ALL_TAC] THEN
  DISCH_THEN DRULE THEN
  RW[] THEN
  RENAME1 "f o (+) a o (+) b o (+) c" THEN
  QEXISTS_TAC "a + b + c" THEN
  RFS[o_DEF; ARITH_ss]);;

(* HOL4 [local] *)
let list_length_eq = prove
 (`(l1:A list) = l2 ==> LENGTH l1 = LENGTH l2`,
  SIMP[]);;

(* HOL4 [local] *)
let list_length_eq2 = prove
 (`(l1:(A list#B)list) = l2 ==> LENGTH(FLAT(MAP FST l1)) = LENGTH(FLAT(MAP FST l2))`,
  SIMP[]);;

(* HOL4's srw_ss has LIST_EQ_ss and ARITH_ss (kit opt-in): added to each   *)
(* simplification; LightCake's APPEND_EQ_APPEND_MID is quantified: SPEC_ALL *)
let MEM_FLAT_MAP_FST_SING = prove
 (`MEM (FLAT (MAP FST r),u) (r:((A)list#B)list)
   /\
   ALL_DISTINCT(FLAT (MAP FST r))
   /\
   MEM (ns, u') r
   /\
   ~(ns = [])
   ==>
   ns = FLAT(MAP FST r) /\ u' = u`,
  STRIP_TAC THEN
  QCASES_ON "r" THEN RFS[LIST_EQ_ss; ARITH_ss] THEN HOL4_RVEQ_TAC THEN
  RFS[LIST_EQ_ss; ARITH_ss] THEN
  QCASES_ON "FLAT (MAP FST t)" THEN
  RFS[LIST_EQ_ss; ARITH_ss; FLAT_EQ_NIL; EVERY_MAP] THEN
  IMP_RES_TAC EVERY_MEM THEN RFS[LIST_EQ_ss; ARITH_ss] THEN
  TRY(QPAT_X_ASSUM "_ = h"
        (ASSUME_TAC o CONV_RULE(RHS_CONV(PURE_ONCE_REWRITE_CONV[GSYM PAIR])))) THEN
  RFS[LIST_EQ_ss; ARITH_ss] THENL
   [RFS[LIST_EQ_ss; ARITH_ss; MEM_APPEND] THEN
    RFS[LIST_EQ_ss; ARITH_ss; MEM_SPLIT] THEN HOL4_RVEQ_TAC THEN
    RFS[LIST_EQ_ss; ARITH_ss; FLAT_APPEND] THEN
    RFS[LIST_EQ_ss; ARITH_ss; APPEND_EQ_CONS] THEN HOL4_RVEQ_TAC THEN
    RFS[LIST_EQ_ss; ARITH_ss] THEN
    IMP_RES_TAC list_length_eq THEN RFS[LIST_EQ_ss; ARITH_ss];
    ALL_TAC] THEN
  RFS[LIST_EQ_ss; ARITH_ss; MEM_APPEND] THEN
  RFS[LIST_EQ_ss; ARITH_ss; MEM_SPLIT] THEN HOL4_RVEQ_TAC THEN
  RFS[LIST_EQ_ss; ARITH_ss; FLAT_APPEND] THEN
  QPAT_X_ASSUM "_ = CONS _ _"
    (CAKE_CHECK_STRIP_ASSUME_TAC o REWRITE_RULE [APPEND_EQ_CONS]) THEN
  RFS[LIST_EQ_ss; ARITH_ss] THEN HOL4_RVEQ_TAC THEN RFS[LIST_EQ_ss; ARITH_ss] THEN
  QPAT_X_ASSUM "APPEND _ _ = APPEND _ _"
    (CAKE_CHECK_STRIP_ASSUME_TAC o REWRITE_RULE [APPEND_EQ_APPEND_MID]) THEN
  HOL4_RVEQ_TAC THEN RFS[LIST_EQ_ss; ARITH_ss] THEN
  TRY(
    QPAT_X_ASSUM "APPEND _ _ = APPEND _ _" (CAKE_CHECK_STRIP_ASSUME_TAC o REWRITE_RULE
      [CONV_RULE(LHS_CONV SYM_CONV) (SPEC_ALL APPEND_EQ_APPEND_MID)]) THEN
    HOL4_RVEQ_TAC THEN RFS[LIST_EQ_ss; ARITH_ss] THEN HOL4_RVEQ_TAC THEN
    RFS[LIST_EQ_ss; ARITH_ss] THEN
    IMP_RES_TAC list_length_eq2 THEN RFS[LIST_EQ_ss; ARITH_ss] THEN
    QPAT_X_ASSUM "CONS _ _ = APPEND _ _" (CAKE_CHECK_STRIP_ASSUME_TAC o REWRITE_RULE
      [CONV_RULE(LHS_CONV SYM_CONV) APPEND_EQ_SING]) THEN
    HOL4_RVEQ_TAC THEN RFS[LIST_EQ_ss; ARITH_ss] THEN HOL4_RVEQ_TAC THEN
    RFS[LIST_EQ_ss; ARITH_ss] THEN
    NO_TAC) THEN
  IMP_RES_TAC list_length_eq THEN RFS[LIST_EQ_ss; ARITH_ss; ADD1] THEN
  QBY "LENGTH ns = 0" COOPER_TAC THEN
  RFS[LIST_EQ_ss; ARITH_ss; LENGTH_EQ_NIL]);;

(* HOL4's CONJ_ASM2_TAC (src/1/Tactic.sml, CONJ_ASM2_TAC: CONJ_TAC         *)
(* THEN_LT USE_SG_THEN ASSUME_TAC 2 1): A /\ B gives the goals A (with B    *)
(* assumed) and B; not in the kit                                           *)
let cfDiv_CONJ_ASM2_TAC : tactic =
  MATCH_MP_TAC (TAUT `!a b. (b ==> a) /\ b ==> a /\ b`) THEN
  CONJ_TAC THENL [DISCH_TAC; ALL_TAC];;

(* HOL4's PURE_FULL_CASE_TAC: FULL_CASE_TAC; HOL4's rewrite maker splits a  *)
(* disjunctive condition (IMP_CANON), the kit keeps it whole: DISJ_IMP_THM  *)
(* and FORALL_AND_THM; metis_tac as MESON (faster here)                     *)
let limited_parts_unique_part = prove
 (`limited_parts ns (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) /\
   cf_FFI_part s u ns events IN st2heap p (st:(FFI)state) /\
   cf_FFI_part s' u' ns' events' IN st2heap p st
   ==>
   s = s' /\ u = u' /\ ns = ns' /\ events = events'`,
  STRIP_TAC THEN
  QCASES_ON "p" THEN RFS[st2heap_def; limited_parts_def] THEN
  RFS[cfApp_FFI_part_NOT_IN_store2heap; ffi2heap_def] THEN
  FULL_CASE_TAC THEN RFS[] THEN HOL4_RVEQ_TAC THEN
  RFS[parts_ok_def] THEN
  cfDiv_CONJ_ASM2_TAC THENL
   [RFS[] THEN HOL4_RVEQ_TAC THEN RFS[] THEN QCASES_ON "FLAT (MAP FST r)" THEN
    RFS[DISJ_IMP_THM; FORALL_AND_THM];
    ALL_TAC] THEN
  ASM_MESON_TAC[MEM_FLAT_MAP_FST_SING]);;

(* HOL4's pred_set makes an applied form NAME_applied [simp] of each        *)
(* theorem IN_NAME (pred_setScript.sml, add_applied); the one of IN_IMAGE,  *)
(* used by HOL4's simp[IN_DEF] below, is not in LightCake                   *)
let DIV2AUX_IMAGE_applied = prove
 (`!(f:A->B) s x. IMAGE f s x <=> ?x'. x = f x' /\ s x'`,
  REWRITE_TAC[REWRITE_RULE[IN] IN_IMAGE]);;

(* HOL4's Cases on the leading !x: GEN_TAC THEN QCASES_ON; HOL4's           *)
(* PURE_FULL_CASE_TAC: FULL_CASE_TAC; HOL4's rw has NOT_ss (kit opt-in)      *)
let IMAGE_purge_parts_no_parts = prove
 (CASE_TERM
  `(!s u ns es. ~(cf_FFI_part s u ns es IN h))
   ==>
   IMAGE
       (\x.
            match x with
              cf_Mem v7 v8 -> x
            | cf_FFI_split -> x
            | cf_FFI_part s u ns l -> cf_FFI_part s u ns []
            | cf_FFI_full v13 -> x) h = h`,
  SIMP[IN_DEF; FUN_EQ_THM; DIV2AUX_IMAGE_applied] THEN STRIP_TAC THEN
  GEN_TAC THEN QCASES_ON "x" THEN RFS[] THEN
  RW[NOT_ss; EQ_IMP_THM] THEN REPEAT(FULL_CASE_TAC THEN HOL4_RVEQ_TAC THEN RFS[]) THEN
  MATCH_ASMSUB_ABBREV_TAC "h a1" THEN
  QEXISTS_TAC "a1" THEN SIMP[ABBR "a1"]);;

let IMAGE_purge_parts_no_parts2 = prove
 (CASE_TERM
  `(!s u ns es. ~(cf_FFI_part s u ns es IN h))
   ==>
   IMAGE
       (\x.
            match x with
              cf_Mem v7 v8 -> x
            | cf_FFI_split -> x
            | cf_FFI_part s u ns l -> cf_FFI_part s u ns (f ns)
            | cf_FFI_full v13 -> x) h = h`,
  SIMP[IN_DEF; FUN_EQ_THM; DIV2AUX_IMAGE_applied] THEN STRIP_TAC THEN
  GEN_TAC THEN QCASES_ON "x" THEN RFS[] THEN
  RW[NOT_ss; EQ_IMP_THM] THEN REPEAT(FULL_CASE_TAC THEN HOL4_RVEQ_TAC THEN RFS[]) THEN
  MATCH_ASMSUB_ABBREV_TAC "h a1" THEN
  QEXISTS_TAC "a1" THEN SIMP[ABBR "a1"]);;

let LFLATTEN_fromList_REPLICATE_LNIL = prove
 (`LFLATTEN (llist_fromList (REPLICATE a1 (LNIL:A llist))) = LNIL`,
  RW[LFLATTEN_EQ_NIL; cf_every_LNTH; LNTH_fromList; EL_REPLICATE]);;

(* HOL4's impl_keep_tac (src/1/Tactic.sml, impl_keep_tac: disch_then with  *)
(* provehyp_then): (A ==> B) ==> C gives the goals A and B ==> C with A     *)
(* assumed; not in the kit                                                  *)
let cfDiv_IMPL_KEEP_TAC : tactic =
  DISCH_THEN (fun th ->
    let l = fst (dest_imp (concl th)) in
    SUBGOAL_THEN l (fun lth -> ASSUME_TAC lth THEN MP_TAC (MP th lth)));;

(* HOL4's SPOSE_NOT_THEN (src/basicProof/BasicProvers.sml, SPOSE_NOT_THEN): *)
(* CCONTR_TAC, then ttac on the negated goal simplified by bool_ss with     *)
(* GSYM IMP_DISJ_THM; not in the kit                                        *)
let cfDiv_SPOSE_NOT_THEN (ttac:thm_tactic) : tactic =
  CCONTR_TAC THEN
  POP_ASSUM (fun th ->
    ttac (CONV_RULE (CAKE_SIMPLIFY_CONV bool_ss [GSYM IMP_DISJ_THM]) th));;

(* HOL4 pred_set [simp] theorems that the kit's simpset lacks              *)
(* (DISJOINT_INSERT is HOL Light's; HOL4's DISJOINT_INSERT' and             *)
(* DISJOINT_UNION_BOTH as DIV2AUX_ lemmas), given where HOL4's simp uses    *)
(* them                                                                      *)
let DIV2AUX_DISJOINT_INSERT' = prove
 (`!(x:A) s t. DISJOINT t (x INSERT s) <=> DISJOINT t s /\ ~(x IN t)`,
  ONCE_REWRITE_TAC[DISJOINT_SYM] THEN REWRITE_TAC[DISJOINT_INSERT]);;

let DIV2AUX_DISJOINT_UNION_BOTH = prove
 (`!(s:A->bool) t u.
     (DISJOINT (s UNION t) u <=> DISJOINT s u /\ DISJOINT t u) /\
     (DISJOINT u (s UNION t) <=> DISJOINT s u /\ DISJOINT t u)`,
  MESON_TAC[DISJOINT_UNION; DISJOINT_SYM]);;

let cfDiv_pred_set_simps =
  [DISJOINT_INSERT; DIV2AUX_DISJOINT_INSERT'; DIV2AUX_DISJOINT_UNION_BOTH];;

(* Local steps: LISTAUX_list_of_seq_1 for HOL4's GENLIST numeral expansion *)
(* (documented difference); HOL4's simp has ARITH_ss (kit opt-in) and the   *)
(* pred_set [simp] theorems cfDiv_pred_set_simps; HOL4's metis_tac calls on *)
(* these contexts do not finish in 100 s with METIS or MESON: the           *)
(* memberships are shown first and limited_parts_unique_part applied by     *)
(* IMP_RES_TAC (MESON where it is fast); metis up to eta: ETA_AX; HOL4's    *)
(* UNION is left-associative (the abbreviation pattern is parenthesized);   *)
(* HOL Light's GEN_ALL quantifies f first; the kit turns x + SUC m into     *)
(* SUC (x + m) before HOL4's GENLIST_APPEND split, so GENLIST_APPEND is     *)
(* applied to the instance of the prefix fact first                         *)
let repeat_POSTd_one_FFI_part_FLATTEN = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) env fv xv H Q ns.
     limited_parts ns p /\
     (?Hs events vs ss u (io:A).
        vs 0 xv /\ H ==>> Hs 0 STAR set_sep_one (cf_FFI_part (ss 0) u ns (events 0)) /\
        (!i xv. vs i xv ==>
           (cfApp_app p fv [xv] (Hs i STAR set_sep_one (cf_FFI_part (ss i) u ns []))
              (POSTv v'. set_sep_cond (vs (SUC i) v') STAR Hs (SUC i)
                 STAR set_sep_one (cf_FFI_part (ss(SUC i)) u ns (events(SUC i)))))) /\
        Q(LFLATTEN(LGENLIST (llist_fromList o events) NONE)))
     ==>
     cfApp_app p (some_repeat_clos env) [fv; xv] H ((POSTd) Q)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(GEN_ALL repeat_POSTd_one_FFI_part) THEN
  ASM_EXISTS_TAC THEN SIMP[] THEN
  ASM_EXISTS_TAC THEN SIMP[] THEN
  QEXISTS_TAC "\\n. Hs n STAR
    set_sep_one (cf_FFI_part (ss n) u ns (FLAT(list_of_seq events (SUC n))))" THEN
  SIMP[LISTAUX_list_of_seq_1] THEN
  QEXISTS_TAC "\\n. FLAT(list_of_seq events (SUC n))" THEN
  QEXISTS_TAC "ss" THEN
  QEXISTS_TAC "u" THEN
  QEXISTS_TAC "LFLATTEN (LGENLIST (llist_fromList o events) NONE)" THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [RW[] THEN FIRST_X_ASSUM DRULE THEN
    RFS[cfApp_app_def; cfApp_app_basic_def; evaluate_to_heap_def] THEN
    RW[] THEN
    RFS[STAR_def; set_sep_one_def] THEN
    QBY "parts_ok (state_ffi st) p"
      (QCASES_ON "p" THEN CCONTR_TAC THEN
       RFS[SPLIT_def; st2heap_def] THEN
       HOL4_RVEQ_TAC THEN RFS[ffi2heap_def] THEN
       RFS[UNION_DEF; FUN_EQ_THM; EQ_IMP_THM; DISJ_IMP_THM] THEN
       RFS[cfApp_FFI_part_NOT_IN_store2heap] THEN RFS[FORALL_AND_THM]) THEN
    RENAME1 "SPLIT h_i (u1, _)" THEN
    QABBREV_TAC "h_i' = cf_FFI_part (ss i) u ns [] INSERT u1" THEN
    FIRST_X_ASSUM(QSPECL_THEN ["h_i'"; "h_k";
      "state_ffi_fupd (combin_K (ffi_state_io_events_fupd (combin_K []) (state_ffi st))) st"]
      MP_TAC) THEN
    cfDiv_IMPL_KEEP_TAC THENL
     [RFS[ABBR "h_i'"; SPLIT_SING_2] THEN
      RFS[remove_events_IMAGE; SPLIT_def] THEN
      QPAT_X_ASSUM "_ = st2heap _ _" (ASSUME_TAC o GSYM) THEN
      RFS[DISJOINT_INSERT] THEN
      REVERSE_TAC CONJ_TAC THENL
       [CCONTR_TAC THEN RFS[] THEN
        QBY "cf_FFI_part (ss i) u ns [] IN st2heap p st" (ASM_MESON_TAC[IN_UNION]) THEN
        QBY "cf_FFI_part (ss i) u ns (FLAT (list_of_seq events (SUC i))) IN st2heap p st"
          (ASM_MESON_TAC[IN_UNION; IN_INSERT]) THEN
        IMP_RES_TAC limited_parts_unique_part THEN RFS[];
        ALL_TAC] THEN
      MATCH_GOALSUB_ABBREV_TAC "(_ INSERT a1) UNION a2 = (_ INSERT a3) UNION a4" THEN
      QSUFFICES_BY "a3 = a1 /\\ a4 = a2" (SIMP[]) THEN
      CONJ_TAC THEN UNABBREV_ALL_TAC THEN MATCH_MP_TAC IMAGE_purge_parts_no_parts THEN
      RW[] THEN cfDiv_SPOSE_NOT_THEN STRIP_ASSUME_TAC THEN
      QBY "cf_FFI_part s u' ns' es IN st2heap p st" (RFS[]) THEN
      QBY "cf_FFI_part (ss i) u ns (FLAT (list_of_seq events (SUC i))) IN st2heap p st"
        (RFS[]) THEN
      IMP_RES_TAC limited_parts_unique_part THEN RFS[];
      ALL_TAC] THEN
    SIMP[PULL_EXISTS] THEN DISCH_THEN(QSPEC_THEN "u1" MP_TAC) THEN
    cfDiv_IMPL_KEEP_TAC THENL
     [SIMP[] THEN RFS[SPLIT_SING_2] THEN RFS[SPLIT_def] THEN
      CCONTR_TAC THEN RFS[] THEN
      QBY "cf_FFI_part (ss i) u ns [] IN st2heap p st"
        (QPAT_X_ASSUM "_ = st2heap p st" (SUBST1_TAC o SYM) THEN RFS[]) THEN
      QBY "cf_FFI_part (ss i) u ns (FLAT (list_of_seq events (SUC i))) IN st2heap p st"
        (QPAT_X_ASSUM "_ = st2heap p st" (SUBST1_TAC o SYM) THEN RFS[]) THEN
      IMP_RES_TAC limited_parts_unique_part THEN RFS[];
      ALL_TAC] THEN
    STRIP_TAC THEN RFS[] THEN QEXISTS_TAC "r" THEN
    QCASES_ON "r" THEN RFS[set_sep_cond_def; SPLIT_emp1] THEN
    HOL4_RVEQ_TAC THEN
    RENAME1 "SPLIT h_f (u2, _)" THEN
    QABBREV_TAC "h_f' = cf_FFI_part (ss (SUC i)) u ns
      (FLAT (list_of_seq events (SUC (SUC i)))) INSERT u2" THEN
    QBY "SPLIT3 (st2heap p (state_ffi_fupd (combin_K (ffi_state_io_events_fupd
        (combin_K (FLAT (list_of_seq events (SUC(SUC i))))) (state_ffi st'))) st')) (h_f',h_k,h_g)"
     (MATCH_GOALSUB_ABBREV_TAC "st2heap _ st2" THEN
      QBY "parts_ok (state_ffi st') p"
        (QCASES_ON "p" THEN CCONTR_TAC THEN
         RFS[SPLIT3_def; SPLIT_def; st2heap_def] THEN
         HOL4_RVEQ_TAC THEN RFS[ffi2heap_def] THEN
         RFS[UNION_DEF; FUN_EQ_THM; EQ_IMP_THM; DISJ_IMP_THM] THEN
         RFS[cfApp_FFI_part_NOT_IN_store2heap] THEN RFS[FORALL_AND_THM]) THEN
      DRULE(GEN_ALL remove_events_IMAGE2) THEN
      QBY "cf_FFI_part (ss (SUC i)) u ns (events (SUC i)) IN st2heap p st'"
        (ASM_MESON_TAC[IN_UNION; IN_INSERT; SPLIT_def; SPLIT3_def]) THEN
      QBY "cf_FFI_part (ss i) u ns (FLAT (list_of_seq events (SUC i))) IN st2heap p st"
        (ASM_MESON_TAC[IN_UNION; IN_INSERT; SPLIT_def; SPLIT3_def]) THEN
      QBY "parts_ok (state_ffi st2) p"
        (SIMP[ABBR "st2"] THEN
         MATCH_MP_TAC parts_ok_swap_events THEN
         SIMP[] THEN
         IMP_RES_TAC limited_FFI_part_IN_st2heap_IMP THEN
         IMP_RES_TAC FFI_part_has_index_in THEN
         SIMP[ONCE GENLIST; SNOC_APPEND]) THEN
      IMP_RES_TAC FFI_part_has_index_in THEN
      QUNABBREV_TAC "st2" THEN RFS[] THEN
      DISCH_THEN DRULE THEN DISCH_THEN (K ALL_TAC) THEN
      RFS[SPLIT_def; SPLIT3_def; ABBR "h_f'"] THEN HOL4_RVEQ_TAC THEN RFS[] THEN
      QPAT_X_ASSUM "_ = st2heap _ _" (ASSUME_TAC o GSYM) THEN
      RFS cfDiv_pred_set_simps THEN
      REVERSE_TAC CONJ_TAC THENL
       [CONJ_TAC THEN CCONTR_TAC THEN RFS[] THEN
        QBY "cf_FFI_part (ss (SUC i)) u ns (FLAT (list_of_seq events (SUC (SUC i)))) IN
             st2heap p st'"
          (RFS[]) THEN
        QBY "cf_FFI_part (ss (SUC i)) u ns (events (SUC i)) IN st2heap p st'" (RFS[]) THEN
        IMP_RES_TAC limited_parts_unique_part THEN RFS[];
        ALL_TAC] THEN
      PURE_ONCE_REWRITE_TAC[GENLIST] THEN
      QBY "ns = FLAT(MAP FST(SND p))" (QCASES_ON "p" THEN RFS[limited_parts_def]) THEN
      RFS[EVERY_FILTER; SNOC_APPEND; FILTER_APPEND] THEN
      RFS[GSYM FILTER_EQ_ID] THEN
      MATCH_GOALSUB_ABBREV_TAC
        "((_ INSERT a1) UNION a2) UNION a3 = ((a4 UNION _) UNION a5) UNION a6" THEN
      QSUFFICES_BY "a4 = a1 /\\ a5 = a2 /\\ a6 = a3"
        (SIMP[IN_DEF; UNION_DEF; INSERT_DEF; FUN_EQ_THM] THEN HOL4_RVEQ_TAC THEN
         ASM_METIS_TAC[]) THEN
      UNABBREV_ALL_TAC THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC IMAGE_purge_parts_no_parts2 THEN
      RW[] THEN cfDiv_SPOSE_NOT_THEN STRIP_ASSUME_TAC THEN
      QBY "cf_FFI_part s u' ns' es IN st2heap p st'" (RFS[]) THEN
      QBY "cf_FFI_part (ss (SUC i)) u (FLAT (MAP FST (SND p))) (events (SUC i)) IN st2heap p st'"
        (RFS[]) THEN
      IMP_RES_TAC limited_parts_unique_part THEN RFS[]) THEN
    ASM_EXISTS_TAC THEN SIMP[] THEN
    CONJ_TAC THENL
     [UNABBREV_ALL_TAC THEN RFS[SPLIT_SING_2] THEN
      QEXISTS_TAC "u2" THEN RFS[] THEN
      RFS[SPLIT_def; SPLIT3_def] THEN
      CCONTR_TAC THEN RFS[] THEN
      QBY "cf_FFI_part (ss (SUC i)) u ns (FLAT (list_of_seq events (SUC (SUC i)))) IN st2heap p st'"
        (QPAT_X_ASSUM "_ = st2heap p st'" (SUBST1_TAC o SYM) THEN RFS[]) THEN
      QBY "cf_FFI_part (ss (SUC i)) u ns (events (SUC i)) IN st2heap p st'"
        (QPAT_X_ASSUM "_ = st2heap p st'" (SUBST1_TAC o SYM) THEN RFS[]) THEN
      IMP_RES_TAC limited_parts_unique_part THEN RFS[];
      ALL_TAC] THEN
    DRULE(GEN_ALL evaluate_ck_history_irrelevance) THEN
    STRIP_TAC THEN ASM_EXISTS_TAC THEN SIMP[] THEN
    QBY "cf_FFI_part (ss (SUC i)) u ns (events (SUC i)) IN st2heap p st'"
      (ASM_MESON_TAC[IN_UNION; IN_INSERT; SPLIT_def; SPLIT3_def]) THEN
    QBY "cf_FFI_part (ss i) u ns (FLAT (list_of_seq events (SUC i))) IN st2heap p st"
      (ASM_MESON_TAC[IN_UNION; IN_INSERT; SPLIT_def; SPLIT3_def]) THEN
    SIMP[ONCE GENLIST; SNOC_APPEND] THEN
    IMP_RES_TAC limited_FFI_part_IN_st2heap_IMP THEN SIMP[];
    ALL_TAC] THEN
  REVERSE_TAC CONJ_TAC THENL [SIMP[]; ALL_TAC] THEN
  RW[lprefix_lub_def] THENL
   [RW[LPREFIX_APPEND] THEN
    QSPECL_THEN ["llist_fromList o events"; "SUC x"] MP_TAC (GEN_ALL LGENLIST_CHUNK_GENLIST) THEN
    DISCH_THEN (fun th -> SIMP[th]) THEN
    SIMP[LFLATTEN_LAPPEND_fromList; GSYM MAP_GENLIST; LFLATTEN_fromList] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  RFS[PULL_EXISTS] THEN
  MATCH_GOALSUB_ABBREV_TAC "LPREFIX ll1 ll2" THEN
  QCASES_ON "LFINITE ll1" THENL
   [UNABBREV_ALL_TAC THEN
    IMP_RES_TAC LFINITE_LFLATTEN_LGENERATE THEN
    QSPECL_THEN ["llist_fromList o events"; "n"] MP_TAC (GEN_ALL LGENLIST_CHUNK_GENLIST) THEN
    DISCH_TAC THEN
    RFS[LFLATTEN_LAPPEND_fromList; LAPPEND_NIL_2ND] THEN
    RFS[GSYM MAP_GENLIST; LFLATTEN_fromList] THEN
    QCASES_ON "n" THEN RFS[];
    ALL_TAC] THEN
  QSUFFICES_BY "ll1 = ll2" (SIMP[]) THEN
  UNABBREV_ALL_TAC THEN
  MATCH_MP_TAC LLIST_BISIM_UPTO THEN
  QEXISTS_TAC "\\ll1 ll2. ?n.
    ll1 = LFLATTEN (LGENLIST (llist_fromList o events o (+) n) NONE) /\\
    ~LFINITE ll1 /\\
    (!x. LPREFIX(llist_fromList(FLAT (list_of_seq (events o (+) n) (SUC x)))) ll2)" THEN
  CONJ_TAC THENL
   [RW[] THEN QEXISTS_TAC "0" THEN RW[o_DEF] THEN
    REWRITE_TAC[ETA_AX] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  REPEAT(POP_ASSUM (K ALL_TAC)) THEN RW[] THEN
  QCASES_ON "llist_every ((=) LNIL) (LGENLIST (llist_fromList o events o (+) n) NONE)" THENL
   [RFS[ONCE LFLATTEN]; ALL_TAC] THEN
  MATCH_MP_TAC OR_INTRO_THM2 THEN
  POP_ASSUM(ASSUME_TAC o REWRITE_RULE [every_LGENLIST; o_DEF; NOT_FORALL_THM]) THEN
  POP_ASSUM(CAKE_CHECK_STRIP_ASSUME_TAC o REWRITE_RULE[LEAST_EXISTS]) THEN
  RFS[CONV_RULE(LHS_CONV SYM_CONV) fromList_EQ_LNIL] THEN
  QSPECL_THEN ["llist_fromList o events o (+) n"; "minimal x. ~(events (n + x) = [])"] MP_TAC
    (GEN_ALL LGENLIST_CHUNK_GENLIST) THEN
  DISCH_THEN(fun th -> SIMP[th]) THEN
  SIMP[LFLATTEN_LAPPEND_fromList] THEN
  SIMP[ONCE LGENLIST_NONE_UNFOLD] THEN
  SIMP[GSYM LAPPEND_ASSOC] THEN
  QCASES_ON "events(n + minimal x. ~(events(n + x) = []))" THEN RFS[] THEN
  SIMP[ONCE(GSYM MAP_GENLIST); LFLATTEN_fromList] THEN
  MATCH_GOALSUB_ABBREV_TAC "list_of_seq a1 a2" THEN
  QBY "list_of_seq a1 a2 = REPLICATE a2 []"
    (UNABBREV_ALL_TAC THEN MATCH_MP_TAC list_LIST_EQ THEN RW[EL_REPLICATE]) THEN
  LAST_ASSUM(QSPEC_THEN "a2" ASSUME_TAC) THEN
  FS[GENLIST; LPREFIX_APPEND; SNOC_APPEND; FLAT_REPLICATE_NIL] THEN
  CONJ_TAC THENL [UNABBREV_ALL_TAC THEN RFS[]; ALL_TAC] THEN
  SIMP[GSYM MAP_GENLIST; LFLATTEN_fromList; FLAT_REPLICATE_NIL] THEN
  FS[LFLATTEN_fromList_REPLICATE_LNIL] THEN
  CONV_TAC(RATOR_CONV(RAND_CONV(PURE_ONCE_REWRITE_CONV[LGENLIST_NONE_UNFOLD]))) THEN
  SIMP[] THEN
  UNABBREV_ALL_TAC THEN SIMP[] THEN
  RFS[] THEN
  MATCH_MP_TAC llist_upto_context THEN
  MATCH_MP_TAC llist_upto_rel THEN
  RW[] THEN
  QEXISTS_TAC "n + (minimal x. ~(events (n + x) = [])) + 1" THEN
  SIMP[o_DEF; ARITH_ss] THEN
  CONJ_TAC THENL
   [QPAT_X_ASSUM "~LFINITE _" MP_TAC THEN
    QSPECL_THEN ["llist_fromList o events o (+) n"; "SUC(minimal x. ~(events(n + x) = []))"]
      MP_TAC (GEN_ALL LGENLIST_CHUNK_GENLIST) THEN
    SIMP[ONCE(GSYM MAP_GENLIST)] THEN
    SIMP[LFLATTEN_LAPPEND_fromList; LFINITE_APPEND; LFLATTEN_fromList; LFINITE_fromList] THEN
    SIMP[o_DEF; ADD1; ARITH_ss];
    ALL_TAC] THEN
  RW[] THEN RFS[GSYM MAP_GENLIST] THEN
  LAST_ASSUM(QSPEC_THEN "x + SUC(minimal x. ~(events(n + x) = []))"
    (CAKE_CHECK_STRIP_ASSUME_TAC o REWRITE_RULE[GENLIST_APPEND])) THEN
  FS[GENLIST; SNOC_APPEND; FLAT_REPLICATE_NIL] THEN
  RFS[GSYM LAPPEND_fromList; LAPPEND_ASSOC] THEN
  IMP_RES_TAC LAPPEND_fromList_EQ THEN
  HOL4_RVEQ_TAC THEN
  RFS[ADD1] THEN
  PURE_ONCE_REWRITE_TAC[prove(`(+) n = \x. n + x:num`, RW[FUN_EQ_THM])] THEN
  SIMP[ARITH_ss] THEN
  ASM_MESON_TAC[]);;

(* HOL4's Cases_on on the boolean term l = [] is QCASES_ON of it          *)
let LFLATTEN_LGENLIST_REPEAT = prove
 (`LFLATTEN(LGENLIST (\x. llist_fromList (l:A list)) NONE) = LREPEAT l`,
  QCASES_ON "l = []" THENL
   [RW[ONCE LFLATTEN; cf_every_LNTH; LNTH_LGENLIST];
    MATCH_MP_TAC LLIST_BISIM_UPTO THEN
    QEXISTS_TAC "\\ll1 ll2. ?n:num. ll1 = LFLATTEN(LGENLIST (\\x. llist_fromList l) NONE) /\\
                               ll2 = LREPEAT l" THEN
    CONJ_TAC THENL [RFS[] THEN QEXISTS_TAC "0" THEN RFS[]; ALL_TAC] THEN
    RW[] THEN
    QCASES_ON "l" THEN RFS[] THENL
     [RFS[ONCE LGENLIST_NONE_UNFOLD; ONCE LREPEAT_thm]; ALL_TAC] THEN
    CONV_TAC(RATOR_CONV(RAND_CONV(PURE_ONCE_REWRITE_CONV [LGENLIST_NONE_UNFOLD]))) THEN
    RFS[] THEN MATCH_MP_TAC llist_upto_context THEN
    MATCH_MP_TAC llist_upto_rel THEN SIMP[o_DEF]]);;

let IMP_app_POSTd_one_FFI_part_FLATTEN = prove
 (`make_stepfun_closure env fname farg fbody = SOME stepv /\
   ~(fname = farg) /\
   limited_parts ns (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) /\
   (?Hs events vs ss u (io:A).
      vs 0 xv /\ H ==>> Hs 0 STAR set_sep_one (cf_FFI_part (ss 0) u ns (events 0)) /\
      (!i xv. vs i xv ==>
         (cfApp_app p stepv [xv] (Hs i STAR set_sep_one (cf_FFI_part (ss i) u ns []))
            (POSTv v'. set_sep_cond (vs (SUC i) v') STAR Hs (SUC i)
               STAR set_sep_one (cf_FFI_part (ss(SUC i)) u ns (events(SUC i)))))) /\
      Q(LFLATTEN(LGENLIST (llist_fromList o events) NONE)))
     ==>
   cfApp_app p (Recclosure env [(fname,farg,fbody)] fname) [xv] H ((POSTd) Q)`,
  STRIP_TAC THEN
  MATCH_MP_TAC make_repeat_closure_sound THEN RFS[] THEN
  RFS[make_repeat_closure_def] THEN
  HOL4_RVEQ_TAC THEN RFS[] THEN HOL4_RVEQ_TAC THEN RFS[] THEN
  MATCH_MP_TAC app_opapp_intro THEN
  RFS[evaluate_def; build_rec_env_def] THEN
  RFS[GSYM some_repeat_clos_def] THEN
  MATCH_MP_TAC (GEN_ALL repeat_POSTd_one_FFI_part_FLATTEN) THEN RFS[] THEN
  QEXISTS_TAC "ns" THEN RFS[] THEN
  ASM_EXISTS_TAC THEN RFS[] THEN ASM_EXISTS_TAC THEN RFS[]);;
