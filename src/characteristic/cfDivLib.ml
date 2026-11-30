(* ========================================================================= *)
(* cfDivLib: HOL4 characteristic/cfDivLib.sml of CakeML v3479, the tactics   *)
(* for reasoning about divergent programs.  xcf_div_FFI_full name st,        *)
(* xcf_div_rule thm name st and xcf_div name st (xcf_div_rule with           *)
(* IMP_app_POSTd_one_FFI_part) start the proof of a goal                     *)
(* cfApp_app p f [xv] H ((POSTd) Q) about the recursive closure f of the     *)
(* CakeML function name of the translation state st: the closure is         *)
(* unfolded with its definition (fetch_def), IMP_app_POSTd (or thm) applied, *)
(* the step closure computed and its application turned into its cf          *)
(* (app_of_cf).  The conversions naryFun_repack_conv and                     *)
(* naryClosure_repack_conv are local, as in HOL4.  Local steps: HOL4's EVAL  *)
(* is cfDivLib_eval, the call-by-value evaluation of the CF compset of       *)
(* cfTacticsLib.ml extended by make_stepfun_closure and the definitions it   *)
(* needs (ml_parseLib's mlp_closure; cfTacticsLib's eval is HOL4's eval the  *)
(* same way); HOL4's ONCE_CONSEQ_REWRITE_CONV (not ported in                 *)
(* hol4/ConseqConv.ml) is CONSEQ_TOP_REWRITE_CONV, which DEPTH_CONSEQ_CONV   *)
(* applies at every redex, where HOL4's step limit (SOME 1) rewrites one:    *)
(* the goals of the three tools have one redex, so they give HOL4's goals;   *)
(* HOL4's SIMP_CONV list_ss and srw_ss () are CAKE_SIMPLIFY_CONV             *)
(* (list_ss ()) and (srw_ss ()); astTheory's op_case_def is case_def "op";   *)
(* cf_def is cf_cf_def; THEN1 is THENL [t; ALL_TAC].                         *)
(* ========================================================================= *)

needs "characteristic/cfTacticsLib.ml";;
needs "characteristic/cfNormalise.ml";;
needs "characteristic/cfDiv_part2.ml";;

type_invention_error := true;;

(* HOL4's EVAL for the step closures: the CF compset with                   *)
(* make_stepfun_closure and its dependency closure                           *)
let cfDivLib_cs =
  let sem_env = record_info "sem_env" in
  let roots = map (fun n -> mk_const (n,[]))
                  ("make_stepfun_closure" :: cfTacticsLib_cs_roots) in
  let ov = ["nsLookup",[nsLookup_eq]; "merge_env",[]; "ml_write",[]; "ml_write_mod",[];
            "ml_write_cons",[]; "empty_env",[];
            "sem_env_v",[sem_env.ri_accessors; sem_env.ri_accfupds];
            "sem_env_c",[sem_env.ri_accessors; sem_env.ri_accfupds];
            "sem_env_v_fupd",[sem_env.ri_fupds]; "sem_env_c_fupd",[sem_env.ri_fupds]] in
  let ths,missing =
    mlp_with_overrides ov (fun () ->
      mlp_closure ~handled:["nsLookup_Short"; "nsLookup_Mod1"] roots) in
  if missing <> [] then
    failwith ("cfDivLib_cs: no equations for " ^ String.concat ", " missing) else
  let cs = mlp_new_compset ths in
  Mlp_compute.add_thms [nsLookup_eq] cs;
  List.iter (fun c -> Mlp_compute.add_conv (c,2,nsLookup_conv) cs)
    [mk_const ("nsLookup_Short",[]); mk_const ("nsLookup_Mod1",[])];
  add_cf_aux_compset cs;;

let cfDivLib_eval (tm:term) = Mlp_compute.CBV_CONV cfDivLib_cs tm;;

let xcf_div_FFI_full,xcf_div_rule =
  let rec naryFun_repack_conv tm =
    let base_case,rec_case = CONJ_PAIR (GSYM naryFun_def) in
    let fun_pat = `Fun (x:mlstring) (e:exp)` in
    let conv =
      if can (term_match [] fun_pat) tm then
        (RAND_CONV naryFun_repack_conv) THENC
        (REWR_CONV rec_case)
      else
        REWR_CONV base_case in
    conv tm in
  let naryClosure_repack_conv =
    (RAND_CONV naryFun_repack_conv) THENC (REWR_CONV (GSYM naryClosure_def)) in
  let app_of_cf_rw = GEN_ALL (REWRITE_RULE [AND_IMP_INTRO] app_of_cf) in
  let cf_conv =
    CONV_TAC(
      STRIP_QUANT_CONV(
        PATH_CONV "rrlr" (
          QUANT_CONV(
            RATOR_CONV(CAKE_SIMPLIFY_CONV (list_ss ()) [])
                      THENC PURE_REWRITE_CONV [AND_CLAUSES]
                      THENC CAKE_SIMPLIFY_CONV (srw_ss ())
                              [cf_cf_def; is_bound_Fun_def; case_def "op";
                               dest_opapp_def])))) in
  let xcf_div_FFI_full (name:string) (st:ml_prog_state) : tactic =
    let f_def = fetch_def name st in
    REPEAT STRIP_TAC THEN
    SIMP[f_def] THEN
    MATCH_MP_TAC(GEN_ALL IMP_app_POSTd) THEN
    (* TODO: we could look at the goal state and generate a fresh name instead *)
    MATCH_GOALSUB_ABBREV_TAC "make_stepfun_closure highly_improbable_name" THEN
    CONV_TAC(QUANT_CONV(PATH_CONV "l" cfDivLib_eval)) THEN
    QUNABBREV_TAC "highly_improbable_name" THEN
    MATCH_GOALSUB_ABBREV_TAC "highly_improbable_name = _" THEN
    QEXISTS_TAC "highly_improbable_name" THEN
    CONJ_TAC THENL [MATCH_ACCEPT_TAC(REFL `highly_improbable_name:A`); ALL_TAC] THEN
    CONJ_TAC THENL [CONV_TAC cfDivLib_eval; ALL_TAC] THEN
    QUNABBREV_TAC "highly_improbable_name" THEN
    CONV_TAC(STRIP_QUANT_CONV(PATH_CONV "rrl" (DEPTH_CONV naryClosure_repack_conv))) THEN
    CONSEQ_CONV_TAC(
      DEPTH_CONSEQ_CONV(
        CONSEQ_TOP_REWRITE_CONV ([],[app_of_cf_rw],[]))) THEN
    cf_conv THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) in
  let xcf_div_rule (thm:thm) (name:string) (st:ml_prog_state) : tactic =
    let f_def = fetch_def name st in
    REPEAT STRIP_TAC THEN
    SIMP[f_def] THEN
    MATCH_MP_TAC(GEN_ALL thm) THEN
    (* TODO: we could look at the goal state and generate a fresh name instead *)
    MATCH_GOALSUB_ABBREV_TAC "make_stepfun_closure highly_improbable_name" THEN
    CONV_TAC(STRIP_QUANT_CONV(PATH_CONV "l" cfDivLib_eval)) THEN
    QUNABBREV_TAC "highly_improbable_name" THEN
    MATCH_GOALSUB_ABBREV_TAC "highly_improbable_name = _" THEN
    QEXISTS_TAC "highly_improbable_name" THEN
    (* TODO: give an error if limited_parts is not present *)
    MATCH_ASSUM_ABBREV_TAC "limited_parts another_highly_improbable_name _" THEN
    QEXISTS_TAC "another_highly_improbable_name" THEN
    CONJ_TAC THENL [MATCH_ACCEPT_TAC(REFL `highly_improbable_name:A`); ALL_TAC] THEN
    CONJ_TAC THENL [CONV_TAC cfDivLib_eval; ALL_TAC] THEN
    CONJ_TAC THENL [RFS[]; ALL_TAC] THEN
    QUNABBREV_TAC "highly_improbable_name" THEN
    QUNABBREV_TAC "another_highly_improbable_name" THEN
    CONV_TAC(STRIP_QUANT_CONV(PATH_CONV "rrl" (DEPTH_CONV naryClosure_repack_conv))) THEN
    CONSEQ_CONV_TAC(
      DEPTH_CONSEQ_CONV(
        CONSEQ_TOP_REWRITE_CONV ([],[app_of_cf_rw],[]))) THEN
    cf_conv THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) in
  xcf_div_FFI_full,xcf_div_rule;;

let xcf_div = xcf_div_rule IMP_app_POSTd_one_FFI_part;;
