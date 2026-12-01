(* ========================================================================= *)
(* cfTacticsLib: port of HOL4 characteristic/cfTacticsLib.sml (CakeML        *)
(* v3479), the CF tactics on goals app p f xs H Q and cf_X ... env H Q:      *)
(* xpull, xsimpl, xlet, xfun, xapply, xspec, xapp, xapp_spec, xret, xlit,     *)
(* xcon, xvar, xlog, xif, xcases, xmatch, xffi, xraise, xhandle, xint_cmp,   *)
(* xarith, xref, with the CF compset cs, eval, reduce_conv and the spec       *)
(* registry of xspec.  xcf, xcfs, xcf_with_def(s) are in                      *)
(* xcf_lib.ml.                                                                *)
(*                                                                           *)
(* HOL4's algorithms step by step, with HOL4's theorems, orders and names of *)
(* new variables, so that the goals left are HOL4's.  Differences, forced by *)
(* HOL Light:                                                                *)
(* - Simpsets: HOL4's simp / fs / rw are boss_ss (srw_ss with LET_ss and     *)
(*   ARITH_ss): the kit's SIMP / RFS / RW with the ARITH_LIN_ss marker (the  *)
(*   kit's ARITH_ss with HOL4's normalisation of linear sums; the kit's      *)
(*   FS is HOL4's rfs); srw_ss() alone is the kit's simpset without the      *)
(*   marker (SIMP_NOASM [], SIMP []); HOL4's std_ss is the CF tools' bool_ss *)
(*   (cfHeapsBaseLib_bool_ss: HOL Light's basic simpset, NOT_ss, UNWIND);    *)
(*   pure_ss (no rewrites) changes nothing and is left out.                   *)
(* - The CF compset cs (HOL4: the_compset with the list, basic, semantics and *)
(*   environment compsets and cfComputeLib's definitions) is the Mlp_compute *)
(*   compset of the dependency closure of the CF functions (ml_parseLib's     *)
(*   mlp_closure); lookups in environment constants are ml_progLib's         *)
(*   nsLookup_conv (as HOL4's EVAL has ml_progComputeLib's conversions);     *)
(*   merge_env, ml_write, ml_write_mod, ml_write_cons and empty_env stay      *)
(*   symbolic, nsLookup_conv knows them (HOL4 unfolds them: the normal forms *)
(*   of the lookups are the same).  HOL4's eval is CBV_CONV cs THENC EVAL;   *)
(*   here CBV_CONV cs.  In HOL4 mode two more points of the_compset: EL by   *)
(*   EL_restricted only, and every type_num definition (CFEL, CFLTN; the     *)
(*   compsets of the settings at cfTacticsLib_mk_cs).                         *)
(* - HOL4's DEPTH_CONV and REPEATC stop when the conversion changes nothing  *)
(*   (QCHANGED); HOL Light's only on failure: the conversions inside are     *)
(*   wrapped by CHANGED_CONV (cfTacticsLib_DEPTH_CONV).                      *)
(* - HOL4's irule is cf_irule (xcf_lib.ml: no splitting of conjunctions);    *)
(*   HOL4's THEN1 and NTH_GOAL 1 are cfTacticsLib_THEN1 and                  *)
(*   cfTacticsLib_THEN_FIRST; asm_exists_tac is HOL4's (the first conjunct    *)
(*   only, cfTacticsLib_asm_exists_tac), not the kit's ASM_EXISTS_TAC.       *)
(* - HOL4's quotations are strings parsed in the goal's context (as the      *)
(*   kit's QEXISTS_TAC): xlet "POSTv v. ...", xfun "f", xhandle "POSTe e. ..";*)
(*   xlet_tm and xhandle_tm take terms (HOL4's xlet `^c`).                   *)
(* - xspec_in_db (HOL4 DB.matchp over all loaded theories, first in HOL4's  *)
(*   order: theory, then lower-cased name, newest first): the registry       *)
(*   cf_spec_registry, filled by cf_save_spec "Theory" "name" th in the spec *)
(*   files (HOL4's names), seen only from files that load the registering    *)
(*   file (HOL4: the ancestry), cf_save_local_spec for HOL4's [local] specs  *)
(*   (seen only from the files of the same theory), and the translator's     *)
(*   saved certificates NAME_v_thm of every translation (theory) that the    *)
(*   current file loads (ml_translatorLib's tr_saved_thms_thy).              *)
(* - The printers of hide_environments print (...), not HOL4's (U+2026).     *)
(* - HOL4's ERR is cfTacticsLib_ERR (a Failure); HOL4's cf_defs is           *)
(*   cfTacticsLib_cf_defs (cf_p2.ml binds cf_defs); CF_spec is Cf_spec.       *)
(* Deliberate difference that changes only time, not results:                *)
(* - xlocal tries cfTacticsLib_xlocal_head just before HOL4's last           *)
(*   alternative: on a goal cf_is_local (cf_X .. env) it unfolds only the    *)
(*   head cf constant, then beta and local_is_local, and counts only when    *)
(*   it proves the goal, as HOL4's alternative then does too (that one       *)
(*   unfolds every cf constant of the term: 10.7 s in HOL Light on the cf    *)
(*   term of CommandLine's cloop, base case; 0.002 s with the head only).    *)
(* Addition: cfTacticsLib_xlet_goals_tm c, the goals of xlet_tm c before its *)
(*   branch tactics (the first is xlet_tm c's first goal), for xlet_auto's   *)
(*   xlet_find_spec, which uses only that goal (HOL4: xlet dummy_spec g |>   *)
(*   #1 |> List.hd); xlet_tm's TRY xpull on the third goal there unfolds     *)
(*   the whole cf term (HOL4's xlocal on the main goal: 16 s on cloop).      *)
(* ========================================================================= *)

needs "characteristic/cf.ml";;
needs "characteristic/cfTactics.ml";;
needs "characteristic/xcf.ml";;
needs "characteristic/cfSyntax.ml";;
needs "characteristic/cfAppSyntax.ml";;
needs "hol4/ConseqConv.ml";;
needs "characteristic/cfTacticsBaseLib.ml";;
needs "characteristic/evarsConseqConvLib.ml";;
needs "characteristic/cfHeapsBaseSyntax.ml";;
needs "characteristic/cfHeapsBaseLib.ml";;
needs "characteristic/cfHeapsLib.ml";;
needs "characteristic/cfHol4TermOrder.ml";;
needs "characteristic/cfComputeLib.ml";;
needs "characteristic/xcf_lib.ml";;
needs "characteristic/cfAppLib.ml";;
needs "translator/ml_progLib.ml";;
needs "translator/ml_parseLib.ml";;
needs "translator/ml_translatorSyntax.ml";;
needs "translator/ml_translatorLib.ml";;

type_invention_error := true;;

let cfTacticsLib_ERR (orig:string) (msg:string) = Failure ("cfTacticsLib." ^ orig ^ ": " ^ msg);;

(* HOL4's srw_ss has wordsTheory's SHIFT_ZERO (w << 0 = w) and              *)
(* integerTheory's INT_INJ (&m = &n <=> m = n) and INT_LE (&m <= &n <=>     *)
(* m <= n) (ml_WORD of a byte is Litv (Word8 (w2w w << 0)) in both, HOL4's  *)
(* fs [WORD_def] removes the shift; xsimpl's simp turns ml_NUM n (Litv      *)
(* (IntLit 0)) into 0 = n with INT_INJ).  In HOL4 mode the kit's default    *)
(* simpset has the same rewrites (WORD_SHL_ZERO, INT_OF_NUM_EQ,             *)
(* INT_OF_NUM_LE); this registration, for the files that load the CF        *)
(* tactics, keeps the kit's legacy mode (cake_with_legacy_kit) equal to     *)
(* release 015, which had them from here.                                    *)
let _ = cake_add_simps [WORD_SHL_ZERO; INT_OF_NUM_EQ; INT_OF_NUM_LE];;

(* ------------------------------------------------------------------------- *)
(* HOL4 combinators that HOL Light lacks                                     *)
(* ------------------------------------------------------------------------- *)

(* HOL4 DEPTH_CONV and REPEATC: no change stops, as a failure does *)
let cfTacticsLib_DEPTH_CONV (c:conv) = DEPTH_CONV (CHANGED_CONV c);;
let cfTacticsLib_REPEATC (c:conv) = REPEATC (CHANGED_CONV c);;

(* HOL4's STRIP_QUANT_CONV, QUANT_CONV, FORK_CONV, LHS_CONV, RHS_CONV,       *)
(* HO_REWR_CONV and Tactical.REVERSE (REVERSE_TAC) are the kit's            *)

(* tac1 THEN1 tac2 (HOL4): tac2 must solve the first goal of tac1 *)
let cfTacticsLib_THEN1 (tac1:tactic) (tac2:tactic) : tactic = fun g ->
  let (_,gls,_) as gs = tac1 g in
  match gls with
    [] -> failwith "THEN1: goal completely solved by first tactic"
  | _::rest -> ((fun _ -> gs) THENL ((tac2 THEN NO_TAC) :: map (fun _ -> ALL_TAC) rest)) g;;

(* tac1 THEN_LT NTH_GOAL tac2 1 (HOL4): tac2 on the first goal of tac1 *)
let cfTacticsLib_THEN_FIRST (tac1:tactic) (tac2:tactic) : tactic = fun g ->
  let (_,gls,_) as gs = tac1 g in
  match gls with
    [] -> failwith "NTH_GOAL: no nth subgoal in list"
  | _::rest -> ((fun _ -> gs) THENL (tac2 :: map (fun _ -> ALL_TAC) rest)) g;;

(* HOL4 qx_gen_tac: the bound variable renamed as given.  HOL4's X_GEN_TAC *)
(* checks the goal's terms (assumptions and conclusion); HOL Light's also  *)
(* the hidden hypotheses of the assumption theorems, which HOL4 does not   *)
(* have: the assumptions whose hypotheses alone contain the variable are   *)
(* used as ASSUMEs (put back by PROVE_HYP in the justification) first      *)
(* (e.g. in input1_aux_spec after a GVS)                                    *)
let cfTacticsLib_clean_hidden_hyps (x:term) : tactic = fun (asl,w) ->
  let hidden (_,th) = exists (vfree_in x) (hyp th) in
  if not (exists hidden asl) then ALL_TAC (asl,w) else
  let asl' = map (fun (l,th as a) -> if hidden a then (l, ASSUME (concl th)) else a) asl in
  (null_meta, [asl',w],
   fun i ths ->
     itlist (fun (_,a as la) th -> if hidden la then PROVE_HYP (INSTANTIATE_ALL i a) th else th)
       asl (hd ths));;

let cfTacticsLib_qx_gen_tac (qname:string) : tactic = fun (_,w as g) ->
  let v,_ = try dest_forall w with Failure _ -> failwith "qx_gen_tac: not a forall" in
  let x = mk_var (qname, type_of v) in
  (cfTacticsLib_clean_hidden_hyps x THEN X_GEN_TAC x) g;;

(* HOL4's HO_PART_MATCH, CONSEQ_TOP_HO_REWRITE_CONV, CONSEQ_HO_REWRITE_CONV  *)
(* and CONSEQ_HO_REWRITE_TAC (xcases) are hol4/ConseqConv.ml's.             *)

(* HOL4 asm_exists_tac: first_assum (match_exists_tac o concl), the first    *)
(* conjunct of the body matched (part_match_exists_tac (hd o strip_conj));  *)
(* the kit's kit_hol4_asm_exists_tac differs only in the matcher (here HOL   *)
(* Light's term_match), kept for the fidelity to release 015                 *)
let cfTacticsLib_asm_exists_tac : tactic =
  FIRST_ASSUM (cfTacticsBaseLib_part_match_exists_tac (fun b -> hd (conjuncts b)) o concl);;

(* the CF-local name of the kit's REVERSE_TAC (used by the basis proofs)    *)
let cfTacticsLib_REVERSE = REVERSE_TAC;;

(* HOL4 full_simp_tac std_ss (bool_ss), newest assumption first *)
let cfTacticsLib_std_full_simp_tac (thl:thm list) = cfHeapsBaseLib_full_simp_tac thl;;

(* HOL4 prim_variant: cfHol4TermOrder's cf_hol4_prim_variant (names only,  *)
(* whatever the types)                                                       *)
let cfTacticsLib_prim_variant = cf_hol4_prim_variant;;

(* HOL4 free_varsl (w :: asl) of a goal *)
let cfTacticsLib_goal_vars ((asl,w):goal) =
  itlist (fun (_,th) acc -> union (frees (concl th)) acc) asl (frees w);;

let cfTacticsLib_v_ty = `:v`;;

(* ------------------------------------------------------------------------- *)
(* hide_environments: print extend_env .. and extend_env_rec .. (and their  *)
(* updates env with v := ..) as (...)                                        *)
(* ------------------------------------------------------------------------- *)

let cfTacticsLib_printer_names =
  ["extend_env_ellipsis"; "extend_env_rec_ellipsis"; "extend_env_with_ellipsis";
   "extend_env_rec_with_ellipsis"];;

let hide_environments (b:bool) =
  let is_ext n k tm =
    let f,args = strip_comb tm in
    is_const f && fst (dest_const f) = n && length args = k in
  let pr test = fun fmt tm ->
    if test tm then Format.pp_print_string fmt "(...)" else failwith "not hidden" in
  let with_v test tm =
    match tm with
      Comb(Comb(Const("sem_env_v_fupd",_),_),e) -> test e
    | _ -> false in
  let printers =
    [ "extend_env_ellipsis", pr (is_ext "cf_extend_env" 3);
      "extend_env_rec_ellipsis", pr (is_ext "cf_extend_env_rec" 5);
      "extend_env_with_ellipsis", pr (with_v (is_ext "cf_extend_env" 3));
      "extend_env_rec_with_ellipsis", pr (with_v (is_ext "cf_extend_env_rec" 5)) ] in
  if b then List.iter install_user_printer printers
  else List.iter (fun n -> try delete_user_printer n with _ -> ()) cfTacticsLib_printer_names;;

(* ------------------------------------------------------------------------- *)
(* The CF compset (HOL4 cs), eval, eval_pat, simp_conv                       *)
(* ------------------------------------------------------------------------- *)

let cfTacticsLib_cs_roots =
  ["find_recfun"; "is_bound_Fun"; "dest_opapp"; "exp2v"; "exp2v_list"; "do_con_check";
   "build_conv"; "Fun_body"; "Fun_params"; "naryFun"; "letrec_pull_params"; "naryClosure";
   "naryRecclosure"; "cf_extend_env_v"; "cf_extend_env"; "build_rec_env_aux";
   "cf_extend_env_v_rec"; "cf_extend_env_rec"; "v_of_pat"; "v_of_pat_norest";
   "pat_typechecks"; "pat_without_Pref_Pas"; "validate_pat"; "pat_bindings";
   "pat_wildcards"; "LENGTH"; "APPEND"; "REVERSE"; "MAP"; "EL"; "HD"; "TL"; "ALL";
   "EX"; "FILTER"; "MEM"; "ALL_DISTINCT"; "ITLIST"; "FLAT"; "NULL"; "THE";
   "OPTION_MAP"; "FST"; "SND"];;

(* Two HOL4-mode items of the compset (CONS3): in legacy mode, and with an  *)
(* item switched off (cake_with_hol4_off ["CFEL"]), the compset is release  *)
(* 017's.  HOL4's cs is computeLib's the_compset, which has                 *)
(* - CFEL: for EL only listTheory's EL_restricted and EL_simp_restricted     *)
(*   (EL_compute is deliberately left out, listScript.sml 5710): EL 0 = HD,  *)
(*   EL (SUC n) (h::t) = EL n t and the numeral cases; so EL n l with a      *)
(*   variable n, or with a list that is not a cons, stays (017: EL's         *)
(*   definition, which unfolds EL n l to if n = 0 then HD l else             *)
(*   EL (n - 1) (TL l)); the port's EL_restricted and EL_simp_restricted     *)
(*   (hol4/list.ml), EL itself kept opaque in the closure;                  *)
(* - CFLTN: every definition, so every type_num constant of                  *)
(*   semanticPrimitives (017: those that the closure reaches; 1 =            *)
(*   list_type_num stayed undecided).                                        *)
(* One compset per setting, all made here (cfTacticsLib_mk_cs; cfDivLib's   *)
(* compset is made the same way); eval and eval_pat take the compset of the  *)
(* setting when they run (cfTacticsLib_cs_of).                               *)
let cfTacticsLib_type_num_defs =
  [bool_type_num_def; list_type_num_def; option_type_num_def; lit_type_num_def;
   id_type_num_def; ast_t_type_num_def; pat_type_num_def; lop_type_num_def;
   opn_type_num_def; opb_type_num_def; opw_type_num_def; shift_type_num_def;
   word_size_type_num_def; fp_uop_type_num_def; fp_bop_type_num_def;
   fp_top_type_num_def; fp_cmp_type_num_def; op_type_num_def; locn_type_num_def;
   locs_type_num_def; exp_type_num_def; dec_type_num_def];;

let cfTacticsLib_mk_cs (name:string) (rootnames:string list) (cfel:bool) (cfltn:bool) =
  let sem_env = record_info "sem_env" in
  let roots = map (fun n -> mk_const (n,[])) rootnames in
  let ov = (if cfel then ["EL",[]] else []) @
           ["nsLookup",[nsLookup_eq]; "merge_env",[]; "ml_write",[]; "ml_write_mod",[];
            "ml_write_cons",[]; "empty_env",[];
            "sem_env_v",[sem_env.ri_accessors; sem_env.ri_accfupds];
            "sem_env_c",[sem_env.ri_accessors; sem_env.ri_accfupds];
            "sem_env_v_fupd",[sem_env.ri_fupds]; "sem_env_c_fupd",[sem_env.ri_fupds]] in
  let ths,missing =
    mlp_with_overrides ov (fun () ->
      mlp_closure ~handled:["nsLookup_Short"; "nsLookup_Mod1"] roots) in
  if missing <> [] then
    failwith (name ^ ": no equations for " ^ String.concat ", " missing) else
  let cset = mlp_new_compset ths in
  Mlp_compute.add_thms [nsLookup_eq] cset;
  List.iter (fun c -> Mlp_compute.add_conv (c,2,nsLookup_conv) cset)
    [mk_const ("nsLookup_Short",[]); mk_const ("nsLookup_Mod1",[])];
  (if cfel then Mlp_compute.add_thms [EL_restricted; EL_simp_restricted] cset);
  (if cfltn then Mlp_compute.add_thms cfTacticsLib_type_num_defs cset);
  add_cf_aux_compset cset;;

(* the compsets of the four settings (CFEL, CFLTN): off off, on off, off on, *)
(* on on; the one of the current setting                                     *)
let cfTacticsLib_mk_cs4 (name:string) (rootnames:string list) =
  (cfTacticsLib_mk_cs name rootnames false false, cfTacticsLib_mk_cs name rootnames true false,
   cfTacticsLib_mk_cs name rootnames false true, cfTacticsLib_mk_cs name rootnames true true);;

let cfTacticsLib_cs_of (c00,c10,c01,c11) =
  match kit_hol4 "CFEL", kit_hol4 "CFLTN" with
    false,false -> c00
  | true,false -> c10
  | false,true -> c01
  | true,true -> c11;;

let cfTacticsLib_cs4 = cfTacticsLib_mk_cs4 "cfTacticsLib.cs" cfTacticsLib_cs_roots;;

(* release 017's compset (HOL4's name cs) *)
let cs = let c,_,_,_ = cfTacticsLib_cs4 in c;;

let eval (tm:term) = Mlp_compute.CBV_CONV (cfTacticsLib_cs_of cfTacticsLib_cs4) tm;;
let eval_tac : tactic = CONV_TAC eval;;

(* HOL4 cfTacticsBaseLib compute_pat cs pat: the evaluation of a term that  *)
(* the pattern matches                                                       *)
let compute_pat (cs':Mlp_compute.compset) (pat:term) (tm:term) =
  if can (term_match [] pat) tm then Mlp_compute.CBV_CONV cs' tm else NO_CONV tm;;

let eval_pat (t:term) = fun tm -> compute_pat (cfTacticsLib_cs_of cfTacticsLib_cs4) t tm;;
let eval_pat_tac (pat:term) : tactic = CONV_TAC (cfTacticsLib_DEPTH_CONV (eval_pat pat));;

(* HOL4 SIMP_CONV / SIMP_RULE with srw_ss, LET_ss and ARITH_ss *)
let simp_conv (thl:thm list) = CAKE_SIMP_CONV (ARITH_LIN_ss :: thl);;
let simp_rule (thl:thm list) = CAKE_SIMP_RULE (ARITH_LIN_ss :: thl);;

(* xmatch's (xcases') simp_conv: HOL4's srw_ss decides equations of         *)
(* character literals (#"r" = #"l" is F), the kit's does not (a kit gap,    *)
(* whose uniform fix belongs in the kit's simpset): inside xmatch's         *)
(* own evaluation (clean_cases_conv,                                        *)
(* validate_pat_conv) the injectivity of char's ASCII turns the equation of *)
(* two literals into equations of truth values (e.g.                         *)
(* xmatch of Inr against the value Conv Inl, whose names                     *)
(* differ in the last character: the Inr case is dropped, as in HOL4)        *)
let cfTacticsLib_char_lit_eqs = [injectivity "char"];;
let cfTacticsLib_xmatch_simp_conv (thl:thm list) = simp_conv (cfTacticsLib_char_lit_eqs @ thl);;

(* ------------------------------------------------------------------------- *)
(* head_unfold, reduce_conv                                                  *)
(* ------------------------------------------------------------------------- *)

let head_unfold_conv (th:thm) =
  TRY_CONV hnf_conv THENC rewr_head_conv th THENC TRY_CONV hnf_conv;;

let head_unfold (th:thm) : tactic = CONV_TAC (head_unfold_conv th);;

(* the constant applied to fresh variables of its generic argument types *)
let cfTacticsLib_pat (name:string) (n:int) =
  let c = mk_const (name,[]) in
  let rec go i t ty =
    if i = 0 then t else
    let a,b = dest_fun_ty ty in
    go (i - 1) (mk_comb (t, mk_var ("_" ^ string_of_int (n - i), a))) b in
  go n c (type_of c);;

let reducible_pats =
  [cfTacticsLib_pat "find_recfun" 2;
   cfTacticsLib_pat "is_bound_Fun" 2;
   cfTacticsLib_pat "dest_opapp" 1;
   cfTacticsLib_pat "exp2v" 2;
   cfTacticsLib_pat "exp2v_list" 2;
   cfTacticsLib_pat "do_con_check" 3;
   cfTacticsLib_pat "build_conv" 3;
   cfTacticsLib_pat "nsLookup" 2;
   cfTacticsLib_pat "nsLookup_Short" 2;
   cfTacticsLib_pat "nsLookup_Mod1" 2;
   cfTacticsLib_pat "Fun_body" 1];;

let reduce_conv : conv =
  cfTacticsLib_DEPTH_CONV
    (List.fold_left (fun conv pat -> eval_pat pat ORELSEC conv) NO_CONV reducible_pats)
  THENC CAKE_SIMP_CONV [];;

let reduce_tac : tactic = CONV_TAC reduce_conv;;

let err_tac (orig:string) (msg:string) : tactic = fun _ -> raise (cfTacticsLib_ERR orig msg);;

(* ------------------------------------------------------------------------- *)
(* xpull                                                                     *)
(* ------------------------------------------------------------------------- *)

let cf_get_precondition (t:term) = rand (rator t);;

let cfTacticsLib_cf_defs =
  [cf_lit_def; cf_con_def; cf_var_def; cf_let_def; cf_arith_def; cf_int_cmp_def;
   cf_app_def; cf_fun_def; cf_fun_rec_def; cf_ref_def; cf_assign_def; cf_deref_def;
   cf_aalloc_def; cf_asub_def; cf_alength_def; cf_aupdate_def; cf_aw8alloc_def;
   cf_aw8sub_def; cf_aw8length_def; cf_aw8update_def; cf_copyaw8aw8_def; cf_log_def;
   cf_if_def; cf_match_def; cf_ffi_def; cf_raise_def; cf_handle_def];;

let cleanup_exn_side_cond : tactic =
  SIMP[ARITH_LIN_ss;
       SEP_IMPPOSTv_POSTe_left; SEP_IMPPOSTv_POSTf_left; SEP_IMPPOSTv_POSTd_left;
       SEP_IMPPOSTv_POSTed_left; SEP_IMPPOSTe_POSTv_left; SEP_IMPPOSTe_POSTf_left;
       SEP_IMPPOSTe_POSTd_left; SEP_IMPPOSTe_POSTvd_left; SEP_IMPPOSTf_POSTv_left;
       SEP_IMPPOSTf_POSTe_left; SEP_IMPPOSTf_POSTd_left; SEP_IMPPOSTf_POSTve_left;
       SEP_IMPPOSTf_POSTvd_left; SEP_IMPPOSTf_POSTed_left; SEP_IMPPOSTd_POSTv_left;
       SEP_IMPPOSTd_POSTe_left; SEP_IMPPOSTd_POSTf_left; SEP_IMPPOSTd_POSTve_left;
       SEP_IMPPOSTv_inv_POSTv_left; SEP_IMPPOSTe_inv_POSTe_left];;

(* xlocal on a goal cf_is_local (cf_X .. env): unfold the head cf constant *)
(* only, beta, local_is_local.  HOL4's last alternative unfolds every cf    *)
(* constant of the term (asm_rewrite_tac cf_defs) and then proves such a    *)
(* goal the same way; this one is tried just before it and counts only when *)
(* it proves the goal, so the result is HOL4's, without the full unfolding  *)
(* (which costs seconds on a long program in HOL Light: 10.7 s on the cf    *)
(* term of CommandLine's cloop, base case; the beta-reduced unfolded term   *)
(* has millions of nodes).                                                   *)
let CFT2AUX_LOCAL_IS_LOCAL = GEN_ALL (EQT_ELIM (SPEC_ALL local_is_local));;

let cfTacticsLib_xlocal_head : tactic = fun (_,w as g) ->
  if not (is_comb w && is_const (rator w) &&
          fst (dest_const (rator w)) = "cf_is_local") then
    failwith "xlocal_head" else
  (CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV cfTacticsLib_cf_defs THENC
                        TRY_CONV BETA_CONV)) THEN
   MATCH_ACCEPT_TAC CFT2AUX_LOCAL_IS_LOCAL) g;;

let xlocal : tactic =
  FIRST [
    FIRST_ASSUM MATCH_ACCEPT_TAC;
    (MATCH_MP_TAC (GEN_ALL app_local) THEN RFS[ARITH_LIN_ss] THEN NO_TAC);
    (MATCH_ACCEPT_TAC cf_cases_local THEN NO_TAC);
    (cfTacticsLib_xlocal_head THEN NO_TAC);
    (ASM_REWRITE_TAC cfTacticsLib_cf_defs THEN
     CONV_TAC (ONCE_DEPTH_CONV BETA_CONV) THEN
     REWRITE_TAC [local_is_local])
  ];;

let xpull_check_not_needed : tactic = fun (_,w as g) ->
  let h = cf_get_precondition w in
  hpullable_rec h; ALL_TAC g;;

let xpull_core : tactic = fun (_,w as g) ->
  if is_sep_imp w || is_sep_imppost w then hpull g else hclean g;;

(* HOL4 Tactic.STRIP_TAC: STRIP_GOAL_THEN STRIP_ASSUME_TAC, the assumptions *)
(* added by CHECK_ASSUME_TAC: CONTR_TAC, ACCEPT_TAC, OPPOSITE_TAC (the goal  *)
(* is closed when the negation of the new assumption is an assumption, or   *)
(* the new one negates an assumption), DISCARD_TAC (already an assumption, *)
(* or T), ASSUME_TAC.  HOL Light's STRIP_ASSUME_TAC has no OPPOSITE_TAC and *)
(* keeps T (e.g. xlet's xpull closes a                                      *)
(* continuation with inFS_fname fs s and ~inFS_fname fs s, as HOL4's)       *)
let cfTacticsLib_OPPOSITE_TAC (th:thm) : tactic = fun (asl,w as g) ->
  let c = concl th in
  let opp = if is_neg c then dest_neg c else mk_neg c in
  match (try Some (snd (find (fun (_,a) -> aconv opp (concl a)) asl)) with Failure _ -> None) with
    None -> failwith "OPPOSITE_TAC"
  | Some a ->
      let fth = if is_neg c then MP (NOT_ELIM th) a else MP (NOT_ELIM a) th in
      CONTR_TAC fth g;;

let cfTacticsLib_DISCARD_TAC (th:thm) : tactic = fun (asl,w as g) ->
  let c = concl th in
  if c = `T` || exists (fun (_,a) -> aconv c (concl a)) asl then ALL_TAC g
  else failwith "DISCARD_TAC";;

let cfTacticsLib_CHECK_ASSUME_TAC (th:thm) : tactic =
  FIRST [CONTR_TAC th; ACCEPT_TAC th; cfTacticsLib_OPPOSITE_TAC th;
         cfTacticsLib_DISCARD_TAC th; ASSUME_TAC th];;

let cfTacticsLib_STRIP_ASSUME_TAC : thm_tactic =
  REPEAT_TCL STRIP_THM_THEN cfTacticsLib_CHECK_ASSUME_TAC;;

let cfTacticsLib_STRIP_TAC : tactic = STRIP_GOAL_THEN cfTacticsLib_STRIP_ASSUME_TAC;;

let xpull : tactic =
  cfTacticsLib_THEN_FIRST (xpull_core THEN REPEAT cfTacticsLib_STRIP_TAC) xlocal;;

(* ------------------------------------------------------------------------- *)
(* xsimpl (sep_imp_instantiate_tac is cfHeapsBaseLib's)                      *)
(* ------------------------------------------------------------------------- *)

let xsimpl : tactic =
  (SIMP[ARITH_LIN_ss; PULL_EXISTS; BOOL_T; BOOL_F] THEN
   CHANGED_TAC (REPEAT (hsimpl THEN sep_imp_instantiate_tac)))
  ORELSE sep_imp_instantiate_tac;;

(* ------------------------------------------------------------------------- *)
(* xlet                                                                      *)
(* ------------------------------------------------------------------------- *)

let cfTacticsLib_xlet_core_with (ex_tac:tactic) (qname:string) : tactic =
  xpull_check_not_needed THEN
  head_unfold cf_let_def THEN
  cf_irule local_elim THEN hnf THEN
  REWRITE_TAC [nsOptBind_def] THEN
  ex_tac THEN
  REPEAT CONJ_TAC THENL [
    ALL_TAC;
    TRY (MATCH_ACCEPT_TAC SEP_IMPPOSTv_inv_POSTv_left);
    cfTacticsLib_qx_gen_tac qname THEN SIMP_NOASM [] THEN TRY xpull
  ];;

(* xlet's goals before their branch tactics (the three goals of HOL4's      *)
(* xlet_core after rpt CONJ_TAC): the first is HOL4's first goal of xlet c; *)
(* for xlet_auto's xlet_find_spec, which only takes that goal (HOL4: xlet   *)
(* dummy_spec g |> #1 |> List.hd).  The third goal is then left as it is:   *)
(* HOL4's TRY xpull there, on a precondition &T that heap_clean_conv turns   *)
(* into emp, leaves no is_local goal, so xlocal unfolds the whole cf term   *)
(* with cf_defs (HOL4's last alternative), which here costs seconds (the     *)
(* beta-reduced term grows from thousands to millions of nodes).             *)
let cfTacticsLib_xlet_goals_tm (c:term) : tactic =
  xpull_check_not_needed THEN
  head_unfold cf_let_def THEN
  cf_irule local_elim THEN hnf THEN
  REWRITE_TAC [nsOptBind_def] THEN
  EXISTS_TAC c THEN
  REPEAT CONJ_TAC;;

(* HOL4 xlet_core Q qname: Q a quotation (here a string parsed in the       *)
(* goal's context), qname the name of the result variable                   *)
let xlet_core (q:string) (qname:string) : tactic =
  cfTacticsLib_xlet_core_with (QEXISTS_TAC q) qname;;

let res_CASE_tm = mk_const ("res_CASE",[]);;
let POSTv_tm = mk_const ("POSTv",[]);;
let POST_tm = mk_const ("POST",[]);;

(* the name of the result variable of a postcondition: POSTv v. .., POST    *)
(* (\v. ..) .., else fallback (HOL4's third test, on a res case expression, *)
(* compares the whole body with the case constant and so never applies)     *)
let vname_of_post (fallback:string) (qtm:term) =
  let vname_lam tm = fst (dest_var (fst (dest_abs tm))) in
  let vname_res_CASE_lam tm =
    let body = snd (dest_abs tm) in
    if body = res_CASE_tm then vname_lam (el 1 (snd (strip_comb body)))
    else failwith "vname_res_CASE_lam" in
  let same_head c tm = let f,_ = strip_comb tm in
                       is_const f && fst (dest_const f) = fst (dest_const c) in
  let vname_POSTv tm =
    let base,args = strip_comb tm in
    if same_head POSTv_tm base then vname_lam (hd args) else failwith "vname_POSTv" in
  let vname_POST tm =
    let base,args = strip_comb tm in
    if same_head POST_tm base then vname_lam (hd args) else failwith "vname_POST" in
  try vname_POSTv qtm with Failure _ ->
  try vname_POST qtm with Failure _ ->
  try vname_res_CASE_lam qtm with Failure _ ->
  fallback;;

let cfTacticsLib_xlet_name (qtm:term) (g:goal) =
  let ctx = cfTacticsLib_goal_vars g in
  let name = vname_of_post "v" qtm in
  fst (dest_var (cfTacticsLib_prim_variant ctx (mk_var (name, cfTacticsLib_v_ty))));;

(* HOL4 xlet `Q`: the quotation as a string parsed in the goal's context *)
let xlet (q:string) : tactic = fun g ->
  let qtm = kit_parse_in (kit_goal_frees g) q in
  xlet_core q (cfTacticsLib_xlet_name qtm g) g;;

(* HOL4 xlet `^c` (a term, e.g. built by xlet_auto) *)
let xlet_tm (c:term) : tactic = fun g ->
  cfTacticsLib_xlet_core_with (EXISTS_TAC c) (cfTacticsLib_xlet_name c g) g;;

(* ------------------------------------------------------------------------- *)
(* xfun                                                                      *)
(* ------------------------------------------------------------------------- *)

let reduce_spec_conv : conv =
  STRIP_QUANT_CONV (LAND_CONV eval) THENC
  simp_conv [LENGTH_EQ_NUM_compute; PULL_EXISTS];;

let reduce_curried_conv : conv = RATOR_CONV (RAND_CONV eval);;

let fun_reduce_conv : conv =
  QUANT_CONV (
    LAND_CONV (
      LAND_CONV reduce_curried_conv THENC
      RAND_CONV reduce_spec_conv
    )
  );;

let rec fun_rec_aux_unfold_conv tm =
  let base_case = fst (CONJ_PAIR fun_rec_aux_def) in
  let ind_case = fst (CONJ_PAIR (snd (CONJ_PAIR fun_rec_aux_def))) in
  let base_conv = REWR_CONV base_case in
  let ind_conv =
    REWR_CONV ind_case THENC
    LAND_CONV (
      LAND_CONV reduce_curried_conv THENC
      RAND_CONV reduce_spec_conv
    ) THENC
    RAND_CONV fun_rec_aux_unfold_conv in
  (base_conv ORELSEC ind_conv) tm;;

let fun_rec_reduce_conv : conv =
  let reduce_length =
    eval THENC simp_conv [LENGTH_EQ_NUM_compute; PULL_EXISTS] in
  let lpp_pat = cfTacticsLib_pat "letrec_pull_params" 1 in
  simp_conv [] THENC
  QUANT_CONV (
    LAND_CONV reduce_length THENC
    RAND_CONV (
      LAND_CONV eval THENC
      RAND_CONV (cfTacticsLib_DEPTH_CONV (eval_pat lpp_pat))
    )
  ) THENC
  simp_conv [PULL_EXISTS] THENC
  QUANT_CONV fun_rec_aux_unfold_conv;;

let xfun_norec_core : tactic =
  head_unfold cf_fun_def THEN
  cf_irule local_elim THEN hnf THEN
  CONV_TAC fun_reduce_conv;;

let xfun_rec_core : tactic =
  head_unfold cf_fun_rec_def THEN
  cf_irule local_elim THEN hnf THEN
  CONV_TAC fun_rec_reduce_conv;;

let xfun_core : tactic = fun (_,w as g) ->
  if is_cf_fun w then xfun_norec_core g
  else if is_cf_fun_rec w then xfun_rec_core g
  else err_tac "xfun" "goal is not a cf_fun or cf_fun_rec" g;;

let simp_spec : thm -> thm =
  CONV_RULE (cfTacticsLib_REPEATC (reduce_conv THENC PURE_ONCE_REWRITE_CONV [cf_cf_def]));;

let xfun (qname:string) : tactic =
  xpull_check_not_needed THEN
  xfun_core THEN
  cfTacticsLib_qx_gen_tac qname THEN
  DISCH_THEN (fun th -> ASSUME_TAC (simp_spec th));;

let xfun_spec (qname:string) (qspec:string) : tactic =
  (xfun_core THEN
   cfTacticsLib_qx_gen_tac qname THEN
   DISCH_THEN (fun th ->
     let curried_th,spec_th = CONJ_PAIR th in
     let spec_th = simp_spec spec_th in
     ASSUME_TAC curried_th THEN
     REVERSE_TAC (QSUFF_TAC qspec) THENL [
       ASSUME_TAC spec_th;
       cfTacticsLib_STRIP_TAC
     ]))
  ORELSE FAIL_TAC "invalid spec";;

(* ------------------------------------------------------------------------- *)
(* xapply                                                                    *)
(* ------------------------------------------------------------------------- *)

let cfTacticsLib_AND_CLAUSES_TX = cfHeapsLib_AND_CLAUSES_TX;;

let xapply_core (h:thm) (cont1:tactic) (cont2:tactic) : tactic =
  cfTacticsLib_THEN1 (cf_irule local_frame_gc THEN CONJ_TAC) xlocal THEN
  CONSEQ_CONV_TAC (fun _ -> ecc_conseq_conv (conj1_ecc (irule_ecc h))) THEN
  CONV_TAC (cfTacticsLib_DEPTH_CONV (REWR_CONV cfTacticsLib_AND_CLAUSES_TX));;

(* A CF spec theorem with a hypothesis that is not one of the goal's        *)
(* assumptions (an assumption's theorem: HOL Light's assumption theorems    *)
(* can carry other hypotheses, e.g. an induction hypothesis specialised by  *)
(* QSPECL_THEN and popped by FIRST_X_ASSUM) is used as HOL4 sees an          *)
(* assumption, ASSUME t (t |- t), so that IRULE_CANON's GEN_ALL keeps its    *)
(* free variables fixed, as in HOL4's FIRST_X_ASSUM xapp_spec; the           *)
(* justification discharges t with PROVE_HYP th.  A spec whose hypotheses   *)
(* are all assumptions of the goal (xlet_auto's, as in HOL4), closed specs   *)
(* and translator certificates (preconditions, discharged by                 *)
(* app_of_Arrow_rule as in HOL4) are used as they are                         *)
(* (xapp_spec: for a CF spec only; xapply takes CF specs)                    *)
let cfTacticsLib_as_hol4_spec (tac:thm -> tactic) (th:thm) : tactic = fun (asl,_ as g) ->
  let asms = map (concl o snd) asl in
  if forall (fun h -> exists (aconv h) asms) (hyp th) then tac th g else
  let (m,gl,j) = tac (ASSUME (concl th)) g in
  (m, gl, fun i ths -> PROVE_HYP (INSTANTIATE_ALL i th) (j i ths));;

let xapply (h:thm) : tactic =
  cfTacticsLib_as_hol4_spec (fun h ->
    (xpull_check_not_needed THEN xapply_core h ALL_TAC ALL_TAC)
    ORELSE err_tac "xapply" "Failed to apply the given theorem") h;;

(* ------------------------------------------------------------------------- *)
(* xspec and the spec registry                                               *)
(* ------------------------------------------------------------------------- *)

type spec_kind = Cf_spec | Translator_spec;;

let spec_kind_toString (k:spec_kind) =
  match k with Cf_spec -> "CF" | Translator_spec -> "translator";;

(* the conclusion of a spec: IRULE_CANON, the quantifiers and antecedent off *)
let concl_tm (tm:term) =
  let thm' = evarsConseqConvLib_IRULE_CANON (ASSUME tm) in
  let _,body = strip_forall (concl thm') in
  if is_imp body then snd (dest_imp body) else body;;

let goal_app_infos (tm:term) : hol_type * term =
  let (p, f_tm, _, _, _) = dest_app tm in
  let ffi_ty = dest_ffi_proj (type_of p) in
  (ffi_ty, f_tm);;

let is_cf_spec_for (f:term) (tm:term) =
  try snd (goal_app_infos (concl_tm tm)) = f with Failure _ -> false;;

let is_arrow_spec_for (f:term) (tm:term) =
  try let tm = snd (splitlist dest_imp tm) in
      is_Arrow (rator (rator tm)) && rand tm = f
  with Failure _ -> false;;

let spec_kind_for (f:term) (tm:term) : spec_kind option =
  if is_cf_spec_for f tm then Some Cf_spec
  else if is_arrow_spec_for f tm then Some Translator_spec
  else None;;

let is_spec_for (f:term) (tm:term) = spec_kind_for f tm <> None;;

let xspec_in_asl (f:term) (asl:term list) : (spec_kind * term) option =
  find_map (fun tm ->
      match spec_kind_for f tm with
        Some k -> Some (k, tm)
      | None -> None) asl;;

(* the registry (HOL4: the theorems of the loaded theories), by the name of *)
(* the closure constant: (theory, name, registering file, local, theorem),  *)
(* newest first                                                              *)
let cf_spec_registry =
  (Hashtbl.create 1000 : (string, (string * string * string * bool * thm) list) Hashtbl.t);;

(* the closure constants a theorem is a spec for *)
let cfTacticsLib_spec_consts (th:thm) =
  let c = try concl_tm (concl th) with Failure _ -> concl th in
  let cf = try [snd (goal_app_infos c)] with Failure _ -> [] in
  let ar = try let t = snd (splitlist dest_imp (concl th)) in
               if is_Arrow (rator (rator t)) then [rand t] else []
           with Failure _ -> [] in
  filter is_const (cf @ ar);;

(* HOL4 save_thm of a spec: cf_save_spec "Theory" "name" th registers th    *)
(* under the HOL4 theory and theorem names, for the closure constant of its *)
(* conclusion; it returns th.  A new registration replaces the one of the   *)
(* same theory, name and file only (a reloaded file), so that a test        *)
(* fixture saving under the same names elsewhere does not hide the spec     *)
(* file's own entry from the files that load it                             *)
let cfTacticsLib_save_spec (local:bool) (thy:string) (name:string) (th:thm) =
  let file = cake_context_key () in
  List.iter (fun c ->
      let k = fst (dest_const c) in
      let old = try Hashtbl.find cf_spec_registry k with Not_found -> [] in
      let old = filter (fun (t,n,f,_,_) -> not (t = thy && n = name && f = file)) old in
      Hashtbl.replace cf_spec_registry k ((thy,name,file,local,th) :: old))
    (cfTacticsLib_spec_consts th);
  th;;

let cf_save_spec (thy:string) (name:string) (th:thm) = cfTacticsLib_save_spec false thy name th;;

(* HOL4 Theorem NAME[local] of a spec: seen by HOL4's DB.matchp only within  *)
(* the theory's own script (DB.store_local: the current theory's localmap,  *)
(* allnamemap), so here only from the files of the same HOL4 theory (the   *)
(* parts of a theory: TextIOProof_p1 .. _p6 are theory TextIOProof) that    *)
(* load the registering file                                                *)
let cf_save_local_spec (thy:string) (name:string) (th:thm) = cfTacticsLib_save_spec true thy name th;;

(* the HOL4 theory of a file: its base name without a trailing _pN or        *)
(* _partN (the parts of one theory, decision D2)                             *)
let cfTacticsLib_theory_of_file (file:string) =
  let b = Filename.remove_extension (Filename.basename file) in
  let strip pre =
    match String.rindex_opt b '_' with
      Some i when String.length b > i + 1 + String.length pre &&
                  String.sub b (i + 1) (String.length pre) = pre &&
                  (let r = String.sub b (i + 1 + String.length pre)
                             (String.length b - i - 1 - String.length pre) in
                   r <> "" && String.for_all (fun c -> c >= '0' && c <= '9') r) ->
        Some (String.sub b 0 i)
    | _ -> None in
  match strip "part" with
    Some t -> t
  | None -> (match strip "p" with Some t -> t | None -> b);;

(* the registered specs visible from the current file (HOL4: the theories   *)
(* of its ancestry): the registering file is in the current file's needs    *)
(* closure (everything is visible outside a file and without cake_begin)    *)
let cfTacticsLib_visible (file:string) =
  let key = cake_context_key () in
  key = "*" || file = key || file = "*" || Hashtbl.mem (kit_closure_set key) file;;

(* the same for a translation (theory) name: its file is in the closure     *)
let cfTacticsLib_thy_visible (thy:string) =
  let key = cake_context_key () in
  key = "*" ||
  Filename.remove_extension (Filename.basename key) = thy ||
  Hashtbl.fold (fun f () acc ->
      acc || Filename.remove_extension (Filename.basename f) = thy)
    (kit_closure_set key) false;;

(* the translator's saved certificates NAME_v_thm of a value constant (HOL4: *)
(* the theorems save_thm'd by the translations, which DB.matchp finds in    *)
(* every theory of the ancestry; not the raw certificates of get_v_thms,    *)
(* which some translations rewrite before saving them): every save of       *)
(* ml_translatorLib's tr_saved_thms_thy (theory, name) whose certificate is *)
(* about the value and whose theory is visible from the current file, as   *)
(* (theory, name, theorem), by theory and name.  The table by name alone    *)
(* (tr_saved_thms) has the newest save of each name only: there a later     *)
(* translation's save of a name (SetProg's map_1_v_thm) hides an earlier    *)
(* theory's (ListProg's map_1_v_thm), where HOL4 keeps both                 *)
let cfTacticsLib_translator_specs (f:term) =
  let l = Hashtbl.fold (fun (thy,name) th acc ->
      let ln = String.length name in
      if ln > 6 && String.sub name (ln - 6) 6 = "_v_thm" &&
         (try rand (snd (splitlist dest_imp (concl th))) = f with Failure _ -> false) &&
         cfTacticsLib_thy_visible thy
      then
        let th' = DISCH_ALL th in
        if is_arrow_spec_for f (concl th') then (thy, name, th') :: acc else acc
      else acc) tr_saved_thms_thy [] in
  List.sort (fun (t1,n1,_) (t2,n2,_) -> compare (t1,n1) (t2,n2)) l;;

(* HOL4 DB.matchp P [] lists the theories in Symtab order (case-sensitive   *)
(* theory names), within a theory the theorems by lower-cased name (the     *)
(* submap keys), theorems with the same lower-cased name newest first; the  *)
(* current theory's [local] theorems are included (allnamemap).  xspec      *)
(* takes the first: here a stable sort of the candidates (registry newest   *)
(* first) by (theory, lower-cased name); case-sensitive names would         *)
(* reorder the inputLineWith specs                                          *)
let cfTacticsLib_local_visible (thy:string) =
  let key = cake_context_key () in
  key = "*" || cfTacticsLib_theory_of_file key = thy;;

let xspec_in_db (f:term) : (string * string * spec_kind * thm) option =
  let reg = try Hashtbl.find cf_spec_registry (fst (dest_const f)) with _ -> [] in
  let cands =
    mapfilter (fun (thy,name,file,local,th) ->
        if cfTacticsLib_visible file && (not local || cfTacticsLib_local_visible thy) &&
           is_spec_for f (concl th) then (thy,name,th)
        else failwith "") reg @
    cfTacticsLib_translator_specs f in
  let key (t,n,_) = (t, String.lowercase_ascii n) in
  let sorted = List.stable_sort (fun a b -> compare (key a) (key b)) cands in
  match sorted with
    (thy,name,th)::_ ->
      (match spec_kind_for f (concl th) with
         Some k -> Some (thy, name, k, th)
       | None -> failwith "xspec_in_db")
  | [] -> None;;

let cf_spec (ffi_ty:hol_type) (kind:spec_kind) (spec:thm) : thm =
  match kind with
    Cf_spec -> spec
  | Translator_spec -> app_of_Arrow_rule ffi_ty spec;;

let xspec (ffi_ty:hol_type) (f:term) (ttac:thm_tactic) : tactic = fun (asl,w as g) ->
  match xspec_in_asl f (map (concl o snd) asl) with
    Some (k, a) ->
      (Format.print_string
         ("Using a " ^ spec_kind_toString k ^ " specification from the assumptions\n");
       Format.print_flush ();
       ttac (cf_spec ffi_ty k (ASSUME a)) g)
  | None ->
      match xspec_in_db f with
        Some (thy, name, k, thm) ->
          (Format.print_string
             ("Using " ^ spec_kind_toString k ^ " specification " ^ name ^
              " from theory " ^ thy ^ "\n");
           Format.print_flush ();
           ttac (cf_spec ffi_ty k thm) g)
      | None ->
          raise (cfTacticsLib_ERR "xspec"
                   ("Could not find a specification for " ^ fst (dest_const f)));;

(* ------------------------------------------------------------------------- *)
(* xapp                                                                      *)
(* ------------------------------------------------------------------------- *)

let unfolded_app_reduce_conv : conv =
  let fail_if_F_conv msg tm =
    if tm = `F` then raise (cfTacticsLib_ERR "xapp" msg) else ALL_CONV tm in
  let fname_lookup_reduce_conv = reduce_conv THENC fail_if_F_conv "Unbound function" in
  let args_lookup_reduce_conv = reduce_conv THENC fail_if_F_conv "Unbound argument(s)" in
  STRIP_QUANT_CONV (
    FORK_CONV (
      fname_lookup_reduce_conv,
      LAND_CONV args_lookup_reduce_conv
    )
  );;

let unfold_cf_app : tactic =
  head_unfold cf_app_def THEN
  cf_irule local_elim THEN hnf THEN
  CONV_TAC unfolded_app_reduce_conv THEN
  reduce_tac;;

let xapp_prepare_goal : tactic =
  xpull_check_not_needed THEN
  (fun (_,w as g) ->
     if is_cf_app w then unfold_cf_app g
     else if is_app w then ALL_TAC g
     else err_tac "xapp" "Goal is not of the right form (must be a cf_app or app)" g);;

let app_f_tac (tmtac:hol_type * term -> tactic) : tactic = fun (_,w as g) ->
  tmtac (goal_app_infos w) g;;

let xapp_common (spec:thm option) (do_xapp:thm -> tactic) : tactic =
  xapp_prepare_goal THEN
  app_f_tac (fun (ffi_ty, f) ->
    match spec with
      Some thm ->
        (match spec_kind_for f (concl thm) with
           Some Cf_spec -> cfTacticsLib_as_hol4_spec do_xapp thm
         | Some k -> do_xapp (cf_spec ffi_ty k thm)
         | None -> failwith "Invalid specification")
    | None -> xspec ffi_ty f do_xapp);;

let xapp_xapply_no_simpl (k:thm) : tactic =
  FIRST [cf_irule k; xapply_core k ALL_TAC ALL_TAC] ORELSE
  err_tac "xapp" "Could not apply specification";;

let xapp_core (spec:thm option) : tactic = xapp_common spec xapp_xapply_no_simpl;;

let xapp : tactic = xapp_core None;;
let xapp_spec (spec:thm) : tactic = xapp_core (Some spec);;

(* ------------------------------------------------------------------------- *)
(* xret, xlit, xcon, xvar                                                    *)
(* ------------------------------------------------------------------------- *)

let xret_irule_lemma : tactic =
  FIRST [MATCH_MP_TAC xret_lemma THEN CONJ_TAC;
         MATCH_MP_TAC xret_lemma1];;

let xret_no_gc_core : tactic =
  FIRST [MATCH_MP_TAC xret_no_gc_lemma THEN CONJ_TAC];;

let xlit_core : tactic = head_unfold cf_lit_def THEN cbv;;
let xcon_core : tactic = head_unfold cf_con_def THEN reduce_tac;;
let xvar_core : tactic = head_unfold cf_var_def THEN reduce_tac;;

let xret_pre (cont1:tactic) (cont2:tactic) : tactic = fun (_,w as g) ->
  (xpull_check_not_needed THEN
   (if is_cf_lit w then xlit_core
    else if is_cf_con w then xcon_core
    else if is_cf_var w then xvar_core
    else fun _ -> failwith "xret_pre") THEN
   cont1 THEN
   cleanup_exn_side_cond) g;;

let xret : tactic = xret_pre xret_irule_lemma (TRY xpull);;
let xlit = xret;;
let xcon = xret;;
let xvar = xret;;

(* ------------------------------------------------------------------------- *)
(* xlog, xif                                                                 *)
(* ------------------------------------------------------------------------- *)

(* HOL4's case (lop, b) of .. in cf_log_def compiles to a decision tree:    *)
(* for Orelse, if b then H ==>> Q (Val v) else cf2 env H Q.  The kit's match *)
(* compiles the clauses in order, so that reduce_tac leaves                 *)
(* if ~b then cf2 env H Q else if b then H ==>> Q (Val v) else ARB: the      *)
(* cascade is put back into HOL4's form (Andalso already reduces to HOL4's)  *)
(* (e.g. in SexpProg's read_symbol_imp_spec)                                 *)
let CFT2AUX_LOG_CASCADE = prove
 (`!b (x:A) y z. (if ~b then x else if b then y else z) = (if b then y else x)`,
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `b:bool` THEN REWRITE_TAC[]);;

(* the cascade is the last conjunct under the existentials that reduce_tac   *)
(* leaves (?v b. A /\ B /\ cascade, or ?b. A /\ cascade when exp2v is known) *)
let rec cfTacticsLib_last_conj_conv (c:conv) (tm:term) =
  if is_conj tm then RAND_CONV (cfTacticsLib_last_conj_conv c) tm else c tm;;

let cfTacticsLib_log_cascade_conv : conv =
  STRIP_QUANT_CONV
    (cfTacticsLib_last_conj_conv (TRY_CONV (REWR_CONV CFT2AUX_LOG_CASCADE)));;

let xlog_base : tactic =
  xpull_check_not_needed THEN
  head_unfold cf_log_def THEN
  cf_irule local_elim THEN hnf THEN
  reduce_tac THEN
  TRY (CONV_TAC cfTacticsLib_log_cascade_conv) THEN
  cleanup_exn_side_cond THEN
  TRY (cfTacticsLib_asm_exists_tac THEN SIMP[ARITH_LIN_ss]);;

let xlog = xlog_base;;

let xif_base : tactic =
  xpull_check_not_needed THEN
  head_unfold cf_if_def THEN
  cf_irule local_elim THEN hnf THEN
  reduce_tac THEN
  TRY (cfTacticsLib_asm_exists_tac THEN
       cfTacticsLib_std_full_simp_tac [] THEN
       CONJ_TAC THEN DISCH_TAC);;

let xif = xif_base;;

(* ------------------------------------------------------------------------- *)
(* xcases, xmatch                                                            *)
(* ------------------------------------------------------------------------- *)

let rec clean_cases_conv tm =
  let cond_conv =
    HO_REWR_CONV exists_v_of_pat_norest_length THENC
    STRIP_QUANT_CONV (LAND_CONV (RHS_CONV eval)) THENC
    STRIP_QUANT_CONV (RAND_CONV (LAND_CONV (RHS_CONV eval))) THENC
    cfTacticsLib_xmatch_simp_conv [LENGTH_EQ_NUM_compute; PULL_EXISTS] THENC
    STRIP_QUANT_CONV
      (LHS_CONV eval THENC cfTacticsLib_xmatch_simp_conv [option_CLAUSES]) in
  let then_conv =
    HO_REWR_CONV forall_v_of_pat_norest_length THENC
    STRIP_QUANT_CONV (LAND_CONV (RHS_CONV eval)) THENC
    STRIP_QUANT_CONV (RAND_CONV (LAND_CONV (RHS_CONV eval))) THENC
    cfTacticsLib_xmatch_simp_conv [LENGTH_EQ_NUM_compute; PULL_EXISTS] THENC
    STRIP_QUANT_CONV
      (LAND_CONV (LHS_CONV eval) THENC
       cfTacticsLib_xmatch_simp_conv [option_CLAUSES]) in
  let else_conv =
    TRY_CONV (LAND_CONV clean_cases_conv ORELSEC
              cfTacticsLib_xmatch_simp_conv [cf_bottom_def]) in
  (RATOR_CONV (RATOR_CONV (RAND_CONV cond_conv)) THENC
   RATOR_CONV (RAND_CONV then_conv) THENC
   RAND_CONV else_conv) tm;;

let unfold_cases : tactic =
  PURE_REWRITE_TAC [cf_cases_def] THEN
  CONSEQ_HO_REWRITE_TAC ([local_elim], [], []) THEN
  CONV_TAC (LAND_CONV clean_cases_conv) THEN
  SIMP[];;

let validate_pat_conv tm =
  let conv =
    REWR_CONV validate_pat_def THENC
    RAND_CONV eval THENC
    LAND_CONV (REWR_CONV pat_typechecks_def) THENC
    eval in
  let conv' = QUANT_CONV conv THENC cfTacticsLib_xmatch_simp_conv [] in
  let th = conv' tm in
  if rhs (concl th) = `T` then th else failwith "validate_pat_conv";;

let validate_pat_all_conv : conv =
  REPEATC (
    RAND_CONV validate_pat_conv THENC PURE_REWRITE_CONV [AND_CLAUSES]
  );;

let can_pmatch_all_tm =
  rand (rand (concl (SPEC_ALL (CONJUNCT2 can_pmatch_all_def))));;

let cfTacticsLib_c1 =
  CAKE_SIMP_CONV [can_pmatch_all_EVERY; pmatch_not_type_error_EQ; same_type_def];;

let cfTacticsLib_c2 = eval THENC CAKE_SIMP_CONV [] THENC eval;;

let can_pmatch_all_conv (tm:term) =
  if not (can (term_match [] can_pmatch_all_tm) tm) then NO_CONV tm else
  let th1 = (cfTacticsLib_c1 THENC cfTacticsLib_c2) tm in
  if rhs (concl th1) = `T` then th1 else cfTacticsLib_c1 tm;;

let reduce_can_pmatch_all_tac : tactic =
  CONV_TAC (ONCE_DEPTH_CONV can_pmatch_all_conv) THEN
  PURE_REWRITE_TAC [AND_CLAUSES];;

let xcases : tactic =
  xpull_check_not_needed THEN
  unfold_cases THEN
  CONV_TAC validate_pat_all_conv THEN
  reduce_can_pmatch_all_tac;;

let xmatch_base : tactic =
  xpull_check_not_needed THEN
  head_unfold cf_match_def THEN cf_irule local_elim THEN
  reduce_tac THEN
  xcases;;

let xmatch = xmatch_base;;

(* ------------------------------------------------------------------------- *)
(* xffi, xraise, xhandle, xint_cmp, xarith, xref                             *)
(* ------------------------------------------------------------------------- *)

let xffi : tactic =
  xpull_check_not_needed THEN
  head_unfold cf_ffi_def THEN
  cf_irule local_elim THEN hnf THEN
  SIMP[ARITH_LIN_ss; app_ffi_def] THEN reduce_tac THEN
  cleanup_exn_side_cond;;

let xraise : tactic =
  xpull_check_not_needed THEN
  head_unfold cf_raise_def THEN reduce_tac THEN
  MATCH_MP_TAC xret_lemma1 THEN
  cleanup_exn_side_cond;;

let xhandle_core (cont0:tactic) (cont1:tactic) : tactic =
  xpull_check_not_needed THEN
  head_unfold cf_handle_def THEN
  cf_irule local_elim THEN hnf THEN
  cont0 THEN
  CONJ_TAC THENL [
    CONJ_TAC THENL [ALL_TAC; cleanup_exn_side_cond];
    cont1
  ];;

let cfTacticsLib_xhandle_with (ex_tac:tactic) (qtm:term) : tactic = fun g ->
  let ctx = cfTacticsLib_goal_vars g in
  let name = vname_of_post "e" qtm in
  let name' = fst (dest_var (cfTacticsLib_prim_variant ctx (mk_var (name, cfTacticsLib_v_ty)))) in
  xhandle_core
    ex_tac
    (cfTacticsLib_qx_gen_tac name' THEN
     reduce_tac THEN
     TRY xpull)
    g;;

(* HOL4 xhandle `Q`: the quotation as a string parsed in the goal's context *)
let xhandle (q:string) : tactic = fun g ->
  cfTacticsLib_xhandle_with (QEXISTS_TAC q) (kit_parse_in (kit_goal_frees g) q) g;;

let xhandle_tm (c:term) : tactic = fun g -> cfTacticsLib_xhandle_with (EXISTS_TAC c) c g;;

let xint_cmp : tactic =
  xpull_check_not_needed THEN
  head_unfold cf_int_cmp_def THEN
  reduce_tac THEN
  cf_irule local_elim THEN hnf THEN
  SIMP[ARITH_LIN_ss; app_int_cmp_def; int_cmp_def] THEN
  cleanup_exn_side_cond;;

let xarith : tactic =
  xpull_check_not_needed THEN
  head_unfold cf_arith_def THEN
  reduce_tac THEN
  cf_irule local_elim THEN hnf THEN
  SIMP[ARITH_LIN_ss; app_arith_def] THEN
  cleanup_exn_side_cond;;

let xref : tactic =
  xpull_check_not_needed THEN head_unfold cf_ref_def THEN
  cf_irule local_elim THEN hnf THEN SIMP[ARITH_LIN_ss; app_ref_def] THEN reduce_tac;;
