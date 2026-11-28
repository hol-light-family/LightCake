(* ========================================================================= *)
(* cfHeapsLib: port of HOL4 characteristic/cfHeapsLib.sml (CakeML v3479),    *)
(* conversions and tactics over heap predicates in goals F H Q (F local):   *)
(* hclean pulls the conditions and existentials of the precondition H into  *)
(* the goal (proving is_local F from the context where it can), hchange and *)
(* hchanges rewrite an entailment with a lemma H1 ==>> H1' through          *)
(* hchange_lemma, with the frame found by hcancel (and hsimpl) and hinst.    *)
(*                                                                           *)
(* HOL4's algorithms step by step: hclean runs ConseqConv's depth engine     *)
(* with the full-context congruences and the assumptions as context         *)
(* (ASM_CONSEQ_CONV_TAC); the locality side condition is proved by the       *)
(* first context fact that rewrites it to T (prove_local_conseq_conv; as in  *)
(* HOL4, the first entry GSYM local_is_local never applies, and a           *)
(* locality condition that the context does not give stays in the goal, for *)
(* xpull's xlocal).  Names are HOL4's, except F_pre_post_conv, which OCaml  *)
(* cannot bind under HOL Light's lexer (cf_F_pre_post_conv); is_local is     *)
(* cf_is_local, local is                                                     *)
(* cf_local (cfHeaps.ml).                                                    *)
(* ========================================================================= *)

needs "characteristic/cfHeapsBaseLib.ml";;
needs "characteristic/cfHeaps.ml";;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Auxiliary functions                                                       *)
(* ------------------------------------------------------------------------- *)

let dest_F_pre_post tm = (rator (rator tm),rand (rator tm),rand tm);;

let cf_F_pre_post_conv (conv_pre:conv) (conv_post:conv) =
  RAND_CONV conv_post THENC RATOR_CONV (RAND_CONV conv_pre);;

(* HOL4 ConseqConvTheory IMP_CLAUSES_TX and AND_CLAUSES_TX *)
let cfHeapsLib_IMP_CLAUSES_TX = prove (`!t. (T ==> t) <=> t`, REWRITE_TAC[]);;
let cfHeapsLib_AND_CLAUSES_TX = prove (`!t. (T /\ t) <=> t`, REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* hclean: as hpull, for terms F H Q with F local                            *)
(* ------------------------------------------------------------------------- *)

(* HOL4 STRIP_QUANT_CONV: conv on the body under the outer quantifiers *)
let rec cfHeapsLib_STRIP_QUANT_CONV (conv:conv) tm =
  if is_forall tm || is_exists tm then BINDER_CONV (cfHeapsLib_STRIP_QUANT_CONV conv) tm
  else conv tm;;

(* the context facts |- !xs. P as |- !xs. T ==> P, after GSYM local_is_local *)
let prove_local_conseq_conv (ctx:thm list) =
  let ctx = map (CONV_RULE (cfHeapsLib_STRIP_QUANT_CONV
                              (REWR_CONV (GSYM cfHeapsLib_IMP_CLAUSES_TX)))) ctx in
  let ctx = GSYM local_is_local :: ctx in
  let ctx_cc = map (fun th ->
      CHANGED_CONSEQ_CONV (CONSEQ_TOP_REWRITE_CONV ([],[th],[]) Conseq_strengthen)) ctx in
  FIRST_CONSEQ_CONV ctx_cc;;

(* HOL4's pull of SEP_EXISTS J in hclean: CONSEQ_TOP_HO_REWRITE_CONV with    *)
(* hclean_exists_single, whose HO_PART_MATCH names the binder !x after the   *)
(* abstraction (munge_bvars: base) and beta-reduces J x under it, with HOL4's *)
(* ABS_CONV, whose Term.dest_abs renames the binder when its name is that of *)
(* a free variable of the abstraction (cfHeapsBaseLib_hol4_binder): the      *)
(* rewrite and the renaming in one step here (a renaming alone would be      *)
(* alpha-equivalent: no change for the consequence conversions)               *)
let cfHeapsLib_hclean_exists_cc (base:string) : conseq_conv = fun t ->
  let th = CONSEQ_TOP_HO_REWRITE_CONV ([],[hclean_exists_single],[]) Conseq_strengthen t in
  let a = lhand (concl th) in
  let eq = RAND_CONV (cfHeapsBaseLib_hol4_rename_top_conv base) a in
  if rand (concl eq) = a then th else IMP_TRANS (snd (EQ_IMP_RULE eq)) th;;

let hclean_one_conseq_conv_core (ctx:thm list) t =
  let _,pre,_ = dest_F_pre_post t in
  let hs = list_dest dest_star pre in
  let rearrange_conv tm =
    let rest = filter (fun x -> not (aconv tm x)) hs in
    cf_F_pre_post_conv (rearrange_star_conv tm rest) REFL in
  let try_prove_local_cc t =
    try THEN_CONSEQ_CONV (CONJ1_CONSEQ_CONV (prove_local_conseq_conv ctx))
          (REWR_CONV cfHeapsLib_AND_CLAUSES_TX) t
    with Failure _ -> raise Conseq_unchanged in
  let pull tm =
    if cf_is_cond tm then
      Some (EVERY_CONSEQ_CONV
              [rearrange_conv tm;
               CONSEQ_TOP_HO_REWRITE_CONV ([],[hclean_prop; hclean_prop_single],[])
                 Conseq_strengthen;
               try_prove_local_cc])
    else if is_sep_exists tm then
      Some (EVERY_CONSEQ_CONV
              [rearrange_conv tm;
               cfHeapsLib_hclean_exists_cc
                 (try fst (dest_var (bndvar (rand tm))) with Failure _ -> "x");
               CONJ2_CONSEQ_CONV (REDEPTH_STRENGTHEN_CONSEQ_CONV (REDEPTH_CONV BETA_CONV));
               try_prove_local_cc])
    else None in
  match find_map pull hs with
    Some cc -> cc t
  | None -> raise Conseq_unchanged;;

let hclean_one_dcc_core (ctx:thm list) = STRENGTHEN_CONSEQ_CONV (hclean_one_conseq_conv_core ctx);;

let hclean_setup_conv = cf_F_pre_post_conv (TRY_CONV heap_clean_conv) REFL;;

let hclean_one_conseq_conv (ctx:thm list) =
  THEN_DCC (STRENGTHEN_CONSEQ_CONV hclean_setup_conv) (hclean_one_dcc_core ctx);;

let hclean_conseq_conv (ctx:thm list) =
  THEN_DCC (STRENGTHEN_CONSEQ_CONV hclean_setup_conv)
    (EXT_DEPTH_CONTEXT_CONSEQ_CONV Cc_conseq_conv_full_context true true
       [true,hclean_one_dcc_core] ctx);;

let hclean_one = ASM_CONSEQ_CONV_TAC hclean_one_conseq_conv;;
let hclean = ASM_CONSEQ_CONV_TAC hclean_conseq_conv;;

(* ------------------------------------------------------------------------- *)
(* hchange                                                                   *)
(* ------------------------------------------------------------------------- *)

let hchange_apply_cc (lemma_th:thm) (cont_ecc1:evars_conseq_conv) (cont_ecc2:evars_conseq_conv) =
  THEN_DCC (CONSEQ_TOP_REWRITE_CONV ([],[hchange_lemma],[]))
    (STRENGTHEN_CONSEQ_CONV
       (ecc_conseq_conv
          (then_ecc (conj_ecc (irule_ecc lemma_th) (conj_ecc cont_ecc1 cont_ecc2)) hinst_ecc)));;

let hcancel_cont_ecc = lift_conseq_conv_ecc (hcancel_conseq_conv Conseq_strengthen);;
let hsimpl_cont_ecc = lift_conseq_conv_ecc (hsimpl_conseq_conv Conseq_strengthen);;
let id_cont_ecc = lift_conseq_conv_ecc REFL_CONSEQ_CONV;;

let hchange_core_cc lemma_th cont_ecc1 cont_ecc2 dir t =
  let _ = dest_sep_imp t in
  THEN_DCC hpull_conseq_conv
    (DEPTH_CONSEQ_CONV (hchange_apply_cc lemma_th cont_ecc1 cont_ecc2)) dir t;;

let hchange_conseq_conv th = hchange_core_cc th hcancel_cont_ecc id_cont_ecc;;
let hchanges_conseq_conv th = hchange_core_cc th hcancel_cont_ecc hsimpl_cont_ecc;;

let hchange_top th = CONSEQ_CONV_TAC (hchange_conseq_conv th);;
let hchanges_top th = CONSEQ_CONV_TAC (hchanges_conseq_conv th);;
let hchange th = DEPTH_CONSEQ_CONV_TAC (hchange_conseq_conv th);;
let hchanges th = DEPTH_CONSEQ_CONV_TAC (hchanges_conseq_conv th);;
