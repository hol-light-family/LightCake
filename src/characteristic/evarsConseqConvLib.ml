(* ========================================================================= *)
(* evarsConseqConvLib: port of HOL4 characteristic/evarsConseqConvLib.sml    *)
(* (CakeML v3479): consequence conversions that instantiate "evars", the     *)
(* outermost existentials of a goal ?evars. body, within one step (by        *)
(* matching or unification); the evars left over stay existential in the    *)
(* new goal.  No HOL Light metavariables are used: as in HOL4, an evar never *)
(* lives across tactic steps.                                                *)
(*                                                                           *)
(* HOL4's algorithms step by step, with HOL4's orders of variables (they    *)
(* fix the order of the existentials of the new goals): HOL4's free_vars    *)
(* lists the free variables in reverse order of first occurrence             *)
(* (evarsConseqConvLib_free_vars), Portable.union inserts in front, but      *)
(* returns the first list as it is when the second is empty (union S [] = S; *)
(* evarsConseqConvLib_union, in HOL4 mode: item CFUNION, release 017 without *)
(* that clause), HOLset.listItems is Term.compare order,                     *)
(* variables by name and then by type (evarsConseqConvLib_sorted_vars);     *)
(* HOL Light's SIMPLE_CHOOSE is HOL4's (it chooses in the first             *)
(* hypothesis).  Differences:                                                *)
(* - all_new_evars lists each variable once, at its last occurrence.  HOL4's *)
(*   code (free_varsl of the instantiated old evars, then the new evars)     *)
(*   lists a spec variable left open by the unification twice when an old   *)
(*   evar's instantiation contains it (xapp: H1 := the spec's precondition), *)
(*   so the new goal would get a vacuous outer copy of its binder (the last  *)
(*   copy binds); HOL4's scripts show the list without the vacuous copies:   *)
(*   after xapp_spec openIn_spec, TextIOProof's openIn_STDIO_spec            *)
(*   instantiates exactly [H2; s'; fs'] by qexists_tac (HOL4's code gives    *)
(*   H2 fs' s' s' fs'), closeIn_spec needs fs' after H2.                    *)
(*                                                                           *)
(* - instantiations are HOL Light (value, variable) lists, HOL4 {redex,     *)
(*   residue} records; the record evars_instantiation has HOL4's fields.    *)
(* - unification: HOL4's Unify.simp_unify_terms (terms only) is the kit's   *)
(*   kit_unify (types and terms), made idempotent.                          *)
(* - VARIANT_CONV (quantHeuristicsTools: every bound variable renamed apart  *)
(*   from a list and from the earlier bound variables) is                   *)
(*   evarsConseqConvLib_VARIANT_CONV.                                        *)
(* - IRULE_CANON (HOL4 Drule) is evarsConseqConvLib_IRULE_CANON: HOL4's      *)
(*   normalisation and grouping of the antecedents by their                 *)
(*   antecedent-only variables, with the antecedents in HOL4's Term.compare *)
(*   order (HOLset.listItems; cfHol4TermOrder.ml compares LightCake terms   *)
(*   under HOL4's constant names).  Variables are ordered by name, then     *)
(*   by HOL4's Type.compare.                                                *)
(*                                                                           *)
(* ========================================================================= *)

needs "hol4/ConseqConv.ml";;
needs "characteristic/cfTacticsBaseLib.ml";;
needs "characteristic/cfHol4TermOrder.ml";;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* HOL4's orders of free variables                                           *)
(* ------------------------------------------------------------------------- *)

let evarsConseqConvLib_free_vars tm =
  let rec fv l acc =
    match l with
      [] -> acc
    | (bvs,t)::rest ->
        (match t with
           Var(_,_) -> fv rest (if mem t bvs || mem t acc then acc else t::acc)
         | Const(_,_) -> fv rest acc
         | Comb(f,x) -> fv ((bvs,f)::(bvs,x)::rest) acc
         | Abs(v,b) -> fv ((v::bvs,b)::rest) acc) in
  fv [[],tm] [];;

let rec evarsConseqConvLib_insert_all l s =
  match l with
    [] -> s
  | a::rst -> evarsConseqConvLib_insert_all rst (if mem a s then s else a::s);;

(* HOL4 Portable.union: union [] S = S, union S [] = S, union (a::r) S =     *)
(* union r (insert a S); release 017 (legacy mode, CFUNION off) lacked the   *)
(* second clause, so free_varsl listed the free variables of its last term   *)
(* in reverse                                                                *)
let evarsConseqConvLib_union l s =
  if s = [] && kit_hol4 "CFUNION" then l else evarsConseqConvLib_insert_all l s;;

let evarsConseqConvLib_free_varsl tml =
  itlist (fun t acc -> evarsConseqConvLib_union (evarsConseqConvLib_free_vars t) acc) tml [];;

let evarsConseqConvLib_var_compare v1 v2 = cf_hol4_var_compare v1 v2;;

let evarsConseqConvLib_sorted_vars vs =
  uniq (sort (fun a b -> evarsConseqConvLib_var_compare a b < 0) vs);;

(* ------------------------------------------------------------------------- *)
(* Types and the bookkeeping of new evars                                    *)
(* ------------------------------------------------------------------------- *)

type evars_instantiation = { instantiation : (term * term) list; new_evars : term list };;

type evars_conseq_conv = term * term list -> evars_instantiation * thm;;

let all_new_evars (old_evars:term list) (inst:evars_instantiation) =
  let old_inst = map (vsubst inst.instantiation) old_evars in
  let new_vars = evarsConseqConvLib_free_varsl old_inst @ inst.new_evars in
  let vs = filter (fun v -> mem v (inst.new_evars @ old_evars)) new_vars in
  List.fold_right (fun v acc -> if mem v acc then acc else v :: acc) vs [];;

let all_new_evars_in old_evars inst term =
  intersect (all_new_evars old_evars inst) (frees term);;

(* drop the vacuous outer existentials (HOL4 LIST_EXISTS_SIMP_CONV) *)
let cc_list_exists vs th = itlist (fun v th -> EXISTS (mk_exists(v,concl th),v) th) vs th;;

let rec cc_choose_all t th =
  if is_exists t then
    let v,inner = dest_exists t in CHOOSE (v,ASSUME t) (cc_choose_all inner th)
  else th;;

let LIST_EXISTS_SIMP_CONV t =
  let vs,body = strip_exists t in
  if vs = [] then failwith "LIST_EXISTS_SIMP_CONV" else
  let vs_free = filter (fun v -> vfree_in v body) vs in
  if length vs_free = length vs then failwith "LIST_EXISTS_SIMP_CONV" else
  let t' = list_mk_exists(vs_free,body) in
  let th1 = DISCH t (cc_choose_all t (cc_list_exists vs_free (ASSUME body))) in
  let th2 = DISCH t' (cc_choose_all t' (cc_list_exists vs (ASSUME body))) in
  IMP_ANTISYM_RULE th1 th2;;

(* ------------------------------------------------------------------------- *)
(* ecc_conseq_conv: |- (?new. t') ==> ?evars. body from the result of ecc on *)
(* the body                                                                  *)
(* ------------------------------------------------------------------------- *)

let ecc_conseq_conv (ecc:evars_conseq_conv) (t:term) : thm =
  let evars,t_body = strip_exists t in
  let inst,th = ecc (t_body,evars) in
  let sub = inst.instantiation in
  let t_body_fvs = frees t_body in
  do_list (fun (_,redex) ->
             if not (mem redex evars) && mem redex t_body_fvs then
               failwith "ecc_conseq_conv: trying to instantiate something that is not an evar")
          sub;
  let new_evars = all_new_evars evars inst in
  let t_body' = vsubst sub t_body in
  let th =
    if is_eq (concl th) then
      let l,_ = dest_eq (concl th) in
      let a,b = EQ_IMP_RULE th in
      if aconv t_body' l then b else a
    else th in
  let th0 = CONV_RULE (LAND_CONV (TRY_CONV LIST_EXISTS_SIMP_CONV))
              (LIST_EXISTS_INTRO_IMP new_evars th) in
  let th1 =
    let _,th1b = itlist (fun v (t,th) ->
                   let t' = mk_exists(v,t) in
                   (t',EXISTS (vsubst sub t',vsubst sub v) th))
                 evars (t_body,ASSUME t_body') in
    DISCH_ALL (itlist SIMPLE_CHOOSE new_evars th1b) in
  IMP_TRANS th0 th1;;

(* ------------------------------------------------------------------------- *)
(* match_mp_ecc and irule_ecc: unify the conclusion of !xs. P ==> C with the *)
(* term; the evars and the xs are instantiable                               *)
(* ------------------------------------------------------------------------- *)

(* The bound variables are renamed with HOL4's variant (Term.variant,       *)
(* cfHol4TermOrder's cf_hol4_variant: names only, constants avoided).  HOL  *)
(* Light's variant compares names and types: a bound p of a rule whose type *)
(* variables kit_fresh_tyvars renamed apart was not renamed away from the   *)
(* goal's p, became equal to it by the type unification, and               *)
(* ecc_conseq_conv's SIMPLE_CHOOSE then failed (CHOOSE) on the new evar p   *)
(* (e.g. xapp of a translator spec, whose free p                            *)
(* and a IRULE_CANON quantifies).  conjn_ecc renames new evars with it too, *)
(* as HOL4's conj1_ecc does with its variant.                               *)
let evarsConseqConvLib_VARIANT_CONV (avoid:term list) (t:term) : thm =
  let rec vc vl t =
    match t with
      Var(_,_) | Const(_,_) -> vl,None
    | Comb(t1,t2) ->
        let vl',th1 = vc vl t1 in
        let vl'',th2 = vc vl' t2 in
        if th1 = None && th2 = None then vl'',None else
        let th1 = match th1 with Some th -> th | None -> REFL t1
        and th2 = match th2 with Some th -> th | None -> REFL t2 in
        vl'',Some (MK_COMB(th1,th2))
    | Abs(v,_) ->
        let v' = cf_hol4_variant vl v in
        let thv,b =
          if v' = v then None,snd (dest_abs t) else
          let thv = ALPHA_CONV v' t in Some thv,snd (dest_abs (rand (concl thv))) in
        let vl',thb = vc (v'::vl) b in
        if thv = None && thb = None then (v'::vl'),None else
        let thv = match thv with Some th -> th | None -> REFL t
        and thb = match thb with Some th -> th | None -> REFL b in
        (v'::vl'),Some (TRANS thv (ABS v' thb)) in
  match vc (avoid @ frees t) t with
    _,Some th -> th
  | _,None -> raise Conseq_unchanged;;

let match_mp_ecc (thm:thm) ((t,evars):term * term list) =
  (* the rule's own type variables renamed apart from the goal's (kit) *)
  let thm = kit_fresh_tyvars ([],t) thm in
  let rewr_thm =
    try EQ_MP (evarsConseqConvLib_VARIANT_CONV (frees t) (concl thm)) thm
    with Conseq_unchanged -> thm in
  let rewr_thm =
    let vs,b = strip_forall (concl rewr_thm) in
    if is_imp b then rewr_thm
    else GENL vs (DISCH `T` (SPECL vs rewr_thm)) in
  let quant_vars,t0 = strip_forall (concl rewr_thm) in
  let _,rewr_concl = dest_imp t0 in
  let fixed_tys = itlist (fun v acc -> union (type_vars_in_term v) acc)
                    (frees t) (type_vars_in_term t) in
  let tyi,sub = kit_unify (evars @ quant_vars) fixed_tys rewr_concl t in
  let rewr_thm = INST_TYPE tyi rewr_thm in
  let quant_vars = map (inst tyi) quant_vars in
  let rec close s =
    let s' = map (fun (a,v) -> (vsubst s a,v)) s in
    if s' = s then s else close s' in
  let sub = close sub in
  let evars' = map (vsubst sub) (quant_vars @ evars) in
  let new_evars = filter (fun v -> mem v quant_vars)
                    (evarsConseqConvLib_sorted_vars (freesl evars')) in
  let thm' = ISPECL (map (vsubst sub) quant_vars) rewr_thm in
  let inst = filter (fun (_,v) -> mem v evars) sub in
  ({instantiation = inst; new_evars = new_evars},thm');;

(* HOL4 Drule.IRULE_CANON: !vs. cs ==> concl, the vs in concl; cs a         *)
(* conjunction of ?e1 .. en. c1 /\ .. /\ cm (see the header for the order)  *)
let evarsConseqConvLib_IRULE_CANON (th:thm) : thm =
  (* strip quantifiers and antecedents (conjunctions curried), keeping the  *)
  (* antecedents in their order                                             *)
  let rec norm th ants =
    if is_forall (concl th) then norm (SPEC_ALL th) ants else
    if is_imp (concl th) then
      let l,_ = dest_imp (concl th) in
      if is_conj l then norm (CONV_RULE (REWR_CONV (GSYM IMP_IMP)) th) ants
      else norm (UNDISCH th) (ants @ [l])
    else th,ants in
  let orighyps = hyp th in
  let th1,ants = norm (GEN_ALL th) [] in
  let gfvs = freesl (concl th1 :: orighyps) in
  (* HOL4: HOLset.listItems (hypset th1 - orighyps), in Term.compare order *)
  let newhyps = cf_hol4_sorted_terms (filter (fun h -> not (mem h orighyps)) ants) in
  let group_hyps tl =
    let rec recurse acc tl =
      match tl with
        [] -> acc
      | t::ts ->
          let tfvs = subtract (frees t) gfvs in
          let ovl,rest = partition (fun (fv,_) -> intersect fv tfvs <> []) acc in
          if ovl = [] then recurse ((tfvs,[t])::acc) ts
          else recurse (List.fold_left (fun (fa,ta) (fb,tb) -> (union fb fa, tb @ ta))
                          (tfvs,[t]) ovl :: rest) ts in
    recurse [] tl in
  let conjl ts th =
    let c = list_mk_conj ts in
    (itlist PROVE_HYP (CONJUNCTS (ASSUME c)) th,c) in
  let choosel vs t th =
    itlist (fun v (t,th) -> let ext = mk_exists(v,t) in (ext,CHOOSE (v,ASSUME ext) th))
      vs (t,th) in
  let groups = group_hyps newhyps in
  let cs,th2 =
    List.fold_left (fun (acc,th) (fvs,ts) ->
        let th1,c = conjl ts th in
        let ext,th2 = choosel (evarsConseqConvLib_sorted_vars fvs) c th1 in
        (ext::acc,th2)) ([],th1) groups in
  if cs = [] then GEN_ALL th2 else
  let th3,c = conjl cs th2 in
  GEN_ALL (DISCH c th3);;

let irule_ecc (thm:thm) = match_mp_ecc (evarsConseqConvLib_IRULE_CANON thm);;

(* ------------------------------------------------------------------------- *)
(* Combinators                                                               *)
(* ------------------------------------------------------------------------- *)

let instantiate_ecc (inst_f:term * term list -> evars_instantiation) ((term,_) as etm) =
  let inst = inst_f etm in
  (inst,REFL_CONSEQ_CONV (vsubst inst.instantiation term));;

let lift_conseq_conv_ecc (cc:conseq_conv) ((term,_):term * term list) =
  ({instantiation = []; new_evars = []},cc term);;

let term_subst_then subst1 subst2 =
  subst2 @ map (fun (residue,redex) -> (vsubst subst2 residue,redex)) subst1;;

let then_ecc (ecc1:evars_conseq_conv) (ecc2:evars_conseq_conv)
             ((term,evars):term * term list) =
  let inst1,thm1 = ecc1 (term,evars) in
  let subst1 = inst1.instantiation in
  let term1 = CONSEQ_CONV___GET_SIMPLIFIED_TERM thm1 (vsubst subst1 term) in
  let evars1 = all_new_evars evars inst1 in
  let thm1gen = GENL evars1 thm1 in
  let inst2,thm2 = ecc2 (term1,evars1) in
  let subst2 = inst2.instantiation in
  let evars2 = all_new_evars evars1 inst2 in
  let thm1_with_evars2 = SPECL (map (vsubst subst2) evars1) thm1gen in
  let subst_1_2 = term_subst_then subst1 subst2 in
  let thm_1_2 = THEN_CONSEQ_CONV___combine thm1_with_evars2 thm2 (vsubst subst_1_2 term) in
  ({instantiation = subst_1_2; new_evars = evars2},thm_1_2);;

let orelse_ecc (ecc1:evars_conseq_conv) (ecc2:evars_conseq_conv) g =
  try ecc1 g with Failure _ -> ecc2 g;;

let rec repeat_ecc (ecc:evars_conseq_conv) g =
  orelse_ecc (then_ecc ecc (repeat_ecc ecc)) (lift_conseq_conv_ecc REFL_CONSEQ_CONV) g;;

let evarsConseqConvLib_conjn_ecc first (ecc:evars_conseq_conv) ((term,evars):term * term list) =
  let tm1,tm2 = dest_conj term in
  let this,other = if first then tm1,tm2 else tm2,tm1 in
  let other_fvs = frees other in
  let ctx = union (frees tm1) (frees tm2) in
  let inst,thm = ecc (this,evars) in
  let inst_fresh,new_evars =
    List.fold_left (fun (ins,news) ev ->
        if mem ev other_fvs then
          let ev' = cf_hol4_variant ctx ev in ((ev',ev)::ins,ev'::news)
        else (ins,ev::news)) ([],[]) inst.new_evars in
  let instantiation' =
    map (fun (residue,redex) -> (vsubst inst_fresh residue,redex)) inst.instantiation in
  let thm' = INST inst_fresh thm in
  let cc = if first then CONJ1_CONSEQ_CONV else CONJ2_CONSEQ_CONV in
  let full_thm = cc (fun _ -> thm') (vsubst instantiation' term) in
  ({instantiation = instantiation'; new_evars = new_evars},full_thm);;

let conj1_ecc ecc = evarsConseqConvLib_conjn_ecc true ecc;;
let conj2_ecc ecc = evarsConseqConvLib_conjn_ecc false ecc;;
let conj_ecc ecc1 ecc2 = then_ecc (conj1_ecc ecc1) (conj2_ecc ecc2);;
