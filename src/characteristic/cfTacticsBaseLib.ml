(* ========================================================================= *)
(* cfTacticsBaseLib: port of HOL4 characteristic/cfTacticsBaseLib.sml        *)
(* (CakeML v3479), the general tactics of the CF libraries: instantiate,     *)
(* progress and their variants, head normal forms, and the extensions of     *)
(* ConseqConv the CF libraries use (strict THEN_CONSEQ_CONV, the directed    *)
(* combinators, the binary congruences, MATCH_IMP_STRENGTHEN_CONSEQ_CONV).   *)
(*                                                                           *)
(* HOL4's algorithms, step by step.  Differences:                            *)
(* - instantiate is cf_instantiate (HOL Light binds instantiate); HOL4's    *)
(*   part_match_exists_tac is cfTacticsBaseLib_part_match_exists_tac.        *)
(* - THEN_CONSEQ_CONV, ORELSE_CONSEQ_CONV, EVERY_CONSEQ_CONV,                *)
(*   FIRST_CONSEQ_CONV, STRENGTHEN_CONSEQ_CONV and WEAKEN_CONSEQ_CONV are     *)
(*   CakeML's (as the CF libraries see them, shadowing HOL4 ConseqConv's,    *)
(*   which are CC_THEN_CONSEQ_CONV, ... of hol4/ConseqConv.ml): THEN fails   *)
(*   if either conversion fails (only UNCHANGED is skipped), ORELSE catches  *)
(*   failures only.  UNCHANGED is Conseq_unchanged.                          *)
(* - HOL4's simp in instantiate (boss_ss: srw_ss with ARITH_ss) is the       *)
(*   kit's SIMP with the ARITH_LIN_ss marker (the kit's linear               *)
(*   arithmetic).                                                            *)
(* Not ported yet: the parsing functions (parse_t,                          *)
(* parse_exp, parse_decl, parse_topdecs: see translator/ml_parseLib.ml),    *)
(* fetch_v, fetch_def, EVAL_PAT, eval_pat_tac, compute_pat, and the econj    *)
(* functions (dest_econj .. econj_head_irule).                               *)
(* ========================================================================= *)

needs "hol4/ConseqConv.ml";;

type_invention_error := true;;

let find_map f l =
  let rec go l = match l with [] -> None | x::xs -> (match f x with None -> go xs | r -> r) in
  go l;;

(* ------------------------------------------------------------------------- *)
(* Conv++                                                                    *)
(* ------------------------------------------------------------------------- *)

let rec NCONV n (conv:conv) =
  if n <= 0 then REFL else if n = 1 then conv else conv THENC NCONV (n - 1) conv;;

(* fails with UNCHANGED when the conversion changes nothing *)
let UNCHANGED_CONV (conv:conv) t =
  let th = conv t in
  let l,r = dest_eq (concl th) in
  if aconv l r then raise Conseq_unchanged else th;;

(* ------------------------------------------------------------------------- *)
(* instantiate: for the first conjunct of ?vs. c1 /\ .. /\ cn not tried yet, *)
(* instantiate the existentials by matching it with an assumption (in the    *)
(* order of the assumption list), then simp []; repeated while it changes    *)
(* the goal                                                                  *)
(* ------------------------------------------------------------------------- *)

(* HOL4 part_match_exists_tac selfn tm: the matched existentials first, in   *)
(* the order of the match, then exists_tac with their values.  HOL4's        *)
(* raw_match returns the existentials matched by themselves in its "fixed"   *)
(* set, and part_match_exists_tac instantiates those too (v |-> v), while    *)
(* HOL Light's term_match drops identity bindings: they are added back (an   *)
(* existential insts of the conjunct matching an assumption's free insts).   *)
(* With nothing to instantiate HOL4's tactic succeeds without a change; so   *)
(* does this one (EXISTS_INST_TAC [] is ALL_TAC).                            *)
(*                                                                          *)
(* HOL4 ignores raw_match's type part; a real type instantiation makes its  *)
(* exists_tac fail on the witnesses' types, so one fails here too, but the  *)
(* identity pairs (ty,ty) of HOL Light's type_match (a type variable of a   *)
(* polymorphic state matched to itself) are dropped first (as needed by      *)
(* cfMonad's ArrowP_PURE_to_app).                                            *)
let cfTacticsBaseLib_part_match_exists_tac (selfn:term->term) (tm:term) : tactic =
  fun (asl,w as g) ->
    let vs,b = strip_exists w in
    let c = selfn b in
    let consts = subtract (frees c) vs in
    let _,ti,tyi = term_match consts c tm in
    let tyi = filter (fun (a,b) -> a <> b) tyi in
    if tyi <> [] then failwith "part_match_exists_tac: types" else
    let theta = filter (fun (_,v) -> mem v vs) ti in
    let fixed = filter (fun v -> vfree_in v c && not (exists (fun (_,x) -> x = v) theta)) vs in
    EXISTS_INST_TAC (theta @ map (fun v -> (v,v)) fixed) g;;

let gen_try_one_instantiate_tac () : tactic =
  let tried = ref ([]:term list) in
  let to_try_next body =
    try find (fun t -> not (mem t !tried)) (conjuncts body)
    with Failure _ -> failwith "instantiate: no more conjuncts" in
  fun (asl,w as g) ->
    let try_tm = to_try_next (snd (strip_exists w)) in
    (TRY (FIRST_ASSUM (cfTacticsBaseLib_part_match_exists_tac to_try_next o concl)) THEN
     (fun g -> tried := try_tm :: !tried; ALL_TAC g)) g;;

let rec rpt_until_change (tac:tactic) : tactic = fun g ->
  let (_,gl,_) as r = tac g in
  if gl = [g] then rpt_until_change tac g else r;;

let instantiate1 : tactic = fun g ->
  let tac = gen_try_one_instantiate_tac () in
  (rpt_until_change tac THEN SIMP[ARITH_LIN_ss]) g;;

let cf_instantiate : tactic = CHANGED_TAC (REPEAT instantiate1);;

(* ------------------------------------------------------------------------- *)
(* progress: drule, then drule with each new antecedent, then the theorem    *)
(* tactic on the result                                                      *)
(* ------------------------------------------------------------------------- *)

let progress_then (thm_tac:thm_tactic) (th:thm) : tactic =
  DRULE th THEN REPEAT (DISCH_THEN DRULE) THEN DISCH_THEN thm_tac;;

let try_progress_then (thm_tac:thm_tactic) (th:thm) : tactic = fun g ->
  try (((DRULE th THEN REPEAT (DISCH_THEN DRULE)) ORELSE MP_TAC th) THEN DISCH_THEN thm_tac) g
  with Failure _ -> thm_tac th g;;

let progress (th:thm) : tactic = progress_then STRIP_ASSUME_TAC th;;

let progress_with_then (thm_tac:thm_tactic) (th':thm) (th:thm) : tactic =
  MP_TAC (MATCH_MP th th') THEN REPEAT (DISCH_THEN DRULE) THEN DISCH_THEN thm_tac;;

let progress_with (th':thm) (th:thm) : tactic = progress_with_then STRIP_ASSUME_TAC th' th;;

let sing x = [x];;

let try_finally (tac:tactic) : tactic = TRY (tac THEN NO_TAC);;

(* ------------------------------------------------------------------------- *)
(* Head normal form, head unfolding                                          *)
(* ------------------------------------------------------------------------- *)

let rec hnf_conv tm =
  let f,xs = strip_comb tm in
  if is_abs f then
    (funpow (length xs - 1) RATOR_CONV BETA_CONV THENC hnf_conv) tm
  else REFL tm;;

let hnf : tactic = TRY (CONV_TAC hnf_conv);;

let cbv : tactic = TRY (CONV_TAC (REDEPTH_CONV BETA_CONV));;

(* unfold th = |- f x1 .. xn = .. at the head of a term with more arguments *)
let rewr_head_conv (th:thm) tm =
  let _,args = strip_comb tm in
  let _,args' = strip_comb (lhs (concl (SPEC_ALL th))) in
  let extra = length args - length args' in
  if extra < 0 then failwith "rewr_head_conv" else
  funpow extra RATOR_CONV (REWR_CONV th) tm;;

(* ------------------------------------------------------------------------- *)
(* ConseqConv++ (CakeML's semantics)                                         *)
(* ------------------------------------------------------------------------- *)

let CUSTOM_THEN_CONSEQ_CONV (h1:exn->bool) (h2:exn->bool) (c1:conseq_conv) (c2:conseq_conv) t =
  let th0 = try Some (c1 t) with e -> if h1 e then None else raise e in
  let t2 = match th0 with Some th -> CONSEQ_CONV___GET_SIMPLIFIED_TERM th t | None -> t in
  let th1 = try Some (c2 t2) with e -> if h2 e then None else raise e in
  match th0,th1 with
    Some a,Some b -> THEN_CONSEQ_CONV___combine a b t
  | Some a,None -> a
  | None,Some b -> b
  | None,None -> raise Conseq_unchanged;;

let handle_none (e:exn) = false;;
let handle_UNCHANGED (e:exn) = match e with Conseq_unchanged -> true | _ -> false;;

let THEN_CONSEQ_CONV = CUSTOM_THEN_CONSEQ_CONV handle_UNCHANGED handle_UNCHANGED;;

let ORELSE_CONSEQ_CONV (c1:conseq_conv) (c2:conseq_conv) t = try c1 t with Failure _ -> c2 t;;

let rec EVERY_CONSEQ_CONV l t =
  match l with
    [] -> raise Conseq_unchanged
  | c::cs -> THEN_CONSEQ_CONV c (EVERY_CONSEQ_CONV cs) t;;

let rec FIRST_CONSEQ_CONV l t =
  match l with
    [] -> raise Conseq_unchanged
  | c::cs -> ORELSE_CONSEQ_CONV c (FIRST_CONSEQ_CONV cs) t;;

let CUSTOM_THEN_DCC then_cc (dcc1:directed_conseq_conv) (dcc2:directed_conseq_conv) dir t =
  then_cc (dcc1 dir) (dcc2 dir) t;;

let THEN_DCC dcc1 dcc2 = CUSTOM_THEN_DCC THEN_CONSEQ_CONV dcc1 dcc2;;

let ORELSE_DCC (dcc1:directed_conseq_conv) (dcc2:directed_conseq_conv) dir t =
  ORELSE_CONSEQ_CONV (dcc1 dir) (dcc2 dir) t;;

let rec EVERY_DCC l dir t =
  match l with
    [] -> raise Conseq_unchanged
  | c::cs -> THEN_DCC c (EVERY_DCC cs) dir t;;

let CONV_DCC (conv:conv) dir t =
  if type_of t <> bool_ty then raise Conseq_unchanged else
  snd (CONSEQ_CONV_WRAPPER___CONVERT_RESULT dir (conv t) t);;

let STRENGTHEN_CONSEQ_CONV (conv:conv) dir t =
  if dir = Conseq_weaken then raise Conseq_unchanged else CONV_DCC conv dir t;;

let WEAKEN_CONSEQ_CONV (conv:conv) dir t =
  if dir = Conseq_strengthen then raise Conseq_unchanged else CONV_DCC conv dir t;;

let CHANGED_DCC (dcc:directed_conseq_conv) dir = CHANGED_CONSEQ_CONV (dcc dir);;
let QCHANGED_DCC (dcc:directed_conseq_conv) dir = QCHANGED_CONSEQ_CONV (dcc dir);;

let TOP_REDEPTH_CONSEQ_CONV (dcc:directed_conseq_conv) =
  CUSTOM_THEN_DCC (CUSTOM_THEN_CONSEQ_CONV handle_none handle_UNCHANGED) dcc
    (REDEPTH_CONSEQ_CONV dcc);;

(* congruences of a binary connective from its monotonicity theorem *)
let mk_binop_conseq_conv (mono:thm) =
  let cc_l_r (cc1:conseq_conv) (cc2:conseq_conv) t =
    let l,r = rand (rator t),rand t in
    MATCH_MP mono (CONJ (cc1 l) (cc2 r)) in
  let cc_l cc = cc_l_r cc REFL_CONSEQ_CONV and cc_r cc = cc_l_r REFL_CONSEQ_CONV cc in
  let cc_list assoc_left (ccl:conseq_conv list) =
    let rec aux l =
      match l with
        [] -> (fun t -> raise Conseq_unchanged)
      | [cc] -> cc
      | cc1::cc2::ccs ->
          if assoc_left then cc_l_r (aux (cc2::ccs)) cc1 else cc_l_r cc1 (aux (cc2::ccs)) in
    if assoc_left then aux (rev ccl) else aux ccl in
  cc_l_r,cc_l,cc_r,cc_list;;

let CONJ_CONSEQ_CONV,CONJ1_CONSEQ_CONV,CONJ2_CONSEQ_CONV,CONJ_LIST_CONSEQ_CONV =
  let a,b,c,d = mk_binop_conseq_conv MONO_AND in a,b,c,d false;;

let DISJ_CONSEQ_CONV,DISJ1_CONSEQ_CONV,DISJ2_CONSEQ_CONV,DISJ_LIST_CONSEQ_CONV =
  let a,b,c,d = mk_binop_conseq_conv MONO_OR in a,b,c,d false;;

let IMP_CONSEQ_CONV,IMP_ASSUM_CONSEQ_CONV,IMP_CONCL_CONSEQ_CONV,IMP_LIST_CONSEQ_CONV =
  let a,b,c,d = mk_binop_conseq_conv MONO_IMP in a,b,c,d false;;

let rec STRIP_FORALL_CONSEQ_CONV (cc:conseq_conv) t =
  if is_forall t then FORALL_CONSEQ_CONV (STRIP_FORALL_CONSEQ_CONV cc) t else cc t;;

let rec STRIP_EXISTS_CONSEQ_CONV (cc:conseq_conv) t =
  if is_exists t then EXISTS_CONSEQ_CONV (STRIP_EXISTS_CONSEQ_CONV cc) t else cc t;;
