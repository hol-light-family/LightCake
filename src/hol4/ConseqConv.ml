(* ========================================================================= *)
(* ConseqConv: port of the part of HOL4 src/quantHeuristics/ConseqConv.sml   *)
(* (Thomas Tuerk's consequence conversions) that CakeML v3479's CF tactics   *)
(* use.  A consequence conversion maps a term t to a theorem |- t' ==> t     *)
(* (strengthening), |- t ==> t' (weakening), |- t = t' or |- t.              *)
(*                                                                           *)
(* The algorithms are HOL4's, step by step, so that the CF tactics built on  *)
(* them (characteristic/cfHeapsBaseLib.ml, ...) leave HOL4's goals: the      *)
(* result wrapper, CHANGED/QCHANGED (QCHANGED_CONSEQ_CONV turns UNCHANGED    *)
(* into a failure, which is what makes CONSEQ_CONV_TAC fail when nothing     *)
(* changes), the combination of two steps, and the depth engine of           *)
(* STEP_CONSEQ_CONV and DEPTH_CONSEQ_CONV_num: at each term the "before"     *)
(* conversions in their order, then (if allowed) the congruences, then the   *)
(* "after" conversions, the first that applies winning; with redepth the     *)
(* result is processed again, its subterms only if a conversion (not a      *)
(* congruence) fired; a cache of final results per call.                    *)
(* Differences, forced by HOL Light or by the subset:                        *)
(* - HOL4's datatype CONSEQ_CONV_direction has the constructors              *)
(*   Conseq_strengthen, Conseq_weaken, Conseq_unknown (HOL Light's lexer     *)
(*   reads an all-capital name as a value); HOL4's names                     *)
(*   CONSEQ_CONV_STRENGTHEN_direction, ... are values bound to them.  HOL4's *)
(*   exception UNCHANGED (of conversions) is Conseq_unchanged; HOL4's        *)
(*   HOL_ERR is HOL Light's Failure.                                         *)
(* - HOL4's EXT_DEPTH_CONSEQ_CONV congruences cache step_opt redepth convL  *)
(*   context is EXT_DEPTH_CONTEXT_CONSEQ_CONV ctx cache redepth convL        *)
(*   context: ctx (CONSEQ_CONV_NO_CONTEXT, _IMP_CONTEXT, _FULL_CONTEXT,      *)
(*   values of the constructors Cc_conseq_conv_no_context, ...) chooses      *)
(*   HOL4's congruence list (without the                                     *)
(*   ASM_MARKER congruence), cache true is CONSEQ_CONV_default_cache_opt (a *)
(*   fresh table per call), no step limit (HOL4 NONE), the entries of convL *)
(*   are (before, function of the context) without HOL4's step weights.     *)
(*   EXT_DEPTH_CONSEQ_CONV cache redepth convL is the context-free case     *)
(*   (entries without a context argument).                                  *)
(* - CONSEQ_TOP_REWRITE_CONV prepares the theorems as HOL4 does              *)
(*   (BODY_CONJUNCTS, LEFT_IMP_EXISTS_CONV and RIGHT_IMP_FORALL_CONV at      *)
(*   depth, SPEC_ALL, antecedent-only variables existential) and tries them  *)
(*   in their order (HOL4: the matches of a Net, then FIRST; for the CF rule *)
(*   lists at most one rule matches a term).  CONSEQ_TOP_HO_REWRITE_CONV    *)
(*   matches the implications by HOL4's HO_PART_MATCH (ported here, with     *)
(*   HOL4's names of the bound variables, e.g. hclean keeps the              *)
(*   name of an existential it pulls); CONSEQ_HO_REWRITE_CONV and _TAC       *)
(*   are HOL4's.                                                             *)
(* - HOL4 defines THEN_CONSEQ_CONV, ORELSE_CONSEQ_CONV, EVERY_CONSEQ_CONV,   *)
(*   FIRST_CONSEQ_CONV, STRENGTHEN_CONSEQ_CONV and WEAKEN_CONSEQ_CONV both   *)
(*   here and, with other semantics, in CakeML's cfTacticsBaseLib, which is  *)
(*   what the CF libraries see; in the one OCaml name space of LightCake the *)
(*   plain names are cfTacticsBaseLib's (characteristic/cfTacticsBaseLib.ml) *)
(*   and ConseqConv's own versions are CC_THEN_CONSEQ_CONV, ...,             *)
(*   CC_STRENGTHEN_CONSEQ_CONV.                                              *)
(* Not ported: ASM_MARKER, step counts, EXT_CONSEQ_REWRITE_CONV and the     *)
(* rest of the full rewriting family (CONSEQ_HO_REWRITE_CONV is ported), the *)
(* weakening preparation IMP_FORALL_CONCLUSION_CANON.                        *)
(* ========================================================================= *)

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Types                                                                     *)
(* ------------------------------------------------------------------------- *)

type conseq_conv_direction = Conseq_strengthen | Conseq_weaken | Conseq_unknown;;

let CONSEQ_CONV_STRENGTHEN_direction = Conseq_strengthen
and CONSEQ_CONV_WEAKEN_direction = Conseq_weaken
and CONSEQ_CONV_UNKNOWN_direction = Conseq_unknown;;

exception Conseq_unchanged;;

type conseq_conv = term -> thm;;
type directed_conseq_conv = conseq_conv_direction -> term -> thm;;

let cc_T_tm = `T` and cc_F_tm = `F`;;

let cc_is_unchanged (e:exn) = match e with Conseq_unchanged -> true | _ -> false;;

(* HOL4 Lib.tryfind catches every exception but Interrupt *)
let rec cc_tryfind f l =
  match l with
    [] -> failwith "cc_tryfind"
  | h::t -> (try f h with Sys.Break -> raise Sys.Break | _ -> cc_tryfind f t);;

(* ------------------------------------------------------------------------- *)
(* Generalisation and existential introduction in implications               *)
(* ------------------------------------------------------------------------- *)

(* A |- t1 ==> t2 (v not free in A) gives A |- (!v. t1) ==> (!v. t2); for   *)
(* an equation, |- (!v. t1) = (!v. t2)                                       *)
let GEN_IMP v th =
  if is_eq (concl th) then MK_FORALL v th else
  let a,_ = dest_imp (concl th) in
  let fa = mk_forall(v,a) in
  DISCH fa (GEN v (MP th (SPEC v (ASSUME fa))));;

let LIST_GEN_IMP vl th = itlist GEN_IMP vl th;;

(* A |- t1 ==> t2 (v not free in A) gives A |- (?v. t1) ==> (?v. t2); for   *)
(* an equation, |- (?v. t1) = (?v. t2)                                       *)
let EXISTS_INTRO_IMP v th =
  if is_eq (concl th) then MK_EXISTS v th else
  let a,b = dest_imp (concl th) in
  let ea = mk_exists(v,a) and eb = mk_exists(v,b) in
  DISCH ea (CHOOSE (v,ASSUME ea) (EXISTS (eb,v) (MP th (ASSUME a))));;

let LIST_EXISTS_INTRO_IMP vl th = itlist EXISTS_INTRO_IMP vl th;;

(* REFL_CONSEQ_CONV t = |- t ==> t *)
let REFL_CONSEQ_CONV t = DISCH t (ASSUME t);;

(* ------------------------------------------------------------------------- *)
(* Results, directions, changes                                              *)
(* ------------------------------------------------------------------------- *)

let rec CONSEQ_CONV_WRAPPER___CONVERT_RESULT dir th t =
  let c = concl th in
  if aconv c t then CONSEQ_CONV_WRAPPER___CONVERT_RESULT dir (EQT_INTRO th) t
  else if is_imp c then
    let t1,t2 = dest_imp c in
    if aconv t1 t2 then raise Conseq_unchanged else
    let g' = if aconv t2 t then Conseq_strengthen
             else if aconv t1 t then Conseq_weaken else raise Conseq_unchanged in
    let g'' = if dir = Conseq_unknown then g' else dir in
    if g' <> g'' then raise Conseq_unchanged else (g'',th)
  else if is_eq c then
    (dir,
     if aconv (lhs c) t && not (aconv (rhs c) t) then
       (match dir with
          Conseq_unknown -> th
        | Conseq_strengthen -> snd (EQ_IMP_RULE th)
        | Conseq_weaken -> fst (EQ_IMP_RULE th))
     else raise Conseq_unchanged)
  else raise Conseq_unchanged;;

let CONSEQ_CONV_WRAPPER (conv:directed_conseq_conv) dir t =
  if type_of t <> bool_ty then raise Conseq_unchanged else
  snd (CONSEQ_CONV_WRAPPER___CONVERT_RESULT dir (conv dir t) t);;

let CHANGED_CHECK_CONSEQ_CONV (conv:conseq_conv) t =
  let th = conv t in
  let c = concl th in
  let t1,t2 = try dest_imp c with Failure _ -> dest_eq c in
  if aconv t1 t2 then raise Conseq_unchanged else th;;

let QCHANGED_CONSEQ_CONV (conv:conseq_conv) t =
  try conv t with Conseq_unchanged -> failwith "QCHANGED_CONSEQ_CONV";;

let CHANGED_CONSEQ_CONV conv = QCHANGED_CONSEQ_CONV (CHANGED_CHECK_CONSEQ_CONV conv);;

let CONSEQ_CONV___GET_SIMPLIFIED_TERM th t =
  if aconv (concl th) t then cc_T_tm else
  let t1,t2 = try dest_imp (concl th) with Failure _ -> dest_eq (concl th) in
  if aconv t1 t then t2 else t1;;

let CONSEQ_CONV___OPT_GET_SIMPLIFIED_TERM tho dir t =
  match tho with
    None -> t
  | Some th -> if dir = Conseq_strengthen then fst (dest_imp (concl th))
               else snd (dest_imp (concl th));;

let CONSEQ_CONV___GET_DIRECTION th t =
  if aconv (concl th) t then Conseq_unknown else
  if is_eq (concl th) then Conseq_unknown else
  let t1,t2 = dest_imp (concl th) in
  if aconv t1 t && aconv t2 t then Conseq_unknown
  else if aconv t2 t then Conseq_strengthen
  else if aconv t1 t then Conseq_weaken
  else raise Conseq_unchanged;;

let cc_is_refl_imp t = try let l1,l2 = dest_imp t in aconv l1 l2 with Failure _ -> false;;
let cc_is_refl_eq t = try let l1,l2 = dest_eq t in aconv l1 l2 with Failure _ -> false;;
let cc_is_refl_imp_eq t = cc_is_refl_imp t || cc_is_refl_eq t;;

let rec THEN_CONSEQ_CONV___combine th1 th2 t =
  if cc_is_refl_imp_eq (concl th1) then th2
  else if cc_is_refl_imp_eq (concl th2) then th1
  else if aconv (concl th1) t then THEN_CONSEQ_CONV___combine (EQT_INTRO th1) th2 t
  else if is_eq (concl th1) && aconv (rhs (concl th1)) (concl th2) then
    THEN_CONSEQ_CONV___combine th1 (EQT_INTRO th2) t
  else if is_eq (concl th1) && is_eq (concl th2) then TRANS th1 th2
  else
    let d1 = CONSEQ_CONV___GET_DIRECTION th1 t in
    let t2 = CONSEQ_CONV___GET_SIMPLIFIED_TERM th1 t in
    let d2 = if d1 <> Conseq_unknown then d1 else CONSEQ_CONV___GET_DIRECTION th2 t2 in
    let th1_imp = try snd (CONSEQ_CONV_WRAPPER___CONVERT_RESULT d2 th1 t)
                  with Conseq_unchanged -> REFL_CONSEQ_CONV t in
    let th2_imp = try snd (CONSEQ_CONV_WRAPPER___CONVERT_RESULT d2 th2 t2)
                  with Conseq_unchanged -> REFL_CONSEQ_CONV t2 in
    if d2 = Conseq_strengthen then IMP_TRANS th2_imp th1_imp
    else IMP_TRANS th1_imp th2_imp;;

(* ConseqConv's own THEN, EVERY, ORELSE and FIRST (a failure or UNCHANGED   *)
(* of one conversion counts as no change); CakeML's stricter versions are  *)
(* THEN_CONSEQ_CONV, ... of characteristic/cfTacticsBaseLib.ml              *)
let CC_THEN_CONSEQ_CONV (c1:conseq_conv) (c2:conseq_conv) t =
  let th0 = try Some (c1 t) with Failure _ | Conseq_unchanged -> None in
  let t2 = match th0 with Some th -> CONSEQ_CONV___GET_SIMPLIFIED_TERM th t | None -> t in
  let th1 = try Some (c2 t2) with Failure _ | Conseq_unchanged -> None in
  match th0,th1 with
    Some a,Some b -> THEN_CONSEQ_CONV___combine a b t
  | Some a,None -> a
  | None,Some b -> b
  | None,None -> raise Conseq_unchanged;;

let rec CC_EVERY_CONSEQ_CONV l t =
  match l with
    [] -> raise Conseq_unchanged
  | c::cs -> CC_THEN_CONSEQ_CONV c (CC_EVERY_CONSEQ_CONV cs) t;;

let CC_ORELSE_CONSEQ_CONV (c1:conseq_conv) c2 t =
  try (try c1 t with Failure _ -> raise Conseq_unchanged)
  with Conseq_unchanged -> (try c2 t with Failure _ -> raise Conseq_unchanged);;

let rec CC_FIRST_CONSEQ_CONV l t =
  match l with
    [] -> raise Conseq_unchanged
  | c::cs -> CC_ORELSE_CONSEQ_CONV c (CC_FIRST_CONSEQ_CONV cs) t;;

(* ConseqConv's STRENGTHEN_CONSEQ_CONV and WEAKEN_CONSEQ_CONV (no result    *)
(* wrapper; cfTacticsBaseLib's wrap the conversion with CONV_DCC)            *)
let CC_STRENGTHEN_CONSEQ_CONV (conv:conseq_conv) dir =
  if dir = Conseq_weaken then raise Conseq_unchanged else conv;;
let CC_WEAKEN_CONSEQ_CONV (conv:conseq_conv) dir =
  if dir = Conseq_strengthen then raise Conseq_unchanged else conv;;

(* ------------------------------------------------------------------------- *)
(* Quantifiers, trivial conversions, directions                              *)
(* ------------------------------------------------------------------------- *)

let FORALL_CONSEQ_CONV (conv:conseq_conv) t =
  let v,body = dest_forall t in GEN_IMP v (conv body);;

let EXISTS_CONSEQ_CONV (conv:conseq_conv) t =
  let v,body = dest_exists t in EXISTS_INTRO_IMP v (conv body);;

let QUANT_CONSEQ_CONV conv t =
  if is_forall t then FORALL_CONSEQ_CONV conv t
  else if is_exists t then EXISTS_CONSEQ_CONV conv t
  else failwith "QUANT_CONSEQ_CONV";;

let cc_true_imp = prove(`!t. t ==> T`, REWRITE_TAC[]);;
let cc_false_imp = prove(`!t. F ==> t`, REWRITE_TAC[]);;

let TRUE_CONSEQ_CONV t = SPEC t cc_true_imp;;
let FALSE_CONSEQ_CONV t = SPEC t cc_false_imp;;

let CONSEQ_CONV_DIRECTION_NEGATE d =
  match d with
    Conseq_unknown -> Conseq_unknown
  | Conseq_strengthen -> Conseq_weaken
  | Conseq_weaken -> Conseq_strengthen;;

(* ------------------------------------------------------------------------- *)
(* Contexts (HOL4 CONSEQ_CONV_context, mk_context2, mk_context): facts       *)
(* available to the conversions at a subterm (the assumptions of the goal,   *)
(* the other conjunct, the antecedent of an implication, ...), normalised:   *)
(* conjunctions and universal quantifiers split (BODY_CONJUNCTS), negations *)
(* pushed in, ~(a = b) kept in both orientations, T dropped; a context with *)
(* F is [|- F].                                                              *)
(* ------------------------------------------------------------------------- *)

type conseq_conv_context =
  Cc_conseq_conv_no_context | Cc_conseq_conv_imp_context | Cc_conseq_conv_full_context;;

let CONSEQ_CONV_NO_CONTEXT = Cc_conseq_conv_no_context
and CONSEQ_CONV_IMP_CONTEXT = Cc_conseq_conv_imp_context
and CONSEQ_CONV_FULL_CONTEXT = Cc_conseq_conv_full_context;;

let rec cc_body_conjuncts th =
  let th = SPEC_ALL th in
  if is_conj (concl th) then cc_body_conjuncts (CONJUNCT1 th) @ cc_body_conjuncts (CONJUNCT2 th)
  else [th];;

let cc_not_T = CONJUNCT1 (CONJUNCT2 NOT_CLAUSES);;
let cc_not_not = CONJUNCT1 NOT_CLAUSES;;

let cc_NOT_EXISTS_THM2 = prove
 (`!P:A->bool. ~((?) P) <=> (!x. ~(P x))`,
  GEN_TAC THEN MP_TAC (ISPEC `P:A->bool` NOT_EXISTS_THM) THEN REWRITE_TAC[ETA_AX]);;

let rec mk_context2 (l:thm list) (thml:thm list) : thm list =
  match thml with
    [] -> l
  | th::rest ->
      let c = concl th in
      if is_neg c then
        let body = dest_neg c in
        if body = cc_T_tm then [EQ_MP cc_not_T th]
        else if body = cc_F_tm then mk_context2 l rest
        else if is_neg body then mk_context2 l (EQ_MP (SPEC (dest_neg body) cc_not_not) th :: rest)
        else if is_eq body then mk_context2 (th :: GSYM th :: l) rest
        else if is_disj body then
          let t1,t2 = dest_disj body in
          mk_context2 l (EQ_MP (CONJUNCT2 (SPECL [t1;t2] DE_MORGAN_THM)) th :: rest)
        else if is_imp body then
          let t1,t2 = dest_imp body in
          mk_context2 l (EQ_MP (SPECL [t1;t2] NOT_IMP) th :: rest)
        else if is_exists body then
          let th0 = ISPEC (rand body) cc_NOT_EXISTS_THM2 in
          let th1 = CONV_RULE (RAND_CONV (BINDER_CONV (RAND_CONV BETA_CONV))) th0 in
          mk_context2 l (EQ_MP th1 th :: rest)
        else mk_context2 (th::l) rest
      else if c = cc_F_tm then [th]
      else if c = cc_T_tm then mk_context2 l rest
      else if is_forall c || is_conj c then mk_context2 l (cc_body_conjuncts th @ rest)
      else mk_context2 (th::l) rest;;

let mk_context t = mk_context2 [] [ASSUME t];;

(* ------------------------------------------------------------------------- *)
(* The congruences of CONSEQ_CONV_CONGRUENCE___basic_list___no_context,      *)
(* CONSEQ_CONV_CONGRUENCE___basic_list (implication context) and            *)
(* CONSEQ_CONV_CONGRUENCE___basic_list___full_context, with the trivial     *)
(* simplifications HOL4 applies to the new antecedent (strengthening) or    *)
(* consequent (weakening).  sys new_context dir t processes a subterm with  *)
(* the current context and the new facts (terms) added.                     *)
(* ------------------------------------------------------------------------- *)

let cc_trivial_simp clauses (dest:term->term*term) t =
  let t1,t2 = dest t in
  if t1 = cc_T_tm || t2 = cc_T_tm || t1 = cc_F_tm || t2 = cc_F_tm || aconv t1 t2 then
    GEN_REWRITE_CONV I [clauses] t
  else failwith "cc_trivial_simp";;

let cc_trivial_neg_simp t =
  let t1 = dest_neg t in
  if t1 = cc_T_tm || t1 = cc_F_tm || is_neg t1 then
    REPEATC (GEN_REWRITE_CONV I [NOT_CLAUSES]) t
  else failwith "cc_trivial_neg_simp";;

let cc_trivial_conj_simp = cc_trivial_simp AND_CLAUSES dest_conj;;
let cc_trivial_disj_simp = cc_trivial_simp OR_CLAUSES dest_disj;;
let cc_trivial_imp_simp t =
  (cc_trivial_simp IMP_CLAUSES dest_imp THENC TRY_CONV cc_trivial_neg_simp) t;;
let cc_trivial_cond_simp t =
  let c,(t1,t2) = dest_cond t in
  if c = cc_T_tm || c = cc_F_tm || t1 = cc_T_tm || t1 = cc_F_tm || t2 = cc_T_tm ||
     t2 = cc_F_tm || aconv t1 t2
  then (GEN_REWRITE_CONV I [COND_CLAUSES; COND_ID] ORELSEC
        REWRITE_CONV[COND_EXPAND; NOT_CLAUSES; AND_CLAUSES; OR_CLAUSES]) t
  else failwith "cc_trivial_cond_simp";;

let cc_dir_conv dir = if dir = Conseq_strengthen then (RATOR_CONV o RAND_CONV) else RAND_CONV;;

let cc_simp_result dir simp th = try CONV_RULE (cc_dir_conv dir simp) th with Failure _ -> th;;

(* HOL4 conseq_conv_congruence_EXPAND_THM_OPT *)
let cc_expand tho t ass =
  let th = match tho with Some th -> th | None -> REFL_CONSEQ_CONV t in
  match ass with Some a -> DISCH a th | None -> th;;

let cc_IMP_CONG_conj_strengthen = TAUT
 `!x x' y y'. (y ==> x' ==> x) /\ (x' ==> y' ==> y) ==> (x' /\ y' ==> x /\ y)`;;
let cc_IMP_CONG_conj_weaken = TAUT
 `!x x' y y'. (y ==> x ==> x') /\ (x' ==> y ==> y') ==> (x /\ y ==> x' /\ y')`;;
let cc_IMP_CONG_disj_strengthen = TAUT
 `!x x' y y'. (~y ==> x' ==> x) /\ (~x' ==> y' ==> y) ==> (x' \/ y' ==> x \/ y)`;;
let cc_IMP_CONG_disj_weaken = TAUT
 `!x x' y y'. (~y ==> x ==> x') /\ (~x' ==> y ==> y') ==> (x \/ y ==> x' \/ y')`;;
let cc_IMP_CONG_imp_strengthen = TAUT
 `!x x' y y'. (x ==> y' ==> y) /\ (~y' ==> x ==> x') ==> ((x' ==> y') ==> (x ==> y))`;;
let cc_IMP_CONG_imp_weaken = TAUT
 `!x x' y y'. (x ==> y ==> y') /\ (~y' ==> x' ==> x) ==> ((x ==> y) ==> (x' ==> y'))`;;
let cc_IMP_CONG_simple_imp_strengthen = TAUT
 `!x x' y y'. (x ==> x') /\ (x' ==> y' ==> y) ==> ((x' ==> y') ==> (x ==> y))`;;
let cc_IMP_CONG_simple_imp_weaken = TAUT
 `!x x' y y'. (x' ==> x) /\ (x' ==> y ==> y') ==> ((x ==> y) ==> (x' ==> y'))`;;
let cc_IMP_CONG_cond_simple = prove
 (`!c x x' y y'. (x' ==> x) /\ (y' ==> y) ==>
     ((if c then x' else y') ==> (if c then x else y))`,
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `c:bool` THEN REWRITE_TAC[] THEN MESON_TAC[]);;
let cc_IMP_CONG_cond = prove
 (`!c x x' y y'. (c ==> x' ==> x) /\ (~c ==> y' ==> y) ==>
     ((if c then x' else y') ==> (if c then x else y))`,
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `c:bool` THEN REWRITE_TAC[] THEN MESON_TAC[]);;

(* the recursive call on a subterm, with new facts: None when nothing changes *)
type cc_sys = term list -> conseq_conv_direction -> term -> thm option;;

let cc_cong_conj_no_context (sys:cc_sys) dir t =
  let b1,b2 = dest_conj t in
  let th1 = sys [] dir b1 in
  let a2 = CONSEQ_CONV___OPT_GET_SIMPLIFIED_TERM th1 dir b1 in
  let abort = (a2 = cc_F_tm) in
  let th2 = if abort then None else sys [] dir b2 in
  if th1 = None && th2 = None && not abort then raise Conseq_unchanged else
  let th3 = MATCH_MP MONO_AND (CONJ (cc_expand th1 b1 None) (cc_expand th2 b2 None)) in
  cc_simp_result dir cc_trivial_conj_simp th3;;

let cc_cong_conj (sys:cc_sys) dir t =
  let b1,b2 = dest_conj t in
  let th1 = sys [b2] dir b1 in
  let a2 = CONSEQ_CONV___OPT_GET_SIMPLIFIED_TERM th1 dir b1 in
  let th2 = sys [a2] dir b2 in
  if th1 = None && th2 = None then raise Conseq_unchanged else
  let cong = if dir = Conseq_strengthen then cc_IMP_CONG_conj_strengthen
             else cc_IMP_CONG_conj_weaken in
  let th3 = MATCH_MP cong (CONJ (cc_expand th1 b1 (Some b2)) (cc_expand th2 b2 (Some a2))) in
  cc_simp_result dir cc_trivial_conj_simp th3;;

let cc_cong_disj_no_context (sys:cc_sys) dir t =
  let b1,b2 = dest_disj t in
  let th1 = sys [] dir b1 in
  let a2 = CONSEQ_CONV___OPT_GET_SIMPLIFIED_TERM th1 dir b1 in
  let abort = (a2 = cc_T_tm) in
  let th2 = if abort then None else sys [] dir b2 in
  if th1 = None && th2 = None then raise Conseq_unchanged else
  let th3 = MATCH_MP MONO_OR (CONJ (cc_expand th1 b1 None) (cc_expand th2 b2 None)) in
  cc_simp_result dir cc_trivial_disj_simp th3;;

let cc_cong_disj (sys:cc_sys) dir t =
  let b1,b2 = dest_disj t in
  let a1 = mk_neg b2 in
  let th1 = sys [a1] dir b1 in
  let a2 = mk_neg (CONSEQ_CONV___OPT_GET_SIMPLIFIED_TERM th1 dir b1) in
  let th2 = sys [a2] dir b2 in
  if th1 = None && th2 = None then raise Conseq_unchanged else
  let cong = if dir = Conseq_strengthen then cc_IMP_CONG_disj_strengthen
             else cc_IMP_CONG_disj_weaken in
  let th3 = MATCH_MP cong (CONJ (cc_expand th1 b1 (Some a1)) (cc_expand th2 b2 (Some a2))) in
  cc_simp_result dir cc_trivial_disj_simp th3;;

let cc_cong_neg (sys:cc_sys) dir t =
  let b1 = dest_neg t in
  match sys [] (CONSEQ_CONV_DIRECTION_NEGATE dir) b1 with
    None -> raise Conseq_unchanged
  | Some th1 -> cc_simp_result dir cc_trivial_neg_simp (MATCH_MP MONO_NOT th1);;

let cc_cong_imp_no_context (sys:cc_sys) dir t =
  let b1,b2 = dest_imp t in
  let th1 = sys [] dir b2 in
  let a2 = CONSEQ_CONV___OPT_GET_SIMPLIFIED_TERM th1 dir b2 in
  let abort = (a2 = cc_T_tm) in
  let th2 = if abort then None else sys [] (CONSEQ_CONV_DIRECTION_NEGATE dir) b1 in
  if th1 = None && th2 = None && not abort then raise Conseq_unchanged else
  let th3 = MATCH_MP MONO_IMP (CONJ (cc_expand th2 b1 None) (cc_expand th1 b2 None)) in
  cc_simp_result dir cc_trivial_imp_simp th3;;

(* HOL4's a2 is the negation of OPT_GET_SIMPLIFIED_TERM of the result for    *)
(* b2 (b1 when b2 is unchanged), as in ConseqConv.sml                        *)
let cc_cong_imp_full_context (sys:cc_sys) dir t =
  let b1,b2 = dest_imp t in
  let th1 = sys [b1] dir b2 in
  let a2 = mk_neg (CONSEQ_CONV___OPT_GET_SIMPLIFIED_TERM th1 dir b1) in
  let th2 = sys [a2] (CONSEQ_CONV_DIRECTION_NEGATE dir) b1 in
  if th1 = None && th2 = None then raise Conseq_unchanged else
  let cong = if dir = Conseq_strengthen then cc_IMP_CONG_imp_strengthen
             else cc_IMP_CONG_imp_weaken in
  let th3 = MATCH_MP cong (CONJ (cc_expand th1 b2 (Some b1)) (cc_expand th2 b1 (Some a2))) in
  cc_simp_result dir cc_trivial_imp_simp th3;;

let cc_cong_imp_simple_context (sys:cc_sys) dir t =
  let b1,b2 = dest_imp t in
  let ndir = CONSEQ_CONV_DIRECTION_NEGATE dir in
  let th1 = sys [] ndir b1 in
  let a2 = CONSEQ_CONV___OPT_GET_SIMPLIFIED_TERM th1 ndir b1 in
  let abort = (a2 = cc_F_tm) in
  let th2 = if abort then None else sys [a2] dir b2 in
  if th1 = None && th2 = None && not abort then raise Conseq_unchanged else
  let cong = if dir = Conseq_strengthen then cc_IMP_CONG_simple_imp_strengthen
             else cc_IMP_CONG_simple_imp_weaken in
  let th3 = MATCH_MP cong (CONJ (cc_expand th1 b1 None) (cc_expand th2 b2 (Some a2))) in
  cc_simp_result dir cc_trivial_imp_simp th3;;

(* HOL4 GEN_ASSUM: generalise v in the theorem and in its hypotheses *)
let GEN_ASSUM v th =
  let assums = filter (vfree_in v) (hyp th) in
  let th2 = List.fold_left (fun th t -> DISCH t th) th assums in
  let th3 = GEN v th2 in
  List.fold_left (fun th _ ->
      let v,bod = dest_forall (concl th) in
      let a,_ = dest_imp bod in
      let fa = mk_forall(v,a) in
      UNDISCH (DISCH fa (GEN v (MP (SPEC v th) (SPEC v (ASSUME fa)))))) th3 assums;;

(* from A |- !v. a ==> b: A |- (?v. a) ==> (?v. b) *)
let cc_mono_exists_gen th =
  let v,bod = dest_forall (concl th) in
  let a,b = dest_imp bod in
  let ea = mk_exists(v,a) and eb = mk_exists(v,b) in
  DISCH ea (CHOOSE (v,ASSUME ea) (EXISTS (eb,v) (MP (SPEC v th) (ASSUME a))));;

(* from A |- !v. a ==> b: A |- (!v. a) ==> (!v. b) *)
let cc_mono_forall_gen th =
  let v,bod = dest_forall (concl th) in
  let a,_ = dest_imp bod in
  let fa = mk_forall(v,a) in
  DISCH fa (GEN v (MP (SPEC v th) (SPEC v (ASSUME fa))));;

let cc_cong_forall (sys:cc_sys) dir t =
  let v,b1 = dest_forall t in
  match sys [] dir b1 with
    None -> raise Conseq_unchanged
  | Some th1 ->
      let th1 = if is_eq (concl th1) then
                  if dir = Conseq_strengthen then snd (EQ_IMP_RULE th1) else fst (EQ_IMP_RULE th1)
                else th1 in
      cc_simp_result dir (GEN_REWRITE_CONV I [FORALL_SIMP]) (cc_mono_forall_gen (GEN_ASSUM v th1));;

let cc_cong_exists (sys:cc_sys) dir t =
  let v,b1 = dest_exists t in
  match sys [] dir b1 with
    None -> raise Conseq_unchanged
  | Some th1 ->
      let th1 = if is_eq (concl th1) then
                  if dir = Conseq_strengthen then snd (EQ_IMP_RULE th1) else fst (EQ_IMP_RULE th1)
                else th1 in
      cc_simp_result dir (GEN_REWRITE_CONV I [EXISTS_SIMP]) (cc_mono_exists_gen (GEN_ASSUM v th1));;

let cc_cong_cond_no_context (sys:cc_sys) dir t =
  let c,(b1,b2) = dest_cond t in
  let th1 = sys [] dir b1 in
  let th2 = sys [] dir b2 in
  if th1 = None && th2 = None then raise Conseq_unchanged else
  let th3 = MATCH_MP (SPEC c cc_IMP_CONG_cond_simple)
              (CONJ (cc_expand th1 b1 None) (cc_expand th2 b2 None)) in
  cc_simp_result dir cc_trivial_cond_simp th3;;

let cc_cong_cond_context (sys:cc_sys) dir t =
  let c,(b1,b2) = dest_cond t in
  let th1 = sys [c] dir b1 in
  let th2 = sys [mk_neg c] dir b2 in
  if th1 = None && th2 = None then raise Conseq_unchanged else
  let th3 = MATCH_MP (SPEC c cc_IMP_CONG_cond)
              (CONJ (cc_expand th1 b1 (Some c)) (cc_expand th2 b2 (Some (mk_neg c)))) in
  cc_simp_result dir cc_trivial_cond_simp th3;;

(* HOL4 CONSEQ_CONV_get_context_congruences (without the ASM_MARKER one) *)
let cc_congruences ctx =
  match ctx with
    Cc_conseq_conv_no_context ->
      [cc_cong_conj_no_context; cc_cong_disj_no_context; cc_cong_neg; cc_cong_imp_no_context;
       cc_cong_forall; cc_cong_exists; cc_cong_cond_no_context]
  | Cc_conseq_conv_imp_context ->
      [cc_cong_conj_no_context; cc_cong_disj_no_context; cc_cong_neg;
       cc_cong_imp_simple_context; cc_cong_forall; cc_cong_exists; cc_cong_cond_context]
  | Cc_conseq_conv_full_context ->
      [cc_cong_conj; cc_cong_disj; cc_cong_neg; cc_cong_imp_full_context; cc_cong_forall;
       cc_cong_exists; cc_cong_cond_context];;

(* ------------------------------------------------------------------------- *)
(* The depth engine (HOL4 STEP_CONSEQ_CONV, DEPTH_CONSEQ_CONV_num,           *)
(* EXT_DEPTH_CONSEQ_CONV): EXT_DEPTH_CONTEXT_CONSEQ_CONV congruences cache  *)
(* redepth convL context, the entries of convL functions of the current     *)
(* context; HOL4's step limit is NONE, the cache CONSEQ_CONV_default_cache_ *)
(* opt (final results per term and direction, kept when they use no         *)
(* hypothesis, as in HOL4 whatever the context).  Facts added by a           *)
(* congruence are assumed (mk_context) and discharged by the congruence; a  *)
(* context with F proves the term (HOL4 false_context_sys_call).            *)
(* ------------------------------------------------------------------------- *)

let cc_var_filter_context v (ctx:thm list) =
  filter (fun th -> not (vfree_in v (concl th)) &&
                    not (exists (vfree_in v) (hyp th))) ctx;;

let EXT_DEPTH_CONTEXT_CONSEQ_CONV (congs:conseq_conv_context) (use_cache:bool) (redepth:bool)
      (convL:(bool * (thm list -> directed_conseq_conv)) list) (context0:thm list)
      : directed_conseq_conv =
  let before = filter fst convL and after = filter (not o fst) convL in
  let congl = cc_congruences congs in
  fun dir t ->
    let cache =
      if use_cache then Some ((Hashtbl.create 64 : (term,thm option) Hashtbl.t),
                              (Hashtbl.create 64 : (term,thm option) Hashtbl.t))
      else None in
    let table c d = if d = Conseq_strengthen then fst c else snd c in
    let rec step context use_congs dir t =
      let sys_for cong_v new_context dir' t' =
        if t' = cc_T_tm || t' = cc_F_tm then None else
        let ctx_old = match cong_v with Some v -> cc_var_filter_context v context
                                      | None -> context in
        try
          let ctx' = flat (map mk_context new_context) in
          if ctx' <> [] && concl (hd ctx') = cc_F_tm then
            let thm_t = if dir' = Conseq_strengthen then mk_imp(cc_T_tm,t')
                        else mk_imp(t',cc_F_tm) in
            Some (MP (SPEC thm_t cc_false_imp) (hd ctx'))
          else depth (ctx' @ ctx_old) true dir' t'
        with Conseq_unchanged | Failure _ -> None in
      let conv_entry (_,c) () = (true,CONSEQ_CONV_WRAPPER (c context) dir t) in
      let cong_entry cong () =
        let bv = if is_forall t || is_exists t then Some (fst (dest_abs (rand t))) else None in
        (false,cong (sys_for bv) dir t) in
      let fl = map conv_entry before @
               (if use_congs then map cong_entry congl else []) @
               map conv_entry after in
      try let flag,th = cc_tryfind (fun f -> f ()) fl in (flag,Some th)
      with Failure _ -> (false,None)
    and depth context use_congs dir t =
      if t = cc_T_tm || t = cc_F_tm then None else
      try
        let cached =
          match cache with
            None -> None
          | Some c -> (try Some (Hashtbl.find (table c dir) t) with Not_found -> None) in
        let congs_flag,th1 =
          match cached with
            Some r -> (true,r)
          | None -> step context use_congs dir t in
        let th2 =
          match th1 with
            Some th when redepth ->
              let t2 = CONSEQ_CONV___GET_SIMPLIFIED_TERM th t in
              (match depth context congs_flag dir t2 with
                 Some th' -> Some (THEN_CONSEQ_CONV___combine th th' t)
               | None -> th1)
          | _ -> th1 in
        (match cache with
           Some c when (match th2 with None -> true | Some th -> hyp th = []) ->
             Hashtbl.replace (table c dir) t th2
         | _ -> ());
        th2
      with Conseq_unchanged -> None in
    match depth context0 true dir t with
      Some th -> th
    | None -> raise Conseq_unchanged;;

(* the context-free version: convL entries are directed conseq convs *)
let EXT_DEPTH_CONSEQ_CONV (use_cache:bool) (redepth:bool)
                          (convL:(bool * directed_conseq_conv) list) : directed_conseq_conv =
  EXT_DEPTH_CONTEXT_CONSEQ_CONV Cc_conseq_conv_no_context use_cache redepth
    (map (fun (b,c) -> (b,fun (_:thm list) -> c)) convL) [];;

(* HOL4's DEPTH_CONSEQ_CONV (no cache, no redepth) and REDEPTH_CONSEQ_CONV  *)
(* (cache, redepth): one directed conseq conv tried before the congruences  *)
let DEPTH_CONSEQ_CONV (dcc:directed_conseq_conv) = EXT_DEPTH_CONSEQ_CONV false false [true,dcc];;
let REDEPTH_CONSEQ_CONV (dcc:directed_conseq_conv) = EXT_DEPTH_CONSEQ_CONV true true [true,dcc];;

let CONTEXT_DEPTH_CONSEQ_CONV (ctx:conseq_conv_context) (c:thm list -> directed_conseq_conv) =
  EXT_DEPTH_CONTEXT_CONSEQ_CONV ctx false false [true,c] [];;
let CONTEXT_REDEPTH_CONSEQ_CONV (ctx:conseq_conv_context) (c:thm list -> directed_conseq_conv) =
  EXT_DEPTH_CONTEXT_CONSEQ_CONV ctx true true [true,c] [];;

let DEPTH_STRENGTHEN_CONSEQ_CONV (conv:conseq_conv) =
  DEPTH_CONSEQ_CONV (fun _ -> conv) Conseq_strengthen;;
let REDEPTH_STRENGTHEN_CONSEQ_CONV (conv:conseq_conv) =
  REDEPTH_CONSEQ_CONV (fun _ -> conv) Conseq_strengthen;;

(* ------------------------------------------------------------------------- *)
(* HOL4 Drule.HO_PART_MATCH (for CONSEQ_TOP_HO_REWRITE_CONV), with HOL4's   *)
(* helpers BETA_VAR, bound_vars, munge_bvars, match_bvs and look_for_avoids  *)
(* (cc_ prefix; deep_alpha is HOL Light's, the same algorithm).  For a      *)
(* function variable J of the theorem instantiated to an abstraction        *)
(* \y. .. of the term (whose binders are bound in the term), each binder x  *)
(* of the theorem that is an argument of J is renamed y (munge_bvars:        *)
(* hclean_exists_single's !x. F (J x) Q becomes !events. .. for SEP_EXISTS  *)
(* events. ..); the bound variables of the matched part get the term's      *)
(* names (match_bvs, deep_alpha); then the instantiated applications J a1 *)
(* .. an are beta-reduced (BETA_VAR, at the positions of the theorem).      *)
(* Matching is HOL Light's term_match (HOL4: ho_match_term; the same on     *)
(* the higher-order patterns of the CF rules), instantiation INST_TYPE and *)
(* INST.  Unlike HOL4, the matched part is made identical to the term at   *)
(* the end when it is only alpha-equivalent (as HOL Light's PART_MATCH      *)
(* does).                                                                    *)
(* ------------------------------------------------------------------------- *)

let rec cc_BETA_VAR (v:term) (tm:term) : conv =
  let rec betas n =
    if n = 1 then TRY_CONV BETA_CONV
    else RATOR_CONV (betas (n - 1)) THENC TRY_CONV BETA_CONV in
  if is_abs tm then
    let bv,body = dest_abs tm in
    if aconv v bv then failwith "BETA_VAR: UNCHANGED"
    else ABS_CONV (cc_BETA_VAR v body)
  else
    let oper,args = strip_comb tm in
    if args = [] then failwith "BETA_VAR: UNCHANGED"
    else if aconv oper v then betas (length args)
    else
      let l,r = dest_comb tm in
      try let lconv = cc_BETA_VAR v l in
          (try COMB2_CONV lconv (cc_BETA_VAR v r)
           with Failure _ -> RATOR_CONV lconv)
      with Failure _ -> RAND_CONV (cc_BETA_VAR v r);;

let cc_bound_vars (t:term) =
  let rec go t acc =
    match t with
      Abs(v,b) -> go b (insert v acc)
    | Comb(l,r) -> go l (go r acc)
    | _ -> acc in
  go t [];;

(* the renaming conversions, at their positions in tm; absmap: the          *)
(* instantiation pairs (abstraction, function variable)                     *)
let cc_munge_bvars (absmap:(term * term) list) (tm:term) : conv list =
  let rec arg_conv n (c:conv) =
    if n = 0 then RAND_CONV c else RATOR_CONV (arg_conv (n - 1) c) in
  let rec zip_short l1 l2 =
    match l1,l2 with x::xs,y::ys -> (x,y)::zip_short xs ys | _ -> [] in
  let rec recurse (curposn:conv->conv) (bvarposns:(term * (conv->conv)) list)
                  ((donebvars:term list),(acc:conv list)) (t:term) =
    match t with
      Abs(bv,body) ->
        let newposnmap = (bv,curposn)::bvarposns in
        let newdone,restore =
          if mem bv donebvars then subtract donebvars [bv], (fun m -> insert bv m)
          else donebvars, (fun m -> subtract m [bv]) in
        let dbvars,actions =
          recurse (fun c -> curposn (ABS_CONV c)) newposnmap (newdone,acc) body in
        restore dbvars, actions
    | Comb(_,_) ->
        let f,args = strip_comb t in
        (* HOL4 foldri: the arguments from the last (position 0) to the first *)
        let argfold a0 =
          let rec go i rargs a =
            match rargs with
              [] -> a
            | arg::rest ->
                go (i + 1) rest (recurse (fun c -> curposn (arg_conv i c)) bvarposns a arg) in
          go 0 (rev args) a0 in
        (match (try Some (rev_assoc f absmap) with Failure _ -> None) with
           None -> argfold (donebvars,acc)
         | Some abs_t ->
             let abs_bvars = fst (strip_abs abs_t) in
             let foldthis (dbvars,actionlist) (arg,absv) =
               if mem arg dbvars then (dbvars,actionlist) else
               match (try Some (assoc arg bvarposns) with Failure _ -> None) with
                 None -> (dbvars,actionlist)
               | Some p -> (insert arg dbvars, p (ALPHA_CONV absv) :: actionlist) in
             argfold (List.fold_left foldthis (donebvars,acc) (zip_short args abs_bvars)))
    | _ -> (donebvars,acc) in
  snd (recurse I [] ([],[]) tm);;

let rec cc_match_bvs (t1:term) (t2:term) (acc:(string * string) list) =
  match t1,t2 with
    Abs(v1,b1),Abs(v2,b2) ->
      let n1 = fst (dest_var v1) and n2 = fst (dest_var v2) in
      let newacc = if n1 = n2 then acc else insert (n1,n2) acc in
      cc_match_bvs b1 b2 newacc
  | Comb(l1,r1),Comb(l2,r2) -> cc_match_bvs l1 l2 (cc_match_bvs r1 r2 acc)
  | _ -> acc;;

(* the free variables of the bodies of the binders to be renamed that      *)
(* already have the new name                                                 *)
let rec cc_look_for_avoids (bindings:(string * string) list) (thmc:term) (acc:term list) =
  match thmc with
    Abs(v,b) ->
      let thm_n = fst (dest_var v) in
      (match (try Some (rev_assoc thm_n bindings) with Failure _ -> None) with
         Some n ->
           let acc' = itlist (fun w a -> if fst (dest_var w) = n then insert w a else a)
                        (frees b) acc in
           cc_look_for_avoids bindings b acc'
       | None -> cc_look_for_avoids bindings b acc)
  | Comb(l,r) -> cc_look_for_avoids bindings l (cc_look_for_avoids bindings r acc)
  | _ -> acc;;

let HO_PART_MATCH (partfn:term->term) (th:thm) =
  let sth = SPEC_ALL th in
  let bod = concl sth in
  let pbod = partfn bod in
  let lconsts = intersect (frees pbod) (freesl (hyp th)) in
  let flex = filter (fun v -> can dest_fun_ty (type_of v)) (frees bod) in
  let possbetas = mapfilter (fun v -> (v, cc_BETA_VAR v bod)) flex in
  fun tm ->
    let _,tmin,tyin = term_match lconsts pbod tm in
    let bound_to_abs =
      if flex = [] then [] else
      let tmbvs = cc_bound_vars tm in
      filter (fun (residue,_) ->
                is_abs residue && forall (fun v -> mem v tmbvs) (fst (strip_abs residue)))
             tmin in
    let sth0 = INST_TYPE tyin sth in
    let sth0c = concl sth0 in
    let sth1,tmin' =
      match cc_match_bvs tm (partfn sth0c) [] with
        [] -> sth0,tmin
      | bvms ->
          let avoids = cc_look_for_avoids bvms sth0c [] in
          let newinst = map (fun v -> (genvar (type_of v), v)) avoids in
          let newthm = INST newinst sth0 in
          let tmin' = map (fun (residue,redex) -> (residue, vsubst newinst redex)) tmin in
          let thmc = concl newthm in
          EQ_MP (ALPHA thmc (deep_alpha bvms thmc)) newthm, tmin' in
    let sth2 =
      if bound_to_abs = [] then sth1
      else CONV_RULE (EVERY_CONV (cc_munge_bvars bound_to_abs (concl sth1))) sth1 in
    let th0 = INST tmin' sth2 in
    let th1 =
      if possbetas = [] then th0 else
      let npossbetas =
        if tyin = [] then possbetas else map (fun (v,c) -> (inst tyin v, c)) possbetas in
      CONV_RULE (EVERY_CONV (mapfilter (fun (_,redex) -> TRY_CONV (assoc redex npossbetas))
                                       tmin)) th0 in
    let tm' = partfn (concl th1) in
    if tm' = tm then th1 else
    try SUBS [ALPHA tm' tm] th1 with Failure _ -> th1;;

(* ------------------------------------------------------------------------- *)
(* CONSEQ_TOP_REWRITE_CONV (both, strengthen, weaken): for |- !xs. a ==> c, *)
(* a term matching c becomes a (strengthening) and a term matching a becomes *)
(* c (weakening); an equation rewrites; another theorem c turns c into T.   *)
(* CONSEQ_TOP_HO_REWRITE_CONV: the same with HO_PART_MATCH for the          *)
(* implications (HOL4 CONSEQ_TOP_REWRITE_CONV___ho_opt; equations and the   *)
(* other theorems are matched by PART_MATCH in both, as in HOL4).            *)
(* ------------------------------------------------------------------------- *)

let cc_prepare_general th =
  let th = CONV_RULE (REDEPTH_CONV (REWR_CONV LEFT_IMP_EXISTS_THM)) th in
  SPEC_ALL (CONV_RULE (REDEPTH_CONV (REWR_CONV RIGHT_IMP_FORALL_THM)) th);;

(* HOL4 IMP_EXISTS_PRECOND_CANON: variables free only in the antecedent     *)
(* become existential there                                                  *)
let cc_imp_exists_precond_canon th =
  let th0 = GEN_ALL th in
  let avs,bod = strip_forall (concl th0) in
  let th1 = SPECL avs th0 in
  if not (is_imp bod) then th1 else
  let a,c = dest_imp bod in
  let evs = filter (fun v -> vfree_in v a && not (vfree_in v c)) avs in
  if evs = [] then th1 else
  let th3 = itlist SIMPLE_CHOOSE evs (UNDISCH th1) in
  DISCH (hd (hyp th3)) th3;;

let cc_eqt_intro th =
  let c = concl th in
  if (is_eq c && type_of (lhs c) = bool_ty) || is_imp c then th
  else if is_neg c then EQF_INTRO th else EQT_INTRO th;;

(* HOL4 CONSEQ_REWR_CONV___with_match ho strengthen th (without the         *)
(* pattern term of HOL4's net)                                               *)
let cc_rewr_conv_ho (ho:bool) strengthen th =
  let c = concl th in
  if is_imp c then
    (if ho then HO_PART_MATCH else PART_MATCH)
      ((if strengthen then snd else fst) o dest_imp) th
  else if is_eq c then PART_MATCH lhs th
  else fun t -> EQT_INTRO (PART_MATCH I th t);;

let CONSEQ_TOP_REWRITE_CONV___ho_opt (ho:bool)
      ((both:thm list),(strengthen:thm list),(weaken:thm list)) =
  let prep thl = map (cc_eqt_intro o cc_prepare_general) (flat (map cc_body_conjuncts thl)) in
  let st = map (cc_rewr_conv_ho ho true o cc_imp_exists_precond_canon) (prep (strengthen @ both))
  and we = map (cc_rewr_conv_ho ho false) (prep (weaken @ both)) in
  fun dir t ->
    match dir with
      Conseq_strengthen -> CC_FIRST_CONSEQ_CONV st t
    | Conseq_weaken -> CC_FIRST_CONSEQ_CONV we t
    | Conseq_unknown -> CC_FIRST_CONSEQ_CONV (st @ we) t;;

let CONSEQ_TOP_REWRITE_CONV = CONSEQ_TOP_REWRITE_CONV___ho_opt false;;

let CONSEQ_TOP_HO_REWRITE_CONV = CONSEQ_TOP_REWRITE_CONV___ho_opt true;;

(* HOL4 CONSEQ_HO_REWRITE_CONV (FULL_EXT_CONSEQ_REWRITE_CONV with HOL4's    *)
(* basic congruence list, the cache, no step limit, redepth, ho): the       *)
(* rewrites of CONSEQ_TOP_HO_REWRITE_CONV after the congruences, the        *)
(* context ignored                                                           *)
let CONSEQ_HO_REWRITE_CONV ((both:thm list),(strengthen:thm list),(weaken:thm list)) =
  let rw = CONSEQ_TOP_HO_REWRITE_CONV (both, strengthen, weaken) in
  EXT_DEPTH_CONTEXT_CONSEQ_CONV Cc_conseq_conv_imp_context true true
    [false, (fun (_:thm list) -> rw)] [];;

(* ------------------------------------------------------------------------- *)
(* Rules and tactics                                                         *)
(* ------------------------------------------------------------------------- *)

let STRENGTHEN_CONSEQ_CONV_RULE (dcc:directed_conseq_conv) th =
  let a,_ = dest_imp (concl th) in
  IMP_TRANS (dcc Conseq_strengthen a) th;;

let WEAKEN_CONSEQ_CONV_RULE (dcc:directed_conseq_conv) th =
  let _,b = dest_imp (concl th) in
  IMP_TRANS th (dcc Conseq_weaken b);;

(* strengthen the goal; fails if nothing changes (HOL4: CHANGED_CONSEQ_CONV) *)
let CONSEQ_CONV_TAC (dcc:directed_conseq_conv) : tactic = fun (asl,w as g) ->
  let th = CHANGED_CONSEQ_CONV (dcc Conseq_strengthen) w in
  let th = if is_eq (concl th) then snd (EQ_IMP_RULE th) else th in
  let ant = lhand (concl th) in
  if ant = cc_T_tm then ACCEPT_TAC (MP th TRUTH) g
  else (null_meta,[asl,ant],fun i ths -> MP (INSTANTIATE_ALL i th) (hd ths));;

(* HOL4 ASM_CONSEQ_CONV_TAC: the conversion gets the assumptions as context *)
let ASM_CONSEQ_CONV_TAC (conv:thm list -> directed_conseq_conv) : tactic = fun (asl,w as g) ->
  CONSEQ_CONV_TAC (conv (mk_context2 [] (map (fun (_,th) -> ASSUME (concl th)) asl))) g;;

let DEPTH_CONSEQ_CONV_TAC dcc = CONSEQ_CONV_TAC (DEPTH_CONSEQ_CONV dcc);;
let REDEPTH_CONSEQ_CONV_TAC dcc = CONSEQ_CONV_TAC (REDEPTH_CONSEQ_CONV dcc);;
let CONSEQ_TOP_REWRITE_TAC thls = CONSEQ_CONV_TAC (CONSEQ_TOP_REWRITE_CONV thls);;
let CONSEQ_HO_REWRITE_TAC thls = CONSEQ_CONV_TAC (CONSEQ_HO_REWRITE_CONV thls);;
