(* ========================================================================= *)
(* CakeML kit: HOL4-style tactics (not a translator: the same proof ideas,   *)
(* written by hand, with tactics that behave like HOL4's).                   *)
(*                                                                           *)
(*   CASES_ON tm      Cases_on: split on tm by its type's cases theorem; a   *)
(*                    compound tm keeps its equation as an assumption.       *)
(*   TOP_CASE_TAC     split the outermost case/if in the goal conclusion.    *)
(*   CASE_TAC         split the innermost case/if in the goal conclusion.    *)
(*   EVERY_CASE_TAC   split every case/if in the goal and assumptions.       *)
(*   DRULE th         drule: MP_TAC th with its first antecedent matched     *)
(*                    against an assumption (conjunctions curried first).    *)
(*   DXRULE th        dxrule: the same, removing the assumption used.        *)
(*   DRULE_ALL th     drule_all: every antecedent matched.                   *)
(*   IRULE th         irule: backward chaining; the antecedents as one       *)
(*                    goal (a conjunction, their own variables existential). *)
(*   IMP_RES_TAC th   imp_res_tac: resolve th with all assumptions.          *)
(*   RES_TAC          res_tac: resolve implicational assumptions with the    *)
(*                    others.                                                *)
(*   PAIRARG_TAC      pairarg_tac: split a pair_CASE e f with e not a pair.  *)
(*   INDUCT_ON x      Induct_on: structural induction on the variable x.     *)
(*   ASM_EXISTS_TAC   asm_exists_tac: witnesses matched with assumptions.    *)
(*   IRULE_AT pos th  irule_at: th applied to a conjunct of an existential.  *)
(*   SUFF_TAC t       suff_tac; QEXISTS_TAC "t", QSUFF_TAC "t" (qexists_tac, *)
(*                    qsuff_tac) parse t in the goal context.                *)
(*   QPAT_X_ASSUM "pat" ttac, QPAT_ASSUM  qpat_x_assum, qpat_assum;          *)
(*   QSPEC_THEN "t" ttac th, QSPECL_THEN  qspec_then, qspecl_then.          *)
(*   QCASES_ON "t"    Cases_on with t parsed in the goal context.            *)
(*   LAST_ASSUM, LAST_X_ASSUM  last_assum, last_x_assum (oldest first).      *)
(*   RENAME1 "pat"    rename1; RENAME_TAC ["pat"; ...] rename;               *)
(*                    MATCH_ASMSUB_RENAME_TAC, MATCH_GOALSUB_RENAME_TAC.     *)
(*                                                                           *)
(* The tactics of the forward reasoning, existential goals, assumption       *)
(* patterns, renaming and abbreviation families follow HOL4's code (cited    *)
(* with each).  While !kit_legacy_mode (simp.ml) is true, e.g. inside        *)
(* cake_with_legacy_kit f, those whose behaviour changed after release 015   *)
(* (DRULE, DXRULE, DRULE_THEN, DRULE_ALL, DRULE_AT, IMP_RES_TAC, RES_TAC,    *)
(* HOL4_IMP_RES_THEN, ASM_EXISTS_TAC, IRULE_AT, QPAT_X_ASSUM, QPAT_ASSUM,    *)
(* RENAME1, RENAME_TAC, MATCH_ASMSUB_RENAME_TAC, MATCH_GOALSUB_RENAME_TAC,   *)
(* MATCH_GOALSUB_ABBREV_TAC, MATCH_ASMSUB_ABBREV_TAC) behave exactly as in   *)
(* release 015; the mode is read when a tactic is applied.                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The rewrites used after a case split (HOL4's case_rws + bool_ss): case    *)
(* equations, distinctness, injectivity, with a cached net.                  *)
(* ------------------------------------------------------------------------- *)

let cake_case_net = ref (basic_net());;

(* the case infos and the basic net the net was made from *)
let cake_case_net_infos = ref (!the_case_infos);;
let cake_case_net_basic = ref (basic_net());;

let cake_rebuild_case_net () =
  cake_case_net :=
    itlist (net_of_thm true)
           (itlist (mk_rewrites false) (all_case_rewrites()) [])
           (basic_net());
  cake_case_net_infos := !the_case_infos;
  cake_case_net_basic := basic_net();;

cake_rebuild_case_net();;

(* after new datatypes only their theorems are added (a rebuild of the net  *)
(* takes half a minute in a session with all the semantics); everything is *)
(* rebuilt if a case info was replaced or the basic rewrites changed       *)
let cake_update_case_net () =
  let old = !cake_case_net_infos and cur = !the_case_infos in
  let known e l = exists (fun e' -> e' == e) l in
  if exists (fun e -> not (known e cur)) old ||
     not (basic_net() == !cake_case_net_basic)
  then cake_rebuild_case_net() else
  let news = filter (fun e -> not (known e old)) cur in
  let thms = itlist (fun (_,ci) l -> ci.ci_def :: ci.ci_distinct @
                                     ci.ci_inject @ l) news [] in
  cake_case_net := itlist (net_of_thm true)
                          (itlist (mk_rewrites false) thms [])
                          (!cake_case_net);
  cake_case_net_infos := cur;;

let cake_type s =
  let res = cake_type s in
  cake_update_case_net(); res;;

let CAKE_REWRITE_CONV thl =
  GENERAL_REWRITE_CONV true TOP_DEPTH_CONV (!cake_case_net) thl;;

let CAKE_REWRITE_TAC thl = CONV_TAC (CAKE_REWRITE_CONV thl);;

let CAKE_REWRITE_RULE thl = CONV_RULE (CAKE_REWRITE_CONV thl);;

(* ------------------------------------------------------------------------- *)
(* Cases_on.                                                                 *)
(* ------------------------------------------------------------------------- *)

(* cases theorems for types that are not datatypes (e.g. llist, path):      *)
(* cake_register_cases "llist" LLIST_CASES  with a theorem                  *)
(* !x. x = C1 \/ (?a b. x = C2 a b) \/ ...  makes CASES_ON work on them      *)

let cake_extra_cases = ref ([] : (string * thm) list);;

let cake_register_cases tyname th =
  cake_extra_cases := (tyname,th) ::
                      filter (fun (n,_) -> n <> tyname) (!cake_extra_cases);;

let nchotomy_of_type ty =
  let n = fst(dest_type ty) in
  try assoc n (!cake_extra_cases) with Failure _ ->
  try (case_info_of_tyname n).ci_nchotomy
  with Failure _ ->
    let th = cases n in
    find (fun c -> fst(dest_type(type_of(fst(dest_forall(concl c))))) = n)
         (CONJUNCTS th);;

(* HOL4's names for the new variables of a case split, in the files that     *)
(* call cake_hol4_case_names () at their start (or everywhere, with          *)
(* kit_hol4_case_names := true): h t for a list (HOL4's list_CASES), x for   *)
(* an option, n for a number, q r for a pair, x and y for a sum, and for     *)
(* the other datatypes of define_type (cake_type, cake_record) the names     *)
(* HOL4's Datatype gives (legacyInduction app_letter): the first letter of   *)
(* the argument's type (a type variable A gives a, a list l, a char list     *)
(* s, num n, a word c as in HOL4), numbered n0, n1, .. after the first       *)
(* when one case has several arguments with the same letter.  Cases          *)
(* theorems registered with cake_register_cases or cake_register_case_type   *)
(* keep their own names.  The default are define_type's names a0, a1, ..     *)
(* (existing proofs refer to them).  Used by CASES_ON and so by QCASES_ON,   *)
(* TOP_CASE_TAC, TOP_CASE_NOPAIR_TAC, CASE_TAC, FULL_CASE_TAC and            *)
(* EVERY_CASE_TAC; not in legacy mode, and not by the definition machinery.  *)
(* (PAIRARG_TAC takes its names from the lambda of the pair_CASE, as HOL4's  *)
(* pairarg_tac does.)                                                        *)
let kit_hol4_case_names = ref false;;

let kit_hol4_case_names_files = ref ([] : string list);;

let cake_hol4_case_names () =
  match !cake_loading with
    f::_ -> kit_hol4_case_names_files := f :: !kit_hol4_case_names_files
  | [] -> (match !cake_context with
             Some f -> kit_hol4_case_names_files := f :: !kit_hol4_case_names_files
           | None -> kit_hol4_case_names := true);;

let kit_hol4_case_names_on () =
  kit_hol4_mode () &&
  (!kit_hol4_case_names ||
   (!kit_hol4_case_names_files <> [] &&
    (match !cake_loading with
       f::_ -> mem f !kit_hol4_case_names_files
     | [] -> (match !cake_context with
                Some f -> mem f !kit_hol4_case_names_files
              | None -> false))));;

(* the names of HOL4's cases theorems of its library types, per disjunct     *)
let kit_hol4_library_case_names =
  ["list",[["h";"t"]]; "option",[["x"]]; "num",[["n"]];
   "prod",[["q";"r"]]; "sum",[["x"];["y"]]];;

(* HOL4's app_letter of a type, for HOL Light's names of the types           *)
let kit_app_letter (ty:hol_type) : string =
  let letter s =
    if String.length s > 0 &&
       (('a' <= s.[0] && s.[0] <= 'z') || ('A' <= s.[0] && s.[0] <= 'Z'))
    then String.sub s 0 1 else "a" in
  if is_vartype ty then
    let s = dest_vartype ty in
    let s = if String.length s > 1 && s.[0] = '\'' then String.sub s 1 (String.length s - 1)
            else s in
    String.lowercase_ascii (letter s)
  else
    let op,args = dest_type ty in
    if op = "list" then
      (match args with
         [a] when (try fst (dest_type a) = "char" with Failure _ -> false) -> "s"
       | _ -> "l")
    else if op = "word" then "c"
    else if op = "1" then "o"
    else letter op;;

(* the existentials of each disjunct of a cases theorem !x. d1 \/ .. \/ dn   *)
(* renamed: by a list of names per disjunct (Some), or by app_letter         *)
let kit_rename_nchotomy (names:string list list option) (th:thm) : thm =
  let x,body = dest_forall (concl th) in
  let ds = disjuncts body in
  let by_letter vs =
    rev (itlist (fun v acc ->
                   let n = kit_app_letter (type_of v) in
                   let rec vary k = let f = n ^ string_of_int k in
                                    if mem f acc then vary (k+1) else f in
                   (if mem n acc then vary 0 else n) :: acc) (rev vs) []) in
  (* the new names of each disjunct (None: unchanged)                        *)
  let nms =
    match names with
      Some nss ->
        let rec go ds nss =
          match ds with
            [] -> []
          | d::rest ->
              if fst (strip_exists d) = [] then None :: go rest nss else
              (match nss with
                 ns::nss' -> Some ns :: go rest nss'
               | [] -> None :: go rest []) in
        go ds nss
    | None -> map (fun d -> let vs = fst (strip_exists d) in
                            if vs = [] then None else Some (by_letter vs)) ds in
  (* the variable of the cases theorem renamed apart from the new names first *)
  (* (it is instantiated by CASES_ON; a new name equal to it would capture it, *)
  (* or with another type be confusing)                                      *)
  let news = itlist (fun on acc -> match on with Some ns -> union ns acc | None -> acc) nms [] in
  let rec fresh n = if mem n news then fresh (n ^ "'") else n in
  let x' = if mem (name_of x) news then mk_var(fresh (name_of x),type_of x) else x in
  let ds = if x' = x then ds else map (vsubst [x',x]) ds in
  let rename d on =
    match on with
      None -> d
    | Some ns ->
        let vs,b = strip_exists d in
        if length ns <> length vs then d else
        let vs' = map2 (fun v s -> mk_var(s,type_of v)) vs ns in
        list_mk_exists(vs',vsubst (zip vs' vs) b) in
  let tm' = mk_forall(x',list_mk_disj (map2 rename ds nms)) in
  EQ_MP (ALPHA (concl th) tm') th;;

(* the cases theorem of a type for CASES_ON: with HOL4's names when they     *)
(* are on (above), else nchotomy_of_type's                                   *)
let kit_case_nchotomy (ty:hol_type) : thm =
  let th = nchotomy_of_type ty in
  if not (kit_hol4_case_names_on ()) then th else
  let n = fst (dest_type ty) in
  try kit_rename_nchotomy (Some (assoc n kit_hol4_library_case_names)) th
  with Failure _ ->
  if can (assoc n) (!cake_extra_cases) ||
     not (can (assoc n) (!inductive_type_store)) then th
  else try kit_rename_nchotomy None th with Failure _ -> th;;

(* every free variable of a goal: conclusion, assumptions and their hypotheses *)

let kit_goal_frees ((asl,w):goal) =
  itlist (fun (_,th) acc -> union (freesl (concl th :: hyp th)) acc) asl (frees w);;

(* HOL4's FREEUP: the leading universal quantifiers stripped (the variables  *)
(* renamed apart from the goal's), those of tofree left free, the others     *)
(* quantified again in their order; and m with the freed variables renamed   *)
let kit_freeup (tofree:term list) (m:term) ((asl,w) as g:goal) : tactic * term =
  if tofree = [] then ALL_TAC,m else
  let vs,_ = strip_forall w in
  let rec away av l =
    match l with
      [] -> []
    | v::r -> let v' = kit_primed_var av v in (v,v') :: away (v'::av) r in
  let vmap = away (kit_goal_frees g) vs in
  let theta = filter (fun (v,_) -> mem v tofree) vmap in
  let rebind = map snd (filter (fun (v,_) -> not (mem v tofree)) vmap) in
  (MAP_EVERY X_GEN_TAC (map snd vmap) THEN MAP_EVERY (fun v -> SPEC_TAC(v,v)) (rev rebind)),
  vsubst (map (fun (v,v') -> v',v) theta) m;;

(* HOL4 mode (item FREEUP): a variable that is free neither in the goal nor  *)
(* in an assumption but bound by the goal's leading universal quantifiers   *)
(* is freed first (HOL4's Cases_on: find_subterm's Bound case and FREEUP),  *)
(* then split; release 017's CASES_ON split a new free variable of that     *)
(* name (two copies of the goal)                                             *)
let kit_freeup_case (tm:term) ((asl,w):goal) : bool =
  is_var tm && kit_hol4 "FREEUP" && mem tm (fst (strip_forall w)) &&
  not (vfree_in tm w) && not (exists (fun (_,th) -> vfree_in tm (concl th)) asl);;

let rec CASES_ON (tm:term) : tactic =
  fun (asl,w as gl) ->
    if kit_freeup_case tm gl then
      (kit_hol4_touch "FREEUP";
       let tac,tm' = kit_freeup [tm] tm gl in (tac THEN CASES_ON tm') gl) else
    let ty = type_of tm in
    if ty = bool_ty then
      (if is_var tm then BOOL_CASES_TAC tm gl
       else (ASM_CASES_TAC tm THEN
             (* rewrite the goal AND the other assumptions with the new fact, *)
             (* or a conditional in an assumption is split again and again   *)
             FIRST_ASSUM(fun cth ->
               RULE_ASSUM_TAC(fun th -> if th == cth then th
                                        else REWRITE_RULE[cth] th) THEN
               REWRITE_TAC[cth])) gl)
    else
      let nch = ISPEC tm (kit_case_nchotomy ty) in
      if is_var tm then
        (MP_TAC nch THEN
         DISCH_THEN(REPEAT_TCL STRIP_THM_THEN
           (fun th -> CAKE_SUBST_ALL_TAC th ORELSE ASSUME_TAC th))) gl
      else
        (MP_TAC nch THEN
         DISCH_THEN(REPEAT_TCL STRIP_THM_THEN
           (fun th -> (CAKE_SUBST_ALL_TAC th THEN ASSUME_TAC th)
                      ORELSE ASSUME_TAC th))) gl;;

(* ------------------------------------------------------------------------- *)
(* Finding case expressions.                                                 *)
(* ------------------------------------------------------------------------- *)

(* the scrutinee of a case application or conditional *)

let scrutinee_of tm =
  if is_cond tm then lhand(rator tm)
  else let _,x,_ = dest_case_app tm in x;;

(* innermost-first search, as HOL4's case_find_subterm *)

let case_find_subterm p =
  let f = find_term p in
  let rec g t =
    if is_comb t then
      (try g (f (rator t)) with Failure _ ->
         try g (f (rand t)) with Failure _ -> t)
    else if is_abs t then
      (try g (f (body t)) with Failure _ -> t)
    else t in
  fun t -> g (f t);;

let scrutinized_and_free_in whole t =
  if (is_cond t || is_case_app t) then
    let x = scrutinee_of t in
    if free_in x whole && not (x = cake_true_tm) && not (x = cake_false_tm)
    then x else failwith "scrutinized_and_free_in"
  else failwith "scrutinized_and_free_in";;

(* can (scrutinized_and_free_in whole), without an exception per subterm *)
let is_scrutinized_and_free_in whole t =
  (is_cond t || is_case_app t) &&
  (let x = if is_cond t then lhand(rator t) else hd(snd(strip_comb t)) in
   free_in x whole && not (x = cake_true_tm) && not (x = cake_false_tm));;

let first_case_scrutinee whole tm =
  let t = find_term (is_scrutinized_and_free_in whole) tm in
  scrutinized_and_free_in whole t;;

let inner_case_scrutinee whole tm =
  let t = case_find_subterm (is_scrutinized_and_free_in whole) tm in
  scrutinized_and_free_in whole t;;

(* after a split: drop reflexive assumptions, rewrite with the new ones and *)
(* the case rewrites                                                         *)

(* (functions of the goal, so that the case net is read when they run, not  *)
(* when the kit is loaded)                                                   *)

(* HOL4 mode (item CTIDY): HOL4's case tactics end with use_new_assum and    *)
(* SIMP_CONV (bool_ss ++ the case rewrites) [] on the goal (BasicProvers.sml *)
(* case_conv_of): after the reflexive assumptions are dropped and            *)
(* ASM_REWRITE_TAC[], the goal's trivial lets are reduced (HOL4's            *)
(* TRIV_LET_CONV) and the goal is simplified with the kit's bool_ss and the  *)
(* case equations, distinctness and injectivity theorems of every datatype  *)
(* (kit_case_ss: so ?y. y = t /\ P y becomes P t); release 017's             *)
(* CASE_TIDY_TAC rewrote with the case net only (CAKE_REWRITE_TAC[])         *)

(* HOL4's Literal.is_literal: numerals, character and string literals, and   *)
(* the integer and word literals (&n, -- &n, word n)                         *)
let kit_hol4_is_literal (t:term) : bool =
  is_numeral t || can dest_char t || can dest_string t || is_intconst t ||
  (match t with Comb(Const("word",_),n) -> is_numeral n | _ -> false);;

(* HOL4's TRIV_LET_CONV: let x = a in t is t[a/x] when a is a variable, a    *)
(* constant or a literal                                                     *)
let kit_hol4_triv_let_conv : conv = fun tm ->
  match tm with
    Comb(Comb(Const("LET",_),Abs(_,_)),a)
      when is_var a || is_const a || kit_hol4_is_literal a ->
      (REWR_CONV LET_DEF THENC BETA_CONV THENC TRY_CONV (REWR_CONV LET_END_DEF)) tm
  | _ -> failwith "kit_hol4_triv_let_conv";;

(* HOL4's case_ss: bool_ss with the case equation, distinctness and          *)
(* injectivity theorems of every case type, built once and kept; the         *)
(* theorems of the types registered later are added when it is next used    *)
let kit_case_ss : unit -> simpset =
  let memo_infos = ref ([] : (string * case_info) list) in
  let memo_ss = ref (None : simpset option) in
  let thms_of infos =
    itlist (fun (_,ci) l -> ci.ci_def :: ci.ci_distinct @ ci.ci_inject @ l) infos [] in
  fun () ->
    let cur = !the_case_infos in
    match !memo_ss with
      Some ss when cur == !memo_infos -> ss
    | old ->
        let rec news l acc =
          if l == !memo_infos then Some (rev acc) else
          match l with [] -> None | e::r -> news r (e::acc) in
        let ss = match old,news cur [] with
                   Some ss,Some ns -> ss_of_thms (thms_of ns) ss
                 | _ -> ss_of_thms (thms_of cur) bool_ss in
        memo_infos := cur; memo_ss := Some ss; ss;;

let CASE_TIDY_TAC : tactic =
  fun gl ->
   let drop_refl =
     REPEAT (FIRST_X_ASSUM (fun th ->
       let c = concl th in
       if is_eq c && lhs c = rhs c then ALL_TAC else failwith "keep")) in
   if kit_hol4 "CTIDY" then
     (kit_hol4_touch "CTIDY";
      (drop_refl THEN
       ASM_REWRITE_TAC[] THEN
       CONV_TAC (DEPTH_CONV kit_hol4_triv_let_conv) THEN
       CONV_TAC (CAKE_SIMPLIFY_CONV (kit_case_ss ()) [])) gl)
   else
   (drop_refl THEN
    ASM_REWRITE_TAC[] THEN
    CAKE_REWRITE_TAC[]) gl;;

let CASE_ASM_TIDY_TAC : tactic =
  fun gl ->
   (RULE_ASSUM_TAC (CAKE_REWRITE_RULE[]) THEN
    REPEAT (FIRST_X_ASSUM (fun th ->
      let c = concl th in
      if c = cake_true_tm then ALL_TAC
      else if c = cake_false_tm then CONTR_TAC th
      else failwith "keep"))) gl;;

let TOP_CASE_TAC : tactic =
  fun (asl,w as gl) ->
    let x = first_case_scrutinee w w in
    (CASES_ON x THEN CASE_TIDY_TAC) gl;;

(* TOP_CASE_NOPAIR_TAC: TOP_CASE_TAC as HOL4's, which does not see paired   *)
(* lets (HOL4 writes them with UNCURRY): pair_CASE (let (a,b) = e in t, or  *)
(* a match on a pair) is skipped, and the tactic fails if that is all there *)
(* is (PAIRARG_TAC splits those).  The kit's TOP_CASE_TAC splits the first  *)
(* case expression of any kind, also pair_CASE, and existing proofs rely on  *)
(* that (hol4/mc_multiword), so this is a separate tactic.                   *)
let is_pair_case_app t =
  is_case_app t && (let c,_,_ = dest_case_app t in fst(dest_const c) = "pair_CASE");;

let TOP_CASE_NOPAIR_TAC : tactic =
  fun (asl,w as gl) ->
    let x = scrutinized_and_free_in w
              (find_term (fun t -> is_scrutinized_and_free_in w t &&
                                   not (is_pair_case_app t)) w) in
    (CASES_ON x THEN CASE_TIDY_TAC) gl;;

let CASE_TAC : tactic =
  fun (asl,w as gl) ->
    let x = inner_case_scrutinee w w in
    (CASES_ON x THEN CASE_TIDY_TAC) gl;;

let FULL_CASE_TAC : tactic =
  fun (asl,w as gl) ->
    let whole = list_mk_conj(w :: map (concl o snd) asl) in
    let x = inner_case_scrutinee whole whole in
    (CASES_ON x THEN CASE_ASM_TIDY_TAC THEN CASE_TIDY_TAC) gl;;

let EVERY_CASE_TAC : tactic = REPEAT FULL_CASE_TAC;;

(* HOL4's PURE_TOP_CASE_TAC, PURE_CASE_TAC, PURE_FULL_CASE_TAC                *)
(* (BasicProvers.sml): the split of TOP_CASE_TAC, CASE_TAC, FULL_CASE_TAC     *)
(* without the tidy-up                                                       *)
let PURE_TOP_CASE_TAC : tactic =
  fun (asl,w as gl) -> CASES_ON (first_case_scrutinee w w) gl;;

let PURE_CASE_TAC : tactic =
  fun (asl,w as gl) -> CASES_ON (inner_case_scrutinee w w) gl;;

let PURE_FULL_CASE_TAC : tactic =
  fun (asl,w as gl) ->
    let whole = list_mk_conj(w :: map (concl o snd) asl) in
    CASES_ON (inner_case_scrutinee whole whole) gl;;

(* HOL4's IF_CASES_TAC (Tactic.sml, GEN_COND_CASES_TAC): the first           *)
(* conditional of the goal (pre-order) that has no variable bound around it  *)
(* and whose condition c is neither a constant nor a conditional: c is       *)
(* replaced by T, and by F, in the goal, that conditional reduced, and c,    *)
(* and ~c, assumed.  (COND_CASES_TAC is HOL Light's.)                        *)
let IF_CASES_TAC : tactic = fun (asl,w as g) ->
  let test tm =
    is_cond tm && (let b = lhand (rator tm) in not (is_const b || is_cond b)) in
  let cnd = try find_term (fun tm -> test tm && free_in tm w) w
            with Failure _ -> failwith "IF_CASES_TAC: no conditional" in
  let b,(larm,rarm) = dest_cond cnd in
  let ct,cf = CONJ_PAIR (ISPECL [larm; rarm] COND_CLAUSES) in
  let subst_tac th c = SUBST1_TAC th THEN SUBST1_TAC (SUBS [th] c) in
  DISJ_CASES_THEN2
    (fun th -> subst_tac (EQT_INTRO th) ct THEN ASSUME_TAC th)
    (fun th -> subst_tac (EQF_INTRO th) cf THEN ASSUME_TAC th)
    (SPEC b EXCLUDED_MIDDLE) g;;

(* ------------------------------------------------------------------------- *)
(* HOL4's matching, term order and names, for the tactics below that follow  *)
(* HOL4's code.                                                              *)
(* ------------------------------------------------------------------------- *)

(* the families of tactics below that keep release 015's behaviour although  *)
(* the kit is in its HOL4 mode, for comparisons (none by default): "drule"   *)
(* (DRULE, DXRULE, DRULE_THEN, DRULE_AT, DRULE_ALL), "res" (IMP_RES_TAC,     *)
(* RES_TAC, HOL4_IMP_RES_THEN), "exists" (ASM_EXISTS_TAC), "irule_at",       *)
(* "qpat" (QPAT_X_ASSUM, QPAT_ASSUM), "rename" (RENAME1, RENAME_TAC and the  *)
(* MATCH_ASMSUB/MATCH_GOALSUB_RENAME_TAC) and "abbrev" (MATCH_GOALSUB and    *)
(* MATCH_ASMSUB_ABBREV_TAC)                                                  *)
let kit_hol4_families_off = ref ([] : string list);;

let kit_hol4_on (family:string) =
  kit_hol4_mode () && not (mem family !kit_hol4_families_off);;

(* HOL4's Type.compare, Term.var_compare and Term.compare (free variables    *)
(* before bound variables, constants, combinations, abstractions; names by   *)
(* String.compare), with HOL Light's constant names (HOL4 also compares the  *)
(* theories of constants)                                                    *)
let rec kit_hol4_type_compare (ty1:hol_type) (ty2:hol_type) : int =
  match ty1,ty2 with
    Tyvar a,Tyvar b -> compare a b
  | Tyvar _,Tyapp(_,_) -> -1
  | Tyapp(_,_),Tyvar _ -> 1
  | Tyapp(c1,a1),Tyapp(c2,a2) ->
      let c = compare c1 c2 in
      if c <> 0 then c else
      let rec lex l1 l2 =
        match l1,l2 with
          [],[] -> 0
        | [],_ -> -1
        | _,[] -> 1
        | x::xs,y::ys -> let c = kit_hol4_type_compare x y in if c <> 0 then c else lex xs ys in
      lex a1 a2;;

let kit_hol4_var_compare (v1:term) (v2:term) : int =
  let n1,ty1 = dest_var v1 and n2,ty2 = dest_var v2 in
  let c = compare n1 n2 in if c <> 0 then c else kit_hol4_type_compare ty1 ty2;;

let kit_hol4_term_compare (t1:term) (t2:term) : int =
  let rec index v env i =
    match env with [] -> -1 | x::xs -> if x = v then i else index v xs (i + 1) in
  let rank t env =
    match t with
      Var(_,_) -> if index t env 0 >= 0 then 1 else 0
    | Const(_,_) -> 2
    | Comb(_,_) -> 3
    | Abs(_,_) -> 4 in
  let rec cmp e1 e2 t1 t2 =
    let r1 = rank t1 e1 and r2 = rank t2 e2 in
    if r1 <> r2 then compare r1 r2 else
    match t1,t2 with
      Var(_,_),Var(_,_) ->
        if r1 = 0 then kit_hol4_var_compare t1 t2
        else compare (index t1 e1 0) (index t2 e2 0)
    | Const(n1,ty1),Const(n2,ty2) ->
        let c = compare n1 n2 in if c <> 0 then c else kit_hol4_type_compare ty1 ty2
    | Comb(f1,x1),Comb(f2,x2) ->
        let c = cmp e1 e2 f1 f2 in if c <> 0 then c else cmp e1 e2 x1 x2
    | Abs(v1,b1),Abs(v2,b2) ->
        let c = kit_hol4_type_compare (type_of v1) (type_of v2) in
        if c <> 0 then c else cmp (v1::e1) (v2::e2) b1 b2
    | _ -> 0 in
  cmp [] [] t1 t2;;

(* HOL4's term_size: one per variable, constant, combination, abstraction    *)
let rec kit_term_size (t:term) : int =
  match t with
    Comb(f,x) -> 1 + kit_term_size f + kit_term_size x
  | Abs(_,b) -> 1 + kit_term_size b
  | _ -> 1;;

(* HOL4's GEN_ALL: the free variables that are not free in the hypotheses,   *)
(* the largest (Term.compare) outermost                                      *)
let kit_hol4_gen_all (th:thm) : thm =
  let hv = freesl (hyp th) in
  let vs = filter (fun v -> not (mem v hv)) (frees (concl th)) in
  GENL (List.sort (fun a b -> kit_hol4_var_compare b a) vs) th;;

(* HOL4's free_vars: in the reverse order of the first occurrences           *)
let kit_hol4_free_vars (tm:term) : term list =
  let rec fv bvs t acc =
    match t with
      Var(_,_) -> if mem t bvs || mem t acc then acc else t :: acc
    | Const(_,_) -> acc
    | Comb(f,x) -> fv bvs x (fv bvs f acc)
    | Abs(v,b) -> fv (v::bvs) b acc in
  fv [] tm [];;

(* HOL4's variant (Term.variant): a new name only if the name is that of a   *)
(* variable of avoid (whatever its type); then primes, also avoiding the     *)
(* names of constants (kit_primed_var)                                       *)
let kit_hol4_variant (avoid:term list) (v:term) : term =
  let n = name_of v in
  if exists (fun u -> name_of u = n) avoid then kit_primed_var avoid v else v;;

(* HOL4's Lexis.gen_variant tmvar_vary: x, x0, x1, .. (a name ending in      *)
(* digits counts on), the first not in avoid                                 *)
let rec kit_tmvar_variant (avoid:string list) (s:string) : string =
  if not (mem s avoid) then s else
  let n = String.length s in
  let rec digits i = if i > 0 && '0' <= s.[i-1] && s.[i-1] <= '9' then digits (i-1) else i in
  let k = digits n in
  let s' = if k < n then String.sub s 0 k ^ string_of_int (int_of_string (String.sub s k (n-k)) + 1)
           else s ^ "0" in
  kit_tmvar_variant avoid s';;

(* first-order matching (HOL4's raw_match / match_terml): the variables of   *)
(* pat other than fixed, and its type variables other than fixed_tys, are    *)
(* instantiated so that pat becomes ob; a variable bound in ob matches only  *)
(* the corresponding bound variable of pat, and no instance contains a       *)
(* variable bound in ob.  The instantiation: (value, variable) pairs, the    *)
(* variables with instantiated types (for INST after INST_TYPE), and the     *)
(* type instantiation.                                                       *)
let rec kit_fo_type_match (fixed_tys:hol_type list) (pty:hol_type) (ty:hol_type)
                          (sofar:(hol_type * hol_type) list) : (hol_type * hol_type) list =
  match pty with
    Tyvar _ ->
      if mem pty fixed_tys then (if pty = ty then sofar else failwith "kit_fo_match: type")
      else (match (try Some (rev_assoc pty sofar) with Failure _ -> None) with
              Some t -> if t = ty then sofar else failwith "kit_fo_match: type"
            | None -> (ty,pty) :: sofar)
  | Tyapp(c1,a1) ->
      (match ty with
         Tyapp(c2,a2) when c1 = c2 && length a1 = length a2 ->
           itlist2 (kit_fo_type_match fixed_tys) a1 a2 sofar
       | _ -> failwith "kit_fo_match: type");;

let kit_fo_match (fixed_tys:hol_type list) (fixed:term list) (pat:term) (ob:term)
    : (term * term) list * (hol_type * hol_type) list =
  let rec go bvs pat ob ((ti,tyi) as env) =
    match pat with
      Var(_,pty) ->
        (match (try Some (assoc pat bvs) with Failure _ -> None) with
           Some ob' -> if ob = ob' then env else failwith "kit_fo_match"
         | None ->
             if exists (fun (_,b) -> b = ob) bvs then failwith "kit_fo_match" else
             if mem pat fixed then (if pat = ob then env else failwith "kit_fo_match") else
             if exists (fun (_,b) -> vfree_in b ob) bvs then failwith "kit_fo_match: bound" else
             let tyi' = kit_fo_type_match fixed_tys pty (type_of ob) tyi in
             (match (try Some (rev_assoc pat ti) with Failure _ -> None) with
                Some t0 -> if aconv t0 ob then (ti,tyi') else failwith "kit_fo_match"
              | None -> ((ob,pat)::ti,tyi')))
    | Const(n,pty) ->
        (match ob with
           Const(n',ty') when n = n' -> (ti,kit_fo_type_match fixed_tys pty ty' tyi)
         | _ -> failwith "kit_fo_match")
    | Comb(f,x) ->
        (match ob with
           Comb(f',x') -> go bvs x x' (go bvs f f' env)
         | _ -> failwith "kit_fo_match")
    | Abs(v,b) ->
        (match ob with
           Abs(v',b') ->
             let tyi' = kit_fo_type_match fixed_tys (type_of v) (type_of v') tyi in
             go ((v,v')::bvs) b b' (ti,tyi')
         | _ -> failwith "kit_fo_match") in
  let ti,tyi = go [] pat ob ([],[]) in
  map (fun (t,v) -> t,inst tyi v) ti, tyi;;

(* the free variables of the terms of a goal (HOL4's free_varsl (w::asl):    *)
(* those of the hypotheses of the assumption theorems are not seen)          *)
let kit_visible_frees ((asl,w):goal) : term list =
  itlist (fun (_,th) acc -> union (frees (concl th)) acc) asl (frees w);;

(* ------------------------------------------------------------------------- *)
(* Forward reasoning.                                                        *)
(* ------------------------------------------------------------------------- *)

(* the n theorems of |- t1 /\ ... /\ tn (right nested, as list_mk_conj) *)
let rec kit_conj_split_n n th =
  if n <= 1 then [th] else CONJUNCT1 th :: kit_conj_split_n (n-1) (CONJUNCT2 th);;

(* curry conjunctive antecedents: (a /\ b ==> c) becomes a ==> b ==> c,     *)
(* everywhere under the quantifiers; a non-implication is left alone        *)

let rec IMP_CURRY_RULE th =
  let c = concl th in
  if is_forall c then
    let v = fst(dest_forall c) in
    (* a binder named like a free variable of an antecedent already        *)
    (* discharged is renamed: SPEC would identify the two (and GEN fail)   *)
    let hv = freesl (hyp th) in
    let v' = if mem v hv then variant (hv @ frees c) v else v in
    GEN v' (IMP_CURRY_RULE (SPEC v' th))
  else if is_imp c then
    let a,b = dest_imp c in
    if is_conj a then
      IMP_CURRY_RULE
        (CONV_RULE (REWR_CONV (GSYM IMP_IMP)) th)
    else
      let th1 = IMP_CURRY_RULE (UNDISCH th) in
      DISCH a th1
  else th;;

let MATCH_MP_CURRIED th =
  let th' = IMP_CURRY_RULE (GEN_ALL th) in
  fun a -> MATCH_MP th' a;;

let DRULE th : tactic =
  let mp = MATCH_MP_CURRIED th in
  FIRST_ASSUM (fun a -> MP_TAC (mp a));;

let DXRULE th : tactic =
  let mp = MATCH_MP_CURRIED th in
  FIRST_X_ASSUM (fun a -> MP_TAC (mp a));;

(* drule_all: discharge every antecedent with assumptions *)

let rec drule_all_with asl th =
  let c = concl th in
  if is_imp(snd(strip_forall c)) then
    let mp = MATCH_MP_CURRIED th in
    tryfind (fun a -> drule_all_with asl (mp a)) asl
  else th;;

(* HOL4's drule_all fails on a theorem that is not an implication; the    *)
(* kit's gave the theorem back (FIRST_X_ASSUM DRULE_ALL took the newest      *)
(* assumption whatever it was).  It fails too (check mode: KITDIFF and the   *)
(* old behaviour).  (The legacy mode's DRULE_ALL; the HOL4 one is below.)    *)
let DRULE_ALL th : tactic =
  fun (asl,w as gl) ->
    let th' = IMP_CURRY_RULE (GEN_ALL th) in
    if not (is_imp (snd (strip_forall (concl th')))) then
      (if !kit_check then (kit_diff "DRULE_ALL on a non-implication"; MP_TAC th' gl)
       else failwith "DRULE_ALL: not an implication")
    else MP_TAC (drule_all_with (map snd asl) th') gl;;

(* theorem-tactic forms: use an assumption as the rule *)

let DRULE_THEN (ttac:thm_tactic) th : tactic =
  let mp = MATCH_MP_CURRIED th in
  FIRST_ASSUM (fun a -> ttac (mp a));;

(* irule.  A curried theorem !xs. a1 ==> !ys. a2 ==> c is used as           *)
(* !xs ys. a1 /\ a2 ==> c (HOL4's irule chains on the conclusion after all  *)
(* the antecedents) when MATCH_MP_TAC of it as it is (which matches a2 ==> c *)
(* with the goal) fails                                                      *)

let kit_irule_plain th : tactic =
  let th' = GEN_ALL th in
  let c = snd(strip_forall(concl th')) in
  if not (is_imp c) then MATCH_ACCEPT_TAC th' else
  MATCH_MP_TAC th' THEN
  (fun (asl,w as gl) ->
     if is_exists w then ALL_TAC gl else REPEAT CONJ_TAC gl);;

(* !xs. a1 ==> !ys. a2 ==> .. ==> c  as  !xs ys .. a1 /\ a2 /\ .. ==> c, *)
(* for at least two antecedents, or one followed by quantifiers              *)
(* (!xs. a ==> !ys. c as !xs ys. a ==> c); else failure                      *)
let kit_uncurry_rule th =
  let th1 = GEN_ALL th in
  let rec strip th avoid vs ants late =
    let c = concl th in
    if is_forall c then
      let v = fst(dest_forall c) in
      let v' = if mem v avoid then variant avoid v else v in
      strip (SPEC v' th) (v'::avoid) (vs @ [v']) ants (late || ants <> [])
    else if is_imp c then strip (UNDISCH th) avoid vs (ants @ [fst(dest_imp c)]) late
    else th,vs,ants,late in
  let thc,vs,ants,late = strip th1 (thm_frees th1) [] [] false in
  if length ants < 2 && not (late && ants <> []) then failwith "kit_uncurry_rule" else
  let ant = list_mk_conj ants in
  let parts = kit_conj_split_n (length ants) (ASSUME ant) in
  GENL vs (DISCH ant (itlist PROVE_HYP parts thc));;

(* release 017's IRULE (legacy mode, and the fallback of HOL4's below)       *)
let kit_legacy_irule th : tactic = fun g ->
  try kit_irule_plain th g with Failure _ as e ->
  match (try Some (kit_uncurry_rule th) with Failure _ -> None) with
    None -> raise e
  | Some th' -> (try let r = kit_irule_plain th' g in kit_note "IRULE curried"; r
                 with Failure _ -> raise e);;

(* HOL4's IRULE_CANON (Drule.sml): th with its quantifiers and antecedents   *)
(* stripped (conjunctive antecedents split), the antecedents (in Term.compare *)
(* order) grouped by the variables that they share and that are free neither *)
(* in the conclusion nor in the hypotheses of th (HOL4's group_hyps), each    *)
(* group one conjunct ?vs. a1 /\ .. /\ ak (vs in Term.compare order), the     *)
(* conjuncts in the reverse order of the groups: |- !xs. e1 /\ .. /\ en ==> c *)
let kit_hol4_irule_canon (th:thm) : thm =
  let rec norm th =
    let c = concl th in
    if is_forall c then norm (SPEC_ALL th)
    else if is_imp c then
      let l,_ = dest_imp c in
      if is_conj l then
        let c1,c2 = dest_conj l in
        norm (DISCH c1 (DISCH c2 (MP th (CONJ (ASSUME c1) (ASSUME c2)))))
      else norm (UNDISCH th)
    else th in
  let th1 = norm (GEN_ALL th) in
  let orighyps = hyp th in
  let gfvs = freesl (concl th1 :: orighyps) in
  let newhyps = List.stable_sort kit_hol4_term_compare
                  (filter (fun h -> not (exists (aconv h) orighyps)) (hyp th1)) in
  let rec group acc l =
    match l with
      [] -> acc
    | t::ts ->
        let tfvs = subtract (frees t) gfvs in
        let ov,rest = partition (fun (fvs,_) -> intersect fvs tfvs <> []) acc in
        if ov = [] then group ((tfvs,[t]) :: acc) ts
        else group (rev_itlist (fun (f1,t1) (f2,t2) -> union f1 f2,t1 @ t2) ov (tfvs,[t])
                    :: rest) ts in
  let conjl ts th =
    let c = list_mk_conj ts in
    itlist PROVE_HYP (CONJUNCTS (ASSUME c)) th,c in
  let choosel vs t th =
    itlist (fun v (t,th) -> let e = mk_exists(v,t) in e,CHOOSE (v,ASSUME e) th) vs (t,th) in
  let cs,th2 =
    rev_itlist (fun (fvs,ts) (acc,th) ->
                  let th1,c = conjl ts th in
                  let e,th2 = choosel (List.stable_sort kit_hol4_var_compare fvs) c th1 in
                  e :: acc,th2)
               (group [] newhyps) ([],th1) in
  if cs = [] then GEN_ALL th2 else
  let th3,c = conjl cs th2 in
  GEN_ALL (DISCH c th3);;

(* HOL4's MATCH_MP_TAC (Tactic.sml) for a theorem of IRULE_CANON's form: the *)
(* goal's leading universal quantifiers are stripped for the match and       *)
(* quantified again in the justification (fails if one of their variables    *)
(* is free in the new goal)                                                  *)
let kit_hol4_match_mp_tac (th:thm) : tactic = fun (asl,w as g) ->
  let vs,w' = strip_forall w in
  if vs = [] then MATCH_MP_TAC th g else
  let ith = PART_MATCH (snd o dest_imp) th w' in
  let ant = lhand (concl ith) in
  if exists (fun v -> vfree_in v ant) vs
  then failwith "IRULE: a variable of the goal's quantifiers in the new goal" else
  MATCH_MP_TAC (DISCH ant (GENL vs (UNDISCH ith))) g;;

(* HOL4's irule (Tactic.sml): IRULE_CANON, then MATCH_MP_TAC (or             *)
(* MATCH_ACCEPT_TAC for a theorem without antecedents): ONE new goal, the    *)
(* conjunction of the grouped antecedents                                    *)
let kit_hol4_irule (th:thm) : tactic = fun g ->
  let th' = kit_hol4_irule_canon th in
  if is_imp (snd (strip_forall (concl th'))) then kit_hol4_match_mp_tac th' g
  else MATCH_ACCEPT_TAC th' g;;

(* IRULE th: HOL4 mode (item IRFULL) HOL4's irule, release 017's IRULE when  *)
(* that fails; release 017's (the antecedents as separate goals, REPEAT      *)
(* CONJ_TAC, the existential variables in the theorem's order) otherwise     *)
let IRULE th : tactic = fun g ->
  if kit_hol4 "IRFULL" then
    (kit_hol4_touch "IRFULL";
     try kit_hol4_irule th g with Failure _ -> kit_legacy_irule th g)
  else kit_legacy_irule th g;;

(* imp_res_tac: resolve the antecedents of th with every assumption, as far *)
(* as they go; add every result (stripped)                                   *)

let HOL4_IMP_RES_THEN (ttac:thm_tactic) th : tactic =
  fun (asl,w as gl) ->
    let asms = map snd asl in
    let rec resolve th =
      if not (is_imp(snd(strip_forall(concl th)))) then [th] else
      let mp = MATCH_MP_CURRIED th in
      let rs = mapfilter mp asms in
      if rs = [] then [th] else flat (map resolve rs) in
    let th' = IMP_CURRY_RULE (GEN_ALL th) in
    let mp = MATCH_MP_CURRIED th' in
    let first = mapfilter mp asms in
    if first = [] then failwith "HOL4_IMP_RES_THEN: no match" else
    let results = flat (map resolve first) in
    EVERY (map ttac results) gl;;

(* a conjunction of implications (under quantifiers) is resolved conjunct by *)
(* conjunct (the legacy mode's IMP_RES_TAC and RES_TAC; HOL4's are below)    *)

let IMP_RES_TAC th : tactic =
  fun gl -> try HOL4_IMP_RES_THEN CAKE_ASSUME_TAC th gl
            with Failure _ ->
              let cs = try map GEN_ALL (CONJUNCTS (SPEC_ALL (GEN_ALL th)))
                       with Failure _ -> [] in
              if length cs < 2 then ALL_TAC gl else
              let ok = filter (fun c -> is_imp(snd(strip_forall(concl c)))) cs in
              let tacs = map (fun c g -> try HOL4_IMP_RES_THEN CAKE_ASSUME_TAC c g
                                         with Failure _ -> ALL_TAC g) ok in
              let res = EVERY tacs gl in
              (match res with
                 (_,[g'],_) when g' = gl -> ()
               | _ -> kit_note "IMP_RES_TAC conjunction");
              res;;

(* res_tac: every implicational assumption against the others *)

let RES_TAC : tactic =
  fun (asl,w as gl) ->
    let imps = filter (fun th -> is_imp(snd(strip_forall(concl th))))
                      (map snd asl) in
    (EVERY (map IMP_RES_TAC imps)) gl;;

(* FULL_RES_TAC: RES_TAC (HOL4's res_tac, one round), then, while a round   *)
(* added a fact that is new (not an assumption already, up to alpha),       *)
(* another round that adds only new facts, at most kit_res_rounds rounds in *)
(* all: chains a ==> b, b ==> c need no second RES_TAC.  (RES_TAC itself is *)
(* unchanged: more facts change the witnesses ASM_EXISTS_TAC picks after    *)
(* it.)                                                                      *)

let kit_res_rounds = ref 3;;

let kit_res_with (ttac:thm_tactic) : tactic =
  fun (asl,w as gl) ->
    let imps = filter (fun th -> is_imp(snd(strip_forall(concl th))))
                      (map snd asl) in
    EVERY (map (fun th g -> try HOL4_IMP_RES_THEN ttac th g with Failure _ -> ALL_TAC g)
               imps) gl;;

let kit_assume_new th : tactic = fun (asl,w as g) ->
  if exists (fun (_,a) -> aconv (concl a) (concl th)) asl then ALL_TAC g
  else CAKE_ASSUME_TAC th g;;

let kit_full_res_old : tactic =
  let rec rounds k old : tactic = fun (asl,w as gl) ->
    let is_new (_,th) = not (exists (fun (_,a) -> aconv (concl a) (concl th)) old) in
    if k <= 1 || not (exists is_new asl) then ALL_TAC gl
    else (kit_res_with kit_assume_new THEN rounds (k-1) asl) gl in
  fun (asl,w as gl) -> (RES_TAC THEN rounds !kit_res_rounds asl) gl;;

(* FULL_RES_TAC goes on to a fixpoint (at most                               *)
(* kit_res_max_rounds rounds), every round adding only new facts, and the  *)
(* one-point rule is applied to each new fact first (!x. x = t ==> P x     *)
(* becomes P t, ?x. x = t /\ P x becomes P t), so that a resolvent such as *)
(* !v. v = f a ==> Q v is used at once (check mode: KITDIFF where the goals *)
(* differ from the old FULL_RES_TAC's, and those).                          *)

let kit_res_max_rounds = ref 10;;

let kit_one_point_rule (th:thm) : thm =
  try CONV_RULE (CHANGED_CONV (TOP_DEPTH_CONV
         (CHANGED_CONV FORALL_UNWIND_CONV ORELSEC CHANGED_CONV UNWIND_CONV))) th
  with Failure _ -> th;;

let kit_full_res_new : tactic =
  let rec rounds k old : tactic = fun (asl,w as gl) ->
    let is_new (_,th) = not (exists (fun (_,a) -> aconv (concl a) (concl th)) old) in
    if k <= 0 || not (exists is_new asl) then ALL_TAC gl
    else (kit_res_with (fun th -> kit_assume_new (kit_one_point_rule th)) THEN
          rounds (k-1) asl) gl in
  fun gl -> rounds !kit_res_max_rounds [] gl;;

let kit_same_goalstate ((_,gs1,_):goalstate) ((_,gs2,_):goalstate) =
  length gs1 = length gs2 &&
  forall2 (fun (a1,w1) (a2,w2) ->
             aconv w1 w2 && length a1 = length a2 &&
             forall2 (fun (_,x) (_,y) -> aconv (concl x) (concl y)) a1 a2) gs1 gs2;;

(* FULL_RES_TAC behaves as in release 015 in either mode of the kit (it is   *)
(* the kit's own resolution, not HOL4's)                                     *)
let FULL_RES_TAC : tactic = fun gl -> cake_with_legacy_kit (fun () ->
  if !kit_check then
    kit_check_both "FULL_RES_TAC fixpoint" kit_same_goalstate
      (fun () -> kit_full_res_old gl) (fun () -> kit_full_res_new gl)
  else kit_full_res_new gl);;

(* ------------------------------------------------------------------------- *)
(* HOL4's resolution tactics (Drule.sml RES_CANON, Thm_cont.sml              *)
(* IMP_RES_THEN and RES_THEN with their local MATCH_MP, Tactic.sml           *)
(* IMP_RES_TAC and RES_TAC).                                                 *)
(*   HOL4_IMP_RES_THEN ttac th  every rule of RES_CANON th (below) matched   *)
(*                     (first order, one way) with every assumption; ttac    *)
(*                     on each result; fails if there is none.               *)
(*   IMP_RES_TAC th    imp_res_tac: HOL4_IMP_RES_THEN with, for each result, *)
(*                     the same again (a result that is an implication and   *)
(*                     resolves with the assumptions of that moment is       *)
(*                     resolved again, else it is added); results are added  *)
(*                     with HOL4's STRIP_ASSUME_TAC                          *)
(*                     (CAKE_CHECK_STRIP_ASSUME_TAC: F, the goal or the      *)
(*                     negation of an assumption closes the goal, T and      *)
(*                     assumptions already there are not added); never       *)
(*                     fails.                                                *)
(*   RES_TAC           res_tac: the same for the rules of every assumption   *)
(*                     against the assumptions (one pass).                   *)
(* RES_CANON th: the conjuncts of th, each: ~t as t ==> F; an implication    *)
(* a ==> c with a = a1 /\ a2 in both orders (a1 ==> a2 ==> c, a2 ==> a1 ==>  *)
(* c), a = a1 \/ a2 as a1 ==> c and a2 ==> c, a = ?x. a' as !x. a' ==> c,    *)
(* each with its conclusion in the same form (an iff below an implication is *)
(* also kept as it is, a conjunctive conclusion split); an iff t1 <=> t2 as  *)
(* t1 ==> t2 and t2 ==> t1; every rule closed by HOL4's GEN_ALL (variables   *)
(* in Term.compare order, the largest outermost).  FULL_RES_TAC keeps its    *)
(* own behaviour (release 015's resolution).                                 *)
(* ------------------------------------------------------------------------- *)

let kit_res_canon (th:thm) : thm list =
  let not_elim th = if is_neg (concl th) then true,NOT_ELIM th else false,th in
  let rec canon (fl,th) =
    let w = concl th in
    if is_conj w then
      let th1,th2 = CONJ_PAIR th in canon (fl,th1) @ canon (fl,th2)
    else if is_imp w then
      let ant,_ = dest_imp w in
      if is_conj ant then
        let conj1,conj2 = dest_conj ant in
        let cth = MP th (CONJ (ASSUME conj1) (ASSUME conj2)) in
        let th1 = DISCH conj2 cth and th2 = DISCH conj1 cth in
        canon (true,DISCH conj1 th1) @ canon (true,DISCH conj2 th2)
      else if is_disj ant then
        let disj1,disj2 = dest_disj ant in
        let ath = DISJ1 (ASSUME disj1) disj2 and bth = DISJ2 disj1 (ASSUME disj2) in
        canon (true,DISCH disj1 (MP th ath)) @ canon (true,DISCH disj2 (MP th bth))
      else if is_exists ant then
        let bv,body = dest_exists ant in
        let newv = kit_hol4_variant (thm_frees th) bv in
        let newa = vsubst [newv,bv] body in
        let th1 = MP th (EXISTS (ant,newv) (ASSUME newa)) in
        canon (true,DISCH newa th1)
      else map (fun t -> kit_hol4_gen_all (DISCH ant t)) (canon (true,UNDISCH th))
    else if is_eq w && type_of (rand w) = bool_ty then
      let th1,th2 = EQ_IMP_RULE th in
      (if fl then [kit_hol4_gen_all th] else []) @ canon (true,th1) @ canon (true,th2)
    else if is_forall w then
      let vs,_ = strip_forall w in
      let fvs = thm_frees th in
      let nvs = itlist (fun v nv -> kit_hol4_variant (nv @ fvs) v :: nv) vs [] in
      canon (fl,SPECL nvs th)
    else if fl then [kit_hol4_gen_all th]
    else [] in
  let operate th acc = acc @ map kit_hol4_gen_all (canon (not_elim (SPEC_ALL th))) in
  let imps = rev_itlist operate (CONJUNCTS (SPEC_ALL th)) [] in
  if imps = [] then failwith "RES_CANON: no implication is derivable" else imps;;

(* HOL4's local MATCH_MP of IMP_RES_THEN: the antecedent of SPEC_ALL rule    *)
(* matched (first order, one way; variables free in the hypotheses fixed)    *)
(* with the conclusion of a theorem                                          *)
let kit_res_match_mp (rule:thm) : thm -> thm =
  let sth = SPEC_ALL rule in
  let hyps = hyp sth in
  let hyptyvars = itlist (union o type_vars_in_term) hyps [] in
  let lconsts = intersect (frees (concl sth)) (freesl hyps) in
  let ant = try fst (dest_imp (concl sth)) with Failure _ -> failwith "MATCH_MP: not an implication" in
  fun th ->
    let ti,tyi = kit_fo_match hyptyvars lconsts ant (concl th) in
    MP (INST ti (INST_TYPE tyi sth)) th;;

(* HOL4's REPEAT_GTCL: ttcl (REPEAT_GTCL ttcl ttac) th, else ttac th         *)
let rec kit_repeat_gtcl (ttcl:thm_tactical) (ttac:thm_tactic) (th:thm) : tactic = fun g ->
  try ttcl (kit_repeat_gtcl ttcl ttac) th g with Failure _ -> ttac th g;;

(* the assumptions as HOL4 has them: ASSUME of their conclusions             *)
let kit_asm_thms (asl:(string * thm) list) : thm list =
  map (fun (_,th) -> ASSUME (concl th)) asl;;

let kit_hol4_imp_res_then (ttac:thm_tactic) (impth:thm) : tactic = fun (asl,w as g) ->
  let rules = try kit_res_canon impth with Failure _ -> failwith "IMP_RES_THEN: no implication" in
  let asms = kit_asm_thms asl in
  let res = itlist (fun r acc -> let mp = kit_res_match_mp r in mapfilter mp asms @ acc) rules [] in
  if res = [] then failwith "IMP_RES_THEN: no resolvents" else
  let tacs = mapfilter ttac res in
  if tacs = [] then failwith "IMP_RES_THEN: no tactics" else
  EVERY tacs g;;

let kit_hol4_res_then (ttac:thm_tactic) : tactic = fun (asl,w as g) ->
  let asms = kit_asm_thms asl in
  let rules = flat (mapfilter kit_res_canon asms) in
  if rules = [] then failwith "RES_THEN: no implication" else
  let res = itlist (fun r acc -> let mp = kit_res_match_mp r in mapfilter mp asms @ acc) rules [] in
  if res = [] then failwith "RES_THEN: no resolvents" else
  let tacs = mapfilter ttac res in
  if tacs = [] then failwith "RES_THEN: no tactics" else
  EVERY tacs g;;

let kit_hol4_imp_res_tac (th:thm) : tactic = fun g ->
  try kit_hol4_imp_res_then
        (kit_repeat_gtcl kit_hol4_imp_res_then CAKE_CHECK_STRIP_ASSUME_TAC) th g
  with Failure _ -> ALL_TAC g;;

let kit_hol4_res_tac : tactic = fun g ->
  try kit_hol4_res_then (kit_repeat_gtcl kit_hol4_imp_res_then CAKE_CHECK_STRIP_ASSUME_TAC) g
  with Failure _ -> ALL_TAC g;;

let kit_legacy_imp_res_then = HOL4_IMP_RES_THEN
and kit_legacy_imp_res_tac = IMP_RES_TAC
and kit_legacy_res_tac = RES_TAC;;

let HOL4_IMP_RES_THEN (ttac:thm_tactic) (th:thm) : tactic = fun g ->
  if kit_hol4_on "res" then kit_hol4_imp_res_then ttac th g
  else kit_legacy_imp_res_then ttac th g;;

let IMP_RES_TAC (th:thm) : tactic = fun g ->
  if kit_hol4_on "res" then kit_hol4_imp_res_tac th g else kit_legacy_imp_res_tac th g;;

let RES_TAC : tactic = fun g ->
  if kit_hol4_on "res" then kit_hol4_res_tac g else kit_legacy_res_tac g;;

(* RES_TAC_SINGLE, IMP_RES_TAC_SINGLE th: release-015 resolution, one order  *)
(* of conjunctive antecedents (the results added by CAKE_ASSUME_TAC), in     *)
(* either mode of the kit: for proofs written for it, where HOL4's RES_CANON *)
(* (both orders, 2^(n-1) rules for n conjuncts) is too slow                  *)
let RES_TAC_SINGLE : tactic = fun g ->
  cake_with_legacy_kit (fun () -> kit_legacy_res_tac g);;

let IMP_RES_TAC_SINGLE (th:thm) : tactic = fun g ->
  cake_with_legacy_kit (fun () -> kit_legacy_imp_res_tac th g);;

(* ------------------------------------------------------------------------- *)
(* pairarg_tac: a pair_CASE e (\a b. ...) with e not a pair becomes          *)
(* e = (a,b) in the assumptions, the goal and assumptions rewritten.        *)
(* ------------------------------------------------------------------------- *)

let PAIRARG_TAC : tactic =
  fun (asl,w as gl) ->
    let whole = list_mk_conj(w :: map (concl o snd) asl) in
    let is_cand t =
      is_case_app t &&
      (let c,x,fs = dest_case_app t in
       fst(dest_const c) = "pair_CASE" && not (is_pair x) &&
       free_in x whole) in
    let t = find_term is_cand whole in
    let _,x,fs = dest_case_app t in
    let f = hd fs in
    let tya,tyb = match dest_type(type_of x) with
        "prod",[a;b] -> a,b | _ -> failwith "PAIRARG_TAC" in
    let n1,n2 =
      try let a,b = dest_abs f in let b1,_ = dest_abs b in
          fst(dest_var a),fst(dest_var b1)
      with Failure _ -> "p1","p2" in
    (* also the variables free only in the hypotheses of an assumption      *)
    (* theorem (a variable eliminated by SUBS stays there): CHOOSE fails     *)
    (* in the justification if one of them is chosen                         *)
    let avoid = itlist (union o thm_frees o snd) asl (frees whole) in
    let v1 = kit_fresh_var avoid (mk_var(n1,tya)) in
    let v2 = kit_fresh_var (v1::avoid) (mk_var(n2,tyb)) in
    let nch = ISPEC x (nchotomy_of_type (type_of x)) in
    (MP_TAC nch THEN
     DISCH_THEN(X_CHOOSE_THEN v1 (X_CHOOSE_THEN v2
       (fun th -> if is_var x then CAKE_SUBST_ALL_TAC th
                  else CAKE_SUBST_ALL_TAC th THEN ASSUME_TAC th))) THEN
     CASE_ASM_TIDY_TAC THEN CAKE_REWRITE_TAC[]) gl;;

(* ------------------------------------------------------------------------- *)
(* Induct_on: structural induction on a free variable; assumptions about it  *)
(* are moved into the goal first.                                            *)
(* ------------------------------------------------------------------------- *)

let cake_induction_thms = ref ([] : (string * thm) list);;

let induction_thm_of_type ty =
  let n = fst(dest_type ty) in
  try assoc n (!cake_induction_thms) with Failure _ ->
  match n with
    "num" -> num_INDUCTION
  | "list" -> list_INDUCT
  | "option" -> option_INDUCT
  | "sum" -> sum_INDUCT
  | _ -> let _,ith,_ = assoc n (!inductive_type_store) in ith;;

let INDUCT_ON (x:term) : tactic =
  fun (asl,w as gl) ->
    (REPEAT (FIRST_X_ASSUM (fun th ->
       if free_in x (concl th) then MP_TAC th else failwith "keep")) THEN
     SPEC_TAC(x,x) THEN
     MATCH_MP_TAC (induction_thm_of_type (type_of x)) THEN
     REPEAT CONJ_TAC) gl;;

(* ------------------------------------------------------------------------- *)
(* HOL Light's Metis builds terms whose types it lets HOL invent (variables  *)
(* __x ...), which type_invention_error := true (set by the prelude) turns   *)
(* into errors: run it with the flag off.                                    *)
(* ------------------------------------------------------------------------- *)

let with_type_invention f x =
  let old = !type_invention_error in
  type_invention_error := false;
  try let r = f x in type_invention_error := old; r
  with e -> (type_invention_error := old; raise e);;

(* the same, also without the warning: for the patterns of the q-tactics, *)
(* whose type variables are found by matching (HOL4's q-tactics parse with  *)
(* its warnings off too)                                                     *)
let with_quiet_type_invention f x =
  let old_e = !type_invention_error and old_w = !type_invention_warning in
  type_invention_error := false; type_invention_warning := false;
  let restore () = type_invention_error := old_e; type_invention_warning := old_w in
  try let r = f x in restore (); r with e -> (restore (); raise e);;

(* Replace HOL Light's METIS_TAC, ASM_METIS_TAC and METIS: the same, with  *)
(* type_invention_error off while Metis runs (see above)                     *)
let METIS_TAC thl : tactic =
  fun g -> with_type_invention (fun g -> METIS_TAC thl g) g;;

let ASM_METIS_TAC thl : tactic =
  fun g -> with_type_invention (fun g -> ASM_METIS_TAC thl g) g;;

let METIS thl tm = with_type_invention (METIS thl) tm;;

(* HOL4's CCONTR_TAC: assume the negation of the goal, prove F *)

let CCONTR_TAC : tactic = REFUTE_THEN ASSUME_TAC;;

(* ------------------------------------------------------------------------- *)
(* Existential goals: witnesses from the assumptions (HOL4 asm_exists_tac)   *)
(* and from an implication (HOL4 irule_at); suffices (HOL4 suff_tac).        *)
(* ------------------------------------------------------------------------- *)

(* |- (?vs. b) <=> (?vs'. b), for vs' a permutation of the variables vs *)

let EXISTS_PERM_CONV (vs':term list) (tm:term) : thm =
  let vs,bod = strip_exists tm in
  if length vs' <> length vs || not (set_eq vs vs') then failwith "EXISTS_PERM_CONV" else
  let tm' = list_mk_exists(vs',bod) in
  let one a b =
    let thb = itlist (fun v th -> EXISTS (mk_exists(v,concl th),v) th)
                     (fst(strip_exists b)) (ASSUME bod) in
    let rec chooses a th =
      if is_exists a then
        let v,inner = dest_exists a in CHOOSE (v,ASSUME a) (chooses inner th)
      else th in
    DISCH a (chooses a thb) in
  IMP_ANTISYM_RULE (one tm tm') (one tm' tm);;

(* names of the variables vs, renamed apart from avoid (and each other) *)

let kit_variants (avoid:term list) (vs:term list) =
  rev (itlist (fun v acc -> variant (acc @ avoid) v :: acc) (rev vs) []);;

(* |- ?vs. b from |- b[vals/vs] (vals: one value per variable of vs, in order) *)

let kit_exists_build (w:term) (vals:term list) (th:thm) : thm =
  let vs,b = strip_exists w in
  let rec build vs vals sofar =
    match vs,vals with
      [],[] -> []
    | v::vs',t::vals' ->
        let pat = vsubst sofar (list_mk_exists(v::vs',b)) in
        pat :: build vs' vals' ((t,v)::sofar)
    | _ -> failwith "kit_exists_build" in
  let pats = build vs vals [] in
  let th' = itlist2 (fun pat t th -> EXISTS (pat,t) th) pats vals th in
  EQ_MP (ALPHA (concl th') w) th';;

(* instantiate some existential variables of the goal (theta: value,var  *)
(* pairs; the values must not contain the goal's existential variables);  *)
(* the others stay existential, in their order                            *)

let EXISTS_INST_TAC (theta:(term * term) list) : tactic = fun (asl,w as g) ->
  let vs,_ = strip_exists w in
  let ins = filter (fun v -> exists (fun (_,x) -> x = v) theta) vs in
  if ins = [] then ALL_TAC g else
  let rest = subtract vs ins in
  (CONV_TAC (EXISTS_PERM_CONV (ins @ rest)) THEN
   MAP_EVERY (fun v -> EXISTS_TAC (rev_assoc v theta)) ins) g;;

(* drop the conjuncts of ?vs. c1 /\ ... /\ cn that are assumptions (and do  *)
(* not mention vs); T if nothing is left                                     *)

let kit_drop_asm_conjuncts_conv (facts:thm list) =
  let and_t = GEN_REWRITE_CONV I [AND_CLAUSES] in
  let rec conjs bvs tm =
    if is_conj tm then
      let l,r = dest_conj tm in
      let th = MK_COMB(AP_TERM (rator(rator tm)) (conjs bvs l),conjs bvs r) in
      let r' = rand(concl th) in
      if lhand r' = cake_true_tm || rand r' = cake_true_tm
      then TRANS th (and_t r') else th
    else if exists (fun v -> vfree_in v tm) bvs then REFL tm
    else try let f = find (fun f -> aconv (concl f) tm) facts in
             EQT_INTRO (EQ_MP (ALPHA (concl f) tm) f)
         with Failure _ -> REFL tm in
  let rec under bvs tm =
    if is_exists tm then
      let v,_ = dest_exists tm in
      let th = BINDER_CONV (under (v::bvs)) tm in
      let r = rand(concl th) in
      if is_exists r && snd(dest_exists r) = cake_true_tm
      then TRANS th (GEN_REWRITE_CONV I [EXISTS_SIMP] r) else th
    else conjs bvs tm in
  under [];;

let KIT_DROP_ASM_CONJUNCTS_TAC : tactic = fun (asl,w as g) ->
  let facts = flat (map (CONJUNCTS o snd) asl) in
  (CONV_TAC (CHANGED_CONV (kit_drop_asm_conjuncts_conv facts)) ORELSE ALL_TAC) g;;

(* ASM_EXISTS_TAC: for a goal ?x1 .. xn. c1 /\ ... /\ ck, choose witnesses  *)
(* by matching conjuncts with assumptions (HOL4 asm_exists_tac matches the  *)
(* first conjunct only); the choice that makes the most conjuncts           *)
(* assumptions is taken (a search over the conjuncts in order, the newest   *)
(* assumption first, of at most kit_exists_budget steps); the conjuncts    *)
(* that are then assumptions are dropped, the other variables stay          *)
(* existential.  Fails if no conjunct matches.                              *)

let kit_exists_budget = ref 2000;;

let kit_asm_witnesses (asl:(string * thm) list) (w:term) =
  let vs0,bod0 = strip_exists w in
  if vs0 = [] then failwith "ASM_EXISTS_TAC: not an existential goal" else
  (* the bound variables renamed apart from everything else *)
  let avoid = kit_goal_frees (asl,w) in
  let vs = kit_variants avoid vs0 in
  let bod = vsubst (zip vs vs0) bod0 in
  let cjs = conjuncts bod in
  let facts = map concl (flat (map (CONJUNCTS o snd) asl)) in
  let head t = try fst(strip_comb t) with Failure _ -> t in
  let same_head p f =
    let hp = head p and hf = head f in
    is_var hp || hp = hf in
  let extend theta c' rem f =
    let lconsts = subtract (frees c') rem in
    let _,ti,tyi = term_match lconsts c' f in
    if exists (fun (ty,v) -> ty <> v) tyi || exists (fun (_,v) -> not (mem v rem)) ti
    then failwith "extend" else ti @ theta in
  let score theta =
    itlist (fun c n ->
      let c' = vsubst theta c in
      if exists (fun v -> vfree_in v c') vs then n
      else if exists (aconv c') facts then n + 1 else n) cjs 0 in
  let ncj = length cjs in
  let best = ref (-1,[]) and budget = ref (!kit_exists_budget) in
  let rec dfs theta cs =
    if !budget <= 0 || fst !best >= ncj then () else
    (decr budget;
     match cs with
       [] -> let s = score theta in if s > fst !best then best := (s,theta)
     | c::rest ->
         let c' = vsubst theta c in
         let rem = filter (fun v -> vfree_in v c') vs in
         if rem = [] then dfs theta rest else
         (do_list (fun f ->
            if same_head c' f then
              match (try Some (extend theta c' rem f) with Failure _ -> None) with
                Some theta' -> dfs theta' rest
              | None -> ()) facts;
          dfs theta rest)) in
  dfs [] cjs;
  let theta = snd !best in
  if theta = [] then failwith "ASM_EXISTS_TAC: no conjunct matches an assumption" else
  (* back to the goal's own bound variables *)
  map (fun (t,v) -> t, assoc v (zip vs vs0)) theta;;

let ASM_EXISTS_TAC : tactic = fun (asl,w as g) ->
  let theta = kit_asm_witnesses asl w in
  (EXISTS_INST_TAC theta THEN KIT_DROP_ASM_CONJUNCTS_TAC) g;;

(* ASM_EXISTS_SEARCH_TAC: the search above (the kit's ASM_EXISTS_TAC of      *)
(* release 015).  ASM_EXISTS_TAC is CakeML's asm_exists_tac (misc/           *)
(* preamble.sml: first_assum (part_match_exists_tac (hd o strip_conj) o      *)
(* concl), HOL4 Tactic.sml): the first conjunct of the body of ?xs. c1 /\    *)
(* .. /\ cn is matched (first order, the goal's other variables fixed) with  *)
(* an assumption, newest first; the xs it binds get those values, the other  *)
(* xs stay existential in their order, and the conjunct stays in the goal.   *)
(* Fails if no assumption matches the first conjunct.                        *)
let ASM_EXISTS_SEARCH_TAC : tactic = ASM_EXISTS_TAC;;

let kit_hol4_asm_exists_tac : tactic = fun (asl,w as g) ->
  let vs,b = strip_exists w in
  let c = hd (conjuncts b) in
  let constvars = subtract (frees c) vs in
  let try_asm (_,th) =
    let ti,tyi = kit_fo_match [] constvars c (concl th) in
    if exists (fun (ty,v) -> not (ty = v)) tyi then failwith "ASM_EXISTS_TAC: type" else
    EXISTS_INST_TAC (filter (fun (_,v) -> mem v vs) ti) g in
  try tryfind try_asm asl
  with Failure _ -> failwith "ASM_EXISTS_TAC: no assumption matches the first conjunct";;

let ASM_EXISTS_TAC : tactic = fun g ->
  if kit_hol4_on "exists" then kit_hol4_asm_exists_tac g else ASM_EXISTS_SEARCH_TAC g;;

(* ------------------------------------------------------------------------- *)
(* IRULE_AT pos th (HOL4 irule_at): for a goal ?vs. c1 /\ ... /\ cn, unify   *)
(* the conclusion of th (!xs. a1 ==> ... ==> c, conjunctions in the         *)
(* antecedents curried) with the conjunct selected by pos, and replace it   *)
(* by th's antecedents; variables of vs instantiated by the unification     *)
(* disappear, variables of xs that are left become existential.  Positions  *)
(* as in HOL4: Any (the whole goal, as IRULE, else the first conjunct that  *)
(* unifies), Pos hd, Pos last, Pos (el n) (a function choosing a conjunct   *)
(* from the list), Pat `pattern` (the first conjunct the pattern matches),  *)
(* Concl (the whole goal: IRULE th).                                         *)
(* ------------------------------------------------------------------------- *)

type match_position = Any | Pos of (term list -> term) | Pat of term | Concl;;

(* the type variables of th that may be instantiated (those not in its      *)
(* hypotheses, e.g. those of a library theorem), renamed apart from the      *)
(* goal's; the type variables of the hypotheses (of an assumption) are fixed *)
let kit_fresh_tyvars (g:goal) (th:thm) =
  let gtys = itlist (fun v acc -> union (type_vars_in_term v) acc) (kit_goal_frees g)
                    (type_vars_in_term (snd g)) in
  let htys = itlist (union o type_vars_in_term) (hyp th) [] in
  let tys = subtract (type_vars_in_term (concl th)) htys in
  let bad = intersect tys gtys in
  if bad = [] then th else
  INST_TYPE (map (fun ty -> mk_vartype("?kit_" ^ dest_vartype ty), ty) bad) th;;

(* the parts of th: its universally quantified variables (renamed apart    *)
(* from avoid), the theorem with them free and the antecedents undischarged *)
(* (hypotheses), the antecedents in order, the conclusion                   *)
let kit_rule_parts (avoid:term list) (th:thm) =
  let rec strip th xs ants =
    let c = concl th in
    if is_forall c then
      let v,_ = dest_forall c in
      let v' = variant (avoid @ xs @ freesl (concl th :: hyp th)) v in
      strip (SPEC v' th) (xs @ [v']) ants
    else if is_imp c then
      let a,_ = dest_imp c in
      if is_conj a then strip (CONV_RULE (REWR_CONV (GSYM IMP_IMP)) th) xs ants
      else strip (UNDISCH th) xs (ants @ [a])
    else th,xs,ants in
  strip th [] [];;

(* unification of the types and then the terms (variables vars instantiable) *)
let kit_unify (vars:term list) (fixed_tys:hol_type list) (t1:term) (t2:term) =
  let rec tyu t1 t2 tyi =
    match t1,t2 with
      Var(_,ty1),_ when mem t1 vars -> type_unify ty1 (type_of t2) tyi
    | _,Var(_,ty2) when mem t2 vars -> type_unify (type_of t1) ty2 tyi
    | Comb(f1,x1),Comb(f2,x2) -> tyu f1 f2 (tyu x1 x2 tyi)
    | Abs(v1,b1),Abs(v2,b2) -> tyu b1 b2 (type_unify (type_of v1) (type_of v2) tyi)
    | Const(n1,ty1),Const(n2,ty2) -> if n1 = n2 then type_unify ty1 ty2 tyi
                                     else failwith "kit_unify"
    | Var(n1,ty1),Var(n2,ty2) -> if n1 = n2 then type_unify ty1 ty2 tyi
                                 else failwith "kit_unify"
    | _ -> failwith "kit_unify" in
  let tyi = tyu t1 t2 [] in
  let tyi = map (fun (ty,v) -> type_subst tyi ty,v) tyi in
  if exists (fun (ty,v) -> mem v fixed_tys && ty <> v) tyi then failwith "kit_unify: type" else
  let vars' = map (inst tyi) vars in
  let t1' = inst tyi t1 and t2' = inst tyi t2 in
  let _,ti,_ = term_unify vars' t1' t2' in
  let s1 = vsubst ti t1' and s2 = vsubst ti t2' in
  if not (aconv s1 s2) then failwith "kit_unify: no unifier" else
  tyi,ti;;

let rec kit_conj_leaves tm =
  if is_conj tm then kit_conj_leaves (lhand tm) @ kit_conj_leaves (rand tm) else [tm];;

(* the n theorems of |- t1 /\ ... /\ tn (right nested, as list_mk_conj) *)
let rec kit_conj_split n th =
  if n <= 1 then [th] else CONJUNCT1 th :: kit_conj_split (n-1) (CONJUNCT2 th);;

(* rebuild a conjunction with the shape of tree from theorems for its leaves *)
let kit_rebuild_tree (tree:term) (ths:thm list) : thm =
  let rec go tm ths =
    if is_conj tm then
      let l,r = dest_conj tm in
      let lth,ths' = go l ths in
      let rth,ths'' = go r ths' in
      CONJ lth rth,ths''
    else match ths with th::rest -> th,rest | [] -> failwith "kit_rebuild_tree" in
  match go tree ths with th,[] -> th | _ -> failwith "kit_rebuild_tree";;

let rec kit_chooses (a:term) (th:thm) =
  if is_exists a then
    let v,inner = dest_exists a in CHOOSE (v,ASSUME a) (kit_chooses inner th)
  else th;;

let kit_irule_at (pos:match_position) (th0:thm) : tactic = fun (asl,w as g) ->
  let vs0,bod0 = strip_exists w in
  let avoid0 = kit_goal_frees g in
  let vs = kit_variants (avoid0 @ freesl (concl th0 :: hyp th0)) vs0 in
  let bod = vsubst (zip vs vs0) bod0 in
  let leaves = kit_conj_leaves bod in
  let n = length leaves in
  let th1 = kit_fresh_tyvars g th0 in
  let thf,xs,ants = kit_rule_parts (avoid0 @ vs) th1 in
  let c = concl thf in
  let fixed_tys = itlist (fun v acc -> union (type_vars_in_term v) acc) avoid0
                         (itlist (union o type_vars_in_term) (hyp th1)
                                 (type_vars_in_term w)) in
  let try_leaf i =
    let tyi,ti = kit_unify (vs @ xs) fixed_tys c (el i leaves) in i,tyi,ti in
  let i,tyi,ti =
    match pos with
      Any -> tryfind try_leaf (0--(n-1))
    | Pos f -> let l = f leaves in
               let i = try index l leaves with Failure _ -> failwith "IRULE_AT: Pos" in
               try_leaf i
    | Pat p -> let i = try index (find (fun l -> can (term_match [] p) l) leaves) leaves
                       with Failure _ -> failwith "IRULE_AT: Pat" in
               try_leaf i
    | Concl -> failwith "IRULE_AT: Concl" in
  (* the instantiated theorem: its hypotheses and the antecedents |- leaf i *)
  let thi = INST ti (INST_TYPE tyi thf) in
  let sub t = vsubst ti (inst tyi t) in
  let ants' = map sub ants and leaves' = map sub leaves in
  let xs' = map (inst tyi) xs in
  let bound v = exists (fun (_,x) -> x = v) ti in
  let before,rest = chop_list i leaves' in
  let after = tl rest in
  let new_leaves = before @ ants' @ after in
  let nb = if new_leaves = [] then cake_true_tm else list_mk_conj new_leaves in
  let ws = filter (fun v -> not (bound v) && vfree_in v nb) (vs @ xs') in
  let w' = list_mk_exists(ws,nb) in
  let vals = map (fun v -> try rev_assoc v ti with Failure _ -> v) vs in
  let wren = list_mk_exists(vs,bod) in
  let just thn =
    let lths = if new_leaves = [] then []
               else kit_conj_split (length new_leaves) (ASSUME nb) in
    let bths,rest = chop_list (length before) lths in
    let aths,aths' = chop_list (length ants') rest in
    let ci = itlist PROVE_HYP aths thi in
    let thbody = kit_rebuild_tree bod (bths @ [ci] @ aths') in
    let thw = kit_exists_build wren vals thbody in
    let thw' = PROVE_HYP thn (kit_chooses w' thw) in
    EQ_MP (ALPHA (concl thw') w) thw' in
  if nb = cake_true_tm then
    let thn = kit_exists_build w' ws TRUTH in
    (null_meta,[],fun _ _ -> just thn)
  else (null_meta,[asl,w'],fun _ thl -> just (hd thl));;

(* the free variables of th that are not free in its hypotheses can be     *)
(* instantiated too (GEN_ALL, as IRULE does), when the unification with     *)
(* them fixed fails (the legacy mode's IRULE_AT; HOL4's is below)            *)
let kit_irule_at_gen (pos:match_position) (th:thm) : tactic = fun g ->
  try kit_irule_at pos th g with Failure _ as e ->
  let th' = GEN_ALL th in
  if concl th' = concl th then raise e else
  try let r = kit_irule_at pos th' g in kit_note "IRULE_AT GEN_ALL"; r
  with Failure _ -> raise e;;

let IRULE_AT (pos:match_position) (th:thm) : tactic =
  match pos with
    Concl -> IRULE th
  | Any -> IRULE th ORELSE kit_irule_at_gen Any th
  | _ -> kit_irule_at_gen pos th;;

(* ------------------------------------------------------------------------- *)
(* HOL4's irule_at (Tactic.sml: irule th, or goal_assum (resolve_then pos    *)
(* mp_tac th); resolve_then.sml, FullUnify.sml).  For the goal ?vs. b:       *)
(* - th is GEN_ALL'd (its type variables renamed apart from the goal's);     *)
(*   its quantifiers and antecedents are stripped, the quantified variables  *)
(*   renamed by name (x, x0, x1, ..: HOL4's gen_variant tmvar_vary) apart    *)
(*   from the variables of the goal and of th's hypotheses (fixed), and the  *)
(*   antecedents split into their conjuncts (existentials opened, renamed);  *)
(* - vs are renamed in the same way, and b split into its conjuncts with     *)
(*   their existentials opened;                                              *)
(* - the conjunct chosen by pos (Any: each in turn, after irule th; Pos f;   *)
(*   Pat p: each conjunct with a subterm that p matches, first order) is     *)
(*   unified with th's conclusion (first order, both sides, with types;      *)
(*   bound variables by position); for two variables the goal's gets th's;   *)
(* - the new goal is ?ws. a1 /\ .. /\ ak /\ c1 /\ .. /\ cm: th's antecedent  *)
(*   conjuncts, then the goal's other conjuncts, in order (a conjunct that   *)
(*   occurs again later dropped), ws its free variables that are not the     *)
(*   goal's, in HOL4's GEN_ALL order (Term.compare, the largest outermost);  *)
(*   with no conjunct left the goal is proved.                               *)
(* ------------------------------------------------------------------------- *)

(* first-order unification (HOL4's FullUnify.unify): the variables other     *)
(* than fixed and the type variables other than fixed_tys can be             *)
(* instantiated, on both sides; bound variables are compared by position;    *)
(* the type instantiation and the term instantiation (types instantiated),   *)
(* both complete                                                             *)
let kit_full_unify (fixed_tys:hol_type list) (fixed:term list) (t1:term) (t2:term)
    : (hol_type * hol_type) list * (term * term) list =
  let tyi = ref ([] : (hol_type * hol_type) list) in
  let ti = ref ([] : (term * term) list) in
  (* the common name of the binders at depth k: _v(n0 + k), apart from t1 and t2 *)
  let n0 = kit_genvar_index [t1; t2] in
  let rec occ_ty v ty = (ty = v) || (match ty with Tyapp(_,a) -> exists (occ_ty v) a | _ -> false) in
  let bind_ty v ty =
    if occ_ty v ty then failwith "kit_full_unify: type occurs" else
    let s = [ty,v] in
    tyi := (ty,v) :: map (fun (t,u) -> type_subst s t,u) !tyi;
    ti := map (fun (t,x) -> inst s t,inst s x) !ti in
  let rec unify_types ty1 ty2 =
    let ty1 = type_subst !tyi ty1 and ty2 = type_subst !tyi ty2 in
    if ty1 = ty2 then () else
    match ty1,ty2 with
      Tyvar _,_ when not (mem ty1 fixed_tys) -> bind_ty ty1 ty2
    | _,Tyvar _ when not (mem ty2 fixed_tys) -> bind_ty ty2 ty1
    | Tyapp(c1,a1),Tyapp(c2,a2) when c1 = c2 && length a1 = length a2 ->
        List.iter2 unify_types a1 a2
    | _ -> failwith "kit_full_unify: types" in
  let rec deref t =
    match t with
      Var(_,_) -> (match (try Some (rev_assoc t !ti) with Failure _ -> None) with
                     Some t' -> deref t'
                   | None -> t)
    | _ -> t in
  let rec full t =
    let t' = vsubst !ti t in if t' = t then t else full t' in
  let rec un bvs s1 s2 =
    let s1 = deref (inst !tyi s1) and s2 = deref (inst !tyi s2) in
    let s1,s2 = if is_var s1 then s1,s2 else if is_var s2 then s2,s1 else s1,s2 in
    match s1,s2 with
      Var(_,_),Var(_,_) ->
        if s1 = s2 then () else
        if mem s1 bvs || mem s2 bvs then failwith "kit_full_unify: bound" else
        if mem s1 fixed then
          (if mem s2 fixed then failwith "kit_full_unify: fixed" else ti := (s1,s2) :: !ti)
        else ti := (s2,s1) :: !ti
    | Var(_,_),_ ->
        if mem s1 fixed || mem s1 bvs then failwith "kit_full_unify: fixed" else
        if exists (fun b -> vfree_in b s2) bvs then failwith "kit_full_unify: bound" else
        if vfree_in s1 (full s2) then failwith "kit_full_unify: occurs" else
        ti := (s2,s1) :: !ti
    | Const(_,_),Const(_,_) -> if s1 = s2 then () else failwith "kit_full_unify: constants"
    | Comb(f1,x1),Comb(f2,x2) ->
        unify_types (type_of x1) (type_of x2);
        un bvs f1 f2; un bvs x1 x2
    | Abs(v1,b1),Abs(v2,b2) ->
        let gv = kit_mk_genvar(n0 + length bvs,type_of v1) in
        un (gv::bvs) (vsubst [gv,v1] b1) (vsubst [gv,v2] b2)
    | _ -> failwith "kit_full_unify" in
  unify_types (type_of t1) (type_of t2);
  un [] t1 t2;
  let tyi = !tyi in
  let ti = map (fun (t,v) -> full t,v) !ti in
  let s1 = vsubst ti (inst tyi t1) and s2 = vsubst ti (inst tyi t2) in
  if not (aconv s1 s2) then failwith "kit_full_unify: no unifier" else
  tyi,ti;;

(* the conjunction tree of a term with its existentials opened (HOL4's       *)
(* buildcth in resolve_then.sml): leaves, conjunctions, and existentials     *)
(* (the term, its bound variable, the new variable, the tree of the body)    *)
type kit_ctree =
    Kit_leaf of term
  | Kit_conj of kit_ctree * kit_ctree
  | Kit_ex of term * term * kit_ctree;;

let rec kit_buildtree (avoid:string list) (t:term) : kit_ctree * term list * string list =
  if is_conj t then
    let l,r = dest_conj t in
    let lt,lcs,av1 = kit_buildtree avoid l in
    let rt,rcs,av2 = kit_buildtree av1 r in
    Kit_conj(lt,rt),lcs @ rcs,av2
  else if is_exists t then
    let bv,bod = dest_exists t in
    let cnm = kit_tmvar_variant avoid (name_of bv) in
    let c = mk_var(cnm,type_of bv) in
    let st,cs,av1 = kit_buildtree (cnm::avoid) (vsubst [c,bv] bod) in
    Kit_ex(t,c,st),cs,av1
  else Kit_leaf t,[t],avoid;;

(* the theorem of the leaves |- t for a tree (CONJ, EXISTS)                  *)
let rec kit_tree_thm (lth:term -> thm) (t:kit_ctree) : thm =
  match t with
    Kit_leaf x -> lth x
  | Kit_conj(l,r) -> CONJ (kit_tree_thm lth l) (kit_tree_thm lth r)
  | Kit_ex(tm,c,st) -> EXISTS (tm,c) (kit_tree_thm lth st);;

let rec kit_tree_inst (f:term -> term) (t:kit_ctree) : kit_ctree =
  match t with
    Kit_leaf x -> Kit_leaf (f x)
  | Kit_conj(l,r) -> Kit_conj(kit_tree_inst f l,kit_tree_inst f r)
  | Kit_ex(tm,c,st) -> Kit_ex(f tm,f c,kit_tree_inst f st);;

(* HOL4's UDALL on th: the quantifiers and antecedents stripped (names as    *)
(* above); the theorem (antecedent conjuncts as hypotheses), its new         *)
(* variables, the antecedent conjuncts, the names used                       *)
let rec kit_udall (avoid:string list) (th:thm) (vs:term list) (cs:term list)
    : thm * term list * term list * string list =
  let c = concl th in
  if is_imp c then
    let l,_ = dest_imp c in
    let tr,lcs,avoid' = kit_buildtree avoid l in
    let lth = kit_tree_thm ASSUME tr in
    kit_udall avoid' (PROVE_HYP lth (UNDISCH th)) vs (cs @ lcs)
  else if is_forall c then
    let v,_ = dest_forall c in
    let n = kit_tmvar_variant avoid (name_of v) in
    let v' = mk_var(n,type_of v) in
    kit_udall (n::avoid) (SPEC v' th) (vs @ [v']) cs
  else th,vs,cs,avoid;;

let kit_hol4_irule_at_core (pos:match_position) (th0:thm) : tactic = fun (asl,w as g) ->
  let th1 = kit_hol4_gen_all (kit_fresh_tyvars g th0) in
  let h1 = hyp th1 in
  let fixed = union (freesl h1) (frees w) in
  let fixed_tys = itlist (union o type_vars_in_term) h1 (type_vars_in_term w) in
  let badnames = setify (map name_of fixed) in
  let th1u,_,cs1,nms1 = kit_udall badnames th1 [] [] in
  (* the goal: ?vs. b with vs renamed, b's tree                              *)
  let vs0,b0 = strip_exists w in
  let rec ren av l acc =
    match l with
      [] -> rev acc,av
    | v::r -> let n = kit_tmvar_variant av (name_of v) in
              ren (n::av) r (mk_var(n,type_of v)::acc) in
  let vs,nms2 = ren nms1 vs0 [] in
  let b = vsubst (zip vs vs0) b0 in
  let tree,cs2,_ = kit_buildtree nms2 b in
  let c1 = concl th1u in
  let try_leaf (t:term) =
    let tyi,ti = kit_full_unify fixed_tys fixed t c1 in
    let inst_t x = vsubst ti (inst tyi x) in
    (* (the justification is also built here, so that a failure is one of    *)
    (* the tactic, at this conjunct)                                         *)
    let thi = INST ti (INST_TYPE tyi th1u) in
    let t' = inst_t t in
    let cs1' = map inst_t cs1 and cs2' = map inst_t cs2 in
    let memc x l = exists (aconv x) l in
    let rec mkset l = match l with [] -> [] | a::r -> if memc a r then mkset r else a :: mkset r in
    let dh = filter (fun x -> not (memc x h1) &&
                              (memc x cs1' || (memc x cs2' && not (aconv x t'))))
                    (mkset (cs1' @ cs2')) in
    let d = if dh = [] then cake_true_tm else list_mk_conj dh in
    let ws = List.sort (fun a b -> kit_hol4_var_compare b a)
                       (filter (fun v -> not (mem v fixed)) (if dh = [] then [] else frees d)) in
    let w' = list_mk_exists(ws,d) in
    let just (thn:thm option) : thm =
      let dths = if dh = [] then [] else kit_conj_split (length dh) (ASSUME d) in
      let by_d x = let f = find (fun th -> aconv (concl th) x) dths in EQ_MP (ALPHA (concl f) x) f in
      let thi' = itlist (fun h th -> if memc h h1 then th else PROVE_HYP (by_d h) th)
                        (filter (fun h -> memc h cs1') (hyp thi)) thi in
      let leaf x =
        if aconv x t' then EQ_MP (ALPHA (concl thi') x) thi'
        else if memc x dh then by_d x
        else ASSUME x in
      let thb = kit_tree_thm leaf (kit_tree_inst inst_t tree) in
      let vals = map inst_t vs in
      let thw = kit_exists_build w vals (EQ_MP (ALPHA (concl thb) (vsubst (zip vals vs0) b0)) thb) in
      match thn with
        None -> thw
      | Some thn -> PROVE_HYP thn (kit_chooses w' thw) in
    if dh = [] then (let th = just None in (null_meta,[],fun _ _ -> th))
    else (ignore (just (Some (ASSUME w')));
          (null_meta,[asl,w'],fun _ thl -> just (Some (hd thl)))) in
  let n = length cs2 in
  let fail () = failwith "IRULE_AT: no unifier" in
  match pos with
    Any -> let rec doit i = if i >= n then fail () else
                            try try_leaf (el i cs2) with Failure _ -> doit (i+1) in
           doit 0
  | Pos f -> let t = (try f cs2 with Failure _ -> failwith "IRULE_AT: Pos") in
             (try try_leaf t with Failure _ -> fail ())
  | Pat p ->
      let rec doit i =
        if i >= n then fail () else
        let c = el i cs2 in
        if can (find_term (fun s -> can (kit_fo_match [] [] p) s)) c
        then (try try_leaf c with Failure _ -> doit (i+1))
        else doit (i+1) in
      doit 0
  | Concl -> IRULE th0 g;;

let kit_hol4_irule_at (pos:match_position) (th:thm) : tactic =
  match pos with
    Concl -> IRULE th
  | Any -> IRULE th ORELSE kit_hol4_irule_at_core Any th
  | _ -> kit_hol4_irule_at_core pos th;;

let kit_legacy_irule_at = IRULE_AT;;

let IRULE_AT (pos:match_position) (th:thm) : tactic = fun g ->
  if kit_hol4_on "irule_at" then kit_hol4_irule_at pos th g else kit_legacy_irule_at pos th g;;

(* HOL4 drule_at pos th: as DRULE th, but the antecedent of th matched with *)
(* an assumption is chosen by pos: Any (the first antecedent, in order, that *)
(* matches an assumption, newest assumption first), Pos hd, Pos last,       *)
(* Pos (el n) (n from 0), Pat `p` (the first antecedent p matches) or Concl *)
(* (the first antecedent).  The other antecedents stay, in order (curried). *)
(* The antecedents are those of th with every quantifier and implication    *)
(* stripped and conjunctions curried, as for IRULE_AT.                       *)

let kit_drule_parts (th:thm) =
  let th1 = GEN_ALL th in
  kit_rule_parts (thm_frees th1) th1;;

(* !xs. a_i ==> a_1 ==> .. (without a_i) .. ==> c *)
let kit_ants_first (thf:thm) (xs:term list) (ants:term list) (i:int) =
  let ai = el i ants in
  let others = filter (fun a -> not (a == ai)) ants in
  let others = if length others = length ants - 1 then others
               else (let b,a = chop_list i ants in b @ tl a) in
  GENL xs (DISCH ai (itlist DISCH others thf));;

let DRULE_AT (pos:match_position) (th:thm) : tactic = fun (asl,w as g) ->
  let thf,xs,ants = kit_drule_parts th in
  let n = length ants in
  if n = 0 then failwith "DRULE_AT: not an implication" else
  let idxs =
    match pos with
      Any -> 0--(n-1)
    | Concl -> [0]
    | Pos f -> let a = f ants in
               (try [index a ants] with Failure _ -> failwith "DRULE_AT: Pos")
    | Pat p -> (try [index (find (fun a -> can (term_match [] p) a) ants) ants]
                with Failure _ -> failwith "DRULE_AT: Pat") in
  let rules = map (fun i -> MATCH_MP (kit_ants_first thf xs ants i)) idxs in
  let try_asm (_,a) = tryfind (fun mp -> mp a) rules in
  MP_TAC (tryfind try_asm asl) g;;

(* ------------------------------------------------------------------------- *)
(* HOL4's drule family (Tactic.sml dGEN and dall_prim, mp_then.sml,          *)
(* Drule.sml MP_CANON and PART_MATCH').                                      *)
(*   MP_CANON th          HOL4's MP_CANON: every quantifier outermost (in    *)
(*                        order), the antecedents one conjunction:           *)
(*                        !x. a ==> !y. b ==> c  becomes  !x y. a /\ b ==> c *)
(*   DRULE th             drule: the first conjunct of the antecedent of     *)
(*                        MP_CANON (GEN_ALL th) matched (first order, one    *)
(*                        way) with an assumption, newest first; the         *)
(*                        conjuncts that are that assumption removed, the    *)
(*                        variables left quantified in their order; MP_TAC.  *)
(*                        !xs. a /\ b ==> !ck. c gives !xs' ck. b' ==> c';   *)
(*                        !xs. a ==> b1 ==> b2 ==> c gives                   *)
(*                        !xs'. b1' /\ b2' ==> c'.                           *)
(*   DXRULE th            dxrule: the assumption used is removed.            *)
(*   DRULE_THEN ttac th   drule_then (ttac instead of MP_TAC; if ttac fails, *)
(*                        the next assumption is tried).                     *)
(*   DRULE_AT pos th      drule_at: the conjunct chosen by pos (Any: each in *)
(*                        turn; Pos f; Pat p: each conjunct with a subterm   *)
(*                        that p matches; Concl: the conclusion against the  *)
(*                        negation of an assumption).                        *)
(*   DRULE_ALL th         drule_all: every conjunct in turn (backtracking    *)
(*                        over the assumptions), then MP_TAC of the result;  *)
(*   DRULE_ALL_THEN ttac th  drule_all_then.                                 *)
(* ------------------------------------------------------------------------- *)

let rec kit_right_imp_imp_forall_rule (th:thm) : thm =
  let w = concl th in
  if not (is_imp w) then th else
  let ant,conc = dest_imp w in
  if is_forall conc then
    let bv,_ = dest_forall conc in
    let bv' = kit_hol4_variant (thm_frees th) bv in
    GEN bv' (kit_right_imp_imp_forall_rule (DISCH ant (SPEC bv' (MP th (ASSUME ant)))))
  else if is_imp conc then
    let ant2,_ = dest_imp conc in
    let ct = mk_conj(ant,ant2) in
    let cth = ASSUME ct in
    kit_right_imp_imp_forall_rule (DISCH ct (MP (MP th (CONJUNCT1 cth)) (CONJUNCT2 cth)))
  else th;;

let rec MP_CANON (th:thm) : thm =
  let w = concl th in
  if is_forall w then
    let bv,_ = dest_forall w in
    let bv' = kit_hol4_variant (thm_frees th) bv in
    GEN bv' (MP_CANON (SPEC bv' th))
  else if is_imp w then
    let ant,_ = dest_imp w in
    kit_right_imp_imp_forall_rule (DISCH ant (MP_CANON (MP th (ASSUME ant))))
  else th;;

(* HOL4's PART_MATCH' f th t: the quantified variables of th specialised     *)
(* (renamed apart from the variables of t and of the hypotheses), the part f *)
(* of the body matched with t (first order, one way: the variables of the    *)
(* hypotheses fixed), the variables not instantiated quantified again in     *)
(* their order.  (The specialisation uses new variables, and only the        *)
(* variables left get HOL4's names: in HOL4's kernel a renamed variable      *)
(* cannot capture a bound one, so the names of th's inner binders stay as    *)
(* they are.)                                                                *)
let kit_part_match' (f:term -> term) (th:thm) (t:term) : thm =
  let hyps = hyp th in
  let hypfvs = freesl hyps in
  let hyptyvs = itlist (union o type_vars_in_term) hyps [] in
  let dontspec = union (frees t) hypfvs in
  (* the specialisation variables: fresh, apart from th, t and the hypotheses *)
  let vs0,_ = strip_forall (concl th) in
  let gs0 = kit_genvars (concl th :: t :: hyps) (map type_of vs0) in
  let vgs = zip vs0 gs0 and sth = SPECL gs0 th in
  (* HOL4's names (avSPEC_ALL: variants of the names, in order, avoiding     *)
  (* dontspec and the names chosen before)                                   *)
  let rec names avds l =
    match l with
      [] -> []
    | (v,g)::r -> let v' = kit_hol4_variant avds v in (v',g) :: names (v'::avds) r in
  let named = names dontspec vgs in
  let ti,tyi = kit_fo_match hyptyvs hypfvs (f (concl sth)) t in
  let sth' = INST ti (INST_TYPE tyi sth) in
  let bound = map snd ti in
  let left = filter (fun (_,g) -> not (mem (inst tyi g) bound)) named in
  let ren = map (fun (v',g) -> let g' = inst tyi g in mk_var(name_of v',type_of g'),g') left in
  GENL (map fst ren) (INST ren sth');;

(* T /\ t <=> t, t /\ T <=> t, F /\ t <=> F, t /\ F <=> F, T ==> t <=> t,    *)
(* ~T <=> F (a tuple, not theorem bindings of their own)                     *)
let kit_tidy_thms =
  CONJUNCT1 (SPEC_ALL AND_CLAUSES),
  CONJUNCT1 (CONJUNCT2 (SPEC_ALL AND_CLAUSES)),
  CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (SPEC_ALL AND_CLAUSES))),
  CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (SPEC_ALL AND_CLAUSES)))),
  CONJUNCT1 (SPEC_ALL IMP_CLAUSES),
  CONJUNCT1 (CONJUNCT2 NOT_CLAUSES);;

(* HOL4's EVERY_CONJ_CONV c: c on each conjunct of a conjunction tree, the   *)
(* conjuncts that become T dropped, a conjunct F makes it F                  *)
let kit_every_conj_conv : conv -> conv =
  let t_and,and_t,f_and,and_f,_,_ = kit_tidy_thms in
  let rec conv (c:conv) (tm:term) : thm =
    if is_conj tm then
      (LAND_CONV (conv c) THENC
       (fun t ->
          let l = lhand t in
          if l = cake_false_tm then REWR_CONV f_and t
          else if l = cake_true_tm then (REWR_CONV t_and THENC conv c) t
          else (RAND_CONV (conv c) THENC
                (fun t' -> let r = rand t' in
                           if r = cake_false_tm then REWR_CONV and_f t'
                           else if r = cake_true_tm then REWR_CONV and_t t'
                           else REFL t')) t)) tm
    else c tm in
  conv;;

(* the clean-up of mp_then after the match of th0 with |- t (rth): under the *)
(* quantifiers of !vs. a ==> c, the conjuncts of a that are t become T and   *)
(* go; c becomes T if it is t, F if it is the negation of t (or t is ~c);    *)
(* T ==> c becomes c                                                         *)
let kit_mp_then_tidy (rth:thm) (th0:thm) : thm =
  let _,_,_,_,kit_t_imp_thm,kit_not_t_thm = kit_tidy_thms in
  let t = concl rth in
  let eqt x = EQT_INTRO (EQ_MP (ALPHA t x) rth) in
  let c1 x = if aconv x t then eqt x else REFL x in
  let c2 x =
    if is_neg t then
      (if aconv x (dest_neg t) then EQF_INTRO (EQ_MP (ALPHA t (mk_neg x)) rth) else REFL x)
    else if aconv x t then eqt x
    else if is_neg x && aconv (dest_neg x) t then
      TRANS (AP_TERM (rator x) (eqt (dest_neg x))) kit_not_t_thm
    else REFL x in
  let body tm =
    let th1 = COMB2_CONV (RAND_CONV (kit_every_conj_conv c1)) c2 tm in
    let r = rand (concl th1) in
    if is_imp r && lhand r = cake_true_tm then TRANS th1 (REWR_CONV kit_t_imp_thm r) else th1 in
  let rec under tm = if is_forall tm then BINDER_CONV under tm else body tm in
  CONV_RULE under th0;;

(* HOL4's mp_then pos ttac th rth: th (MP_CANON of its GEN_ALL) used with    *)
(* the theorem rth at the position pos of its antecedent conjuncts; the      *)
(* result goes to ttac; when the match or ttac fails at a position, the      *)
(* next one (for Any and Pat) is tried                                       *)
let kit_mp_then (pos:match_position) (ttac:thm_tactic) (ith0:thm) : thm -> tactic =
  (* (MP_CANON once, when th is given: FIRST_ASSUM tries each assumption)    *)
  let ith = MP_CANON (kit_hol4_gen_all ith0) in
  fun (rth:thm) g ->
    let body = snd (strip_forall (concl ith)) in
    if not (is_imp body) then failwith "mp_then: not an implication" else
    let conjs tm = conjuncts (fst (dest_imp tm)) in
    let max = length (conjs body) in
    let t = concl rth in
    let m (sel:term -> term) (t:term) (k:unit -> goalstate) : goalstate =
      match (try Some (kit_mp_then_tidy rth (kit_part_match' sel ith t)) with Failure _ -> None) with
        None -> k ()
      | Some th -> (try ttac th g with Failure _ -> k ()) in
    let fail () = failwith "mp_then: no match" in
    match pos with
      Any -> let rec doit n = if n > max then fail ()
                              else m (fun tm -> el (n-1) (conjs tm)) t (fun () -> doit (n+1)) in
             doit 1
    | Pos f -> m (fun tm -> f (conjs tm)) t fail
    | Pat p ->
        let rec doit n =
          if n > max then fail () else
          m (fun tm -> let c = el (n-1) (conjs tm) in
                       if can (find_term (fun s -> can (kit_fo_match [] [] p) s)) c then c
                       else failwith "mp_then: Pat")
            t (fun () -> doit (n+1)) in
        doit 1
    | Concl -> m (fun tm -> snd (dest_imp tm)) (if is_neg t then dest_neg t else mk_neg t) fail;;

let kit_hol4_drule (th:thm) : tactic = FIRST_ASSUM (kit_mp_then (Pos hd) MP_TAC th);;

let kit_hol4_dxrule (th:thm) : tactic = FIRST_X_ASSUM (kit_mp_then (Pos hd) MP_TAC th);;

let kit_hol4_drule_then (ttac:thm_tactic) (th:thm) : tactic =
  FIRST_ASSUM (kit_mp_then (Pos hd) ttac th);;

let kit_hol4_drule_at (pos:match_position) (th:thm) : tactic =
  FIRST_ASSUM (kit_mp_then pos MP_TAC th);;

(* HOL4's dall_prim k first_assum th                                         *)
let rec kit_drule_all_gtcl (k:thm_tactic) (th:thm) : tactic = fun g ->
  if is_imp (snd (strip_forall (concl th)))
  then FIRST_ASSUM (kit_mp_then (Pos hd) (kit_drule_all_gtcl k) th) g
  else k th g;;

let DRULE_ALL_THEN (k:thm_tactic) (th:thm) : tactic = fun g ->
  if not (is_imp (snd (strip_forall (concl th)))) then failwith "DRULE_ALL: not an implication"
  else kit_drule_all_gtcl k th g;;

let kit_legacy_drule = DRULE
and kit_legacy_dxrule = DXRULE
and kit_legacy_drule_then = DRULE_THEN
and kit_legacy_drule_all = DRULE_ALL
and kit_legacy_drule_at = DRULE_AT;;

let DRULE (th:thm) : tactic = fun g ->
  if kit_hol4_on "drule" then kit_hol4_drule th g else kit_legacy_drule th g;;

let DXRULE (th:thm) : tactic = fun g ->
  if kit_hol4_on "drule" then kit_hol4_dxrule th g else kit_legacy_dxrule th g;;

let DRULE_THEN (ttac:thm_tactic) (th:thm) : tactic = fun g ->
  if kit_hol4_on "drule" then kit_hol4_drule_then ttac th g else kit_legacy_drule_then ttac th g;;

let DRULE_AT (pos:match_position) (th:thm) : tactic = fun g ->
  if kit_hol4_on "drule" then kit_hol4_drule_at pos th g else kit_legacy_drule_at pos th g;;

let DRULE_ALL (th:thm) : tactic = fun g ->
  if kit_hol4_on "drule" then DRULE_ALL_THEN MP_TAC th g else kit_legacy_drule_all th g;;

(* HOL4's goal_assum ttac (Tactical.sml): the goal ?vs. b is refuted, its    *)
(* negation given to ttac as !vs. b ==> F; ttac's goal (X ==> F) is then     *)
(* turned back (into ?vs'. c for X = !vs'. c ==> F, closed for X = F)        *)
(* (the tautologies a tuple, not theorem bindings of their own)              *)
let kit_goal_assum_thms =
  TAUT `~p <=> (p ==> F)`, TAUT `(p ==> F) <=> ~p`, TAUT `~(p ==> F) <=> p`,
  TAUT `~ ~p <=> p`, TAUT `(p ==> p) <=> T`, TAUT `p <=> (~p ==> F)`;;

let rec kit_ex_imp_f_conv (tm:term) : thm =
  let not_imp_f,_,_,_,_,_ = kit_goal_assum_thms in
  if is_neg tm && is_exists (dest_neg tm) then
    (REWR_CONV NOT_EXISTS_THM THENC BINDER_CONV kit_ex_imp_f_conv) tm
  else REWR_CONV not_imp_f tm;;

let rec kit_undo_conv (tm:term) : thm =
  let _,_,not_imp_f_elim,not_not,_,_ = kit_goal_assum_thms in
  if is_neg tm && is_forall (dest_neg tm) then
    (REWR_CONV NOT_FORALL_THM THENC BINDER_CONV kit_undo_conv) tm
  else (REWR_CONV not_imp_f_elim ORELSEC TRY_CONV (REWR_CONV not_not)) tm;;

let kit_goal_assum (ttac:thm_tactic) : tactic =
  let _,imp_f_not,_,_,p_imp_p,p_eq_not_imp_f = kit_goal_assum_thms in
  CONV_TAC (REWR_CONV p_eq_not_imp_f) THEN
  DISCH_THEN (fun nth -> ttac (CONV_RULE kit_ex_imp_f_conv nth)) THEN
  (CONV_TAC (REWR_CONV p_imp_p) ORELSE
   TRY (CONV_TAC (REWR_CONV imp_f_not THENC kit_undo_conv)));;

(* HOL4's goal_assum drule (about 585 uses in CakeML's scripts): the first   *)
(* conjunct of the goal ?xs. c1 /\ .. /\ cn matched (first order) with an    *)
(* assumption, newest first; the conjuncts that are then that assumption     *)
(* removed; the xs not instantiated stay existential, in their order.  (An   *)
(* implicational assumption is not used as a rule: FIRST_ASSUM (IRULE_AT     *)
(* (Pos hd)) does that, as HOL4's first_assum (irule_at (Pos hd)).)          *)
let GOAL_ASSUM_DRULE_TAC : tactic = fun g -> kit_goal_assum kit_hol4_drule g;;

(* ------------------------------------------------------------------------- *)
(* HOL4 recInduct ind: induction with a theorem !P. hyps ==> !x1 .. xn.     *)
(* P x1 .. xn, or one whose predicate takes a tuple, !P. hyps ==>            *)
(* !x1 .. xn. P (x1,..,xn) (an induction theorem of a function of a tuple), *)
(* or !P. hyps ==> !x. P x with x of a product type.  The goal must be      *)
(* !x1 .. xn y1 .. ym. t, with x1 .. xn of the types of P's arguments (of   *)
(* the components of x); P is instantiated to \x1 .. xn. !y1 .. ym. t      *)
(* (paired for a tuple) and the theorem is used with MATCH_MP_TAC.           *)
(* ------------------------------------------------------------------------- *)

let REC_IND_TAC (ind:thm) : tactic = fun (asl,w as g) ->
  let p,body = dest_forall (concl ind) in
  let cvs,papp = strip_forall (snd (dest_imp body)) in
  let pargs = snd (strip_comb papp) in
  let rec comps ty = match ty with
      Tyapp("prod",[a;b]) -> a :: comps b
    | _ -> [ty] in
  let vs,b = strip_forall w in
  if vs = [] then failwith "REC_IND_TAC: the goal is not universally quantified" else
  (* tupled: P takes one tuple; k: the number of goal variables it takes; *)
  (* split: !x. P x with x of a product type, the goal having components *)
  let tupled,k,split =
    match cvs,pargs with
      [v],[a] when a = v && length (comps (type_of v)) > 1 &&
                   type_of (hd vs) <> type_of v ->
        true,length (comps (type_of v)),true
    | _,[a] when length cvs > 1 -> true,length cvs,false
    | _ -> false,length cvs,false in
  if length vs < k then failwith "REC_IND_TAC: too few quantifiers in the goal" else
  let xs,ys = chop_list k vs in
  let inner = list_mk_forall(ys,b) in
  let pinst = if tupled then mk_gabs(end_itlist (curry mk_pair) xs,inner)
              else list_mk_abs(xs,inner) in
  let ith = ISPEC pinst ind in
  let rec split_n n tm =
    if n <= 1 then REFL tm
    else (REWR_CONV FORALL_PAIR_THM THENC BINDER_CONV (split_n (n-1))) tm in
  let ith = if split then CONV_RULE (RAND_CONV (split_n k)) ith else ith in
  (MP_TAC ith THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
   DISCH_THEN MATCH_MP_TAC) g;;

(* ------------------------------------------------------------------------- *)
(* HOL4 PairCases_on `x`: a variable x of a product type A1 # .. # An is     *)
(* replaced everywhere by a tuple (x0,..,x(n-1)) of new variables.           *)
(* ------------------------------------------------------------------------- *)

let PAIR_CASES_ON (x:term) : tactic = fun (asl,w as g) ->
  if not (is_var x) then failwith "PAIR_CASES_ON: not a variable" else
  let n,ty = dest_var x in
  let rec comps ty = match ty with
      Tyapp("prod",[a;b]) -> a :: comps b
    | _ -> [ty] in
  let tys = comps ty in
  if length tys < 2 then failwith "PAIR_CASES_ON: not of a product type" else
  let avoid = itlist (union o thm_frees o snd) asl (frees w) in
  let rec fresh av l i =
    match l with
      [] -> []
    | t::rest -> let v = kit_fresh_var av (mk_var(n ^ string_of_int i,t)) in
                 v :: fresh (v::av) rest (i+1) in
  let vs = fresh avoid tys 0 in
  let tup = end_itlist (curry mk_pair) vs in
  let rec projs t l =
    match l with
      [_] -> [t]
    | _::rest -> mk_icomb(mk_const("FST",[]),t) ::
                 projs (mk_icomb(mk_const("SND",[]),t)) rest
    | [] -> [] in
  let eth = prove(list_mk_exists(vs,mk_eq(x,tup)),
                  MAP_EVERY EXISTS_TAC (projs x vs) THEN REWRITE_TAC[PAIR]) in
  (MP_TAC eth THEN
   MAP_EVERY (fun v -> DISCH_THEN(X_CHOOSE_THEN v MP_TAC)) vs THEN
   DISCH_THEN(fun th -> CAKE_SUBST_ALL_TAC th)) g;;


(* HOL4 suff_tac t: show t ==> goal (first) and t (second) *)

let SUFF_TAC (t:term) : tactic = fun (asl,w) ->
  (null_meta,[asl,mk_imp(t,w); asl,t],
   fun i thl -> match thl with
                  [th1;th2] -> MP th1 th2
                | _ -> failwith "SUFF_TAC: justification");;

(* ------------------------------------------------------------------------- *)
(* Renaming by patterns (HOL4 rename1, rename, qmatch_asmsub_rename_tac,     *)
(* qmatch_goalsub_rename_tac).  The pattern is a string, parsed when the    *)
(* tactic runs, with the types of the goal's free variables (as HOL4 parses *)
(* its quotations in the goal's context); other types are found by matching. *)
(* Each _ is its own wildcard, and variables whose names start with _ are    *)
(* matched but not renamed.  A pattern variable that is matched to a goal    *)
(* variable renames it; matched to a bigger term, it replaces that term      *)
(* everywhere (generalising it, as in HOL4).                                 *)
(*   RENAME1 "pat"    HOL4 rename1: variables of pat that are free in the   *)
(*                    goal stand for themselves; the first match of pat in  *)
(*                    the goal, a whole assumption, a subterm of the goal,  *)
(*                    a subterm of an assumption (newest first) is used.    *)
(*   RENAME_TAC ["p1"; ...]  HOL4 rename: every variable of the patterns is *)
(*                    a new name (an old variable of that name is renamed   *)
(*                    apart); the patterns are matched in turn, with        *)
(*                    backtracking.                                         *)
(*   MATCH_ASMSUB_RENAME_TAC "pat", MATCH_GOALSUB_RENAME_TAC "pat"  as      *)
(*                    RENAME1, matching only subterms of the assumptions or *)
(*                    of the goal.                                          *)
(*   QEXISTS_TAC "t", QSUFF_TAC "t"  HOL4 qexists_tac, qsuff_tac: EXISTS_TAC *)
(*                    and SUFF_TAC with the term parsed in the goal context. *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Parsing the strings of the q-tactics.                                     *)
(*                                                                           *)
(* OCaml string literals: a backslash followed by a space is a space, and a  *)
(* backslash at the end of a line continues the string on the next line      *)
(* (dropping the leading blanks there), so a conjunction a /\ b written      *)
(* with a space or a line end after /\ reaches the kit as a / b or a /b.     *)
(* The parser then reads real division, and the typechecker fails with a     *)
(* message that does not point there (= has type A->A->bool, or find, HOL    *)
(* Light's message for a type error at an overloaded symbol such as /).  So  *)
(* a string with a lone / (a token / or a symbol token starting with /,      *)
(* other than /\) is read first with /\ in its place, then as it is; a       *)
(* warning names the string when the first reading is used.  (Real           *)
(* division in a q-string: real_div x y.)                                    *)
(*                                                                           *)
(* The free variables of the goal type the names of the string, as HOL4's    *)
(* parse_in_context does.  A goal can have two free variables of one name    *)
(* and different types (case splits name new variables after old ones of     *)
(* other types); a name then gets the type of the first in kit_goal_frees    *)
(* (newest assumption first, the goal last).  When the string does not       *)
(* typecheck that way, the other choices for such names are tried; for a     *)
(* pattern (QPAT_X_ASSUM, RENAME1, ...), names whose goal type conflicts     *)
(* with the pattern are then read as pattern variables.  A string that       *)
(* typechecks at once is read exactly as before.  The failure message        *)
(* gives hints (lone /, OCaml escapes such as \n in a lambda, names with     *)
(* several types in the goal).                                               *)
(* ------------------------------------------------------------------------- *)

let kit_q_is_slash (t:lexcode) =
  match t with
    Ident s -> String.length s >= 1 && s.[0] = '/' && s <> "/\\" &&
               (s = "/" || not (exists (fun (n,_) -> n = s) (infixes())))
  | _ -> false;;

(* the tokens with each lone / (or /-prefixed symbol token) read as /\       *)
let kit_q_unslash (toks:lexcode list) : lexcode list option =
  if not (exists kit_q_is_slash toks) then None else
  Some (flat (map (fun t ->
           match t with
             Ident s when kit_q_is_slash t ->
               Ident "/\\" :: (if String.length s = 1 then []
                               else lex (explode (String.sub s 1 (String.length s - 1))))
           | _ -> [t]) toks));;

(* hints for a failure message                                               *)
let kit_q_hints (s:string) (venv:(string*hol_type) list) (toks:lexcode list) (msg:string) =
  let n = String.length msg in
  let rec has_sub i = i + 6 <= n && (String.sub msg i 6 = "):find" || has_sub (i + 1)) in
  let h1 = if has_sub 0
           then [" (find: HOL Light's message for a type error at an overloaded symbol)"]
           else [] in
  let h2 = if exists kit_q_is_slash toks
           then [" (the string has a lone /: in an OCaml string /\\ before a space or " ^
                 "a line end loses its backslash; write /\\\\)"]
           else [] in
  let ctrl c = c = '\n' || c = '\t' || c = '\b' || c = '\r' in
  let lambda_after i =
    (* a control character followed by names and a dot: \n. or \t x. *)
    let j = ref (i + 1) in
    while !j < String.length s && (s.[!j] = ' ' || isalnum (String.make 1 s.[!j])) do incr j done;
    !j < String.length s && s.[!j] = '.' in
  let h3 = if exists (fun i -> ctrl s.[i] && lambda_after i) (0--(String.length s - 1))
           then [" (an OCaml escape such as \\n, \\t, \\b or \\r in the string, " ^
                 "e.g. a lambda \\n.: write \\\\n)"]
           else [] in
  let names = setify (mapfilter (fun t -> match t with Ident x -> x | _ -> fail()) toks) in
  let amb = filter (fun x -> length (filter (fun (m,_) -> m = x) venv) > 1) names in
  let h4 = map (fun x -> " (the goal has free variables " ^ x ^ " of types " ^
                  String.concat ", " (map (fun (_,ty) -> string_of_type ty)
                                         (filter (fun (m,_) -> m = x) venv)) ^ ")") amb in
  msg ^ String.concat "" (h1 @ h2 @ h3 @ h4);;

(* a match in a q-string is compiled into case constants, as cake_def and    *)
(* CASE_TERM do (the goals have case constants); set in pmatch.ml            *)
let kit_q_compile_matches = ref (fun (t:term) -> t);;

let kit_has_match (tm:term) =
  can (find_term (fun t -> is_const t && fst(dest_const t) = "_MATCH")) tm;;

(* one reading: the tokens typechecked with the variables venv (name, type)  *)
(* typed, as a term of type ty (if given); quiet: type invention without     *)
(* error or warning (the patterns); want_bool: the term must be a boolean    *)
(* or of a type variable (patterns of assumptions); a syntax error is a      *)
(* failure here (HOL Light's parser raises Noparse)                          *)
let kit_q_attempt (s:string) (venv:(string*hol_type) list) (ty:hol_type option)
                  (quiet:bool) (want_bool:bool) (toks:lexcode list) : term =
  let ptm,l = try parse_preterm toks with Noparse -> failwith "syntax error (Noparse)" in
  if l <> [] then failwith "unparsed input" else
  let pv = map (fun (n,t) -> n,pretype_of_type t) venv in
  let ptm' = match ty with Some t -> Typing(ptm,pretype_of_type t) | None -> ptm in
  let tm = if quiet then with_quiet_type_invention (fun p -> cake_preterm_to_term s pv p) ptm'
           else cake_preterm_to_term s pv ptm' in
  let tm = if kit_has_match tm then !kit_q_compile_matches tm else tm in
  if want_bool && not (type_of tm = bool_ty) && not (is_vartype (type_of tm))
  then failwith "not a boolean term" else tm;;

let kit_q_max_choices = ref 64;;

(* the readings of the string s in the context of the variables vars (see    *)
(* above), in order: for each token list (with /\ for a lone / first, then   *)
(* as written), the goal's types, then the other types of names that have    *)
(* several in the goal, then (patterns only) with the names whose goal type  *)
(* conflicts as pattern variables.  Each is a thunk (nothing is parsed       *)
(* before it is needed), with a note: the first reading has none             *)
let kit_q_readings (vars:term list) (ty:hol_type option) (quiet:bool) (want_bool:bool)
                   (s:string) : lexcode list * (string * (unit -> term)) list =
  let toks = flat (map cake_wild_tokens (lex (explode s))) in
  let venv0 = map dest_var vars in
  let attempt venv toks () = kit_q_attempt s venv ty quiet want_bool toks in
  let names = setify (mapfilter (fun t -> match t with Ident x -> x | _ -> fail()) toks) in
  let amb = filter (fun x -> length (filter (fun (m,_) -> m = x) venv0) > 1) names in
  let rest = filter (fun (m,_) -> not (mem m amb)) venv0 in
  let alts = map (fun x -> filter (fun (m,_) -> m = x) venv0) amb in
  let combos = itlist (fun alt acc -> flat (map (fun e -> map (fun c -> e :: c) acc) alt))
                      alts [[]] in
  let combos = if length combos > !kit_q_max_choices
               then fst (chop_list !kit_q_max_choices combos) else combos in
  let choices = map (fun c -> c @ rest) (tl combos) in
  let drop_conflicts first_ok toks () =
    if !first_ok then failwith "kit_q_readings: no conflict" else
    let ctx = filter (fun x -> exists (fun (m,_) -> m = x) venv0) names in
    let without d = filter (fun (m,_) -> not (mem m d)) venv0 in
    let ok d = can (attempt (without d) toks) () in
    let rec grow d l = match l with
        [] -> None
      | x::r -> let d' = d @ [x] in if ok d' then Some d' else grow d' r in
    match grow [] ctx with
      None -> failwith "kit_q_readings"
    | Some d ->
        let d' = itlist (fun x d -> let d2 = filter (fun y -> not (y = x)) d in
                                    if ok d2 then d2 else d) d d in
        attempt (without d') toks () in
  let of_toks note toks =
    let first_ok = ref false in
    (note,(fun () -> let t = attempt venv0 toks () in first_ok := true; t)) ::
    map (fun venv -> note ^ "other type of a name with several",attempt venv toks) choices @
    (if quiet && names <> [] then
       [note ^ "conflicting names as pattern variables",drop_conflicts first_ok toks]
     else []) in
  toks,
  (match kit_q_unslash toks with
     None -> of_toks "" toks
   | Some toks' -> of_toks "slash; " toks' @ of_toks "" toks);;

(* the first reading that parses (and the notes and warnings of a fallback)  *)
let kit_q_report (s:string) (note:string) =
  if note <> "" then
   (kit_note ("q-string: " ^ note ^ ": " ^ s);
    let n = String.length note in
    if n >= 5 && String.sub note 0 5 = "slash" then
      warn true ("q-string read with /\\ for a lone / (OCaml drops the backslash of " ^
                 "/\\ before a space or a line end): " ^ s));;

(* the messages of the failed readings with the goal's types (as written     *)
(* first, then with /\ for /), with hints                                    *)
let kit_q_failure (s:string) (vars:term list) (toks:lexcode list) (errs:(string*string) list) =
  let main = map snd (filter (fun (n,_) -> n = "") errs)
  and sl = map (fun (_,m) -> "with /\\ for /: " ^ m) (filter (fun (n,_) -> n = "slash; ") errs) in
  failwith (kit_q_hints s (map dest_var vars) toks (String.concat "; " (main @ sl)));;

let kit_q_parse (vars:term list) (ty:hol_type option) (quiet:bool) (want_bool:bool)
                (s:string) : term =
  let toks,rs = kit_q_readings vars ty quiet want_bool s in
  let rec go l errs =
    match l with
      [] -> kit_q_failure s vars toks (rev errs)
    | (note,f)::rest ->
        match (try Ok (f ()) with Failure m -> Error m) with
          Ok t -> kit_q_report s note; t
        | Error m -> go rest ((note,m) :: errs) in
  go rs [];;

(* parse s with the free variables vars typed (other types invented) *)
let kit_parse_in (vars:term list) (s:string) : term =
  kit_q_parse vars None true false s;;

(* the same, for a pattern of an assumption (boolean)                        *)
let kit_parse_asm_pat (vars:term list) (s:string) : term =
  kit_q_parse vars None true true s;;

(* parse s with the free variables vars typed, as a term of type ty *)
let kit_parse_typed (vars:term list) (ty:hol_type) (s:string) : term =
  kit_q_parse vars (Some ty) false false s;;

(* HOL4 qexists_tac and qsuff_tac: the term is a string parsed in the goal's *)
(* context (its free variables have the goal's types, the witness the type  *)
(* of the existential variable), so it needs no type annotations            *)
let QEXISTS_TAC (s:string) : tactic = fun (asl,w as g) ->
  let v,_ = try dest_exists w with Failure _ -> failwith "QEXISTS_TAC: not an existential" in
  EXISTS_TAC (kit_parse_typed (kit_goal_frees g) (type_of v) s) g;;

let QSUFF_TAC (s:string) : tactic = fun g ->
  SUFF_TAC (kit_parse_typed (kit_goal_frees g) bool_ty s) g;;

(* HOL4 qpat_x_assum and qpat_assum: the first assumption (newest first)    *)
(* that the pattern matches is given to the theorem-tactic (QPAT_X_ASSUM    *)
(* removes it first); the pattern is a string parsed in the goal context,   *)
(* its variables that are free in the goal stand for themselves, the others *)
(* match anything, each _ is a wildcard, e.g. QPAT_X_ASSUM "f _ = _" MP_TAC. *)
(* HOL4 qspec_then and qspecl_then: SPEC with the terms parsed              *)
(* in the goal context, typed by the bound variables (ISPEC if their types  *)
(* have type variables): FIRST_X_ASSUM (QSPEC_THEN "ck" MP_TAC).            *)

(* the readings of the pattern are tried in order (see                       *)
(* kit_q_readings): the first that matches an assumption is used, so a       *)
(* name of several goal variables is also tried at its other types; a        *)
(* pattern that does not parse fails with its parse error                    *)
let kit_qpat_select_gen (want_bool:bool) (s:string) ((asl,w) as g:goal)
                        (found:term * term list -> 'a option) : 'a =
  let fr = kit_goal_frees g in
  let toks,rs = kit_q_readings fr None true want_bool s in
  let rec go l errs parsed =
    match l with
      [] -> if parsed then failwith ("QPAT: no assumption matches " ^ s)
            else kit_q_failure s fr toks (rev errs)
    | (note,f)::rest ->
        match (try Ok (f ()) with Failure m -> Error m) with
          Error m -> go rest ((note,m) :: errs) parsed
        | Ok pat ->
            match found (pat,intersect (frees pat) fr) with
              Some r -> kit_q_report s note; r
            | None -> go rest errs true in
  go rs [] false;;

let kit_qpat_select s g found = kit_qpat_select_gen true s g found;;

(* the pattern and its fixed variables: the first reading that matches an    *)
(* assumption, else the first that parses (IGNASM; a pattern of any type,    *)
(* as before)                                                                *)
let kit_qpat (s:string) ((asl,w) as g:goal) =
  let first = ref None in
  try kit_qpat_select_gen false s g (fun (pat,fixed) ->
        (if !first = None then first := Some (pat,fixed));
        if exists (fun (_,th) -> can (term_match fixed pat) (concl th)) asl
        then Some (pat,fixed) else None)
  with Failure _ as e -> (match !first with Some r -> r | None -> raise e);;

let kit_qpat_find (s:string) ((asl,w) as g:goal) =
  kit_qpat_select s g (fun (pat,fixed) ->
    let ok th = can (term_match fixed pat) (concl th) in
    let rec split acc l =
      match l with
        [] -> None
      | (_,th as a)::rest -> if ok th then Some (th,List.rev_append acc rest)
                             else split (a::acc) rest in
    split [] asl);;

let QPAT_X_ASSUM (s:string) (ttac:thm_tactic) : tactic = fun (asl,w as g) ->
  let th,asl' = kit_qpat_find s g in ttac th (asl',w);;

let QPAT_ASSUM (s:string) (ttac:thm_tactic) : tactic = fun g ->
  let th,_ = kit_qpat_find s g in ttac th g;;

(* HOL4's PAT_X_ASSUM and PAT_ASSUM (Q.sml with Q_TAC0, Tactical.sml): for   *)
(* each reading of the pattern in turn, FIRST_X_ASSUM / FIRST_ASSUM over the *)
(* assumptions that the pattern matches: ttac is tried on each, newest       *)
(* first, until it succeeds.  The assumptions are made plain first           *)
(* (CAKE_CLEAN_ASM_TAC), so that the pattern's fixed variables are those of  *)
(* the goal's terms and ttac gets ASSUME of the assumption, as in HOL4.      *)
let kit_hol4_qpat (remove:bool) (s:string) (ttac:thm_tactic) : tactic =
  CAKE_CLEAN_ASM_TAC THEN (fun (asl,w as g) ->
    let fr = kit_goal_frees g in
    let toks,rs = kit_q_readings fr None true true s in
    let last = ref None in
    let rec go l errs parsed =
      match l with
        [] -> (match !last with
                 Some e -> raise e
               | None -> if parsed then failwith ("QPAT: no assumption matches " ^ s)
                         else kit_q_failure s fr toks (rev errs))
      | (note,f)::rest ->
          match (try Ok (f ()) with Failure m -> Error m) with
            Error m -> go rest ((note,m) :: errs) parsed
          | Ok pat ->
              let fixed = intersect (frees pat) fr in
              let rec try_asms acc l =
                match l with
                  [] -> None
                | (_,th as a)::rest' ->
                    if can (term_match fixed pat) (concl th) then
                      let g' = if remove then (List.rev_append acc rest',w) else g in
                      (match (try Some (ttac th g') with Failure _ as e -> last := Some e; None) with
                         Some r -> kit_q_report s note; Some r
                       | None -> try_asms (a::acc) rest')
                    else try_asms (a::acc) rest' in
              match try_asms [] asl with
                Some r -> r
              | None -> go rest errs true in
    go rs [] false);;

let kit_legacy_qpat_x_assum = QPAT_X_ASSUM
and kit_legacy_qpat_assum = QPAT_ASSUM;;

let QPAT_X_ASSUM (s:string) (ttac:thm_tactic) : tactic = fun g ->
  if kit_hol4_on "qpat" then kit_hol4_qpat true s ttac g else kit_legacy_qpat_x_assum s ttac g;;

let QPAT_ASSUM (s:string) (ttac:thm_tactic) : tactic = fun g ->
  if kit_hol4_on "qpat" then kit_hol4_qpat false s ttac g else kit_legacy_qpat_assum s ttac g;;

(* for a bound variable with type variables, the term is parsed alone and  *)
(* ISPEC'd; if that invents type variables (QSPEC_THEN "[]" on !l:A list),  *)
(* it is parsed as a term of the variable's type first                       *)
let kit_invented_tyvars (t:term) =
  exists (fun ty -> let n = dest_vartype ty in String.length n > 0 && n.[0] = '?')
         (type_vars_in_term t);;

let QSPEC_THEN (s:string) (ttac:thm_tactic) (th:thm) : tactic = fun g ->
  let v,_ = try dest_forall (concl th) with Failure _ -> failwith "QSPEC_THEN: not universal" in
  let fr = kit_goal_frees g in
  if type_vars_in_term v = [] then ttac (SPEC (kit_parse_typed fr (type_of v) s) th) g
  else
    let t = kit_parse_in fr s in
    if not (kit_invented_tyvars t) then ttac (ISPEC t th) g else
    match (try Some (kit_parse_typed fr (type_of v) s) with Failure _ -> None) with
      Some t' -> (try let r = ttac (SPEC t' th) g in kit_note "QSPEC_THEN typed"; r
                  with Failure _ -> ttac (ISPEC t th) g)
    | None -> ttac (ISPEC t th) g;;

let QSPECL_THEN (sl:string list) (ttac:thm_tactic) (th:thm) : tactic =
  itlist (fun s k th -> QSPEC_THEN s k th) sl ttac th;;

(* HOL4 mode (item FREEUP): a name that no free variable of the goal has but  *)
(* a variable bound by the goal's leading universal quantifiers has names    *)
(* that variable (HOL4's find_subterm: free variables first, by name, then   *)
(* the leading quantifiers), which CASES_ON frees                            *)
let kit_freeup_name (s:string) ((asl,w) as g:goal) : term option =
  if not (kit_hol4 "FREEUP") then None else
  let n = String.trim s in
  if exists (fun v -> name_of v = n) (kit_visible_frees g) then None else
  try Some (find (fun v -> name_of v = n) (fst (strip_forall w))) with Failure _ -> None;;

(* HOL4 mode (item A14): a string that does not typecheck with the goal's    *)
(* free variables (a polymorphic constant whose type only the goal's subterm *)
(* fixes) is read with its types left open (invented), and taken as the      *)
(* first subterm of the goal, then of the assumptions (newest first), that   *)
(* it matches by an instantiation of those types (HOL4 parses Cases_on's     *)
(* term in the goal's context and finds it there)                            *)
let kit_q_typed_by_goal (fr:term list) (s:string) ((asl,w):goal) : term option =
  match (try Some (kit_parse_in fr s) with Failure _ -> None) with
    None -> None
  | Some t ->
      let tvs = type_vars_in_term t in
      let open_tys = filter (fun ty -> let n = dest_vartype ty in
                                       String.length n > 0 && n.[0] = '?') tvs in
      if open_tys = [] then None else
      let fixed_tys = subtract tvs open_tys and fixed = frees t in
      let matches u = can (kit_fo_match fixed_tys fixed t) u in
      let rec first l =
        match l with
          [] -> None
        | u::r -> (try Some (find_term matches u) with Failure _ -> first r) in
      match first (w :: map (concl o snd) asl) with
        None -> None
      | Some u -> let _,tyi = kit_fo_match fixed_tys fixed t u in Some (inst tyi t);;

(* HOL4 Cases_on `t`: CASES_ON with t parsed in the goal context, so that it *)
(* needs no annotation (QCASES_ON "res"); a type that cannot be inferred is *)
(* an error, as for any term (HOL4 mode: after the goal's subterms are       *)
(* tried, A14 above; a name of a bound variable: FREEUP above)               *)
(* a name of several free variables of the goal (of                          *)
(* different types) is the first in kit_goal_frees; when CASES_ON fails on   *)
(* it (no cases theorem for its type), the others are tried                  *)
let QCASES_ON (s:string) : tactic = fun g ->
  match kit_freeup_name s g with
    Some v -> kit_hol4_touch "FREEUP"; CASES_ON v g
  | None ->
  let fr = kit_goal_frees g in
  let tm = try kit_q_parse fr None false false s with Failure _ as e ->
             match (if kit_hol4 "A14" then kit_q_typed_by_goal fr s g else None) with
               Some t -> kit_hol4_touch "A14"; t
             | None -> raise e in
  try CASES_ON tm g with Failure _ as e ->
    let others = if is_var tm then
                   filter (fun v -> name_of v = name_of tm && not (v = tm)) fr
                 else [] in
    try tryfind (fun v -> let r = CASES_ON v g in
                          kit_note ("QCASES_ON: another variable " ^ s); r) others
    with Failure _ -> raise e;;

(* HOL4 last_assum, last_x_assum: FIRST_ASSUM and FIRST_X_ASSUM from the    *)
(* oldest assumption (often an induction hypothesis) to the newest           *)
let LAST_ASSUM (ttac:thm_tactic) : tactic = fun (asl,w as g) ->
  tryfind (fun (_,th) -> ttac th g) (rev asl);;

let LAST_X_ASSUM (ttac:thm_tactic) : tactic = fun (asl,w) ->
  tryfind (fun i -> let before,rest = chop_list i asl in
                    ttac (snd (hd rest)) (before @ tl rest,w))
          (rev (0--(length asl - 1)));;

let kit_is_uscore v = let n = fst(dest_var v) in String.length n > 0 && n.[0] = '_';;

(* the subterms of tm (pre-order) with the variables bound above them *)
let kit_subterms_ctx (tm:term) : (term * term list) list =
  let acc = ref [] in
  let rec go bvs t =
    acc := (t,bvs) :: !acc;
    match t with
      Comb(f,x) -> go bvs f; go bvs x
    | Abs(v,b) -> go (v::bvs) b
    | _ -> () in
  go [] tm; rev !acc;;

(* match pat (variables fixed are constants) against tm: the bindings of the *)
(* pattern variables that are not wildcards, type-instantiated              *)
let kit_rename_match (fixed:term list) (pat:term) (bvs:term list) (tm:term) =
  let _,ti,tyi = term_match fixed pat tm in
  let ti = map (fun (t,v) -> t,inst tyi v) ti in
  if exists (fun (t,_) -> exists (fun b -> vfree_in b t) bvs) ti
  then failwith "kit_rename_match: bound variable" else
  filter (fun (t,v) -> not (kit_is_uscore v) && not (t = v)) ti;;

(* rename the free variable or replace the term r by the variable l, in the *)
(* goal and the assumptions (l must be new to the goal)                      *)
let kit_rename_one ((r:term),(l:term)) : tactic = fun g ->
  if r = l then ALL_TAC g else
  if mem l (kit_goal_frees g) then failwith "kit_rename_one: name in use" else
  let ex = EXISTS (mk_exists(l,mk_eq(r,l)),r) (REFL r) in
  X_CHOOSE_THEN l (fun th -> SUBST_ALL_TAC th) ex g;;

(* the renamings of a list of bindings (value r, name l): residues first to  *)
(* fresh variables (so that bindings cannot interfere), then other free     *)
(* variables with one of the names renamed apart, then to the names         *)
let kit_rename_bindings (binds:(term * term) list) : tactic = fun g ->
  let binds = filter (fun (r,l) -> not (r = l)) binds in
  if binds = [] then ALL_TAC g else
  let gs = kit_genvars (let (asl,w) = g in
                        w :: flat (map (fun (_,th) -> concl th :: hyp th) asl) @
                        flat (map (fun (r,l) -> [r; l]) binds))
                       (map (fun (_,l) -> type_of l) binds) in
  let step1 = MAP_EVERY kit_rename_one (zip (map fst binds) gs) in
  let step2 = fun g ->
    let fr = kit_goal_frees g in
    let clash = filter (fun (_,l) -> mem l fr) binds in
    let avoid = ref (fr @ map snd binds) in
    MAP_EVERY (fun (_,l) ->
        let l' = variant !avoid l in avoid := l' :: !avoid; kit_rename_one (l,l'))
      clash g in
  let step3 = MAP_EVERY kit_rename_one (zip gs (map snd binds)) in
  (step1 THEN step2 THEN step3) g;;

(* the places to match, in HOL4's order: g (the goal), a (an assumption),   *)
(* sg and sa (their strict subterms), sg0 and sa0 (all their subterms)     *)
let kit_rename_places (sel:string list) ((asl,w):goal) =
  let asms = map (concl o snd) asl in
  let whole_g = if mem "g" sel then [w,[]] else []
  and whole_a = if mem "a" sel then map (fun a -> a,[]) asms else []
  and sub_g = if mem "sg" sel then tl (kit_subterms_ctx w)
              else if mem "sg0" sel then kit_subterms_ctx w else []
  and sub_a = if mem "sa" sel then flat (map (fun a -> tl (kit_subterms_ctx a)) asms)
              else if mem "sa0" sel then flat (map kit_subterms_ctx asms) else [] in
  whole_g @ whole_a @ sub_g @ sub_a;;

(* the first place where pat matches and k succeeds after the renaming *)
let kit_rename_with (sel:string list) (allbind:bool) (s:string) (k:tactic) : tactic =
  fun (asl,w as g) ->
    let fr = kit_goal_frees g in
    let pat = kit_parse_in (if allbind then [] else fr) s in
    let fixed = if allbind then [] else intersect (frees pat) fr in
    (* a bare variable as the pattern would stand for the whole goal (HOL4  *)
    (* replaces the goal by the variable); it fails                          *)
    if is_var pat && not (mem pat fixed) && not (kit_is_uscore pat) then
      failwith ("RENAME: the pattern is a bare variable (it would match the whole goal): " ^ s) else
    let rec try_places ps =
      match ps with
        [] -> failwith ("RENAME: no match for " ^ s)
      | (t,bvs)::rest ->
          (match (try Some (kit_rename_match fixed pat bvs t) with Failure _ -> None) with
             None -> try_places rest
           | Some binds ->
               (try (kit_rename_bindings binds THEN k) g
                with Failure _ -> try_places rest)) in
    try_places (kit_rename_places sel g);;

let RENAME1 (s:string) : tactic = kit_rename_with ["g";"a";"sg";"sa"] false s ALL_TAC;;

let MATCH_ASMSUB_RENAME_TAC (s:string) : tactic = kit_rename_with ["sa0"] false s ALL_TAC;;

let MATCH_GOALSUB_RENAME_TAC (s:string) : tactic = kit_rename_with ["sg0"] false s ALL_TAC;;

let RENAME_TAC (sl:string list) : tactic =
  itlist (fun s k -> kit_rename_with ["g";"a";"sg";"sa"] true s k) sl ALL_TAC;;

(* ------------------------------------------------------------------------- *)
(* HOL4's renaming tactics (Q.sml: make_rename_tac, wholeterm_rename_helper, *)
(* subterm_helper, genrename1_with_opt, kRENAME_TAC).  The assumptions are   *)
(* made plain first (CAKE_CLEAN_ASM_TAC: the goal's variables are those of   *)
(* its terms).  The pattern is matched first order (raw_match) at the        *)
(* places as above; the bindings of wildcards (names starting with _) are    *)
(* dropped first, and a place where a named pattern variable would get a     *)
(* term with a variable bound around the place is skipped.  The bindings     *)
(* are made in HOL4's order (markerLib.safe_inst_cmp: the largest term       *)
(* first, then Term.compare, then the name): each term is replaced           *)
(* everywhere by its pattern variable (primed if the name is in use), as     *)
(* CHOOSE_THEN SUBST_ALL_TAC (?v. t = v).  RENAME_TAC renames the goal's     *)
(* variables to new ones first (HOL4's gvarify), so its patterns name new    *)
(* variables only, and back after (primed where a pattern took the name).    *)
(* ------------------------------------------------------------------------- *)

(* the bindings (term, pattern variable) in HOL4's order, without wildcards  *)
let kit_safe_inst_sort (binds:(term * term) list) : (term * term) list =
  let binds = filter (fun (_,l) -> not (kit_is_uscore l)) binds in
  let cmp (r1,l1) (r2,l2) =
    let s1 = kit_term_size r1 and s2 = kit_term_size r2 in
    if s1 <> s2 then compare s2 s1 else
    let c = kit_hol4_term_compare r1 r2 in
    if c <> 0 then c else compare (name_of l1) (name_of l2) in
  List.stable_sort cmp binds;;

(* CHOOSE_THEN tac (?v'. r = v'), v' a variant of v avoiding the goal and r  *)
let kit_choose_eq_then (r:term) (v:term) (ttac:thm_tactic) : tactic = fun g ->
  let v' = kit_primed_var (union (kit_goal_frees g) (frees r)) v in
  let ex = EXISTS (mk_exists(v',mk_eq(r,v')),r) (REFL r) in
  (X_CHOOSE_THEN v' ttac ex THEN CAKE_CLEAN_ASM_TAC) g;;

let kit_hol4_rename_one ((r:term),(l:term)) : tactic =
  kit_choose_eq_then r l (fun th -> SUBST_ALL_TAC th);;

let kit_hol4_make_rename_tac (binds:(term * term) list) : tactic =
  MAP_EVERY kit_hol4_rename_one (kit_safe_inst_sort (filter (fun (r,l) -> not (r = l)) binds));;

(* the match of the pattern at a place (term, bound variables around it):    *)
(* the bindings of the named pattern variables (all of them, each without    *)
(* the bound variables), or failure                                          *)
let kit_hol4_place_match (fixed:term list) (pat:term) (nnamed:int) ((t,bvs):term * term list) =
  let ti,_ = kit_fo_match [] fixed pat t in
  let theta = filter (fun (r,l) -> not (kit_is_uscore l) &&
                                   not (exists (fun b -> vfree_in b r) bvs)) ti in
  if length theta <> nnamed then failwith "kit_hol4_place_match" else theta;;

(* the first place (in HOL4's order, see kit_rename_places) where the        *)
(* pattern matches and make_tac of the bindings THEN k succeeds              *)
let kit_hol4_pattern_places (sel:string list) (make_tac:(term * term) list -> tactic)
                            (s:string) (k:tactic) : tactic =
  CAKE_CLEAN_ASM_TAC THEN (fun (asl,w as g) ->
    let fr = kit_goal_frees g in
    let pat = kit_parse_in fr s in
    let fixed = intersect (frees pat) fr in
    if is_var pat && not (mem pat fixed) && not (kit_is_uscore pat) then
      failwith ("RENAME: the pattern is a bare variable (it would match the whole goal): " ^ s) else
    let nnamed = length (filter (fun v -> not (mem v fixed) && not (kit_is_uscore v)) (frees pat)) in
    let rec try_places ps =
      match ps with
        [] -> failwith ("RENAME: no match for " ^ s)
      | p::rest ->
          (match (try Some (kit_hol4_place_match fixed pat nnamed p) with Failure _ -> None) with
             None -> try_places rest
           | Some binds -> (try (make_tac binds THEN k) g with Failure _ -> try_places rest)) in
    try_places (kit_rename_places sel g));;

let kit_hol4_rename_with (sel:string list) (s:string) (k:tactic) : tactic =
  kit_hol4_pattern_places sel kit_hol4_make_rename_tac s k;;

(* HOL4's kRENAME_TAC: the goal's variables to new variables, the patterns   *)
(* in turn (with backtracking), the new variables back to the old names      *)
let kit_hol4_rename_tac (sl:string list) : tactic =
  CAKE_CLEAN_ASM_TAC THEN (fun g ->
    let fr = kit_goal_frees g in
    let gs = kit_genvars (let (asl,w) = g in
                          w :: flat (map (fun (_,th) -> concl th :: hyp th) asl))
                         (map type_of fr) in
    let back : tactic = fun g' ->
      let fr' = kit_goal_frees g' in
      MAP_EVERY (fun (v,gv) -> if mem gv fr' then kit_hol4_rename_one (gv,v) else ALL_TAC)
                (zip fr gs) g' in
    (MAP_EVERY kit_hol4_rename_one (zip fr gs) THEN
     itlist (fun s k -> kit_hol4_rename_with ["g";"a";"sg";"sa"] s k) sl back) g);;

let kit_legacy_rename1 = RENAME1
and kit_legacy_match_asmsub_rename_tac = MATCH_ASMSUB_RENAME_TAC
and kit_legacy_match_goalsub_rename_tac = MATCH_GOALSUB_RENAME_TAC
and kit_legacy_rename_tac = RENAME_TAC;;

let RENAME1 (s:string) : tactic = fun g ->
  if kit_hol4_on "rename" then kit_hol4_rename_with ["g";"a";"sg";"sa"] s ALL_TAC g
  else kit_legacy_rename1 s g;;

let MATCH_ASMSUB_RENAME_TAC (s:string) : tactic = fun g ->
  if kit_hol4_on "rename" then kit_hol4_rename_with ["sa0"] s ALL_TAC g
  else kit_legacy_match_asmsub_rename_tac s g;;

let MATCH_GOALSUB_RENAME_TAC (s:string) : tactic = fun g ->
  if kit_hol4_on "rename" then kit_hol4_rename_with ["sg0"] s ALL_TAC g
  else kit_legacy_match_goalsub_rename_tac s g;;

let RENAME_TAC (sl:string list) : tactic = fun g ->
  if kit_hol4_on "rename" then kit_hol4_rename_tac sl g else kit_legacy_rename_tac sl g;;

(* HOL4's qmatch_rename_tac and qmatch_assum_rename_tac (Q.MATCH_RENAME_TAC, *)
(* Q.MATCH_ASSUM_RENAME_TAC): the pattern matched with the whole goal, or    *)
(* with a whole assumption (newest first)                                    *)
let MATCH_RENAME_TAC (s:string) : tactic = kit_hol4_rename_with ["g"] s ALL_TAC;;

let MATCH_ASSUM_RENAME_TAC (s:string) : tactic = kit_hol4_rename_with ["a"] s ALL_TAC;;

(* ========================================================================= *)
(* More HOL4 tactics.                                                        *)
(*                                                                           *)
(*   QREFINE_TAC "t"        qrefine: witness t with new existentials.        *)
(*   QREFINEL_TAC ["t";"_"] qrefinel: several witnesses, _ keeps one.        *)
(*   DEP_REWRITE_TAC thl    dep_rewrite: conditional rewrites, antecedents   *)
(*                          as new conjuncts; DEP_ONCE_REWRITE_TAC, and the  *)
(*                          PURE_ versions.                                  *)
(*   MATCH_GOALSUB_ABBREV_TAC "pat"  qmatch_goalsub_abbrev_tac;              *)
(*   MATCH_ASMSUB_ABBREV_TAC "pat"   qmatch_asmsub_abbrev_tac.               *)
(*   QBY "t" tac            `t` by tac; QSUFFICES_BY "t" tac (suffices_by);  *)
(*                          QSUBGOAL "t" (sg).                               *)
(*   NAMED_CASES_ON "t" ["a b";"c"]  namedCases_on.                          *)
(*   QINDUCT_ON "x"         Induct_on `x`, x free or bound in the goal.      *)
(* ========================================================================= *)

(* the free variables of tm, in the order of their first occurrence *)
let kit_frees_lr (tm:term) : term list =
  let rec go bvs t acc =
    match t with
      Var _ -> if mem t bvs || mem t acc then acc else t :: acc
    | Const _ -> acc
    | Comb(f,x) -> go bvs x (go bvs f acc)
    | Abs(v,b) -> go (v::bvs) b acc in
  rev (go [] tm []);;

(* ------------------------------------------------------------------------- *)
(* qrefine and qrefinel (HOL4 Q.REFINE_EXISTS_TAC, Q.LIST_REFINE_EXISTS_TAC) *)
(* ------------------------------------------------------------------------- *)

(* |- w from |- b[vals/vs], for w = ?v1 .. vk. b and vals of length k *)
let rec kit_exists_n (w:term) (vals:term list) (th:thm) : thm =
  match vals with
    [] -> EQ_MP (ALPHA (concl th) w) th
  | t::rest -> let v,b = dest_exists w in
               EXISTS (w,t) (kit_exists_n (vsubst [t,v] b) rest th);;

(* a |- c to (?v1 .. vn. a') |- c, for a = ?v1 .. vn. a' (the vi not free  *)
(* in c or other hypotheses)                                                *)
let rec kit_choose_list (vs:term list) (a:term) (th:thm) : thm =
  match vs with
    [] -> th
  | v::rest -> let v',inner = dest_exists a in
               let inner' = if v' = v then inner else vsubst [v,v'] inner in
               CHOOSE (v,ASSUME a) (kit_choose_list rest inner' th);;

(* the goal ?v1 .. vk. b with the values vals for v1 .. vk (a value may be   *)
(* the variable itself), as the goal ?ws. b[vals/vs]                       *)
let kit_refine (vals:term list) (ws:term list) : tactic = fun (asl,w) ->
  let rec strip n tm acc =
    if n = 0 then rev acc,tm else
    let v,b = try dest_exists tm with Failure _ -> failwith "QREFINE: too few existentials" in
    strip (n-1) b (v::acc) in
  let vs,b = strip (length vals) w [] in
  let b' = vsubst (zip vals vs) b in
  let w' = list_mk_exists(ws,b') in
  let th = kit_choose_list ws w' (kit_exists_n w vals (ASSUME b')) in
  (null_meta,[asl,w'],fun _ thl -> PROVE_HYP (hd thl) th);;

(* HOL4 qrefine `t`: for a goal ?x. P x, the witness t is parsed in the      *)
(* goal's context with the type of x; its free variables that are not free  *)
(* in the goal become existential: ?v1 .. vn. P t (vi in order of           *)
(* occurrence), e.g. QREFINE_TAC "ck + n" on ?ck. evaluate .. ck .. .        *)
let QREFINE_TAC (s:string) : tactic = fun (asl,w as g) ->
  let v,_ = try dest_exists w with Failure _ -> failwith "QREFINE_TAC: not an existential" in
  let fr = kit_goal_frees g in
  let t = kit_parse_typed fr (type_of v) s in
  let ws = filter (fun x -> not (mem x fr)) (kit_frees_lr t) in
  kit_refine [t] ws g;;

(* HOL4 qrefinel [`t1`, `_`, ..]: witnesses for the first existential       *)
(* variables, each parsed in the goal's context and that of the new         *)
(* variables of the witnesses before it; "_" keeps the variable existential *)
(* (renamed apart from the new variables); the goal is then ?ws vs'. b with *)
(* ws the new variables (in order) and vs' the kept ones.                   *)
let QREFINEL_TAC (sl:string list) : tactic = fun (asl,w as g) ->
  let fr = kit_goal_frees g in
  let rec strip n tm acc =
    if n = 0 then rev acc else
    let v,b = try dest_exists tm with Failure _ -> failwith "QREFINEL_TAC: too many witnesses" in
    strip (n-1) b (v::acc) in
  let vs = strip (length sl) w [] in
  let rec go pairs news vals =
    match pairs with
      [] -> rev news,rev vals
    | (s,v)::rest ->
        if String.trim s = "_" then go rest news ((None,v)::vals) else
        let t = kit_parse_typed (fr @ news) (type_of v) s in
        let nw = filter (fun x -> not (mem x fr) && not (mem x news)) (kit_frees_lr t) in
        go rest (rev nw @ news) ((Some t,v)::vals) in
  let news,vals = go (zip sl vs) [] [] in
  (* kept variables, renamed apart from the goal and the new variables *)
  let avoid = ref (fr @ news) in
  let vals' = map (fun (wo,v) ->
      match wo with
        Some t -> t,None
      | None -> let v' = kit_primed_var !avoid v in avoid := v' :: !avoid; v',Some v') vals in
  let kept = mapfilter (fun (_,k) -> match k with Some v -> v | None -> fail()) vals' in
  kit_refine (map fst vals') (news @ kept) g;;

(* ------------------------------------------------------------------------- *)
(* HOL4 dep_rewrite (Homeier): DEP_PURE_ONCE_REWRITE_TAC thl uses each       *)
(* theorem of thl (each conjunct) once, in order: !xs. a1 ==> .. ==> l = r   *)
(* (conjunctive antecedents curried; a conclusion ~p is p = F, other ones p *)
(* are p = T) is matched with the first subterm of the goal (top down, left *)
(* to right) that it matches with antecedents free of variables bound above *)
(* the subterm; the goal is rewritten once (PURE_ONCE_REWRITE_CONV) with    *)
(* the instance and its antecedents are collected; then the goal is         *)
(* a1' /\ .. /\ an' /\ goal' (the antecedents without duplicates and T).    *)
(* DEP_ONCE_REWRITE_TAC thl is that THEN REWRITE_TAC[].  DEP_PURE_REWRITE_TAC *)
(* and DEP_REWRITE_TAC rewrite with each instance to a fixpoint             *)
(* (PURE_REWRITE_CONV, REWRITE_CONV), use the theorems again until nothing   *)
(* changes, and then again on the new goal with its antecedent conjuncts     *)
(* (at most kit_dep_max_steps instances in all).                             *)
(* ------------------------------------------------------------------------- *)

let kit_dep_max_steps = ref 200;;

(* the rules of a theorem: (number of antecedents, a1 ==> .. ==> l = r with *)
(* the variables free, the variables that th quantifies, renamed apart from *)
(* avoid, the variables of the goal); th's own free variables are           *)
(* instantiated by matching too (as in HOL4)                                *)
let kit_dep_rules (avoid:term list) (thl:thm list) : (int * thm * term list) list =
  map (fun th ->
         let thf,xs,ants = kit_rule_parts (union avoid (thm_frees th)) th in
         let c = concl thf in
         let eqth = if is_eq c then thf else if is_neg c then EQF_INTRO thf
                    else EQT_INTRO thf in
         length ants,itlist DISCH ants eqth,xs)
      (flat (map CONJUNCTS thl));;

(* the first instance of a rule in tm: A |- l' = r' (A the antecedents).    *)
(* The variables that the theorem quantifies and that the match leaves in   *)
(* antecedents only become existential, as in HOL4 (DEP_FIND_matches): the  *)
(* antecedents with them are then one antecedent ?vs. ai' /\ .. /\ aj'       *)
let kit_dep_match ((n,rule,xs):int * thm * term list) (tm:term) : thm * term list =
  let partfn c = lhs (funpow n rand c) in
  let mfn = PART_MATCH partfn rule in
  let rec ants k c = if k = 0 then [] else lhand c :: ants (k-1) (rand c) in
  let at bvs t =
    let ith = mfn t in
    let al = ants n (concl ith) in
    let eqi = funpow n UNDISCH ith in
    let eqn = concl eqi in
    let evs = filter (fun x -> not (vfree_in x eqn) && exists (vfree_in x) al &&
                               not (exists (fun h -> vfree_in x h) (hyp rule))) xs in
    let eqi,al =
      if evs = [] then eqi,al else
      let eal,oal = partition (fun a -> exists (fun x -> vfree_in x a) evs) al in
      let a = list_mk_conj eal in
      let eqa = itlist PROVE_HYP (kit_conj_split (length eal) (ASSUME a)) eqi in
      let ex = list_mk_exists(evs,a) in
      kit_choose_list evs ex eqa,oal @ [ex] in
    if exists (fun a -> exists (fun b -> vfree_in b a) bvs) al
    then failwith "kit_dep_match: bound variable" else eqi,al in
  let rec search bvs t =
    try at bvs t with Failure _ ->
    match t with
      Comb(l,r) -> (try search bvs l with Failure _ -> search bvs r)
    | Abs(v,b) -> search (v::bvs) b
    | _ -> failwith "kit_dep_match" in
  search [] tm;;

(* rewrite tm with the rules (each once if once, else again and again):    *)
(* A |- tm = tm' and the antecedents A, or failure if nothing applies      *)
let kit_dep_conv (once:bool) (rw:thm list -> conv) (rules:(int * thm * term list) list)
                 (tm:term) : thm * term list =
  let steps = ref 0 in
  let rec round rules tm (th,acc) changed =
    match rules with
      [] -> (th,acc),changed
    | r::rest ->
        (match (try Some (kit_dep_match r tm) with Failure _ -> None) with
           None -> round rest tm (th,acc) changed
         | Some (eqi,al) ->
             incr steps;
             if !steps > !kit_dep_max_steps then failwith "DEP_REWRITE: too many steps" else
             let cth = rw [eqi] tm in
             let tm' = rand(concl cth) in
             if tm' = tm then round rest tm (th,acc) changed else
             round rest tm' (TRANS th cth,acc @ al) true) in
  let rec loop tm (th,acc) any =
    let (th',acc'),changed = round rules tm (th,acc) false in
    if changed && not once then loop (rand(concl th')) (th',acc') true
    else (th',acc'),(any || changed) in
  let (th,acc),changed = loop tm (REFL tm,[]) false in
  if not changed then failwith "DEP_REWRITE: no change" else th,acc;;

(* the goal from |- A /\ .. /\ tm' (A the antecedents) *)
let kit_dep_tac (once:bool) (rw:thm list -> conv) (thl:thm list) : tactic =
  fun (asl,w) ->
    let rules = kit_dep_rules (variables w) thl in
    let cth,al = kit_dep_conv once rw rules w in
    let w' = rand(concl cth) in
    let atoms = rev_itlist (fun a acc ->
        rev_itlist (fun c acc -> if c = cake_true_tm || exists (aconv c) acc then acc
                                 else acc @ [c])
                   (conjuncts a) acc) al [] in
    if atoms = [] then
      let cth' = itlist (fun a th -> PROVE_HYP (EQT_ELIM (REWRITE_CONV[] a)) th) al cth in
      (null_meta,[asl,w'],fun _ thl -> EQ_MP (SYM cth') (hd thl))
    else
      (* the goal A /\ goal', or just A when goal' is T (as HOL4's DEP_TAC) *)
      let triv = (w' = cake_true_tm) in
      let nw = if triv then list_mk_conj atoms else mk_conj(list_mk_conj atoms,w') in
      (null_meta,[asl,nw],fun _ thl ->
         let th = hd thl in
         let ath = if triv then th else CONJUNCT1 th in
         let aths = kit_conj_split (length atoms) ath in
         let rec build t =
           if t = cake_true_tm then TRUTH
           else if is_conj t then CONJ (build (lhand t)) (build (rand t))
           else let f = find (fun f -> aconv (concl f) t) aths in
                EQ_MP (ALPHA (concl f) t) f in
         let cth' = itlist (fun a th -> PROVE_HYP (build a) th) al cth in
         EQ_MP (SYM cth') (if triv then TRUTH else CONJUNCT2 th));;

let DEP_PURE_ONCE_REWRITE_TAC thl = kit_dep_tac true PURE_ONCE_REWRITE_CONV thl;;
let DEP_ONCE_REWRITE_TAC thl = DEP_PURE_ONCE_REWRITE_TAC thl THEN REWRITE_TAC[];;
let DEP_PURE_REWRITE_TAC thl =
  REPEAT (CHANGED_TAC (kit_dep_tac false PURE_REWRITE_CONV thl));;
let DEP_REWRITE_TAC thl =
  REPEAT (CHANGED_TAC (kit_dep_tac false REWRITE_CONV thl));;
let DEP_ASM_REWRITE_TAC thl = ASSUM_LIST (fun asl -> DEP_REWRITE_TAC (asl @ thl));;
let DEP_ONCE_ASM_REWRITE_TAC thl = ASSUM_LIST (fun asl -> DEP_ONCE_REWRITE_TAC (asl @ thl));;

(* ------------------------------------------------------------------------- *)
(* HOL4 qmatch_goalsub_abbrev_tac `pat` and qmatch_asmsub_abbrev_tac: the    *)
(* pattern (a string, parsed in the goal's context: its variables that are  *)
(* free in the goal stand for themselves) is matched with the subterms of   *)
(* the goal (of the assumptions), top down, newest assumption first; the    *)
(* other pattern variables (not those named _..) become abbreviations       *)
(* (ABBREV_TAC `v = t`: t is replaced by v in the goal and the assumptions  *)
(* and t = v is assumed); EXPAND_TAC "v" undoes one.                        *)
(* ------------------------------------------------------------------------- *)

let kit_match_abbrev (sel:string list) (s:string) : tactic = fun (asl,w as g) ->
  let fr = kit_goal_frees g in
  let pat = kit_parse_in fr s in
  let fixed = intersect (frees pat) fr in
  let binds = tryfind (fun (t,bvs) ->
                 let b = kit_rename_match fixed pat bvs t in
                 if b = [] then failwith "nothing to abbreviate" else b)
                (kit_rename_places sel g) in
  MAP_EVERY (fun (t,v) -> if is_var t then ALL_TAC else ABBREV_TAC (mk_eq(v,t))) binds g;;

let MATCH_GOALSUB_ABBREV_TAC (s:string) : tactic = kit_match_abbrev ["sg0"] s;;

let MATCH_ASMSUB_ABBREV_TAC (s:string) : tactic = kit_match_abbrev ["sa0"] s;;

(* ------------------------------------------------------------------------- *)
(* HOL4's abbreviations (markerLib.sml, Q.sml).  An abbreviation is the      *)
(* assumption Abbrev (v = t) (the constant Abbrev of hol4/basic.ml, HOL4's   *)
(* markerTheory: Abbrev x <=> x), made as HOL4's ABB: t is replaced by v     *)
(* everywhere (CHOOSE_THEN SUBST_ALL_TAC (?v. t = v); v primed if its name   *)
(* is in use) and Abbrev (v = t) assumed.  The kit's simplification uses it  *)
(* as the rewrite t = v and never eliminates it (simp.ml).                   *)
(*   MATCH_GOALSUB_ABBREV_TAC "pat"  qmatch_goalsub_abbrev_tac: the pattern  *)
(*                    matched as for MATCH_GOALSUB_RENAME_TAC (above); each  *)
(*                    named pattern variable abbreviates its term (also a    *)
(*                    variable: then it is renamed), the largest term first. *)
(*   MATCH_ASMSUB_ABBREV_TAC "pat"   qmatch_asmsub_abbrev_tac: the same in   *)
(*                    the assumptions, newest first.                         *)
(*   QABBREV_TAC "v = t"    qabbrev_tac.                                     *)
(*   QPAT_ABBREV_TAC "v = pat"  qpat_abbrev_tac: the first subterm of the    *)
(*                    goal (top down) that pat matches (first order; not     *)
(*                    under a binder named like a variable of pat, nor with  *)
(*                    a variable bound around it in an instance) is          *)
(*                    abbreviated v.                                         *)
(*   MATCH_ABBREV_TAC "pat"  qmatch_abbrev_tac: the whole goal matched; each *)
(*                    pattern variable abbreviates its term.                 *)
(*   MATCH_ASSUM_ABBREV_TAC "pat"  qmatch_assum_abbrev_tac: the same with a  *)
(*                    whole assumption (newest first).                       *)
(*   UNABBREV_ALL_TAC       unabbrev_all_tac: every abbreviation (newest     *)
(*                    first) removed, v replaced by t everywhere.            *)
(*   QUNABBREV_TAC "v"      qunabbrev_tac `v`: the same for one (fails if    *)
(*                    there is none of that name).                           *)
(*   ABBR "v"         HOL4's Abbr v in the list of SIMP, FS, RFS, GVS,       *)
(*                    GVS_ASM or RW: QUNABBREV_TAC "v" first (a marker       *)
(*                    theorem, like IGNASM).                                 *)
(* In legacy mode MATCH_GOALSUB_ABBREV_TAC and MATCH_ASMSUB_ABBREV_TAC are   *)
(* release 015's (HOL Light's ABBREV_TAC: the assumption t = v).             *)
(* ------------------------------------------------------------------------- *)

let kit_hol4_abb ((r:term),(l:term)) : tactic =
  kit_choose_eq_then r l (fun th -> SUBST_ALL_TAC th THEN ASSUME_TAC (kit_mk_abbrev (SYM th)));;

let kit_hol4_make_abbrev_tac (binds:(term * term) list) : tactic =
  MAP_EVERY kit_hol4_abb (kit_safe_inst_sort binds);;

let kit_legacy_match_goalsub_abbrev_tac = MATCH_GOALSUB_ABBREV_TAC
and kit_legacy_match_asmsub_abbrev_tac = MATCH_ASMSUB_ABBREV_TAC;;

let MATCH_GOALSUB_ABBREV_TAC (s:string) : tactic = fun g ->
  if kit_hol4_on "abbrev" then kit_hol4_pattern_places ["sg0"] kit_hol4_make_abbrev_tac s ALL_TAC g
  else kit_legacy_match_goalsub_abbrev_tac s g;;

let MATCH_ASMSUB_ABBREV_TAC (s:string) : tactic = fun g ->
  if kit_hol4_on "abbrev" then kit_hol4_pattern_places ["sa0"] kit_hol4_make_abbrev_tac s ALL_TAC g
  else kit_legacy_match_asmsub_abbrev_tac s g;;

let QABBREV_TAC (s:string) : tactic =
  CAKE_CLEAN_ASM_TAC THEN (fun g ->
    let eq = kit_parse_typed (kit_goal_frees g) bool_ty s in
    let l,r = try dest_eq eq with Failure _ -> failwith ("QABBREV_TAC: not v = t: " ^ s) in
    if not (is_var l) then failwith ("QABBREV_TAC: not v = t: " ^ s) else
    kit_hol4_abb (r,l) g);;

let QPAT_ABBREV_TAC (s:string) : tactic =
  CAKE_CLEAN_ASM_TAC THEN (fun (asl,w as g) ->
    let fr = kit_goal_frees g in
    let eq = kit_parse_in fr s in
    let l,r = try dest_eq eq with Failure _ -> failwith ("QPAT_ABBREV_TAC: not v = pat: " ^ s) in
    if not (is_var l) then failwith ("QPAT_ABBREV_TAC: not v = pat: " ^ s) else
    let rvs = frees r in
    let l' = kit_primed_var (union fr rvs) l in
    let fixed = intersect rvs fr in
    let finder (t,bvs) =
      if exists (fun v -> mem v rvs) bvs then failwith "QPAT_ABBREV_TAC" else
      let ti,tyi = kit_fo_match [] fixed r t in
      if exists (fun (u,_) -> exists (fun b -> vfree_in b u) bvs) ti
      then failwith "QPAT_ABBREV_TAC" else t,tyi in
    let t,tyi = try tryfind finder (kit_subterms_ctx w)
                with Failure _ -> failwith ("QPAT_ABBREV_TAC: no matching term found: " ^ s) in
    kit_hol4_abb (t,inst tyi l') g);;

let MATCH_ABBREV_TAC (s:string) : tactic =
  CAKE_CLEAN_ASM_TAC THEN (fun (asl,w as g) ->
    let fr = kit_goal_frees g in
    let pat = kit_q_parse fr (Some bool_ty) true false s in
    let fixedv = intersect (frees pat) fr in
    let ftys = itlist (union o type_vars_in_term) fixedv [] in
    let ti,_ = try kit_fo_match ftys fixedv pat w
               with Failure _ -> failwith ("MATCH_ABBREV_TAC: no match: " ^ s) in
    kit_hol4_make_abbrev_tac (filter (fun (t,v) -> not (t = v)) ti) g);;

(* HOL4's qmatch_assum_abbrev_tac (markerLib.MATCH_ASSUM_ABBREV_TAC): the    *)
(* same with each assumption in turn, newest first                           *)
let MATCH_ASSUM_ABBREV_TAC (s:string) : tactic =
  CAKE_CLEAN_ASM_TAC THEN (fun (asl,w as g) ->
    let fr = kit_goal_frees g in
    let pat = kit_q_parse fr (Some bool_ty) true false s in
    let fixedv = intersect (frees pat) fr in
    let ftys = itlist (union o type_vars_in_term) fixedv [] in
    let try_asm (_,th) =
      let ti,_ = kit_fo_match ftys fixedv pat (concl th) in
      kit_hol4_make_abbrev_tac (filter (fun (t,v) -> not (t = v)) ti) g in
    try tryfind try_asm asl
    with Failure _ -> failwith ("MATCH_ASSUM_ABBREV_TAC: no matching assumption: " ^ s));;

let UNABBREV_ALL_TAC : tactic =
  REPEAT (FIRST_X_ASSUM (fun th0 ->
    let th = kit_dest_abbrev th0 in
    (SUBST_ALL_TAC th THEN CAKE_CLEAN_ASM_TAC) ORELSE ASSUME_TAC th));;

let QUNABBREV_TAC (s:string) : tactic = fun g ->
  let n = String.trim s in
  try FIRST_X_ASSUM (fun th0 ->
        let th = kit_dest_abbrev th0 in
        if not (is_var (lhs (concl th))) || name_of (lhs (concl th)) <> n then failwith "" else
        SUBST_ALL_TAC th THEN CAKE_CLEAN_ASM_TAC) g
  with Failure _ -> failwith ("QUNABBREV_TAC: no assumption Abbrev (" ^ n ^ " = ..)");;

let kit_abbr_tbl = ref ([] : (thm * string) list);;

let ABBR (s:string) : thm =
  let th = CONJUNCT1 (CONJ TRUTH TRUTH) in
  kit_abbr_tbl := (th,s) :: !kit_abbr_tbl; th;;

let kit_with_abbrs (tac:thm list -> tactic) (thl:thm list) : tactic = fun g ->
  let is_m th = exists (fun (m,_) -> m == th) !kit_abbr_tbl in
  if not (exists is_m thl) then tac thl g else
  let names = map (fun th -> snd (find (fun (m,_) -> m == th) !kit_abbr_tbl)) (filter is_m thl) in
  (MAP_EVERY QUNABBREV_TAC names THEN tac (filter (fun th -> not (is_m th)) thl)) g;;

(* ------------------------------------------------------------------------- *)
(* HOL4 `t` by tac, `t` suffices_by tac, sg `t`, with t a string parsed in   *)
(* the goal's context (no type annotations needed).                          *)
(*   QBY "t" tac          prove t by tac (which must solve it), then strip  *)
(*                        it into the assumptions (as HOL4's by).           *)
(*   QSUFFICES_BY "t" tac t ==> goal by tac; t is the new goal.             *)
(*   QSUBGOAL "t"         the goals t, then the goal with t assumed.        *)
(* ------------------------------------------------------------------------- *)

(* HOL4 mode (item QBY1): HOL4's by is SUBGOAL_THEN t STRIP_ASSUME_TAC      *)
(* gTHEN1 (tac THEN NO_TAC) (BasicProvers.sml by0): tac on the first goal    *)
(* only, so the strip of t may also close the goal or split it (release     *)
(* 017's QBY used THENL [..; ALL_TAC] and failed then)                       *)
let QBY (s:string) (tac:tactic) : tactic = fun g ->
  let t = kit_parse_typed (kit_goal_frees g) bool_ty s in
  let st = SUBGOAL_THEN t CAKE_STRIP_ASSUME_TAC in
  if kit_hol4 "QBY1" then
    let _,gls,_ = st g in
    if length gls = 2 then (st THENL [tac THEN NO_TAC; ALL_TAC]) g else
    (kit_hol4_touch "QBY1";
     (st THENL ((tac THEN NO_TAC) :: replicate ALL_TAC (length gls - 1))) g)
  else (st THENL [tac THEN NO_TAC; ALL_TAC]) g;;

let QSUFFICES_BY (s:string) (tac:tactic) : tactic = fun g ->
  let t = kit_parse_typed (kit_goal_frees g) bool_ty s in
  (SUFF_TAC t THENL [tac THEN NO_TAC; ALL_TAC]) g;;

let QSUBGOAL (s:string) : tactic = fun g ->
  let t = kit_parse_typed (kit_goal_frees g) bool_ty s in
  SUBGOAL_THEN t CAKE_STRIP_ASSUME_TAC g;;

(* ------------------------------------------------------------------------- *)
(* HOL4 namedCases_on `t` ["a b"; "c"]: CASES_ON with the names of the new   *)
(* variables of each case (the disjuncts of the type's cases theorem, in     *)
(* order; "_" or "" keeps the default names of a case); for a product type  *)
(* one string names all the components (HOL4's tupleCases): ["a b c"]      *)
(* gives t = (a,b,c).  t is parsed in the goal's context.                   *)
(* ------------------------------------------------------------------------- *)

let kit_named_nchotomy (names:string list) (ty:hol_type) : thm =
  let words s = filter (fun w -> w <> "") (String.split_on_char ' ' (String.trim s)) in
  let rec comps ty = match ty with Tyapp("prod",[a;b]) -> a :: comps b | _ -> [ty] in
  let tys = comps ty in
  if length tys > 1 && length names = 1 then
    let ns = words (hd names) in
    if length ns <> length tys then failwith "NAMED_CASES_ON: wrong number of names" else
    (* the components "_": fresh variables apart from the named ones *)
    let wild n = (n = "_" || n = "-") in
    let nts = zip ns tys in
    let rec assign l gs =
      match l with
        [] -> []
      | (n,t)::r -> if wild n then hd gs :: assign r (tl gs) else mk_var(n,t) :: assign r gs in
    let vs = assign nts (kit_genvars (map (fun (n,t) -> mk_var(n,t)) (filter (fun (n,_) -> not (wild n)) nts))
                                     (map snd (filter (fun (n,_) -> wild n) nts))) in
    let x = variant vs (mk_var("x",ty)) in
    let tup = end_itlist (curry mk_pair) vs in
    let rec projs t l =
      match l with
        [_] -> [t]
      | _::rest -> mk_icomb(mk_const("FST",[]),t) :: projs (mk_icomb(mk_const("SND",[]),t)) rest
      | [] -> [] in
    GEN x (prove(list_mk_exists(vs,mk_eq(x,tup)),
                 MAP_EVERY EXISTS_TAC (projs x vs) THEN REWRITE_TAC[PAIR]))
  else
    let nch = nchotomy_of_type ty in
    let nch = INST_TYPE (type_match (type_of (fst(dest_forall(concl nch)))) ty []) nch in
    let x,body = dest_forall (concl nch) in
    let ds = disjuncts body in
    let rename (s,d) =
      let bvs,m = strip_exists d in
      let ns = words s in
      if ns = [] || ns = ["_"] || ns = ["-"] || length ns <> length bvs then d else
      let vs' = map2 (fun n v -> if n = "_" || n = "-" then v else mk_var(n,type_of v)) ns bvs in
      list_mk_exists(vs',vsubst (zip vs' bvs) m) in
    let names' = if length names >= length ds then fst(chop_list (length ds) names)
                 else names @ replicate "_" (length ds - length names) in
    let tm' = mk_forall(x,list_mk_disj(map rename (zip names' ds))) in
    EQ_MP (ALPHA (concl nch) tm') nch;;

let rec NAMED_CASES_ON (s:string) (names:string list) : tactic = fun (asl,w as g) ->
  (* HOL4 mode (item FREEUP): a variable bound by the goal's leading          *)
  (* quantifiers is freed first, as for QCASES_ON (HOL4's namedCases_on)     *)
  match kit_freeup_name s g with
    Some v -> kit_hol4_touch "FREEUP";
              let tac,v' = kit_freeup [v] v g in
              (tac THEN NAMED_CASES_ON (name_of v') names) g
  | None ->
  let fr = kit_goal_frees g in
  let tm = kit_q_parse fr None false false s in
  let nch = ISPEC tm (kit_named_nchotomy names (type_of tm)) in
  (* the new variables keep their names unless they are in use *)
  let avoid = itlist (union o thm_frees o snd) asl (frees w) in
  let rec ttac th : tactic =
    let c = concl th in
    if is_disj c then DISJ_CASES_THEN ttac th
    else if is_exists c then
      let v,_ = dest_exists c in
      X_CHOOSE_THEN (kit_primed_var (avoid @ thm_frees th) v) ttac th
    else if is_var tm then CAKE_SUBST_ALL_TAC th ORELSE ASSUME_TAC th
    else (CAKE_SUBST_ALL_TAC th THEN ASSUME_TAC th) ORELSE ASSUME_TAC th in
  (MP_TAC nch THEN DISCH_THEN ttac) g;;

(* ------------------------------------------------------------------------- *)
(* HOL4 Induct_on `x` for a variable x given by name: free in the goal (as  *)
(* INDUCT_ON), or bound by the goal's leading universal quantifiers: the    *)
(* quantifiers are stripped, x stays free and the others are quantified     *)
(* again (HOL4 FREEUP), then INDUCT_ON x; the induction hypothesis is then  *)
(* for all values of the other variables.                                   *)
(* ------------------------------------------------------------------------- *)

let kit_induct_bound (x:term) : tactic = fun (asl,w as g) ->
  let vs,_ = strip_forall w in
  let avoid = ref (filter (fun v -> not (v = x)) (kit_goal_frees g)) in
  let vs' = map (fun v -> if v = x then x else
                   let v' = kit_primed_var (x :: !avoid) v in avoid := v' :: !avoid; v') vs in
  let others = filter (fun v -> not (v = x)) vs' in
  (MAP_EVERY X_GEN_TAC vs' THEN MAP_EVERY (fun v -> SPEC_TAC(v,v)) (rev others) THEN
   INDUCT_ON x) g;;

let QINDUCT_ON (s:string) : tactic = fun (asl,w as g) ->
  let n = String.trim s in
  let fr = kit_goal_frees g in
  match filter (fun v -> fst(dest_var v) = n) fr with
    v::_ -> INDUCT_ON v g
  | [] ->
      let vs,_ = strip_forall w in
      match filter (fun v -> fst(dest_var v) = n) vs with
        v::_ -> kit_induct_bound v g
      | [] -> failwith ("QINDUCT_ON: no variable " ^ n ^
                        " free in the goal or bound by its quantifiers");;

(* INDUCT_ON x with x not free in the goal but bound by its leading          *)
(* universal quantifiers: as HOL4's Induct_on (FREEUP, above).  Before, the  *)
(* induction was on a vacuous quantifier !x around the goal (in check mode:  *)
(* a KITDIFF line, and the old behaviour).                                   *)
let INDUCT_ON (x:term) : tactic = fun (asl,w as g) ->
  if is_var x && not (free_in x w) &&
     not (exists (fun (_,th) -> free_in x (concl th)) asl) &&
     mem x (fst(strip_forall w))
  then (if !kit_check then (kit_diff "INDUCT_ON on a bound variable"; INDUCT_ON x g)
        else kit_induct_bound x g)
  else INDUCT_ON x g;;

(* PAIR_CASES_ON t for a term t of a product type that is not a variable:   *)
(* t = (p0,..,pn) is assumed, with new variables p0 .. pn, and t is         *)
(* replaced by the tuple everywhere (as CASES_ON a compound term; HOL4's    *)
(* PairCases_on takes only variables).                                       *)
let PAIR_CASES_ON (x:term) : tactic = fun (asl,w as g) ->
  if is_var x then PAIR_CASES_ON x g else
  let rec comps ty = match ty with
      Tyapp("prod",[a;b]) -> a :: comps b
    | _ -> [ty] in
  let tys = comps (type_of x) in
  if length tys < 2 then failwith "PAIR_CASES_ON: not of a product type" else
  let avoid = itlist (union o thm_frees o snd) asl (frees w) in
  let rec fresh av l i =
    match l with
      [] -> []
    | t::rest -> let v = kit_primed_var av (mk_var("p" ^ string_of_int i,t)) in
                 v :: fresh (v::av) rest (i+1) in
  let vs = fresh avoid tys 0 in
  let tup = end_itlist (curry mk_pair) vs in
  let rec projs t l =
    match l with
      [_] -> [t]
    | _::rest -> mk_icomb(mk_const("FST",[]),t) ::
                 projs (mk_icomb(mk_const("SND",[]),t)) rest
    | [] -> [] in
  let eth = prove(list_mk_exists(vs,mk_eq(x,tup)),
                  MAP_EVERY EXISTS_TAC (projs x vs) THEN REWRITE_TAC[PAIR]) in
  (MP_TAC eth THEN
   MAP_EVERY (fun v -> DISCH_THEN(X_CHOOSE_THEN v MP_TAC)) vs THEN
   DISCH_THEN(fun th -> CAKE_SUBST_ALL_TAC th THEN ASSUME_TAC th)) g;;

(* ------------------------------------------------------------------------- *)
(* IGNASM "pat" (HOL4 IgnAsm `pat`) in the list of SIMP, FS, RFS, GVS,       *)
(* GVS_ASM or RW: the assumptions that the pattern matches (parsed in the   *)
(* goal's context, as for QPAT_X_ASSUM) are neither used nor simplified:     *)
(* they are set aside while the tactic runs and put back, as the oldest      *)
(* assumptions, in every goal it leaves; e.g. FS[IGNASM "!x. _"; def] keeps *)
(* the induction hypotheses out of FS.  IGNASM "pat" is a marker theorem    *)
(* (a fresh copy of T, with its pattern in a table).                         *)
(* ------------------------------------------------------------------------- *)

let kit_ignasm_tbl = ref ([] : (thm * string) list);;

let IGNASM (s:string) : thm =
  let th = CONJUNCT1 (CONJ TRUTH TRUTH) in
  kit_ignasm_tbl := (th,s) :: !kit_ignasm_tbl; th;;

let kit_with_ignasm (tac:thm list -> tactic) (thl:thm list) : tactic = fun (asl,w as g) ->
  let pats = mapfilter (fun th -> snd (find (fun (m,_) -> m == th) !kit_ignasm_tbl)) thl in
  if pats = [] then tac thl g else
  let thl' = filter (fun th -> not (exists (fun (m,_) -> m == th) !kit_ignasm_tbl)) thl in
  let pts = map (fun s -> kit_qpat s g) pats in
  let ign (_,th) = exists (fun (p,fixed) -> can (term_match fixed p) (concl th)) pts in
  let ignored = filter ign asl and kept = filter (fun a -> not (ign a)) asl in
  let (meta,gs,just) = tac thl' (kept,w) in
  (meta,map (fun (a,w') -> (a @ ignored,w')) gs,just);;

(* a stack overflow of a simplification tactic on a goal with an assumption  *)
(* F (or ~T), or with p and ~p, closes the goal by the contradiction (the    *)
(* ag32 proofs met such overflows and closed contradictions first); other    *)
(* overflows are raised again.                                               *)
let kit_overflow_guard (tac:tactic) : tactic = fun (asl,w as g) ->
  try tac g with Stack_overflow ->
    let cs = map (concl o snd) asl in
    let bad c = c = cake_false_tm || c = mk_neg cake_true_tm ||
                (is_neg c && exists (aconv (dest_neg c)) cs) in
    if not (exists bad cs) then raise Stack_overflow else
    (kit_note "simplifier: stack overflow, contradictory assumptions";
     (FIRST_ASSUM (fun th -> CONTR_TAC (REWRITE_RULE[] th)) ORELSE
      FIRST_ASSUM (fun th -> if is_neg (concl th) then
                               FIRST_ASSUM (fun th' -> CONTR_TAC (MP (NOT_ELIM th) th'))
                             else NO_TAC)) g);;

let SIMP thl = kit_overflow_guard (kit_with_abbrs (kit_with_ignasm SIMP) thl);;
let FS thl = kit_overflow_guard (kit_with_abbrs (kit_with_ignasm FS) thl);;
let RFS thl = kit_overflow_guard (kit_with_abbrs (kit_with_ignasm RFS) thl);;
let GVS thl = kit_overflow_guard (kit_with_abbrs (kit_with_ignasm GVS) thl);;
let GVS_ASM thl = kit_overflow_guard (kit_with_abbrs (kit_with_ignasm GVS_ASM) thl);;
let RW thl = kit_overflow_guard (kit_with_abbrs (kit_with_ignasm RW) thl);;
let GS thl = kit_overflow_guard (kit_with_abbrs (kit_with_ignasm GS) thl);;

(* ========================================================================= *)
(* More HOL4 tactics (selection, induction, case types).                     *)
(*                                                                           *)
(*   HOL4_SELECT_ELIM_TAC  HOL4's SELECT_ELIM_TAC.  HOL Light has a tactic   *)
(*                    of that name (canon.ml, used inside MESON) that does   *)
(*                    something else: it replaces every select term by a     *)
(*                    function variable; a port that writes SELECT_ELIM_TAC  *)
(*                    gets that one.                                         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* HOL4_SELECT_ELIM_TAC (HOL4 Tactic.SELECT_ELIM_TAC = DEEP_INTRO_TAC        *)
(* SELECT_ELIM_THM): the first select term (@x. P x), in HOL4's order        *)
(* (pre-order, operator before operand), that has no variable bound around   *)
(* it is taken out of the goal:                                              *)
(*        Q (@x. P x)                                                        *)
(*   =========================                                               *)
(*   (?x. P x) /\ (!x. P x ==> Q x)                                          *)
(* (every occurrence of the select term is replaced; beta-reduced).  Fails   *)
(* if there is no such select term.                                          *)
(* ------------------------------------------------------------------------- *)

let HOL4_SELECT_ELIM_THM = prove
 (`!P (Q:A->bool). (?x. P x) /\ (!x. P x ==> Q x) ==> Q ((@) P)`,
  SMT_TAC[SELECT_AX]);;

let HOL4_SELECT_ELIM_TAC : tactic = fun (asl,w as g) ->
  let is_sel t = is_comb t && is_const (rator t) && fst(dest_const(rator t)) = "@" in
  let cands = ref [] in
  let rec go bvs t =
    (if is_sel t && not (exists (fun v -> vfree_in v t) bvs) then cands := t :: !cands);
    match t with
      Comb(f,x) -> go bvs f; go bvs x
    | Abs(v,b) -> go (v::bvs) b
    | _ -> () in
  go [] w;
  let try_one t =
    let p = rand t in
    let v = kit_gv [w] (type_of t) in
    let q = mk_abs(v,subst [v,t] w) in
    let th = ISPECL [p; q] HOL4_SELECT_ELIM_THM in
    (MATCH_MP_TAC (CONV_RULE (RAND_CONV BETA_CONV) th) THEN BETA_TAC) g in
  match rev !cands with
    [] -> failwith "HOL4_SELECT_ELIM_TAC: no select term without bound variables"
  | cs -> tryfind try_one cs;;

(* ------------------------------------------------------------------------- *)
(* HOL4_INDUCT_ON "x", HOL4_INDUCT_TAC (HOL4 Induct_on and Induct): the      *)
(* goals HOL4's INDUCT_THEN gives.  The kit's INDUCT_ON and QINDUCT_ON leave *)
(* each case as it comes out of MATCH_MP_TAC with the induction theorem      *)
(* (!a0 a1. P a1 ==> P (CONS a0 a1)), and existing proofs are written for    *)
(* that; HOL4 strips each case: the arguments of the type of x are named     *)
(* after x (x, x', ..), the others keep their names (the head of a list is   *)
(* h, as in HOL4's list_INDUCT), and each induction hypothesis becomes an    *)
(* assumption (ASSUME_TAC), so a HOL4 proof                                  *)
(* Induct_on l >> rw[..] ports as HOL4_INDUCT_ON "l" THEN RW[..].  As in     *)
(* HOL4, the arguments that no induction hypothesis mentions stay            *)
(* quantified (!h. P (h::l)) and a case without a hypothesis is left as it   *)
(* is (the legacy mode strips them too).                                     *)
(* As in HOL4, the assumptions that mention x are first moved into the goal  *)
(* (and so are part of the induction hypotheses), and a variable x bound by  *)
(* the goal's leading quantifiers is freed (the others stay quantified).     *)
(* The cases are split exactly as the induction theorem has them (a case     *)
(* whose goal is a conjunction stays one goal).  Types with one induction    *)
(* predicate only (not nested types).                                        *)
(* ------------------------------------------------------------------------- *)

let kit_hol4_induct (x:term) : tactic = fun (asl,w as g) ->
  let ith = try induction_thm_of_type (type_of x)
            with Failure _ -> failwith ("HOL4_INDUCT_ON: no induction theorem for the type of " ^
                                        name_of x) in
  let p,ibody = dest_forall (concl ith) in
  if is_forall ibody then
    failwith "HOL4_INDUCT_ON: a nested or mutual type (several induction predicates)" else
  let ant,_ = dest_imp ibody in
  let icases = conjuncts ant in
  let nih = map (fun c -> let vs,b = strip_forall c in
                          length vs,
                          if is_imp b then length (conjuncts (fst(dest_imp b))) else 0) icases in
  let xty = type_of x in
  let rec split n = if n <= 1 then ALL_TAC else CONJ_TAC THENL [ALL_TAC; split (n-1)] in
  let rec split_th n th = if n <= 1 then [th] else
                          let a,b = CONJ_PAIR th in a :: split_th (n-1) b in
  let case_tac (k,m) : tactic = fun (asl,w as g) ->
    let rec strip k t = if k = 0 then [] else
                        let v,b = dest_forall t in v :: strip (k-1) b in
    let vs = strip k w in
    let avoid = ref (kit_goal_frees g) in
    (* the head of a list is h, as in HOL4's list_INDUCT (HOL Light's has a0) *)
    let is_list = (try fst(dest_type xty) = "list" with Failure _ -> false) in
    let fresh v =
      let v0 = if type_of v = xty then mk_var(name_of x,xty)
               else if is_list then mk_var("h",type_of v) else v in
      let v' = kit_primed_var !avoid v0 in avoid := v' :: !avoid; v' in
    (* HOL4 mode (item IND1): as with HOL4's induction theorems              *)
    (* (!t. P t ==> !h. P (h::t), and !a. P (SOME a) for a case without a     *)
    (* hypothesis) and INDUCT_THEN, the arguments that no induction          *)
    (* hypothesis mentions stay quantified, in their order; a case without   *)
    (* a hypothesis is left as it is                                         *)
    if kit_hol4 "IND1" && m = 0 then
      ((if vs <> [] then kit_hol4_touch "IND1"); ALL_TAC g) else
    let vs' = map fresh vs in
    let keep =
      if not (kit_hol4 "IND1") then [] else
      let ants = fst (dest_imp (snd (strip_forall w))) in
      map snd (filter (fun (v,_) -> not (vfree_in v ants)) (zip vs vs')) in
    (if keep <> [] then kit_hol4_touch "IND1");
    (MAP_EVERY X_GEN_TAC vs' THEN
     (if m = 0 then ALL_TAC
      else DISCH_THEN (fun th -> MAP_EVERY ASSUME_TAC (split_th m th))) THEN
     MAP_EVERY (fun v -> SPEC_TAC(v,v)) (rev keep)) g in
  let rec cases_tac l =
    match l with
      [] -> ALL_TAC
    | [m] -> case_tac m
    | m::rest -> CONJ_TAC THENL [case_tac m; cases_tac rest] in
  (REPEAT (FIRST_X_ASSUM (fun th ->
     if free_in x (concl th) then MP_TAC th else failwith "keep")) THEN
   SPEC_TAC(x,x) THEN
   MATCH_MP_TAC ith THEN
   cases_tac nih) g;;

let HOL4_INDUCT_ON (s:string) : tactic = fun (asl,w as g) ->
  let n = String.trim s in
  let fr = kit_goal_frees g in
  match filter (fun v -> fst(dest_var v) = n) fr with
    v::_ -> kit_hol4_induct v g
  | [] ->
      let vs,_ = strip_forall w in
      match filter (fun v -> fst(dest_var v) = n) vs with
        v::_ ->
          (* HOL4's FREEUP: the leading quantifiers stripped, the others     *)
          (* quantified again (as kit_induct_bound)                          *)
          let avoid = ref (filter (fun u -> not (u = v)) fr) in
          let vs' = map (fun u -> if u = v then v else
                           let u' = kit_primed_var (v :: !avoid) u in
                           avoid := u' :: !avoid; u') vs in
          let others = filter (fun u -> not (u = v)) vs' in
          (MAP_EVERY X_GEN_TAC vs' THEN MAP_EVERY (fun u -> SPEC_TAC(u,u)) (rev others) THEN
           kit_hol4_induct v) g
      | [] -> failwith ("HOL4_INDUCT_ON: no variable " ^ n ^
                        " free in the goal or bound by its quantifiers");;

let HOL4_INDUCT_TAC : tactic = fun (asl,w as g) ->
  let v = try fst(dest_forall w) with Failure _ -> failwith "HOL4_INDUCT_TAC: not universal" in
  let vs,_ = strip_forall w in
  let free_elsewhere = exists (fun (_,th) -> free_in v (concl th)) asl in
  if (free_elsewhere && not (kit_hol4 "IND2")) || length (filter ((=) v) vs) > 1
  then failwith "HOL4_INDUCT_TAC: the variable is free elsewhere" else
  (* HOL4 mode (item IND2): a variable that is also free in an assumption    *)
  (* (or in a hypothesis of one) is renamed apart first, with the other      *)
  (* leading variables (HOL4's FREEUP in Induct), and the induction is on    *)
  (* the new name                                                            *)
  if kit_hol4 "IND2" && mem v (kit_goal_frees g) then
    (kit_hol4_touch "IND2";
     let tac,v' = kit_freeup [v] v g in
     (tac THEN kit_hol4_induct v') g) else
  let fr = kit_goal_frees g in
  let avoid = ref fr in
  let vs' = map (fun u -> if u = v then v else
                   let u' = kit_primed_var (v :: !avoid) u in avoid := u' :: !avoid; u') vs in
  let others = filter (fun u -> not (u = v)) vs' in
  (MAP_EVERY X_GEN_TAC vs' THEN MAP_EVERY (fun u -> SPEC_TAC(u,u)) (rev others) THEN
   kit_hol4_induct v) g;;

(* ------------------------------------------------------------------------- *)
(* Case types that are not HOL Light datatypes (a type made with             *)
(* new_type_definition or new_coinductive_definition, such as itree or       *)
(* llist): registered with the kit like a cake_type (case constant, CASES_ON *)
(* and NAMED_CASES_ON, TOP_CASE_TAC, match patterns in cake_def and          *)
(* CASE_TERM, case_eq "ty", all_case_eqs (), the simpset, the case net, the  *)
(* rewrites of HOL Light's rectype net, and recursion through the case       *)
(* constant).                                                                *)
(*   cake_register_case_type "ty" case_def nchotomy distinct inject          *)
(*     case_def: the clauses ty_CASE (Ci x1 .. xk) f1 .. fn = fi x1 .. xk,   *)
(*     in the order of the nchotomy !x. (?xs. x = C1 xs) \/ ..;              *)
(*     distinct: the conjunction of ~(Ci .. = Cj ..), i < j (or TRUTH);      *)
(*     inject: the conjunction of Ci xs = Ci ys <=> xs = ys (or TRUTH).      *)
(*   cake_define_case_type "ty" nchotomy distinct inject defines the case    *)
(*     constant ty_CASE (by choice: the value of the arm whose pattern the   *)
(*     scrutinee is) and registers it; it returns the clauses (case_def "ty") *)
(*   cake_register_induction "ty" th  for INDUCT_ON, QINDUCT_ON and          *)
(*     HOL4_INDUCT_ON (th: !P. .. ==> !x. P x).                              *)
(* HOL Light's distinctness "ty" store is not used (its type differs between *)
(* HOL Light versions): use the theorems themselves.                         *)
(* ------------------------------------------------------------------------- *)

let cake_register_induction (tyname:string) (th:thm) =
  cake_induction_thms := (tyname,th) :: filter (fun (n,_) -> n <> tyname) !cake_induction_thms;;

let kit_conjuncts_th (th:thm) =
  if concl th = cake_true_tm then [] else CONJUNCTS th;;

let cake_register_case_type (tyname:string) (case_def:thm) (nch:thm)
                            (distinct:thm) (inject:thm) : case_info =
  let ty = type_of (fst(dest_forall(concl nch))) in
  if (try fst(dest_type ty) <> tyname with Failure _ -> true) then
    failwith ("cake_register_case_type: the nchotomy is not about " ^ tyname) else
  let pats = patterns_of_nchotomy nch in
  let cls = conjuncts (concl case_def) in
  if length cls <> length pats then
    failwith "cake_register_case_type: one clause per disjunct of the nchotomy" else
  let c = fst(strip_comb(lhs(snd(strip_forall(hd cls))))) in
  let ds = kit_conjuncts_th distinct and is = kit_conjuncts_th inject in
  let ds2 = ds @ map sym_neg ds in
  (* the rectype net first: REWRITE_TAC then knows the constructors (a type *)
  (* of define_type is there already: ind_types.ml extend_rectype_net)       *)
  (if not (can (assoc tyname) (!inductive_type_store)) then
     basic_rectype_net :=
       itlist (net_of_thm true) (itlist (mk_rewrites false) (ds2 @ is) [])
              (!basic_rectype_net));
  (if is <> [] then injectivity_store := (tyname,end_itlist CONJ is) :: !injectivity_store);
  let r = funpow (length pats) (fun t -> snd(dest_fun_ty t)) (snd(dest_fun_ty(type_of c))) in
  let fs = map2 (fun (vs,_) i -> mk_var("f"^string_of_int i,itlist (mk_fun_ty o type_of) vs r))
                pats (1--length pats) in
  let x = mk_var("x",ty) and v = mk_var("v",r) in
  let lhs_ = mk_eq(list_mk_comb(c,x::fs),v) in
  let rhs_ = list_mk_disj
    (map2 (fun (vs,pat) f -> list_mk_exists(vs,mk_conj(mk_eq(x,pat),
                                                        mk_eq(list_mk_comb(f,vs),v))))
          pats fs) in
  let ceq = list_mk_forall(x::(fs @ [v]),mk_eq(lhs_,rhs_)) in
  let case_eq = prove(ceq,
    GEN_TAC THEN REPEAT GEN_TAC THEN
    STRUCT_CASES_TAC (SPEC x (nchotomy_fresh (variables ceq) nch)) THEN
    REWRITE_TAC[case_def] THEN REWRITE_TAC(ds2 @ is) THEN MESON_TAC[]) in
  let ci = { ci_tyname = tyname; ci_case = c; ci_def = case_def; ci_pats = pats;
             ci_nchotomy = nch; ci_case_eq = case_eq; ci_match = ref None;
             ci_distinct = ds2; ci_inject = is } in
  the_case_infos := (tyname,ci) :: !the_case_infos;
  cake_register_type_simps tyname;
  cake_update_case_net();
  ci;;

let cake_define_case_type (tyname:string) (nch:thm) (distinct:thm) (inject:thm) : thm =
  let x0,_ = dest_forall (concl nch) in
  let ty = type_of x0 in
  let pats = patterns_of_nchotomy nch in
  let r = fresh_tyvar (tyvars ty) in
  let fs = map2 (fun (vs,_) i -> mk_var("f"^string_of_int i,itlist (mk_fun_ty o type_of) vs r))
                pats (1--length pats) in
  let cname = tyname ^ "_CASE" in
  let cv = mk_var(cname,itlist (mk_fun_ty o type_of) (x0::fs) r) in
  let x = mk_var("x",ty) and v = mk_var("v",r) in
  let body = mk_select(v,list_mk_disj
    (map2 (fun (vs,pat) f -> list_mk_exists(vs,mk_conj(mk_eq(x,pat),
                                                        mk_eq(v,list_mk_comb(f,vs)))))
          pats fs)) in
  let def = new_definition (mk_eq(list_mk_comb(cv,x::fs),body)) in
  let c = fst(strip_comb(lhs(snd(strip_forall(concl def))))) in
  let ds = kit_conjuncts_th distinct and is = kit_conjuncts_th inject in
  let ds2 = ds @ map sym_neg ds in
  let clause (vs,pat) f =
    let tm = list_mk_forall(vs @ fs,mk_eq(list_mk_comb(c,pat::fs),list_mk_comb(f,vs))) in
    prove(tm,
      REPEAT GEN_TAC THEN REWRITE_TAC[def] THEN MATCH_MP_TAC SELECT_UNIQUE THEN
      GEN_TAC THEN REWRITE_TAC(ds2 @ is) THEN MESON_TAC[]) in
  let case_def = end_itlist CONJ (map2 clause pats fs) in
  ignore (cake_register_case_type tyname case_def nch distinct inject);
  case_def;;

(* ========================================================================= *)
(* More HOL4 tactics and conversions.                                        *)
(*                                                                           *)
(*   GEN_EXISTS_TAC "v" "t"  GEN_EXISTS_TAC (bossLib): the existential v of  *)
(*                    the goal's prefix ?v1 .. v .. vn. b gets the witness t *)
(*                    (parsed in the goal's context and that of v1 .. vk     *)
(*                    before it); the others stay.                           *)
(*   COMPLETE_INDUCT_ON "t"  completeInduct_on: complete induction on a      *)
(*                    number, a variable or a term t (BasicProvers           *)
(*                    primInduct, below).                                    *)
(*   QINDUCT_ON_TERM "t"     Induct_on `t` for a term t that is not a        *)
(*                    variable: induction on t's type with HOL4's goals (as  *)
(*                    HOL4_INDUCT_ON).                                       *)
(*   RESORT_EXISTS_CONV f, SWAP_EXISTS_CONV, iffLR th, iffRL th,             *)
(*   STRIP_QUANT_CONV c, QUANT_CONV c, FORK_CONV (c1,c2), LHS_CONV c,        *)
(*   RHS_CONV c, HO_REWR_CONV th, LIST_FORALL_SIMP_CONV, REVERSE_TAC tac     *)
(*                    HOL4's (Conv.sml, Drule.sml, Tactical.REVERSE).        *)
(* ========================================================================= *)

let GEN_EXISTS_TAC (vn:string) (s:string) : tactic = fun (asl,w as g) ->
  let n = String.trim vn in
  let vs,_ = strip_exists w in
  let rec idx i l =
    match l with
      [] -> failwith ("GEN_EXISTS_TAC: no existential " ^ n ^ " in the goal's prefix")
    | v::r -> if name_of v = n then i else idx (i+1) r in
  let i = idx 0 vs in
  let before,rest = chop_list i vs in
  let v = hd rest in
  let t = kit_parse_typed (union before (kit_goal_frees g)) (type_of v) s in
  kit_refine (before @ [t]) before g;;

(* HOL4's find_subterm (BasicProvers): a variable by name, free in the goal  *)
(* or bound by its leading universal quantifiers; another term free in the   *)
(* goal, or with variables bound by those quantifiers (Bound: they are       *)
(* freed), or neither (Alien)                                                *)
type kit_tmkind =
    Kit_free of term
  | Kit_bound of term list * term
  | Kit_alien of term;;

let kit_find_subterm (s:string) ((asl,w) as g:goal) : kit_tmkind =
  let fr = kit_goal_frees g in
  let vs,body = strip_forall w in
  let n = String.trim s in
  let by_name l = find (fun v -> name_of v = n) l in
  match (try Some (by_name fr) with Failure _ -> None) with
    Some v -> Kit_free v
  | None ->
  match (try Some (by_name vs) with Failure _ -> None) with
    Some v -> Kit_bound ([v],v)
  | None ->
      let tm = kit_parse_in (fr @ vs) s in
      if is_var tm then
        failwith ("COMPLETE_INDUCT_ON: no variable " ^ n ^
                  " free in the goal or bound by its quantifiers")
      else if exists (fun (_,th) -> free_in tm (concl th)) asl || free_in tm w then Kit_free tm
      else if free_in tm body then Kit_bound (intersect (frees tm) vs,tm)
      else Kit_alien tm;;

(* HOL4's primInduct: induction ind_tac on the variable m (the assumptions   *)
(* that mention it moved into the goal first), or for another term m on a    *)
(* new variable v with v = m: the assumptions with m's variables moved into  *)
(* the goal, v = m ==> .. , m's variables (HOL4's free_vars order) and v     *)
(* quantified; ind_tac then works on the goal's outer quantifier             *)
let kit_prim_induct (st:kit_tmkind) (ind_tac:tactic) : tactic = fun (asl,c as g) ->
  let ind_non_var tofree m (asl,c as g) =
    let tac,m' = kit_freeup tofree m g in
    (tac THEN (fun (asl,c as g) ->
       let mfrees = kit_hol4_free_vars m' in
       let tms = filter (fun (_,th) -> exists (fun v -> vfree_in v (concl th)) mfrees) asl in
       let newvar = kit_primed_var (kit_goal_frees g) (mk_var("v",type_of m')) in
       let th = EXISTS (mk_exists(newvar,mk_eq(newvar,m')),m') (REFL m') in
       (MAP_EVERY (fun (_,a) -> UNDISCH_TAC (concl a)) tms THEN
        X_CHOOSE_THEN newvar MP_TAC th THEN
        MAP_EVERY (fun v -> SPEC_TAC(v,v)) mfrees THEN
        SPEC_TAC(newvar,newvar) THEN ind_tac) g)) g in
  match st with
    Kit_free m ->
      if is_var m then
        let tms = filter (fun (_,th) -> vfree_in m (concl th)) asl in
        (MAP_EVERY (fun (_,a) -> UNDISCH_TAC (concl a)) tms THEN SPEC_TAC(m,m) THEN ind_tac) g
      else ind_non_var [] m g
  | Kit_bound (vv,m) ->
      if is_var m then
        let tac,m' = kit_freeup vv m g in (tac THEN SPEC_TAC(m',m') THEN ind_tac) g
      else ind_non_var vv m g
  | Kit_alien m ->
      if is_var m then failwith "primInduct: alien variable" else ind_non_var (frees m) m g;;

(* HOL4's INDUCT_THEN COMPLETE_INDUCTION ASSUME_TAC on !n. P n: the case     *)
(* variable keeps the goal's name; the hypothesis !m. m < n ==> P m assumed  *)
let kit_complete_ind_tac : tactic = fun (asl,w as g) ->
  let v,_ = try dest_forall w with Failure _ -> failwith "COMPLETE_INDUCT_ON" in
  if (try fst (dest_type (type_of v)) <> "num" with Failure _ -> true)
  then failwith "COMPLETE_INDUCT_ON: not a number" else
  (MATCH_MP_TAC num_WF THEN BETA_TAC THEN X_GEN_TAC v THEN DISCH_TAC) g;;

let COMPLETE_INDUCT_ON (s:string) : tactic = fun g ->
  kit_prim_induct (kit_find_subterm s g) kit_complete_ind_tac g;;

let QINDUCT_ON_TERM (s:string) : tactic = fun g ->
  let st = kit_find_subterm s g in
  let ind : tactic = fun (asl,w as g) ->
    let v,_ = try dest_forall w with Failure _ -> failwith "QINDUCT_ON_TERM" in
    (X_GEN_TAC v THEN kit_hol4_induct v) g in
  kit_prim_induct st ind g;;

(* HOL4's RESORT_EXISTS_CONV rs: ?xs. t = ?ys. t for ys = rs xs (a           *)
(* permutation, or with variables not free in t added or removed)            *)
let RESORT_EXISTS_CONV (rs:term list -> term list) (tm:term) : thm =
  let xs,t = strip_exists tm in
  let ys = rs xs in
  let mk ys xs t =
    (* |- (?ys. t) ==> (?xs. t)                                              *)
    let thm1 = itlist (fun v th -> EXISTS (mk_exists(v,concl th),v) th) xs (ASSUME t) in
    let t',thm2 = itlist (fun v (t,th) -> let t' = mk_exists(v,t) in t',CHOOSE (v,ASSUME t') th)
                         ys (t,thm1) in
    DISCH t' thm2 in
  IMP_ANTISYM_RULE (mk xs ys t) (mk ys xs t);;

(* HOL4's SWAP_EXISTS_CONV: ?x y. t = ?y x. t (?x x. t = ?x x'. t)           *)
let SWAP_EXISTS_CONV (tm:term) : thm =
  let x,yt = dest_exists tm in
  let y,t = dest_exists yt in
  if x = y then
    let v' = variant (frees t) x in
    let th1 = REWR_CONV EXISTS_SIMP tm in
    let th2 = SYM (REWR_CONV EXISTS_SIMP (mk_exists(v',t))) in
    TRANS th1 (AP_TERM (rator tm) (ABS x th2))
  else
    RESORT_EXISTS_CONV (fun vs -> match vs with a::b::r -> b::a::r | _ -> vs) tm;;

(* HOL4's iffLR, iffRL: |- !xs. a ==> (l <=> r) to !xs. a ==> l ==> r and    *)
(* !xs. a ==> r ==> l (under the quantifiers and implications)               *)
let rec kit_under_ais (f:thm -> thm) (th:thm) : thm =
  let c = concl th in
  if is_forall c then
    let v,_ = dest_forall c in
    let v' = kit_hol4_variant (freesl (hyp th)) v in
    GEN v' (kit_under_ais f (SPEC v' th))
  else if is_imp c then
    let a,_ = dest_imp c in DISCH a (kit_under_ais f (UNDISCH th))
  else f th;;

let iffLR (th:thm) : thm = kit_under_ais (fst o EQ_IMP_RULE) th;;
let iffRL (th:thm) : thm = kit_under_ais (snd o EQ_IMP_RULE) th;;

(* HOL4's STRIP_QUANT_CONV c: c under the leading quantifiers of the kind of *)
(* the outermost one (!, ?, @, ?!); QUANT_CONV c: c on the body of one       *)
let STRIP_QUANT_CONV (c:conv) (tm:term) : thm =
  let kind t =
    if is_forall t then 1 else if is_exists t then 2
    else if is_select t then 3 else if is_uexists t then 4 else 0 in
  let k = kind tm in
  if k = 0 then c tm else
  let rec go t = if kind t = k then BINDER_CONV go t else c t in
  go tm;;

let QUANT_CONV (c:conv) : conv = RAND_CONV (ABS_CONV c);;

(* HOL4's FORK_CONV (c1,c2) on f x y: c1 on x, c2 on y                       *)
let FORK_CONV ((c1:conv),(c2:conv)) : conv = COMB2_CONV (RAND_CONV c1) c2;;

let LHS_CONV (c:conv) (tm:term) : thm =
  if is_eq tm then LAND_CONV c tm else failwith "LHS_CONV: not an equality";;

let RHS_CONV (c:conv) (tm:term) : thm =
  if is_eq tm then RAND_CONV c tm else failwith "RHS_CONV: not an equality";;

let HO_REWR_CONV (th:thm) : conv = GEN_REWRITE_CONV I [th];;

(* HOL4's LIST_FORALL_SIMP_CONV: the leading universal quantifiers whose     *)
(* variables are not free in the body dropped; fails if there are none       *)
let LIST_FORALL_SIMP_CONV (t:term) : thm =
  let vs,body = strip_forall t in
  if vs = [] then failwith "LIST_FORALL_SIMP_CONV" else
  let vs_free = filter (fun v -> vfree_in v body) vs in
  if length vs_free = length vs then failwith "LIST_FORALL_SIMP_CONV" else
  let t' = list_mk_forall(vs_free,body) in
  let th1 = DISCH t (GENL vs_free (SPECL vs (ASSUME t))) in
  let th2 = DISCH t' (GENL vs (SPECL vs_free (ASSUME t'))) in
  IMP_ANTISYM_RULE th1 th2;;

(* HOL4's REVERSE tac: the goals of tac in the reverse order                 *)
let REVERSE_TAC (tac:tactic) : tactic = fun g ->
  let (m,gls,j) = tac g in (m,rev gls,fun i ths -> j i (rev ths));;

(* ========================================================================= *)
(* More HOL4 tactics and conversions (consolidation round 3).                *)
(*                                                                           *)
(*   CONJ_ASM1_TAC, CONJ_ASM2_TAC  HOL4's (Tactic.sml): CONJ_TAC with the    *)
(*                    first (second) conjunct assumed in the goal of the     *)
(*                    other one.                                             *)
(*   IMPL_KEEP_TAC    HOL4's impl_keep_tac (Tactic.sml): (!xs. l ==> r) ==> w *)
(*                    gives the goals l, then (!xs. r) ==> w with l assumed. *)
(*   SPOSE_NOT_THEN ttac  HOL4's (BasicProvers.sml): proof by contradiction: *)
(*                    the goal F, and ttac given the negation of the goal    *)
(*                    simplified with bool_ss (~a \/ b written a ==> b).     *)
(*   sort_vars names vs  HOL4's (HolKernel.sml): the variables of vs with    *)
(*                    the names of names first, in that order, then the      *)
(*                    others in their order (for RESORT_EXISTS_CONV).        *)
(*   SWAP_FORALL_CONV HOL4's (Conv.sml): |- (!x y. t) <=> (!y x. t).         *)
(*   HOL4_HINT_EXISTS_TAC  HOL4's HINT_EXISTS_TAC (Tactic.sml): the witness  *)
(*                    of ?x. .. /\ c /\ .. from the first conjunct c (without *)
(*                    the inner existential variables) that matches an       *)
(*                    assumption; HOL Light's HINT_EXISTS_TAC (impconv.ml)   *)
(*                    is another tactic.                                      *)
(*   QHDTM_X_ASSUM "c" ttac, QHDTM_ASSUM  HOL4's Q.hdtm_x_assum, hdtm_assum: *)
(*                    ttac on the newest assumption (removed, or kept) whose *)
(*                    head symbol (of its left side when it is an equation)  *)
(*                    is the constant c.                                      *)
(*   GOAL_ASSUM ttac  HOL4's goal_assum (Tactical.sml): ttac given the       *)
(*                    negation of the existential goal as an assumption      *)
(*                    (GOAL_ASSUM_DRULE_TAC is GOAL_ASSUM with HOL4's drule). *)
(* PURE_TOP_CASE_TAC, PURE_CASE_TAC, PURE_FULL_CASE_TAC and IF_CASES_TAC are *)
(* with the case tactics (above).                                            *)
(* ========================================================================= *)

let CONJ_ASM1_TAC : tactic = fun (asl,w) ->
  let a,b = try dest_conj w with Failure _ -> failwith "CONJ_ASM1_TAC: not a conjunction" in
  (null_meta,[asl,a; ("",ASSUME a)::asl,b],
   fun i ths -> match ths with
                  [tha; thb] -> CONJ tha (PROVE_HYP tha thb)
                | _ -> failwith "CONJ_ASM1_TAC: justification");;

let CONJ_ASM2_TAC : tactic = fun (asl,w) ->
  let a,b = try dest_conj w with Failure _ -> failwith "CONJ_ASM2_TAC: not a conjunction" in
  (null_meta,[("",ASSUME b)::asl,a; asl,b],
   fun i ths -> match ths with
                  [tha; thb] -> CONJ (PROVE_HYP thb tha) thb
                | _ -> failwith "CONJ_ASM2_TAC: justification");;

let IMPL_KEEP_TAC : tactic = fun (asl,w as g) ->
  let ant,_ = try dest_imp w with Failure _ -> failwith "IMPL_KEEP_TAC: not an implication" in
  let vs,body = strip_forall ant in
  let l,_ = try dest_imp body
            with Failure _ -> failwith "IMPL_KEEP_TAC: the antecedent is not an implication" in
  if exists (fun v -> vfree_in v l) vs
  then failwith "IMPL_KEEP_TAC: a quantified variable in the antecedent" else
  DISCH_THEN (fun th ->
    SUBGOAL_THEN l (fun lth -> ASSUME_TAC lth THEN
                               MP_TAC (GENL vs (MP (SPECL vs th) lth)))) g;;

let SPOSE_NOT_THEN =
  let not_or_imp = TAUT `!t1 t2. ~t1 \/ t2 <=> (t1 ==> t2)` in
  fun (ttac:thm_tactic) ((asl,w):goal) ->
    let sth = CONV_RULE (CAKE_SIMPLIFY_CONV bool_ss [not_or_imp]) (ASSUME (mk_neg w)) in
    let (m,gls,j) = ttac sth (asl,cake_false_tm) in
    ((m,gls,fun i ths -> CCONTR w (j i ths)) : goalstate);;

let sort_vars (names:string list) (vs:term list) : term list =
  let rec pull ns l =
    match ns with
      [] -> l
    | n::ns' -> let s,l0 = partition (fun v -> name_of v = n) l in s @ pull ns' l0 in
  pull names vs;;

let SWAP_FORALL_CONV (tm:term) : thm =
  let x,yt = dest_forall tm in
  let y,t = dest_forall yt in
  let tm' = mk_forall(y,mk_forall(x,t)) in
  IMP_ANTISYM_RULE
    (DISCH tm (GENL [y; x] (SPECL [x; y] (ASSUME tm))))
    (DISCH tm' (GENL [x; y] (SPECL [y; x] (ASSUME tm'))));;

let HOL4_HINT_EXISTS_TAC : tactic = fun (asl,w as g) ->
  let v,b = try dest_exists w with Failure _ -> failwith "HOL4_HINT_EXISTS_TAC: not an existential" in
  let vs,c' = strip_exists b in
  let hyp_match c h =
    if exists (fun u -> mem u vs) (frees c) then failwith "HOL4_HINT_EXISTS_TAC" else
    filter (fun (t,u) -> not (t = u)) (fst (kit_fo_match [] [] c h)) in
  let subs = tryfind (fun c -> tryfind (hyp_match c) (map (concl o snd) asl)) (conjuncts c') in
  let witness =
    match subs with
      [] -> v
    | [t,u] -> if u = v then t else failwith "HOL4_HINT_EXISTS_TAC: not applicable"
    | _ -> failwith "HOL4_HINT_EXISTS_TAC: not applicable" in
  EXISTS_TAC witness g;;

let kit_qhdtm (sel:thm_tactic -> tactic) (s:string) (ttac:thm_tactic) : tactic = fun g ->
  let c = kit_parse_in (kit_goal_frees g) s in
  if not (is_const c) then failwith ("QHDTM_X_ASSUM: not a constant: " ^ s) else
  let n = fst (dest_const c) in
  let hdsym t = fst (strip_comb (try lhs t with Failure _ -> t)) in
  sel (fun th -> let h = hdsym (concl th) in
                 if is_const h && fst (dest_const h) = n then ttac th
                 else failwith "QHDTM_X_ASSUM") g;;

let QHDTM_X_ASSUM (s:string) (ttac:thm_tactic) : tactic = kit_qhdtm FIRST_X_ASSUM s ttac;;

let QHDTM_ASSUM (s:string) (ttac:thm_tactic) : tactic = kit_qhdtm FIRST_ASSUM s ttac;;

let GOAL_ASSUM (ttac:thm_tactic) : tactic = kit_goal_assum ttac;;

(* a (negated) comparison =, <, <=, > or >= of two numbers                   *)
let cake_is_num_fact tm =
  let t = if is_neg tm then dest_neg tm else tm in
  try let h,args = strip_comb t in
      length args = 2 && type_of (hd args) = `:num` &&
      mem (fst(dest_const h)) ["="; "<"; "<="; ">"; ">="]
  with Failure _ -> false;;

(* ASM_ARITH_TAC on each conjunct of the goal with fewer facts (the          *)
(* conjuncts of the arithmetic assumptions): first those whose atoms all     *)
(* occur in the goal, then those near it (sharing an atom with it or with    *)
(* such a fact), then all assumptions.  With all of them, ARITH_TAC took     *)
(* 9-40 s on goals of the data_to_word proofs.                               *)
let CAKE_FOCUSED_ARITH_TAC : tactic =
  let num_ty = `:num` in
  let rec atoms tm = match tm with
      Comb(Comb(Const(("+"|"-"|"*"|"DIV"|"MOD"|"<="|"<"|">="|">"|"/\\"|"\\/"|"==>"),_),a),b) ->
        union (atoms a) (atoms b)
    | Comb(Comb(Const("=",_),a),b) -> union (atoms a) (atoms b)
    | Comb(Const("~",_),a) -> atoms a
    | Comb(Comb(Comb(Const("COND",_),c),a),b) -> union (atoms c) (union (atoms a) (atoms b))
    | _ -> if is_numeral tm || is_const tm && type_of tm = bool_ty then [] else [tm] in
  let rec isarith tm =
    if is_neg tm then isarith (rand tm) else
    if is_conj tm || is_disj tm || is_imp tm then isarith (lhand tm) && isarith (rand tm) else
    match tm with
      Comb(Comb(Const(("<="|"<"|">="|">"),_),a),_) -> type_of a = num_ty
    | Comb(Comb(Const("=",_),a),_) -> type_of a = num_ty
    | _ -> false in
  let facts asl = mapfilter (fun th -> let c = concl th in
                               if isarith c then (th,atoms c) else failwith "")
                            (flat (map (CONJUNCTS o snd) asl)) in
  (* the atoms of the goal; for the goal F, those of the newest arithmetic fact *)
  let seed afs w =
    match atoms w, afs with
      [],(_,a)::_ -> a
    | ws,_ -> ws in
  let within_tac (asl,w as gl) =
    let afs = facts asl in
    let ws = seed afs w in
    (MAP_EVERY (MP_TAC o fst) (filter (fun (_,a) -> subset a ws) afs) THEN ARITH_TAC) gl in
  let near_tac (asl,w as gl) =
    let afs = facts asl in
    let near ats = filter (fun (_,a) -> intersect a ats <> []) afs in
    let ws = seed afs w in
    let ats1 = itlist (union o snd) (near ws) ws in
    (MAP_EVERY (MP_TAC o fst) (near ats1) THEN ARITH_TAC) gl in
  REPEAT CONJ_TAC THEN (within_tac ORELSE near_tac ORELSE ASM_ARITH_TAC);;

(* prove ?vs. A1 /\ ... /\ An from the assumptions: each existential      *)
(* variable is found by matching a conjunct with an assumption (or the two *)
(* sides of an equation), the instantiated conjunction is proved by        *)
(* rewriting with the assumptions                                          *)
let CAKE_EXISTS_ASM_TAC : tactic = fun (asl,w as g) ->
  let vs,body = strip_exists w in
  let facts = map (concl o snd) asl in
  let rec go theta cjs =
    match cjs with
      [] -> theta
    | c::rest ->
        let c' = vsubst theta c in
        let fvs = filter (fun v -> mem v vs && not (can (rev_assoc v) theta))
                         (frees c') in
        if fvs = [] then go theta rest else
        let try_m p t =
          let (_,tmi,tyi) = term_match [] p t in
          if forall (fun (t,v) -> mem v fvs || t = v) tmi &&
             forall (fun (a,b) -> a = b) tyi
          then filter (fun (t,v) -> mem v fvs) tmi else failwith "" in
        let tmi = try tryfind (try_m c') facts
                  with Failure _ ->
                    try let l,r = dest_eq c' in
                        (try try_m r l with Failure _ -> try_m l r)
                    with Failure _ -> [] in
        go (tmi @ theta) rest in
  let theta = go [] (conjuncts body) in
  let wits = map (fun v -> try rev_assoc v theta with Failure _ -> v) vs in
  (MAP_EVERY EXISTS_TAC wits THEN ASM_REWRITE_TAC[]) g;;
