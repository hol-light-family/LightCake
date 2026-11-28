(* ========================================================================= *)
(* cfLetAutoLib: port of HOL4 characteristic/cfLetAutoLib.sml (CakeML v3479), *)
(* the xlet_auto tactic: on a goal cf_let n F1 F2 env H Q whose F1 is an     *)
(* application (cf_app) or a constructor (cf_con), it finds a specification *)
(* of the application, instantiates it from the arguments, the assumptions  *)
(* and the precondition H (heap frame theorems HPROP_INJ, equality types,   *)
(* refinement invariants, unification heuristics), builds the post-        *)
(* condition of the let from the specification's post-condition and the    *)
(* frame, and applies xlet with it and xapp_spec with the instantiated       *)
(* specification.                                                           *)
(*                                                                           *)
(* HOL4's algorithm step by step, with HOL4's orders and generated names    *)
(* (nv1, the frame, ...).  HOL4 library functions with another behaviour in *)
(* HOL Light are emulated (prefix CFT3AUX_; HOL4's variant and prim_variant *)
(* are cfHol4TermOrder's, by name only, unlike HOL Light's): SPEC_ALL,       *)
(* GEN_ALL (variable orders), dest_imp (a negation ~t is t ==> F),           *)
(* mapfilter (left to right, every exception but an interrupt), tryfind,    *)
(* Lib.sort (HOL4's merge sort, equal elements reversed), Int.fromString,   *)
(* match_terml and raw_match with fixed variables and type variables.       *)
(* HOL4's THEN1 and NTH_GOAL are cfTacticsLib's.  HOL4's redex-residue      *)
(* records are pairs (redex, residue) here; CFT3AUX_hl turns them into HOL  *)
(* Light's (residue, redex) instantiations.  HOL4's Satisfy library, which  *)
(* cfLetAutoLib opens, is not used by it: nothing of it is ported.          *)
(*                                                                           *)
(* Registries (HOL4 ThmSetData exporters, applied by the attributes          *)
(* [hprop_inj] and [xlet_auto_match]): export_frame_thms,                    *)
(* export_match_thms, export_refinement_invariants and                      *)
(* export_equality_type_thms take theorems (HOL4: theorem names) and record *)
(* them for the file being loaded; a file sees what the files of its needs  *)
(* closure registered (as HOL4 sees what its ancestor theories exported),   *)
(* newest first, then the built-in theorems of this file.                   *)
(*                                                                           *)
(* Simpsets: HOL4's bool_ss is cfHeapsBaseLib_bool_ss; list_ss is the kit's *)
(* global simpset (the datatype and case rewrites, numerals, unwinding)     *)
(* with NOT_ss, the [simp] theorems of hol4/basic.ml and hol4/list.ml (HOL4 *)
(* thy_ssfrag of combin, pair, option, sum, arithmetic, list), IN_INSERT,   *)
(* NOT_IN_EMPTY, IN_UNION and the kit's arithmetic (ARITH_ss); the default  *)
(* simpset adds the [simp] theorems of cfTactics, cfHeapsBase and cf and    *)
(* HOL4's integer [simp] theorems (CFT3AUX_integer_simps); HOL4's SQI_ss is *)
(* the unwinding of the kit's simpset; srw_ss is the kit's project simpset. *)
(* All of them run on the kit's simplifier (CAKE_SIMPLIFY_CONV).            *)
(* ========================================================================= *)

needs "translator/ml_translator.ml";;
needs "characteristic/cfLetAuto.ml";;
needs "characteristic/cf.ml";;
needs "characteristic/cfTactics.ml";;
needs "characteristic/cfSyntax.ml";;
needs "characteristic/cfHol4TermOrder.ml";;
needs "characteristic/cfHeapsBaseSyntax.ml";;
needs "characteristic/cfHeapsBaseLib.ml";;
needs "characteristic/cfHeapsLib.ml";;
needs "characteristic/cfTacticsLib.ml";;
needs "characteristic/eqSolveRewriteLib.ml";;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* HOL4 library functions with HOL4's behaviour                              *)
(* ------------------------------------------------------------------------- *)

(* HOL4 Portable.total: every exception but an interrupt *)
let CFT3AUX_total f x =
  try Some (f x) with Sys.Break -> raise Sys.Break | _ -> None;;

(* HOL4 Portable.mapfilter: left to right *)
let CFT3AUX_mapfilter f l =
  let rec mf l =
    match l with
      [] -> []
    | h::t -> (match CFT3AUX_total f h with
                 Some y -> let rest = mf t in y::rest
               | None -> mf t) in
  mf l;;

(* HOL4 Lib.tryfind *)
let CFT3AUX_tryfind f l =
  let rec tf l =
    match l with
      [] -> failwith "tryfind: all applications failed"
    | h::t -> (match CFT3AUX_total f h with Some y -> y | None -> tf t) in
  tf l;;

(* HOL4 Lib.first *)
let CFT3AUX_first p l =
  try find p l with Failure _ -> failwith "first: unsatisfied predicate";;

(* HOL4 Portable.sort, a naive merge sort: the list sorted so far is merged *)
(* with the next element, which goes first unless p holds                   *)
let CFT3AUX_sort (p:'a->'a->bool) (l:'a list) =
  let rec merge a b =
    match a,b with
      [],_ -> b
    | _,[] -> a
    | (x::t1),(y::t2) -> if p x y then x :: merge t1 b else y :: merge a t2 in
  let rec srt ll =
    match ll with
      [] -> []
    | [a] -> a
    | h1::h2::t -> srt (merge h1 h2 :: t) in
  srt (map (fun x -> [x]) l);;

(* SML Int.fromString: initial white space, an optional sign + ~ -, then    *)
(* at least one digit; the rest of the string is ignored                    *)
let CFT3AUX_int_of_string (s:string) : int =
  let n = String.length s in
  let rec skip i = if i < n && (s.[i] = ' ' || s.[i] = '\t' || s.[i] = '\n') then skip (i+1)
                   else i in
  let i = skip 0 in
  let neg,i = if i < n && (s.[i] = '~' || s.[i] = '-') then true,i+1
              else if i < n && s.[i] = '+' then false,i+1 else false,i in
  let rec digits j = if j < n && s.[j] >= '0' && s.[j] <= '9' then digits (j+1) else j in
  let j = digits i in
  if j = i then failwith "string_to_int: not convertable" else
  let v = int_of_string (String.sub s i (j - i)) in
  if neg then -v else v;;

let CFT3AUX_is_prefix (p:string) (s:string) =
  String.length p <= String.length s && String.sub s 0 (String.length p) = p;;

(* HOL4 dest_imp, is_imp and strip_imp: a negation ~t is t ==> F *)
let CFT3AUX_dest_imp tm =
  try dest_imp tm with Failure _ ->
  try dest_neg tm,cake_false_tm with Failure _ -> failwith "dest_imp";;

let CFT3AUX_is_imp tm = can CFT3AUX_dest_imp tm;;

let CFT3AUX_strip_imp tm =
  let rec strip acc m =
    match CFT3AUX_total CFT3AUX_dest_imp m with
      None -> rev acc,m
    | Some (a,c) -> strip (a::acc) c in
  strip [] tm;;

(* HOL4 same_const: constants of the same name, whatever their types *)
let CFT3AUX_same_const c1 c2 =
  match c1,c2 with
    Const(n1,_),Const(n2,_) -> n1 = n2
  | _ -> false;;

(* HOL4's sets of variables (HOLset, Term.compare: by name, then type) are   *)
(* lists without duplicates; listItems is evarsConseqConvLib_sorted_vars     *)
let CFT3AUX_FVL (tml:term list) (acc:term list) =
  evarsConseqConvLib_sorted_vars (freesl tml @ acc);;

(* the type variables of terms, sorted by name (HOL4 Type.compare) *)
let CFT3AUX_tyvars (tml:term list) : hol_type list =
  let tvs = itlist (fun t acc -> union (type_vars_in_term t) acc) tml [] in
  sort (fun a b -> dest_vartype a < dest_vartype b) tvs;;

(* HOL4 redex-residue pairs to HOL Light instantiations *)
let CFT3AUX_hl (l:('a * 'a) list) = map (fun (x,y) -> (y,x)) l;;

(* HOL4 Term.all_consts: the names of the constants.  HOL4's constants with *)
(* a name that HOL4's ivariant can take for a numbered variant of a          *)
(* variable (a variable-like prefix and then digits) and that LightCake      *)
(* writes otherwise are added (HOL4 words and bitstring theories)            *)
let CFT3AUX_hol4_const_names =
  ["n2w"; "w2n"; "w2w"; "sw2sw"; "v2w"; "w2v"; "v2n"; "n2v"; "v2s"; "s2v";
   "i2w"; "w2i"; "n2l"; "l2n"; "s2n"; "n2s"; "w2l"; "l2w"; "w2s"; "s2w"];;

let CFT3AUX_all_const_names () =
  map fst (constants()) @ CFT3AUX_hol4_const_names;;

(* HOL4 inST: a constant of that name (the kit's table of the constants) *)
let CFT3AUX_inST (s:string) = cake_ptab_sync (); can cake_ptab_const_type s;;

(* HOL4 Drule.SPEC_ALL: the bound variables renamed (prim_variant, the last *)
(* first) apart from the free variables of the hypotheses and conclusion    *)
let CFT3AUX_SPEC_ALL th =
  if is_forall (concl th) then
    let hvs = evarsConseqConvLib_sorted_vars (freesl (hyp th)) in
    let fvs = evarsConseqConvLib_sorted_vars (frees (concl th)) in
    let vars = fst (strip_forall (concl th)) in
    let _,l = itlist (fun v (vs,l) -> let v' = cf_hol4_prim_variant vs v in
                                      (v'::vs, v'::l)) vars (hvs @ fvs,[]) in
    SPECL l th
  else th;;

(* HOL4 Drule.SPEC_VAR *)
let CFT3AUX_SPEC_VAR th =
  let bvar,_ = dest_forall (concl th) in
  let bv' = cf_hol4_prim_variant (evarsConseqConvLib_sorted_vars (freesl (hyp th))) bvar in
  bv',SPEC bv' th;;

(* HOL4 Drule.GEN_ALL: the smallest variable (Term.compare) innermost *)
let CFT3AUX_GEN_ALL th =
  let vs = evarsConseqConvLib_sorted_vars
             (subtract (frees (concl th)) (freesl (hyp th))) in
  rev_itlist (fun v th -> GEN v th) vs th;;

(* HOL4 match_terml tyfixed tmfixed pat ob: (term subst, type subst) as      *)
(* HOL4 redex-residue pairs without identities; the redexes have the      *)
(* instantiated types; fixed variables and type variables match themselves  *)
let CFT3AUX_match_terml (tyfixed:hol_type list) (tmfixed:term list) pat ob =
  let (_,tminst,tyinst) = term_match tmfixed pat ob in
  if exists (fun (ty,tv) -> mem tv tyfixed && ty <> tv) tyinst
  then failwith "match_terml: fixed type variable" else
  (map (fun (t,v) -> (v,t)) (filter (fun (t,v) -> t <> v) tminst),
   map (fun (ty,tv) -> (tv,ty)) (filter (fun (ty,tv) -> ty <> tv) tyinst));;

(* HOL4 raw_match as cfLetAutoLib uses it: the substitution and the          *)
(* identities of the unfixed variables (every free variable of pat that is   *)
(* not fixed gets a pair), and the same for the type variables              *)
let CFT3AUX_raw_match (tyfixed:hol_type list) (tmfixed:term list) pat ob =
  let (_,tminst,tyinst) = term_match tmfixed pat ob in
  if exists (fun (ty,tv) -> mem tv tyfixed && ty <> tv) tyinst
  then failwith "raw_match: fixed type variable" else
  let pvars = filter (fun v -> not (mem v tmfixed)) (frees pat) in
  let tms = map (fun v -> let v' = inst tyinst v in (v', vsubst tminst v')) pvars in
  let ptvs = filter (fun tv -> not (mem tv tyfixed)) (type_vars_in_term pat) in
  let tys = map (fun tv -> (tv, type_subst tyinst tv)) ptvs in
  (tms,tys);;

(* the first goal left by a tactic (HOL4 tac g |> #1 |> List.hd) *)
let CFT3AUX_first_goal (gs:goalstate) : goal =
  match gs with
    (_,g::_,_) -> g
  | _ -> failwith "no goal left";;

(* ------------------------------------------------------------------------- *)
(* The simpsets                                                              *)
(* ------------------------------------------------------------------------- *)

(* the [simp] theorems registered by the src files whose path ends with f   *)
(* (HOL4 BasicProvers.thy_ssfrag)                                           *)
let CFT3AUX_thy_simps (f:string) : thm list =
  let sfx = "/" ^ f in
  let ends_with s =
    let n = String.length s and k = String.length sfx in
    n >= k && String.sub s (n - k) k = sfx in
  flat (map snd (filter (fun (g,_) -> ends_with g) (!cake_simp_buckets)));;

(* HOL4 integerTheory's [simp] theorems (and its export_rewrites list) that *)
(* HOL Light states with the same meaning                                    *)
let CFT3AUX_integer_simps =
  [INT_ADD_LID; INT_ADD_RID; INT_ADD_LINV; INT_ADD_RINV; INT_MUL_LID;
   INT_MUL_RID; INT_MUL_LZERO; INT_MUL_RZERO; INT_NEG_NEG; INT_LE_REFL;
   INT_NEG_0; INT_OF_NUM_LT; INT_OF_NUM_EQ; INT_SUB_LZERO; INT_SUB_RZERO;
   INT_EQ_NEG2; NUM_OF_INT_OF_NUM; INT_ADD_SUB; INT_ADD_SUB2; INT_EQ_ADD_LCANCEL;
   INT_EQ_ADD_RCANCEL; INT_OF_NUM_LE; INT_LE_LADD; INT_LE_RADD;
   INT_LT_LADD; INT_LT_RADD; INT_LT_REFL; INT_OF_NUM_MUL;
   INT_NEG_EQ_0; INT_SUB_REFL; INT_SUB_ADD; INT_SUB_ADD2; INT_SUB_RNEG;
   INT_NEG_SUB; INT_ENTIRE; INT_OF_NUM_ADD; INT_OF_NUM_POW;
   INT_DIV; INT_DIV_NEG; INT_MOD; INT_MOD0];;

(* HOL4 bool_ss *)
let CFT3AUX_bool_ss_conv (thl:thm list) : conv =
  CAKE_SIMPLIFY_CONV cfHeapsBaseLib_bool_ss thl;;

(* HOL4 bossLib.list_ss: the kit's basic rewrites (without the let          *)
(* rewrites: list_ss has no LET_ss), the case, distinctness and injectivity *)
(* rewrites of the library types only (HOL4's PAIR_ss, OPTION_ss, SUM_ss and *)
(* the list theory; no TypeBase rewrites of other types), NOT_ss, the        *)
(* [simp] theorems of hol4/basic.ml and hol4/list.ml, numerals, unwinding    *)
(* and the kit's arithmetic                                                  *)
let CFT3AUX_list_ss =
  let basic = filter (fun th -> not (th == LET_DEF || th == LET_END_DEF)) cake_basic_rewrites in
  let type_rws =
    flat (map (fun ty -> try let ci = case_info_of_tyname ty in
                             ci.ci_def :: ci.ci_distinct @ ci.ci_inject
                         with Failure _ -> [])
              ["prod"; "num"; "sum"; "option"; "list"]) in
  let ss = ss_of_thms (basic @ type_rws @ kit_not_ss_rewrites @
                       CFT3AUX_thy_simps "hol4/basic.ml" @ CFT3AUX_thy_simps "hol4/list.ml" @
                       [IN_INSERT; NOT_IN_EMPTY; IN_UNION]) (cake_base_ss()) in
  kit_arith_ss ss;;

(* HOL4 list_ss ++ SQI_ss: the kit's simpset unwinds already *)
let CFT3AUX_list_sqi_ss = CFT3AUX_list_ss;;

let CFT3AUX_simp_conv (ss:simpset) (thl:thm list) : conv = CAKE_SIMPLIFY_CONV ss thl;;

(* HOL4 SIMP_CONV (srw_ss()) thl: the kit's project simpset *)
let CFT3AUX_srw_simp_conv (thl:thm list) : conv = CAKE_SIMP_CONV thl;;

(* ------------------------------------------------------------------------- *)
(* Theorems, conversions, solvers used by the xlet_auto tactic               *)
(* ------------------------------------------------------------------------- *)

(* TODO gen rid of every usage of this (HOL4) *)
let CONV_TERM (conv:conv) t = rhs (concl (conv t));;

(* the registrations, newest first: (registry, file, theorems) *)
let CFT3AUX_registry = ref ([] : (string * string * thm list) list);;

let CFT3AUX_register (reg:string) (thl:thm list) =
  CFT3AUX_registry := (reg,cake_context_key(),thl) :: !CFT3AUX_registry;;

(* what the current file sees: the registrations of its needs closure *)
let CFT3AUX_visible (reg:string) : thm list =
  let key = cake_context_key() in
  let seen f = key = "*" || f = "*" || f = key || Hashtbl.mem (kit_closure_set key) f in
  flat (map (fun (r,f,thl) -> if r = reg && seen f then thl else []) !CFT3AUX_registry);;

(* Theorems used to compute the frame *)
let FRAME_THMS = [REF_HPROP_INJ; ARRAY_HPROP_INJ; W8ARRAY_HPROP_INJ];;

let add_frame_thms thms = CFT3AUX_register "hprop_inj" thms;;
let get_frame_thms () = CFT3AUX_visible "hprop_inj" @ FRAME_THMS;;

(* HOL4's exporter adds the theorems one at a time: the last one first *)
let export_frame_thms (thms:thm list) = List.iter (fun th -> add_frame_thms [th]) thms;;

(* Refinement invariants: definitions *)
let RI_DEFSL = ref ([] : thm list);;
let add_RI_defs defs = CFT3AUX_register "ri_defs" defs;;
let get_RI_defs () = CFT3AUX_visible "ri_defs" @ !RI_DEFSL;;

(* Theorem generation *)
let generate_expand_retract_thms ri_defs =
  let ri_l = map (fun x -> fst (dest_eq (concl (SPEC_ALL x)))) ri_defs in
  let inst_ri ri =
    try
      let ty = hd (snd (dest_type (type_of ri))) in
      let v = mk_var("v",ty) in
      let v' = cf_hol4_variant (frees ri) v in
      mk_comb(ri,v')
    with Failure _ -> ri in
  let inst_ri_l = map inst_ri ri_l in
  let expandThms =
    map (GEN_ALL o CFT3AUX_srw_simp_conv (ri_defs @ get_RI_defs())) inst_ri_l in
  let retractThms = map GSYM expandThms in
  (expandThms,retractThms);;

(* Theorems to expand or retract the definitions of refinement invariants *)
let RI_EXPAND_THMSL = ref [UNIT_TYPE_EXPAND];;
let RI_RETRACT_THMSL = ref [UNIT_TYPE_RETRACT];;
let add_expand_retract_thms expandThms retractThms =
  CFT3AUX_register "ri_expand" expandThms;
  CFT3AUX_register "ri_retract" retractThms;;

let get_expand_thms () = CFT3AUX_visible "ri_expand" @ !RI_EXPAND_THMSL;;
let get_retract_thms () = CFT3AUX_visible "ri_retract" @ !RI_RETRACT_THMSL;;

(* HOL4 FULL_SIMP_TAC (srw_ss()) is the kit's RFS *)
let cf_EXPAND_TAC g = RFS (get_expand_thms()) g;;
let RETRACT_TAC g = RFS (get_retract_thms()) g;;
let REWRITE_RI_TAC g = (cf_EXPAND_TAC THEN RETRACT_TAC) g;;

(* List of equality types *)
let EQUALITY_TYPE_THMS = ref ([] : thm list);;

let add_equality_type_thms thms =
  CFT3AUX_register "equality_types" (flat (map CONJUNCTS thms));;
let get_equality_type_thms () =
  CFT3AUX_visible "equality_types" @ !EQUALITY_TYPE_THMS;;

(* Unicity theorems *)
let INTRO_RW_THMS = ref [NUM_INT_EQ; LIST_REL_UNICITY_RIGHT; LIST_REL_UNICITY_LEFT;
                         EQTYPE_UNICITY_R; EQTYPE_UNICITY_L];;

let add_intro_rewrite_thms thms = CFT3AUX_register "intro_rw" thms;;
let get_intro_rewrite_thms () = CFT3AUX_visible "intro_rw" @ !INTRO_RW_THMS;;

(* Automatic generation of theorems (HOL4: not used, export_equality_type_  *)
(* thms_aux has the call commented out)                                     *)
let generate_RI_unicity_thms eq_type_thms =
  let get_ref_inv th = snd (dest_comb (concl th)) in
  let get_types ref_inv =
    match snd (dest_type (type_of ref_inv)) with
      [t1;t'] -> (match snd (dest_type t') with
                    [t2;_] -> (t1,t2)
                  | _ -> failwith "get_types")
    | _ -> failwith "get_types" in
  let gen_left_rule eq_type_thm =
    let ref_inv = get_ref_inv eq_type_thm in
    let t1,t2 = get_types ref_inv in
    let th1 = INST_TYPE [t1,`:A`] EQTYPE_UNICITY_L in
    let th2 = ISPEC ref_inv th1 in
    let x1,x2,y = mk_var("x1",t1),mk_var("x2",t1),mk_var("y",t2) in
    let th3 = SPECL [x1;x2;y] th2 in
    GEN_ALL (MP th3 eq_type_thm) in
  let gen_right_rule eq_type_thm =
    let ref_inv = get_ref_inv eq_type_thm in
    let t1,t2 = get_types ref_inv in
    let th1 = INST_TYPE [t1,`:A`] EQTYPE_UNICITY_R in
    let th2 = ISPEC ref_inv th1 in
    let x,y1,y2 = mk_var("x",t1),mk_var("y1",t2),mk_var("y2",t2) in
    let th3 = SPECL [x;y1;y2] th2 in
    GEN_ALL (MP th3 eq_type_thm) in
  let eq_type_thms = flat (map CONJUNCTS eq_type_thms) in
  let left_rules = map gen_left_rule eq_type_thms in
  let right_rules = map gen_right_rule eq_type_thms in
  left_rules @ right_rules;;

let export_equality_type_thms_aux thms =
  let thms = map (CONV_RULE (PURE_REWRITE_CONV [IMP_CONJ])) thms in
  add_equality_type_thms thms;;

let export_equality_type_thms (thms:thm list) =
  List.iter (fun th -> export_equality_type_thms_aux [th]) thms;;

let () =
  EQUALITY_TYPE_THMS :=
    flat (map CONJUNCTS (map (CONV_RULE (PURE_REWRITE_CONV [IMP_CONJ]))
                            [EqualityType_NUM_BOOL; EqualityType_LIST_TYPE;
                             EqualityType_PAIR_TYPE]));;

(* Basic rewrite theorems *)
let RW_THMS =
  ref [(* Handle the int_of_num operator *)
       INT_OF_NUM_ADD;
       INT_OF_NUM_TIMES;
       cf_INT_OF_NUM_LE;
       INT_OF_NUM_LESS;
       cf_INT_OF_NUM_GE;
       INT_OF_NUM_GREAT;
       cf_INT_OF_NUM_EQ;
       INT_OF_NUM_SUBS;
       INT_OF_NUM_SUBS_2;
       (* Handle lists *)
       LENGTH_NIL;
       LENGTH_NIL_SYM;
       REPLICATE_APPEND_DECOMPOSE;
       REPLICATE_APPEND_DECOMPOSE_SYM;
       LIST_REL_DECOMPOSE_RIGHT;
       LIST_REL_DECOMPOSE_LEFT;
       LENGTH_REPLICATE;
       TAKE_LENGTH_ID;
       DROP_nil;
       DROP_LENGTH_TOO_LONG;
       NULL_EQ;
       (* Arithmetic equations simplification *)
       NUM_EQ_SIMP1;
       NUM_EQ_SIMP2;
       NUM_EQ_SIMP3;
       NUM_EQ_SIMP4;
       NUM_EQ_SIMP5;
       NUM_EQ_SIMP6;
       NUM_EQ_SIMP7;
       NUM_EQ_SIMP8;
       NUM_EQ_SIMP9;
       NUM_EQ_SIMP10;
       NUM_EQ_SIMP11;
       NUM_EQ_SIMP12;
       MIN_DEF];;

let add_rewrite_thms thms = CFT3AUX_register "rewrites" thms;;
let get_rewrite_thms () = CFT3AUX_visible "rewrites" @ !RW_THMS;;

(* Default simpset *)
let DEF_SIMPSET =
  ref (ss_of_thms (CFT3AUX_thy_simps "characteristic/cfTactics.ml" @
                   CFT3AUX_thy_simps "characteristic/cfHeapsBase.ml" @
                   CFT3AUX_thy_simps "characteristic/cf.ml" @
                   CFT3AUX_thy_simps "characteristic/cf_p1.ml" @
                   CFT3AUX_thy_simps "characteristic/cf_p2.ml" @
                   CFT3AUX_thy_simps "characteristic/cf_p3.ml" @
                   CFT3AUX_thy_simps "characteristic/cf_p4.ml" @
                   CFT3AUX_integer_simps) CFT3AUX_list_ss);;

(* HOL4: only works locally *)
let add_simp_frag (thl:thm list) = DEF_SIMPSET := ss_of_thms thl (!DEF_SIMPSET);;
let get_default_simpset () = !DEF_SIMPSET;;

let add_refinement_invariants ri_defs =
  let expandThms,retractThms = generate_expand_retract_thms ri_defs in
  let invertDefs = map GSYM ri_defs in
  add_RI_defs ri_defs;
  add_expand_retract_thms (expandThms @ ri_defs) (invertDefs @ retractThms);;

let export_refinement_invariants (thms:thm list) =
  List.iter (fun th -> add_refinement_invariants [th]) thms;;

(* Don't put UNIT_TYPE in here and use UNIT_TYPE_EXPAND and UNIT_TYPE_RETRACT *)
(* instead - because of the nature of the unit type, the automatically      *)
(* generated retract rule for UNIT_TYPE introduces a new variable (HOL4)    *)
let () =
  let ri_defs = [ml_NUM_def; ml_INT_def; ml_BOOL_def; STRING_TYPE_def] in
  let expandThms,retractThms = generate_expand_retract_thms ri_defs in
  RI_DEFSL := ri_defs @ !RI_DEFSL;
  RI_EXPAND_THMSL := (expandThms @ ri_defs) @ !RI_EXPAND_THMSL;
  RI_RETRACT_THMSL := (map GSYM ri_defs @ retractThms) @ !RI_RETRACT_THMSL;;

let add_match_thms thms =
  (* Partition the theorems between the rewrite theorems and the intro       *)
  (* rewrite ones                                                            *)
  let rec is_intro_rw t =
    let vars,t' = strip_forall t in
    let imps,t'' = CFT3AUX_strip_imp t' in
    match vars,imps with
      [],[] ->
        (try let leq,req = dest_eq t'' in
             let lvars = frees leq and rvars = frees req in
             not (subset rvars lvars)
         with Failure _ -> false)
    | _ -> is_intro_rw t'' in
  let intro_rws,rws = partition (is_intro_rw o concl) thms in
  add_intro_rewrite_thms intro_rws;
  add_rewrite_thms rws;;

let export_match_thms (thms:thm list) = List.iter (fun th -> add_match_thms [th]) thms;;

(* Store the last iteration of the manipulated app_spec for debugging       *)
(* purposes, if xlet_auto fails                                             *)
let debug_app_spec = ref (REFL cake_true_tm);;
let debug_get_app_spec () = !debug_app_spec;;
let debug_set_app_spec app_spec = debug_app_spec := app_spec;;

(* set_sep syntax *)
let sep_imp_tm = `SEP_IMP:hprop->hprop->bool`;;
let CFT3AUX_sep_imp_gen = `SEP_IMP:((A->bool)->bool)->((A->bool)->bool)->bool`;;
let mk_sep_imp (t1,t2) = mk_icomb(mk_icomb(CFT3AUX_sep_imp_gen,t1),t2);;

(* semanticPrimitives syntax: the field c of sem_env *)
let sem_env_c_tm = `sem_env_c:v sem_env->(mlstring,mlstring,num#stamp)namespace`;;
let mk_sem_env_c env = mk_comb(sem_env_c_tm,env);;
let dest_sem_env_c tm =
  match tm with
    Comb(Const("sem_env_c",_),env) -> env
  | _ -> failwith "dest_sem_env_c";;
let is_sem_env_c tm = can dest_sem_env_c tm;;

let set_sep_cond_hprop_tm = `set_sep_cond:bool->hprop`;;
let mk_cond_hprop tm = mk_comb(set_sep_cond_hprop_tm,tm);;

(* ------------------------------------------------------------------------- *)
(* Some conversions used to perform the matching                             *)
(* ------------------------------------------------------------------------- *)

(* MP_ASSUML:  (!a in T'. T |= a)   T' |= g   gives   T |= g *)
let MP_ASSUML thl th =
  let conclList = map (fun x -> (concl x,x)) thl in
  let num_hyps = length (hyp th) in
  let th' = DISCH_ALL th in
  let rec rec_mp th n =
    if n > 0 then
      let h = fst (dest_imp (concl th)) in
      let hyp_th =
        try snd (find (fun (c,_) -> aconv c h) conclList)
        with Failure _ -> failwith ("MP_ASSUML: Could not find the hypothesis: " ^
                                    string_of_term h) in
      rec_mp (MP th hyp_th) (n-1)
    else th in
  rec_mp th' num_hyps;;

(* CONV_ASSUM: rewrite an assumption list; the conjuncts of the assumptions *)
(* as theorems, each simplified if possible                                 *)
let CONV_ASSUM (sset:simpset) (rws:thm list) (asl:term list) =
  let tautl = flat (map (CONJUNCTS o ASSUME) asl) in
  let try_conv th = try CONV_RULE (CFT3AUX_simp_conv sset rws) th with Failure _ -> th in
  map try_conv tautl;;

(* INTRO_REWRITE: use rewrite rules of the form h1 ==> ... ==> hn ==> PAT    *)
(* <=> y = z                                                                 *)
let INTRO_REWRITE_CONV (thl:thm list) (asl:term list) : conv =
  let base_thms = map ASSUME asl @ thl in
  let disj_thl = flat (map CONJUNCTS thl) in
  let match_on_asl th = CFT3AUX_mapfilter (MATCH_MP th) base_thms in
  let is_rw_th th = is_eq (concl (SPEC_ALL th)) in
  let rec generate_rewrites thl =
    let rewrite_thl,thl' = partition is_rw_th thl in
    let thl'' = flat (CFT3AUX_mapfilter match_on_asl thl') in
    match thl'' with
      [] -> rewrite_thl
    | _ -> List.rev_append (generate_rewrites thl'') rewrite_thl in
  let rw_thms = generate_rewrites disj_thl in
  CFT3AUX_bool_ss_conv rw_thms;;

let INTRO_REWRITE_TAC (rws:thm list) : tactic = fun ((asl,w) as g) ->
  CONV_TAC (INTRO_REWRITE_CONV rws (map (concl o snd) asl)) g;;

(* RENAME_SPEC_ALL *)
let rec RENAME_SPEC_ALL (varsl:term list) th =
  try
    let v,th' = CFT3AUX_SPEC_VAR th in
    let v' = cf_hol4_variant varsl v in
    if v' <> v then RENAME_SPEC_ALL (v'::varsl) (INST [v',v] th')
    else RENAME_SPEC_ALL (v::varsl) th'
  with Failure _ -> th;;

(* ------------------------------------------------------------------------- *)
(* Functions                                                                 *)
(* ------------------------------------------------------------------------- *)

let cfLetAutoLib_ERR (f:string) (msg:string) = failwith (f ^ ": " ^ msg);;

(* TODO: move to semanticPrimitivesSyntax (HOL4) *)
let build_conv_tm = `build_conv`;;
let mk_build_conv (a,b,c) = mk_icomb(mk_icomb(mk_icomb(build_conv_tm,a),b),c);;
let dest_build_conv tm =
  match tm with
    Comb(Comb(Comb(Const("build_conv",_),a),b),c) -> (a,b,c)
  | _ -> failwith "dest_build_conv";;
let is_build_conv tm = can dest_build_conv tm;;

(* TODO: move to cfNormaliseSyntax? (HOL4) *)
let exp2v_tm = `exp2v`;;
let mk_exp2v (env,e) = mk_icomb(mk_icomb(exp2v_tm,env),e);;
let dest_exp2v tm =
  match tm with
    Comb(Comb(Const("exp2v",_),env),e) -> (env,e)
  | _ -> failwith "dest_exp2v";;
let is_exp2v tm = can dest_exp2v tm;;

let CFT3AUX_dest_some tm =
  match tm with
    Comb(Const("SOME",_),x) -> x
  | _ -> failwith "dest_some";;

let CFT3AUX_v_ty = `:v`;;

let EqualityType_tm = `EqualityType:(A->v->bool)->bool`;;

let CFT3AUX_dest_EqualityType tm =
  match tm with
    Comb(Const("EqualityType",_),a) -> a
  | _ -> failwith "dest_EqualityType";;

(* Manipulation of expressions *)

let get_value env e = CFT3AUX_dest_some (CONV_TERM reduce_conv (mk_exp2v (env,e)));;

(* Rename a variable by adding numbers rather than adding primes - useful   *)
(* for xlet_auto, which introduces variables (Postv, Poste, Post)  (HOL4)    *)

let dest_suffix (s:string list) =
  let is_suffix_char c = (String.length c = 1 && c >= "0" && c <= "9") || c = "'" in
  let rec rec_dest s1 s2 =
    match s2 with
      c::s2' -> if is_suffix_char c then rec_dest (c::s1) s2' else (rev (c::s2'), s1)
    | [] -> failwith "dest_suffix" in
  rec_dest [] (rev s);;

let ivariant (varsl:term list) v =
  if not (is_var v) then failwith "variant: not a variable" else
  let vname = fst (dest_var v) in
  let var_names = map (fst o dest_var) varsl in
  if mem vname var_names || CFT3AUX_inST vname || mem vname CFT3AUX_hol4_const_names then
    let varnamesl = var_names @ CFT3AUX_all_const_names () in
    let name_pre = implode (fst (dest_suffix (explode vname))) in
    let filt_names = filter (CFT3AUX_is_prefix name_pre) varnamesl in
    let l = String.length name_pre in
    let drop s = String.sub s l (String.length s - l) in
    let suffixes = map drop filt_names in
    let nums = CFT3AUX_mapfilter CFT3AUX_int_of_string suffixes in
    let max_s = itlist max nums 0 in
    let suffix = string_of_int (max_s + 1) in
    mk_var(name_pre ^ suffix,type_of v)
  else v;;

(* [dest_post_condition] *)
let dest_post_condition c =
  if is_postv c then
    let v,p = dest_postv c in (Some v,Some p,None,None,None,None,None,None)
  else if is_poste c then
    let e,p = dest_poste c in (None,None,Some e,Some p,None,None,None,None)
  else if is_postd c then
    let io,p = dest_postd c in (None,None,None,None,None,None,Some io,Some p)
  else if is_postve c then
    let v,pv,e,pe = dest_postve c in (Some v,Some pv,Some e,Some pe,None,None,None,None)
  else if is_postvd c then
    let v,pv,io,pd = dest_postvd c in (Some v,Some pv,None,None,None,None,Some io,Some pd)
  else if is_posted c then
    let e,pe,io,pd = dest_posted c in (None,None,Some e,Some pe,None,None,Some io,Some pd)
  else if is_post c then
    let v,pv,e,pe,fl,pf,io,pd = dest_post c in
    (Some v,Some pv,Some e,Some pe,Some fl,Some pf,Some io,Some pd)
  else failwith "rename_dest_post: Not a heap post-condition";;

(* [rename_dest_post] *)
let rename_dest_post ((varsl:term list),c) =
  if is_postv c then
    let postv_v,postv_pred = dest_postv c in
    let postv_v' = cf_hol4_variant varsl postv_v in
    let postv_pred' = vsubst [postv_v',postv_v] postv_pred in
    (Some postv_v',Some postv_pred',None,None,None,None,None,None)
  else if is_poste c then
    let poste_v,poste_pred = dest_poste c in
    let poste_v' = cf_hol4_variant varsl poste_v in
    let poste_pred' = vsubst [poste_v',poste_v] poste_pred in
    (None,None,Some poste_v',Some poste_pred',None,None,None,None)
  else if is_postd c then
    let postd_io,postd_pred = dest_postd c in
    let postd_io' = cf_hol4_variant varsl postd_io in
    let postd_pred' = vsubst [postd_io',postd_io] postd_pred in
    (None,None,None,None,None,None,Some postd_io',Some postd_pred')
  else if is_postve c then
    let postv_v,postv_pred,poste_v,poste_pred = dest_postve c in
    let postv_v' = cf_hol4_variant varsl postv_v in
    let postv_pred' = vsubst [postv_v',postv_v] postv_pred in
    let poste_v' = cf_hol4_variant (postv_v'::varsl) poste_v in
    let poste_pred' = vsubst [poste_v',poste_v] poste_pred in
    (Some postv_v',Some postv_pred',Some poste_v',Some poste_pred',None,None,None,None)
  else if is_postvd c then
    let postv_v,postv_pred,postd_io,postd_pred = dest_postvd c in
    let postv_v' = cf_hol4_variant varsl postv_v in
    let postv_pred' = vsubst [postv_v',postv_v] postv_pred in
    let postd_io' = cf_hol4_variant (postv_v'::varsl) postd_io in
    let postd_pred' = vsubst [postd_io',postd_io] postd_pred in
    (Some postv_v',Some postv_pred',None,None,None,None,Some postd_io',Some postd_pred')
  else if is_posted c then
    let poste_v,poste_pred,postd_io,postd_pred = dest_posted c in
    let poste_v' = cf_hol4_variant varsl poste_v in
    let poste_pred' = vsubst [poste_v',poste_v] poste_pred in
    let postd_io' = cf_hol4_variant (poste_v'::varsl) postd_io in
    let postd_pred' = vsubst [postd_io',postd_io] postd_pred in
    (None,None,Some poste_v',Some poste_pred',None,None,Some postd_io',Some postd_pred')
  else if is_post c then
    let postv_v,postv_pred,poste_v,poste_pred,postf_args,postf_pred,postd_io,postd_pred =
      dest_post c in
    let postv_v' = cf_hol4_variant varsl postv_v in
    let postv_pred' = vsubst [postv_v',postv_v] postv_pred in
    let poste_v' = cf_hol4_variant (postv_v'::varsl) poste_v in
    let poste_pred' = vsubst [poste_v',poste_v] poste_pred in
    let rec variants ts l =
      match l with
        [] -> []
      | f::r -> let f' = cf_hol4_variant ts f in f'::variants (f'::ts) r in
    let postf_args' = variants (poste_v'::postv_v'::varsl) postf_args in
    let postf_pred' = vsubst (map2 (fun a a' -> (a',a)) postf_args postf_args') postf_pred in
    let postd_io' = cf_hol4_variant (postf_args' @ poste_v'::postv_v'::varsl) postd_io in
    let postd_pred' = vsubst [postd_io',postd_io] postd_pred in
    (Some postv_v',Some postv_pred',Some poste_v',Some poste_pred',
     Some postf_args',Some postf_pred',Some postd_io',Some postd_pred')
  else failwith "rename_dest_post: Not a heap post-condition";;

(* [rename_dest_exists]: the existential quantifiers of a heap condition,  *)
(* the bound variables renamed to prevent name conflicts                     *)
let rename_dest_exists ((varsl:term list),c) =
  let rec rec_dest varsl lv c =
    if is_sep_exists c then
      let nv,nc = dest_sep_exists c in
      let nv' = cf_hol4_variant varsl nv in
      let nc' = vsubst [nv',nv] nc in
      let nlv,fc = rec_dest (nv'::varsl) lv nc' in
      (nv'::nlv,fc)
    else ([],c) in
  rec_dest varsl [] c;;

(* [dest_pure_fact]: a pure fact (a heap predicate of the form &P) *)
let dest_pure_fact p =
  match p with
    Comb(f,x) when CFT3AUX_same_const set_sep_cond_hprop_tm f -> x
  | _ -> failwith "dest_pure_fact: Not a pure fact";;

(* [sort_heap_pred]: a pure fact or not, added to the according list *)
let sort_heap_pred hp hpl pfl =
  try let pure_pred = dest_pure_fact hp in (hpl,pure_pred::pfl)
  with Failure _ -> (hp::hpl,pfl);;

(* list_dest_star: the conjuncts of a star conjunction, split between heap *)
(* conditions and pure facts (both lists newest first, as in HOL4)          *)
let list_dest_star c =
  let rec rec_dest hpl pfl c =
    try
      let nc1,nc2 = dest_star c in
      let hpl1,pfl1 = rec_dest hpl pfl nc1 in
      let hpl2,pfl2 = rec_dest hpl1 pfl1 nc2 in
      (hpl2,pfl2)
    with Failure _ -> sort_heap_pred c hpl pfl in
  rec_dest [] [] c;;

(* [dest_heap_condition]: the existentially quantified variables, the heap *)
(* predicates and the pure facts                                             *)
let dest_heap_condition ((varsl:term list),c) =
  let ex_vl,c' = rename_dest_exists (varsl,c) in
  let hpl,pfl = list_dest_star c' in
  (ex_vl,hpl,pfl);;

(* [mk_heap_condition]: SEP_EXISTS x1 .. xn. H1 STAR .. STAR Hk STAR       *)
(* set_sep_cond P1 STAR .. STAR set_sep_cond Pl                             *)
let mk_heap_condition (ex_vl,hpl,pfl) =
  let c1 = list_mk_star hpl in
  let hprop_pfl = map (fun x -> mk_comb(set_sep_cond_hprop_tm,x)) pfl in
  let c2 = list_mk_star (c1::hprop_pfl) in
  itlist (fun v c -> mk_sep_exists (v,c)) ex_vl c2;;

(* [mk_post_condition]: a heap post condition from the optional parts *)
let mk_post_condition (postv_v,postv_pred,poste_v,poste_pred,postf_args,postf_pred,
                       postd_io,postd_pred) =
  match (postv_v,postv_pred,poste_v,poste_pred,postf_args,postf_pred,postd_io,postd_pred) with
    (Some v,Some pv,None,None,None,None,None,None) -> mk_postv (v,pv)
  | (None,None,Some e,Some pe,None,None,None,None) -> mk_poste (e,pe)
  | (None,None,None,None,None,None,Some io,Some pd) -> mk_postd (io,pd)
  | (Some v,Some pv,Some e,Some pe,None,None,None,None) -> mk_postve (v,pv,e,pe)
  | (Some v,Some pv,None,None,None,None,Some io,Some pd) -> mk_postvd (v,pv,io,pd)
  | (None,None,Some e,Some pe,None,None,Some io,Some pd) -> mk_posted (e,pe,io,pd)
  | (Some v,Some pv,Some e,Some pe,Some fl,Some pf,Some io,Some pd) ->
      mk_post (v,pv,e,pe,fl,pf,io,pd)
  | _ -> failwith "mk_heap_post_condition: Not valid parameters";;

(* ------------------------------------------------------------------------- *)
(* Get the post-condition given by the app specification                     *)
(* ------------------------------------------------------------------------- *)

(* [find_spec]: a specification for the application in the goal (the code  *)
(* of xspec, HOL4 cfTacticsLib)                                              *)
let find_spec g =
  let (asl,w) = CFT3AUX_first_goal (xapp_prepare_goal g) in
  let ffi_ty,f = goal_app_infos w in
  match xspec_in_asl f (map (concl o snd) asl) with
    Some (k,a) ->
      Format.print_string ("Using a " ^ spec_kind_toString k ^
                           " specification from the assumptions\n");
      cf_spec ffi_ty k (ASSUME a)
  | None ->
      match xspec_in_db f with
        Some (thy,name,k,thm) ->
          Format.print_string ("Using " ^ spec_kind_toString k ^ " specification " ^ name ^
                               " from theory " ^ thy ^ "\n");
          cf_spec ffi_ty k thm
      | None -> failwith ("find_spec: Could not find a specification for " ^
                          fst (dest_const f));;

(* [rename_dest_foralls]: the universal quantifiers removed, the bound      *)
(* variables renamed apart from the assumptions                             *)
let rename_dest_foralls ((asl:term list),spec) =
  let fvl = freesl asl in
  let rec rec_remove fvl spec =
    if not (is_forall spec) then ([],spec) else
    let x,spec' = dest_forall spec in
    let x' = cf_hol4_variant fvl x in
    let subst_spec = vsubst [x',x] spec' in
    let xl,fspec = rec_remove (x'::fvl) subst_spec in
    (x'::xl,fspec) in
  rec_remove fvl spec;;

(* [xlet_find_spec]: the app specification to use for a goal *)
let CFT3AUX_dummy_spec = `POSTv (v:v). set_sep_cond T`;;

(* HOL4 takes the first goal of xlet dummy_spec g; cfTacticsLib_xlet_goals_tm *)
(* gives xlet's goals before its branch tactics (the first goal is the same; *)
(* the third branch's xpull can cost seconds on big goals)                   *)
let xlet_find_spec g =
  let g' = CFT3AUX_first_goal (cfTacticsLib_xlet_goals_tm CFT3AUX_dummy_spec g) in
  CFT3AUX_SPEC_ALL (find_spec g');;

(* [xlet_dest_app_spec] (HOL4: not used) *)
let xlet_dest_app_spec (asl:term list) let_pre specH =
  let _,noquant_spec_tm = rename_dest_foralls (let_pre::asl,concl specH) in
  let impsl_spec = list_dest CFT3AUX_dest_imp noquant_spec_tm in
  (butlast impsl_spec,last impsl_spec);;

(* [xlet_subst_parameters]: the app specification is supposed to be         *)
(* quantified over all the unknwn variables                                 *)
let xlet_subst_parameters env app_info (asl:term list) let_pre app_spec =
  (* Retrieve the list of free variables *)
  let fvl = CFT3AUX_FVL (concl app_spec::app_info::let_pre::asl) [] in
  (* Retrieve the type variables *)
  let asl_typevars = CFT3AUX_tyvars (app_info::let_pre::asl) in
  let spec_typevars = CFT3AUX_tyvars [concl (DISCH_ALL app_spec)] in
  let redundant_typevars = filter (fun t -> mem t spec_typevars) asl_typevars in
  let all_typevars = union asl_typevars spec_typevars in
  let all_typevars_names = setify (map dest_vartype all_typevars) in
  let red_typevars_names = map dest_vartype redundant_typevars in
  (* Substitute the redundant type variables *)
  let rec rename_typevar varnames name i =
    let name' = name ^ string_of_int i in
    if mem name' varnames then rename_typevar varnames name (i+1) else name' in
  let rec rename_typevars varnames vars =
    match vars with
      vn::vars' ->
        let varnames',pairs = rename_typevars varnames vars' in
        let vn' = rename_typevar varnames' vn 0 in
        (vn'::varnames', (vn,vn')::pairs)
    | [] -> (varnames,[]) in
  let _,new_type_names = rename_typevars all_typevars_names red_typevars_names in
  let type_subst = map (fun (x,y) -> (mk_vartype y,mk_vartype x)) new_type_names in
  let app_spec = INST_TYPE type_subst app_spec in
  (* Find the parameters given to the function *)
  let app_info',parameters = dest_comb app_info in
  let params_expr_list = dest_list parameters in
  let params_tm_list = map (get_value env) params_expr_list in
  (* Find the app variable *)
  let app_info'',app_var = dest_comb app_info' in
  let app_value = get_value env app_var in
  (* Find the ffi variable *)
  let ffi = snd (dest_comb app_info'') in
  (* Get the parameters written in the specification *)
  let inst_app_spec = RENAME_SPEC_ALL fvl app_spec in
  let app_spec1 = last (list_dest CFT3AUX_dest_imp (concl inst_app_spec)) in
  let app_spec2 = fst (dest_comb app_spec1) in
  let app_spec3 = fst (dest_comb app_spec2) in
  let app_spec4,spec_parameters = dest_comb app_spec3 in
  let spec_params_tm_list = dest_list spec_parameters in
  (* Get the app variable written in the specification *)
  let app_spec5,spec_app_var = dest_comb app_spec4 in
  let spec_params_tm_list,params_tm_list =
    if is_var spec_app_var then (spec_app_var::spec_params_tm_list, app_value::params_tm_list)
    else (spec_params_tm_list,params_tm_list) in
  (* And the ffi variable written in the specification *)
  let spec_ffi = snd (dest_comb app_spec5) in
  (* Match the parameters *)
  let rec create_subst l1 l2 =
    match l1,l2 with
      e1::l1',e2::l2' ->
        let tys1 = type_match (type_of e1) (type_of e2) [] in
        let tms2,tys2 = create_subst l1' l2' in
        ((e1,e2)::tms2, tys1 @ tys2)
    | [],[] -> ([],[])
    | _ -> failwith "create_subst" in
  let tm_pairs,ty_subst =
    create_subst (spec_ffi::spec_params_tm_list) (ffi::params_tm_list) in
  let params_subst = map (fun (x,y) -> (y,inst ty_subst x)) tm_pairs in
  (* Perform the substitution in the app specification *)
  let typed_app_spec = INST_TYPE ty_subst inst_app_spec in
  INST params_subst typed_app_spec;;

(* HPROP_INJ A B EQ: (A, B, EQ) *)
let hprop_inj_tm = `HPROP_INJ`;;
let mk_hprop_inj (a,b,c) = list_mk_comb(hprop_inj_tm,[a;b;c]);;
let dest_hprop_inj tm =
  match tm with
    Comb(Comb(Comb(Const("HPROP_INJ",_),a),b),c) -> (a,b,c)
  | _ -> failwith "dest_hprop_inj";;
let is_hprop_inj tm = can dest_hprop_inj tm;;

let convert_extract_thm th =
  try dest_hprop_inj (snd (strip_forall (concl th)))
  with Failure _ -> failwith ("hprop_extract_pattern: not a valid heap extraction theorem: " ^
                              string_of_thm th);;

(* Some auxiliary definitions for the match_heap_conditions function *)
let mk_sep_imp_hprop (t1,t2) =
  if type_of t1 = hprop_ty then mk_sep_imp (t1,t2) else failwith "assert";;

(* Convert equations to substitutions (redex, residue) *)
let convert_eqs_to_subs eqs = map dest_eq (list_dest dest_conj eqs);;

(* The name of the variable introduced by POSTv/POSTe/POST: from the        *)
(* shallow embedding if it is a variable, or its type if it is a constant   *)
let type_to_name =
  let int_ty = `:int` and num_ty = `:num` and one_ty = `:1`
  and string_ty = `:string` and mlstring_ty = `:mlstring` in
  [(fun ty -> ty = int_ty),"iv";
   (fun ty -> ty = num_ty),"nv";
   (fun ty -> ty = bool_ty),"bv";
   (fun ty -> ty = one_ty),"uv";
   (fun ty -> match ty with Tyapp("list",[_]) -> true | _ -> false),"lv";
   (fun ty -> ty = string_ty),"sv";
   (fun ty -> ty = mlstring_ty),"sv";
   (fun ty -> can dest_fun_ty ty),"fv";
   (fun ty -> true),"v"];;

let cfLetAutoLib_x = `x:A`;;
let cfLetAutoLib_RI = `RI:A->v->bool`;;

let rename_post_variables ri_thms (asl:term list) post_condition =
  try
    let ri_terms = CFT3AUX_mapfilter (fun th -> snd (dest_comb (concl th))) ri_thms in
    let ri_set = ri_terms in
    let varsl = CFT3AUX_FVL asl [] in
    let (v_o,vpred_o,e_o,epred_o,f_o,fpred_o,d_o,dpred_o) =
      dest_post_condition post_condition in
    (* Rename the exception *)
    let e_o',epred_o' =
      match e_o,epred_o with
        Some e,Some pred ->
          let n_e = ivariant varsl e in
          (Some n_e, Some (vsubst [n_e,e] pred))
      | _ -> (e_o,epred_o) in
    (* Rename the ressource *)
    let v_o',vpred_o' =
      match v_o,vpred_o with
        Some v,Some h ->
          (try
             (* Find the predicate giving information about the type of v *)
             let preds = list_dest dest_star h in
             let pat = mk_cond_hprop (list_mk_comb(cfLetAutoLib_RI,[cfLetAutoLib_x;v])) in
             let sgl = [v] in
             let get_shallow p =
               let tms,tys = CFT3AUX_match_terml [] sgl pat p in
               let apply_subst t = vsubst (CFT3AUX_hl tms) (inst (CFT3AUX_hl tys) t) in
               let ri = apply_subst cfLetAutoLib_RI in
               let shallow = apply_subst cfLetAutoLib_x in
               (* Check that RI is a refinement invariant *)
               if exists (aconv ri) ri_set then shallow else failwith "" in
             let shallow = CFT3AUX_tryfind get_shallow preds in
             if is_var shallow then
               let x_name = fst (dest_var shallow) in
               let v_name = x_name ^ "v" in
               let n_var = ivariant varsl (mk_var(v_name,CFT3AUX_v_ty)) in
               (Some n_var, Some (vsubst [n_var,v] h))
             else
               let s_t = type_of shallow in
               let v_name = snd (CFT3AUX_first (fun (t,_) -> t s_t) type_to_name) in
               let n_var = ivariant varsl (mk_var(v_name,CFT3AUX_v_ty)) in
               (Some n_var, Some (vsubst [n_var,v] h))
           with Failure _ ->
             let n_var = ivariant varsl v in
             (Some n_var, Some (vsubst [n_var,v] h)))
      | _ -> (v_o,vpred_o) in
    (* Rename ffi-divergence *)
    let f_o',fpred_o' =
      match f_o,fpred_o with
        Some f,Some pred ->
          let rec ivariants varsl l =
            match l with
              [] -> []
            | h::r -> let h' = ivariant varsl h in h'::ivariants (h::varsl) r in
          let n_f = ivariants varsl f in
          (Some n_f, Some (vsubst (map2 (fun a a' -> (a',a)) f n_f) pred))
      | x -> x in
    (* Rename the io lazy list *)
    let d_o',dpred_o' =
      match d_o,dpred_o with
        Some d,Some pred ->
          let n_d = ivariant varsl d in
          (Some n_d, Some (vsubst [n_d,d] pred))
      | _ -> (d_o,dpred_o) in
    mk_post_condition (v_o',vpred_o',e_o',epred_o',f_o',fpred_o',d_o',dpred_o')
  with Failure _ -> failwith "rename_post_variables";;

(* ------------------------------------------------------------------------- *)
(* Match heap preconditions                                                  *)
(* ------------------------------------------------------------------------- *)

(* [match_heap_conditions]: the substitutions (redex, residue) the frame    *)
(* theorems give, the factors of hcond not matched (the frame) and the      *)
(* factors of sub_hcond not matched                                          *)
let match_heap_conditions hcond sub_hcond =
  let extract_thms = get_frame_thms () in
  (* Retrieve the extraction triplets *)
  let extr_triplets = CFT3AUX_mapfilter convert_extract_thm extract_thms in
  let extr_pairs = map (fun (c,w,r) -> (mk_sep_imp_hprop (c,w),r)) extr_triplets in
  (* Decompose the heap conditions *)
  let hc_hpl = filter (fun x -> not (CFT3AUX_same_const emp_tm x)) (list_dest dest_star hcond) in
  let shc_hpl = filter (fun x -> not (CFT3AUX_same_const emp_tm x))
                       (list_dest dest_star sub_hcond) in
  (* Perfom the matching *)
  let try_match obj (pat,r) =
    let eqs = instantiate (term_match [] pat obj) r in
    convert_eqs_to_subs eqs in
  (* Interior loop *)
  let rec match_loop_int h1 hl2 =
    match hl2 with
      [] -> failwith "match_loop_int: Empty"
    | h2::hl2' ->
        if aconv h1 h2 then ([],hl2')
        else
          (try
             let result = CFT3AUX_tryfind (try_match (mk_sep_imp_hprop (h1,h2))) extr_pairs in
             (result,hl2')
           with Failure _ ->
             let results,hl2'' = match_loop_int h1 hl2' in (results,h2::hl2'')) in
  (* Exterior loop *)
  let rec match_loop_ext hl1 hl2 =
    match hl1 with
      h1::hl1' ->
        (try
           let res1,hl2' = match_loop_int h1 hl2 in
           let results,hl1'',hl2'' = match_loop_ext hl1' hl2' in
           (List.rev_append res1 results,hl1'',hl2'')
         with Failure _ ->
           let results,hl1'',hl2' = match_loop_ext hl1' hl2 in (results,h1::hl1'',hl2'))
    | [] -> ([],[],hl2) in
  match_loop_ext hc_hpl shc_hpl;;

(* the precondition of a specification |- .. ==> app p f args pre post *)
let CFT3AUX_spec_pre app_spec =
  rand (fst (dest_comb (last (list_dest CFT3AUX_dest_imp (concl (UNDISCH_ALL app_spec))))));;

(* [match_hconds]: match two pre-conditions in order to extract a frame *)
let match_hconds (rewrite_thms:thm list) (avoid_tms:term list) let_pre app_spec =
  let app_pre = CFT3AUX_spec_pre app_spec in
  let substsl,_,_ = match_heap_conditions let_pre app_pre in
  let filt_subst = filter (fun (x,y) -> not (exists (aconv x) avoid_tms)) substsl in
  let used_subst = map fst filt_subst in
  (* Instantiate the variables *)
  let vars_subst,terms_subst = partition (fun (x,y) -> is_var x) filt_subst in
  let app_spec1 = INST (CFT3AUX_hl vars_subst) app_spec in
  (* And add the other equalities as new hypotheses *)
  let terms_eqs = map (fun (x,y) -> mk_eq(x,y)) terms_subst in
  let app_spec2 = itlist (fun eq th -> ADD_ASSUM eq th) terms_eqs app_spec1 in
  let app_spec3 = itlist (fun eq th -> DISCH eq th) terms_eqs app_spec2 in
  let app_spec4 = PURE_REWRITE_RULE [IMP_IMP] app_spec3 in
  (app_spec4,used_subst);;

(* ------------------------------------------------------------------------- *)
(* Heuristics                                                                *)
(* ------------------------------------------------------------------------- *)

(* For each hypothesis of the app spec the list of possible substitutions   *)
(* which make it match with one of the assumptions                          *)
let find_possible_instantiations (tmsl0:term list) (tmsl1:term list) =
  (* Retrieve the known variables *)
  let knwn_vars = freesl tmsl0 in
  (* Retrieve the type variables present in tmsl0 *)
  let knwn_typevars = CFT3AUX_tyvars tmsl0 in
  (* Match every term of tmsl0 against every term of tmsl1 *)
  let find_insts tm =
    let pos_matches = tmsl0 in
    let match_aux a = CFT3AUX_raw_match knwn_typevars knwn_vars tm a in
    CFT3AUX_mapfilter match_aux pos_matches in
  map find_insts tmsl1;;

let find_possible_instantiations_from_eqs (tmsl0:term list) (tmsl1:term list) =
  (* Retrieve the known variables *)
  let knwn_vars = freesl tmsl0 in
  (* Retrieve the type variables present in tmsl0 *)
  let knwn_typevars = CFT3AUX_tyvars tmsl0 in
  (* Find valid equalities *)
  let is_not_schematic tm = not (exists (fun x -> not (mem x knwn_vars)) (frees tm)) in
  let find_eq tm =
    if not (is_eq tm) then failwith "" else
    let tm1,tm2 = dest_eq tm in
    if is_not_schematic tm1 then (tm1,tm2)
    else if is_not_schematic tm2 then (tm2,tm1)
    else failwith "" in
  let eqs = CFT3AUX_mapfilter find_eq tmsl1 in
  (* Match the equalities *)
  let find_insts (tm1,tm2) = [CFT3AUX_raw_match knwn_typevars knwn_vars tm2 tm1] in
  filter (fun l -> l <> []) (CFT3AUX_mapfilter find_insts eqs);;

let find_possible_instantiations_from_spec (asl:term list) context_pre app_spec =
  (* Retrieve the list of hypothesis to satisfy *)
  let app_spec_hyps = list_dest dest_conj (fst (CFT3AUX_dest_imp (concl app_spec))) in
  (* Retrieve the precondition given by the spec *)
  let spec_pre = CFT3AUX_spec_pre app_spec in
  (* Compare the two pre-conditions *)
  let _,context_pres,spec_pres = match_heap_conditions context_pre spec_pre in
  (* Compute the instantiations *)
  let tmsl0 = asl @ context_pres in
  let tmsl1 = app_spec_hyps @ spec_pres in
  find_possible_instantiations tmsl0 tmsl1 @ find_possible_instantiations_from_eqs tmsl0 tmsl1;;

(* Add a substitution to a map of substitutions (key, value) *)
let add_tms (x,y) (tm_map:(term * term) list) =
  match CFT3AUX_total (assoc x) tm_map with
    Some y' -> if aconv y y' then tm_map else failwith ""
  | None -> (x,y)::tm_map;;

let add_tmsl tmsl tm_map = itlist add_tms tmsl tm_map;;

let add_tys (x,y) (ty_map:(hol_type * hol_type) list) =
  match CFT3AUX_total (assoc x) ty_map with
    Some y' -> if y = y' then ty_map else failwith ""
  | None -> (x,y)::ty_map;;

let add_tysl tysl ty_map = itlist add_tys tysl ty_map;;

(* the maps as substitutions (HOL4 Redblackmap.listItems: in key order) *)
let CFT3AUX_tm_items (tm_map:(term * term) list) =
  sort (fun (a,_) (b,_) -> evarsConseqConvLib_var_compare a b < 0) tm_map;;
let CFT3AUX_ty_items (ty_map:(hol_type * hol_type) list) =
  sort (fun (a,_) (b,_) -> dest_vartype a < dest_vartype b) ty_map;;

(* Find an instantiation such that all the hypothesis are satisfied - not   *)
(* efficient (HOL4)                                                          *)
let instantiations_union pos_insts =
  (* Recursive (and exhaustive) search *)
  let rec rec_search (tm_map,ty_map) pos_insts =
    match pos_insts with
      insts::pos_insts' ->
        let rec rec_search_i insts =
          match insts with
            inst::insts' ->
              (try
                 let tm_map' = add_tmsl (fst inst) tm_map in
                 let ty_map' = add_tysl (snd inst) ty_map in
                 rec_search (tm_map',ty_map') pos_insts'
               with Failure _ -> rec_search_i insts')
          | [] -> failwith "" in
        rec_search_i insts
    | [] -> (tm_map,ty_map) in
  let tm_inst,ty_inst = rec_search ([],[]) pos_insts in
  (CFT3AUX_tm_items tm_inst,CFT3AUX_ty_items ty_inst);;

(* A heuristic solver based on unification - succeeds only if it can find a *)
(* substitution such that all the hypothesis are satisfied                  *)
let unification_solver (asl:term list) context_pre app_spec =
  let pos_insts = find_possible_instantiations_from_spec asl context_pre app_spec in
  instantiations_union pos_insts;;

(* Find an instantiation by giving priority to the substitutions            *)
(* instantiating the highest number of variables, and by possibly ignoring  *)
(* some hypothesis                                                           *)
let max_instantiations_union pos_insts =
  let filt_pos_insts = filter (fun l -> l <> []) pos_insts in
  let compare_f insts1 insts2 =
    length (fst (hd insts1)) > length (fst (hd insts2)) in
  let sorted_pos_insts = CFT3AUX_sort compare_f filt_pos_insts in
  (* Recursive search *)
  let rec add_pos_inst (tm_map,ty_map) insts =
    match insts with
      inst::insts' ->
        (try
           let tm_map' = add_tmsl (fst inst) tm_map in
           let ty_map' = add_tysl (snd inst) ty_map in
           (tm_map',ty_map')
         with Failure _ -> add_pos_inst (tm_map,ty_map) insts')
    | [] -> (tm_map,ty_map) in
  let rec_search maps pos_insts = List.fold_left (fun m i -> add_pos_inst m i) maps pos_insts in
  let tm_inst,ty_inst = rec_search ([],[]) sorted_pos_insts in
  (CFT3AUX_tm_items tm_inst,CFT3AUX_ty_items ty_inst);;

(* A solver which performs unification on as much hypothesis as possible -  *)
(* succeeds if it can find a substitution such that all variables and types *)
(* are instantiated                                                          *)
let unif_heuristic_solver (asl:term list) context_pre app_spec =
  let pos_insts = find_possible_instantiations_from_spec asl context_pre app_spec in
  let tms,tys = max_instantiations_union pos_insts in
  (* Check that all unknown variables are instantiated *)
  let knwn_vars = freesl asl in
  let unkwn_vars = subtract (frees (fst (CFT3AUX_dest_imp (concl app_spec)))) knwn_vars in
  if length unkwn_vars = length tms then (tms,tys)
  else failwith "default_heuristic_solver: unable to find an instantiation of all the variables";;

let default_heuristic_solver (asl:term list) context_pre app_spec =
  try unification_solver asl context_pre app_spec
  with Failure _ -> unif_heuristic_solver asl context_pre app_spec;;

let heuristic_solver = ref default_heuristic_solver;;

let set_heuristic_solver solver = heuristic_solver := solver;;
let get_heuristic_solver () = !heuristic_solver;;

let USE_HEURISTICS = ref true;;
(* HOL4: the argument is ignored *)
let use_heuristics (b:bool) = USE_HEURISTICS := true;;
let using_heuristics () = !USE_HEURISTICS;;

(* ------------------------------------------------------------------------- *)
(* Some simplification functions                                             *)
(* ------------------------------------------------------------------------- *)

(* [find_equality_types]: the potential equality types of the assumptions  *)
(* that are proved to be equality types (theorems without hypotheses)       *)
let find_equality_types (asl:term list) eqTypeThms =
  (* Get the potential equalityTypes *)
  let get_pot_EqualityType t =
    let t',xv = dest_comb t in
    let eqType = fst (dest_comb t') in
    if type_of xv = CFT3AUX_v_ty then eqType else failwith "" in
  let pot_eqTypes = CFT3AUX_mapfilter get_pot_EqualityType asl in
  (* Get the assumptions of the form EqualityType A *)
  let isEqTypeHyp a =
    try CFT3AUX_same_const (fst (dest_comb a)) EqualityType_tm with Failure _ -> false in
  let eqType_asl = filter isEqTypeHyp asl in
  let eqType_asl_thms = map ASSUME eqType_asl in
  (* thmsNet: links every theorem conclusion to the theorem itself *)
  let eqTypeThms = map SPEC_ALL eqTypeThms in
  let get_last_concl th = snd (dest_comb (last (list_dest CFT3AUX_dest_imp (concl th)))) in
  let thmsNet = ref (map (fun th -> (get_last_concl th,th)) (eqType_asl_thms @ eqTypeThms)) in
  (* For each potential equality type P present in the asl, try to prove     *)
  (* that P is an EqualityType                                               *)
  let rec prove_EqualityType t =
    (* Match t with the theorems net *)
    let concl_matches = !thmsNet in
    (* Finish the matching and perform the instantiations *)
    let match_th_concl (cth,th) = INSTANTIATE (term_match [] cth t) th in
    let matched_thms = CFT3AUX_mapfilter match_th_concl concl_matches in
    (* Transform each theorem into a list of subgoals *)
    let get_subgoal_list th =
      let imps = list_dest CFT3AUX_dest_imp (concl th) in
      let subgoals = butlast imps in
      let intermEqTypes = map (snd o dest_comb) subgoals in
      (intermEqTypes,th) in
    let sg_thms = CFT3AUX_mapfilter get_subgoal_list matched_thms in
    (* For each theorem, try to prove the subgoals *)
    let prove_subgoals (intermEqTypes,th) =
      let proved_subgoals = map prove_EqualityType intermEqTypes in
      let proved_thm = List.fold_left (fun th hyp -> MP th hyp) th proved_subgoals in
      if hyp proved_thm = [] then proved_thm else failwith "assert" in
    let proved_thm = CFT3AUX_tryfind prove_subgoals sg_thms in
    thmsNet := (concl proved_thm,proved_thm) :: !thmsNet;
    proved_thm in
  let final_thms = CFT3AUX_mapfilter prove_EqualityType pot_eqTypes in
  (* Remove redundancy in the theorems *)
  let final_thms_map =
    itlist (fun th m -> (concl th,th) :: filter (fun (c,_) -> not (aconv c (concl th))) m)
           final_thms [] in
  map snd (sort (fun (a,_) (b,_) -> cf_hol4_term_compare a b < 0) final_thms_map);;

(* [inst_refinement_invariants]: find instantiations for the quantified     *)
(* refinement invariants                                                     *)
let inst_refinement_invariants eq_type_thms (asl:term list) app_spec =
  try
    (* Retrieve information from the assumptions list *)
    let is_eqtype_clause t =
      try CFT3AUX_same_const (fst (dest_comb (concl t))) EqualityType_tm
      with Failure _ -> false in
    let eq_types_thmsl = flat (map (fun th -> filter is_eqtype_clause (CONJUNCTS th))
                                   eq_type_thms) in
    let eq_types_set = map (fun x -> snd (dest_comb (concl x))) eq_types_thmsl in
    (* Find the known and unknown variables *)
    let knwn_vars = freesl asl in
    (* Destroy the conjunctions in the hypotheses of the app specification *)
    let clauses = list_dest dest_conj (fst (CFT3AUX_dest_imp (concl app_spec))) in
    (* Find the polymorphic types *)
    let extract_eqtype t =
      let a = CFT3AUX_dest_EqualityType t in
      let ty = hd (snd (dest_type (type_of a))) in
      if not (mem a knwn_vars) then (a,ty) else failwith "" in
    let eq_types = CFT3AUX_mapfilter extract_eqtype clauses in
    (* Find the hyp clauses giving information about those types *)
    let find_related a ty =
      let x = mk_var("x",ty) in
      let mterm = mk_comb(mk_comb(a,x),mk_var("v",CFT3AUX_v_ty)) in
      let matchf t = CFT3AUX_match_terml [] [a] mterm t in
      CFT3AUX_mapfilter (fun t -> ignore (matchf t); t) clauses in
    let related_clauses = map (fun (a,ty) -> (a,find_related a ty)) eq_types in
    (* Compare with the assumptions list *)
    let match_with_asl a clause =
      let varsl = filter (fun v -> mem v knwn_vars) (frees clause) in
      CFT3AUX_mapfilter (CFT3AUX_match_terml [] varsl clause) asl in
    let substs = map (fun (a,clauses) -> (a,flat (map (match_with_asl a) clauses)))
                     related_clauses in
    (* Analyse the possible substitutions and instantiate if possible *)
    let keep_substitution a (tm_subst,ty_subst) =
      let a' = vsubst (CFT3AUX_hl tm_subst) (inst (CFT3AUX_hl ty_subst) a) in
      exists (aconv a') eq_types_set in
    let filt_substs_ll = map (fun (a,sl) -> filter (keep_substitution a) sl) substs in
    let filt_substs = flat filt_substs_ll in
    (* Perform the substitutions *)
    let perform_subst (tm_subst,ty_subst) spec =
      INST (CFT3AUX_hl tm_subst) (INST_TYPE (CFT3AUX_hl ty_subst) spec) in
    let app_spec' = itlist perform_subst filt_substs app_spec in
    (* For every A, remove the EqualityType A predicate if A is instantiated *)
    let conv_f = CFT3AUX_bool_ss_conv eq_types_thmsl in
    CONV_RULE (RATOR_CONV (RAND_CONV conv_f)) app_spec'
  with Failure _ -> app_spec;;

(* [simplify_spec]: simplify an app specification by instantiating the     *)
(* quantified variables in a safe manner                                    *)
let simplify_spec let_pre (asl:term list) app_spec =
  let sset = get_default_simpset() in
  let asl_thms = map ASSUME asl in
  let knwn_vars = freesl (let_pre::asl) in
  (* Perform the simplification *)
  let compos_conv =
    INTRO_REWRITE_CONV (get_intro_rewrite_thms()) asl THENC
    CFT3AUX_simp_conv sset asl_thms THENC
    CFT3AUX_simp_conv CFT3AUX_list_sqi_ss [] THENC
    ELIM_UNKWN_CONV knwn_vars in
  let app_spec1,changed =
    try CONV_RULE (CHANGED_CONV (RATOR_CONV (RAND_CONV compos_conv))) app_spec,true
    with Failure _ -> app_spec,false in
  (* Perform substitutions *)
  let conjuncts =
    try list_dest dest_conj (fst (CFT3AUX_dest_imp (concl app_spec1))) with Failure _ -> [] in
  let equalities = CFT3AUX_mapfilter dest_eq conjuncts in
  let can_be_subst x y =
    is_var x && not (mem x knwn_vars) && not (exists (aconv x) (frees y)) in
  let subst_f (x,y) =
    if can_be_subst x y then (y,x)
    else if can_be_subst y x then (x,y)
    else failwith "" in
  let instList = CFT3AUX_mapfilter subst_f equalities in
  let app_spec2 = INST instList app_spec1 in
  if changed || instList <> [] then app_spec2
  else failwith "simplify_spec: unchanged";;

exception Xlet_err of (string * string * thm);;

let XLET_ERR_MSG (fname,msg,app_spec) =
  fname ^ ": " ^ msg ^ "\n Using specification: \n" ^ string_of_thm app_spec;;

(* Quantifies the variables in app_spec and returns a Xlet_err *)
let generate_XLET_ERR fname msg (asl:term list) let_pre app_spec =
  let knwn_vars = freesl (let_pre::asl) in
  let unkwn_vars = subtract (frees (concl app_spec)) knwn_vars in
  let quant_app_spec =
    try GENL (evarsConseqConvLib_sorted_vars unkwn_vars) app_spec with Failure _ -> app_spec in
  Xlet_err (fname,msg,quant_app_spec);;

(* [xlet_simp_spec] *)
let xlet_simp_spec (asl:term list) app_info let_pre app_spec =
  try
    let rw_thms = get_rewrite_thms () in
    let sset = get_default_simpset () in
    (* Perform rewrites and simplifications on the assumptions *)
    let rw_asl = CONV_ASSUM CFT3AUX_list_ss
                   (marker_Abbrev_def::(get_retract_thms() @ rw_thms)) asl in
    let rw_asl_concl = map concl rw_asl in
    (* Find the refinement invariants used in the assumptions *)
    let local_equality_types_thms =
      find_equality_types rw_asl_concl (get_equality_type_thms()) in
    let rw_asl = local_equality_types_thms @ rw_asl in
    let rw_asl_concl = map concl local_equality_types_thms @ rw_asl_concl in
    let all_rw_thms = List.rev_append rw_asl rw_thms in
    (* Add the rewritten asl in the assumptions of the app spec *)
    let app_spec1 = itlist (fun x y -> ADD_ASSUM x y) rw_asl_concl app_spec in
    (* Replace the ==> by /\ in the app specification, remove the quantifiers *)
    let app_spec2 = PURE_REWRITE_RULE [IMP_IMP] app_spec1 in
    let norm_app_spec = CFT3AUX_SPEC_ALL app_spec2 in
    (* Get rid of the constants *)
    let constElimConv =
      CFT3AUX_simp_conv sset (IMP_IMP::(get_expand_thms() @ rw_thms)) THENC
      CFT3AUX_simp_conv sset (IMP_IMP::(get_retract_thms() @ rw_thms)) in
    let norm_app_spec' = CONV_RULE (RATOR_CONV constElimConv) norm_app_spec in
    (* Recursive modifications *)
    let rec rec_simplify used_subst app_spec =
      (* Match the pre-conditions *)
      let app_spec1,new_subst = match_hconds all_rw_thms used_subst let_pre app_spec in
      (* Update the used substitutions (prevents loopings) *)
      let used_subst' =
        itlist (fun t s -> if exists (aconv t) s then s else t::s) new_subst used_subst in
      (* Instantiate the refinement invariants and get rid of the constants *)
      let app_spec2 =
        CONV_RULE (RATOR_CONV constElimConv)
          (inst_refinement_invariants local_equality_types_thms (let_pre::rw_asl_concl)
             app_spec1) in
      (* Perform the simplification *)
      (try rec_simplify used_subst' (simplify_spec let_pre rw_asl_concl app_spec2)
       with Failure _ -> app_spec2) in
    let simp_app_spec =
      (* Get rid of T ==> _ and some other expressions *)
      PURE_REWRITE_RULE [cfHeapsLib_IMP_CLAUSES_TX] (rec_simplify [] norm_app_spec') in
    (* Check that all variables have been instantiated *)
    let all_instantiated asl let_pre app_info app_spec =
      let app_spec_fvs = frees (concl app_spec) in
      let original_fvs = freesl (app_info::let_pre::asl) in
      subset app_spec_fvs original_fvs in
    (* Use heuristics if necessary *)
    let heuristic_inst ext_asl context_pre app_spec =
      if not (all_instantiated ext_asl let_pre app_info app_spec) && using_heuristics()
      then
        (try
           Format.print_string "xlet_auto : using heuristics\n";
           let solver = get_heuristic_solver() in
           let tm_subst,ty_subst = solver ext_asl context_pre app_spec in
           let ty_app_spec = INST_TYPE (CFT3AUX_hl ty_subst) app_spec in
           let tm_subst' = map (fun (x,y) -> (y,inst (CFT3AUX_hl ty_subst) x)) tm_subst in
           INST tm_subst' ty_app_spec
         with Failure _ -> app_spec)
      else app_spec (* instantiation is re-tested below *) in
    (* To perform the matching, we give both the rewritten asl and the        *)
    (* original asl to match against - in some situations, it might be too    *)
    (* expensive (HOL4)                                                       *)
    let hsimp_app_spec = heuristic_inst (rw_asl_concl @ asl) let_pre simp_app_spec in
    (* Modify the post-condition inside the app_spec *)
    let simplify_app_post app_spec =
      let b_conv =
        (* Start by simplifying what can be *)
        CFT3AUX_simp_conv sset all_rw_thms THENC
        (* Expand and retract the refinement invariants *)
        CFT3AUX_bool_ss_conv (get_expand_thms()) THENC
        CFT3AUX_bool_ss_conv (get_retract_thms()) in
      let f_conv = if CFT3AUX_is_imp (concl app_spec) then RAND_CONV (RAND_CONV b_conv)
                   else RAND_CONV b_conv in
      CONV_RULE f_conv app_spec in
    (* Modify the hypothesis inside the app_spec *)
    let simplify_app_hypothesis app_spec =
      if CFT3AUX_is_imp (concl app_spec) then
        let b_conv = CFT3AUX_simp_conv sset all_rw_thms THENC
                     PURE_REWRITE_CONV (get_retract_thms()) in
        CONV_RULE (RATOR_CONV (RAND_CONV b_conv)) app_spec
      else app_spec in
    let hsimp_app_spec' = simplify_app_hypothesis (simplify_app_post hsimp_app_spec) in
    (* Compute the frame *)
    let app_pre = CFT3AUX_spec_pre hsimp_app_spec' in
    let vars_subst,frame_hpl,rest = match_heap_conditions let_pre app_pre in
    if rest <> [] then
      raise (generate_XLET_ERR "xlet_simp_spec" "cannot extract the frame" asl let_pre
               hsimp_app_spec');
    (* Replace the assumptions in the spec by the original asl *)
    let final_spec = MP_ASSUML (map ASSUME asl @ rw_asl) hsimp_app_spec' in
    (* For debugging purposes *)
    debug_set_app_spec final_spec;
    (* Have all the variables been instantiated? *)
    if not (all_instantiated asl let_pre app_info final_spec) then
      raise (generate_XLET_ERR "xlet_simp_spec" "cannot instantiate the variables" asl
               let_pre final_spec);
    (final_spec,frame_hpl)
  with Failure s -> failwith ("xlet_simp_spec: " ^ s);;

(* [xlet_mk_post_conditions] *)
let xlet_mk_post_condition (asl:term list) frame_hpl app_spec =
  (* Find the currently free variables (to prevent name conflicts) *)
  let fvl = CFT3AUX_FVL asl [] in
  (* Retrieve the post_condition *)
  let app_post = rand (concl (UNDISCH_ALL app_spec)) in
  (* Decompose the app post-condition *)
  let (post_postv_vo,post_postv_po,post_poste_vo,post_poste_po,
       post_postf_argso,post_postf_po,post_postd_ioo,post_postd_po) =
    rename_dest_post (fvl,app_post) in
  (* Filter the heap predicates from the let pre-condition *)
  let mk_post_cond_aux pred_opt =
    match pred_opt with
      Some pred ->
        let post_ex_vl,post_hpl,post_pfl = dest_heap_condition (fvl,pred) in
        Some (mk_heap_condition (post_ex_vl,post_hpl @ frame_hpl,post_pfl))
    | None -> None in
  let post_postv_po' = mk_post_cond_aux post_postv_po in
  let post_poste_po' = mk_post_cond_aux post_poste_po in
  let post_postf_po' = mk_post_cond_aux post_postf_po in
  (* Construct the post-condition *)
  mk_post_condition (post_postv_vo,post_postv_po',post_poste_vo,post_poste_po',
                     post_postf_argso,post_postf_po',post_postd_ioo,post_postd_po);;

(* [xlet_app_auto] *)
let xlet_app_auto app_info env let_pre (opt_app_spec:thm option) ((asl,w) as g) =
  let asl = map (concl o snd) asl in
  (* Find the specification *)
  let app_spec =
    match opt_app_spec with
      Some spec -> spec
    | None -> CFT3AUX_GEN_ALL (DISCH_ALL (xlet_find_spec g)) in
  (* Substitute the paramaters *)
  let subst_app_spec = xlet_subst_parameters env app_info asl let_pre app_spec in
  (* Perform the matching *)
  let final_app_spec,frame_hpl = xlet_simp_spec asl app_info let_pre subst_app_spec in
  (* Compute the let post-condition *)
  let let_post_condition =
    xlet_mk_post_condition (concl final_app_spec::(frame_hpl @ asl)) frame_hpl final_app_spec in
  (* Rename the variable introduced by POSTv/POSTe/POST *)
  let ri_thms = get_equality_type_thms () in
  let let_post_condition' = rename_post_variables ri_thms asl let_post_condition in
  Format.print_string ("Post condition: " ^ string_of_term let_post_condition' ^ "\n");
  (final_app_spec,let_post_condition');;

(* [xlet_expr_con]: the post-condition for an expression of the form        *)
(* let x = Conv ... ... in ... end                                           *)
let xlet_expr_con let_expr_args (asl:term list) w env pre post =
  (* Create a new variable for the Postv abstraction *)
  let nvar_ = mk_var("v",CFT3AUX_v_ty) in
  let varsl = freesl (w::asl) in
  let nvar = cf_hol4_variant varsl nvar_ in
  (* Compute the value of the expression *)
  let xx = let_expr_args in
  let con_name = el 0 xx in
  let con_args = el 1 xx in
  let con_args_exprs = dest_list con_args in
  let con_args_tms = map (get_value env) con_args_exprs in
  let con_args_list_tm = mk_list (con_args_tms,CFT3AUX_v_ty) in
  let con_tm = CFT3AUX_dest_some
                 (CONV_TERM reduce_conv
                    (mk_build_conv (mk_sem_env_c env,con_name,con_args_list_tm))) in
  (* Build the post-condition *)
  let nvar_eqn = mk_eq(nvar,con_tm) in
  let post_condition = mk_postv (nvar,mk_star(mk_cond_hprop nvar_eqn,pre)) in
  (* Retrieve the assumptions defining equalities between variables and terms *)
  let transf_vt_eq a =
    let lt,rt = dest_eq a in
    if is_var lt && not (is_var rt) then ASSUME (mk_eq(rt,lt))
    else if is_var rt && not (is_var lt) then ASSUME a
    else failwith "transf_vt_eq" in
  let eqs = CFT3AUX_mapfilter transf_vt_eq asl in
  (* Perform rewrites on the post-conditions *)
  let rw_conv = PURE_REWRITE_CONV (get_retract_thms()) THENC PURE_REWRITE_CONV eqs in
  CONV_TERM rw_conv post_condition;;

(* [xlet_expr_auto] *)
let xlet_expr_auto let_expr env pre post ((asl,w):goal) =
  let let_expr_op,let_expr_args = strip_comb let_expr in
  if CFT3AUX_same_const let_expr_op cf_con_tm then
    let asl = map (concl o snd) asl in
    let let_post_condition = xlet_expr_con let_expr_args asl w env pre post in
    (* Rename the variable introduced by POSTv/POSTe/POST *)
    let ri_thms = get_equality_type_thms () in
    let let_post_condition' = rename_post_variables ri_thms asl let_post_condition in
    Format.print_string ("Post condition: " ^ string_of_term let_post_condition' ^ "\n");
    let_post_condition'
  else failwith "xlet_expr_auto: expression not handled";;

(* Auxiliary functions to test that a given term is of the given form (the *)
(* standard is_cf_con,... don't work in the cases I need them) (HOL4)       *)
let is_cf_con_aux let_expr =
  try CFT3AUX_same_const cf_con_tm (fst (strip_comb let_expr)) with Failure _ -> false;;

let is_cf_app_aux let_expr =
  try CFT3AUX_same_const cf_app_tm (fst (strip_comb let_expr)) with Failure _ -> false;;

(* [xlet_find_auto]: the post-condition xlet_auto would use *)
let xlet_find_auto ((asl,w) as g) =
  if is_cf_let w then
    let goal_op,goal_args = strip_comb w in
    let let_expr = el 1 goal_args in
    let env = el 3 goal_args in
    let pre = el 4 goal_args in
    let post = el 5 goal_args in
    if is_cf_con_aux let_expr then xlet_expr_auto let_expr env pre post g
    else if is_cf_app_aux let_expr then
      (try snd (xlet_app_auto let_expr env pre None g)
       with Xlet_err err ->
         (Format.print_string (XLET_ERR_MSG err);
          failwith "xlet_find_auto: unable to find the post-condition"))
    else failwith "xlet_find_auto: Not handled yet"
  else failwith "xlet_find_auto: Not a cf_let expression";;

(* [xlet_auto_spec]: with an optional app specification *)
let xlet_auto_spec (opt_spec:thm option) : tactic = fun ((asl,w) as g) ->
  if is_cf_let w then
    let goal_op,goal_args = strip_comb w in
    let let_expr = el 1 goal_args in
    let env = el 3 goal_args in
    let pre = el 4 goal_args in
    let post = el 5 goal_args in
    if is_cf_con_aux let_expr then
      let c = xlet_expr_auto let_expr env pre post g in
      xlet_tm c g
    else if is_cf_app_aux let_expr then
      (try
         let h,c = xlet_app_auto let_expr env pre opt_spec g in
         cfTacticsLib_THEN_FIRST (xlet_tm c) (xapp_spec h) g
       with Xlet_err err ->
         (Format.print_string (XLET_ERR_MSG err);
          failwith "xlet_auto: unable to find the post-condition"))
    else failwith "xlet_auto_spec: Not handled yet"
  else failwith "xlet_auto_spec: Not a cf_let expression";;

(* [xlet_auto]: the default function to use *)
let xlet_auto : tactic = fun g ->
  try xlet_auto_spec None g
  with Failure s -> failwith ("xlet_auto: " ^ s);;

(* A version of xlet_auto that tries to generate less side goals.  The       *)
(* heuristics are derived from common patterns seen in the wild (HOL4)       *)
let xlet_autop : tactic = cfTacticsLib_THEN1 xlet_auto (TRY xcon THEN xsimpl);;
