(* ========================================================================= *)
(* compiler_eval: evaluation of the CakeML compiler's functions inside the   *)
(* logic, for the lightcake executable (src/driver/lightcake.ml).  Not a    *)
(* port of a HOL4 file: HOL4 runs the compiler with EVAL (or cv_compute);    *)
(* here it runs with the dependency-closure compsets of                     *)
(* translator/ml_parseLib.ml (mlp_closure), which the parser of the basis    *)
(* scripts uses, with three additions:                                       *)
(* - HOL Light's conversions for the word operations (word_red_conv_list of *)
(*   Library/words.ml), DIMINDEX_CONV and num_of_int (&n) = n, in place of   *)
(*   the definitions of these constants, whose right sides are not values    *)
(*   (val w is a sum over the bits of w, word_and v w a word_of_bits ..);    *)
(* - executable equations for constants whose definitions are not          *)
(*   (ce_overrides): op_requires_names (bvi_to_data's op_requires_names_eqn, *)
(*   by cases), the HOL4 bit-field operations word_bits, word_slice and      *)
(*   word_slice_alt (as word_subword), v2w (bitstring's n2w_v2n) and REVERSE *)
(*   (ce_rev, with an accumulator);                                          *)
(* - backend_compile by compile_oracle (backend.ml), through to_livesets and *)
(*   from_livesets, where ce_eval_col puts the colourings of                 *)
(*   colour_oracle.ml (see lightcake_compile_col).                           *)
(* The equations are prepared when the compset is built: equations by cases  *)
(* are split into one per constructor (ce_split_thm), and abstractions with  *)
(* free variables are lifted into constants of their own (ce_lift_thm).      *)
(* The type inferencer cannot be evaluated: its unifier (unifDef_unify) and  *)
(* walkstar are specified only for well-formed substitutions (wfs s ==> ..), *)
(* and HOL4's executable implementation of them (cunify, cwalkstar, .. of    *)
(* unifyScript.sml) is not ported (see compiler/inference/unify.ml).  These  *)
(* constants (and o_f) are kept opaque (ce_inference_consts): an evaluation *)
(* that needs them is stuck there.                                           *)
(* Every evaluation is a theorem |- t = v of HOL Light's kernel.             *)
(* ========================================================================= *)

needs "translator/ml_parseLib.ml";;
needs "compiler/compiler.ml";;
needs "compiler/encoders/ag32/ag32_target.ml";;
needs "compiler/backend/ag32/ag32_config.ml";;
needs "compiler/backend/ag32/export_ag32.ml";;
needs "driver/colour_oracle.ml";;

(* ------------------------------------------------------------------------- *)
(* The bit-field operations of words4 as subwords.                           *)
(* ------------------------------------------------------------------------- *)

let ce_word_bits_subword = prove
 (`!h l (w:N word). word_bits h l w = word_subword w (l,SUC h - l):N word`,
  REPEAT GEN_TAC THEN REWRITE_TAC[WORD_EQ_BITS_ALT; word_bits_DEF; BIT_WORD_SUBWORD] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[FCP_BETA] THEN
  SUBST1_TAC (ARITH_RULE `l + i = i + l`) THEN
  ASM_CASES_TAC `dimindex(:N) <= i + l` THEN ASM_SIMP_TAC[BIT_TRIVIAL] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC);;

let ce_word_slice_subword = prove
 (`!h l (w:N word).
     word_slice h l w = word_shl (word_subword w (l,SUC h - l):N word) l`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[WORD_EQ_BITS_ALT; word_slice_DEF; BIT_WORD_SHL; BIT_WORD_SUBWORD] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[FCP_BETA] THEN
  ASM_CASES_TAC `l <= i` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `l + i - l = i` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC);;

let ce_word_slice_alt_subword = prove
 (`!h l (w:N word).
     word_slice_alt h l w = word_shl (word_subword w (l,h - l):N word) l`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[WORD_EQ_BITS_ALT; word_slice_alt_DEF; BIT_WORD_SHL; BIT_WORD_SUBWORD] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[FCP_BETA] THEN
  ASM_CASES_TAC `l <= i` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `l + i - l = i` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* REVERSE with an accumulator: HOL Light's REVERSE (CONS x l) =             *)
(* APPEND (REVERSE l) [x] takes time quadratic in the length (lab_to_target  *)
(* of the empty program: 65k steps of REVERSE, 20M of APPEND).               *)
(* ------------------------------------------------------------------------- *)

let ce_rev_def = cake_def
  `(ce_rev ([]:A list) acc = acc) /\
   (ce_rev (CONS h t) acc = ce_rev t (CONS h acc))`;;

let ce_REVERSE_rev = prove
 (`!l:A list. REVERSE l = ce_rev l []`,
  SUBGOAL_THEN `!(l:A list) acc. ce_rev l acc = APPEND (REVERSE l) acc`
    (fun th -> REWRITE_TAC[th; APPEND_NIL]) THEN
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[ce_rev_def; REVERSE; APPEND; GSYM APPEND_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* The compset.                                                              *)
(* ------------------------------------------------------------------------- *)

let ce_inference_consts = ["unifDef_unify"; "walkstar"; "o_f"];;

let ce_overrides = ref
  (map (fun n -> n,[]) ce_inference_consts @
  ["op_requires_names", [op_requires_names_eqn];
   "word_bits", [ce_word_bits_subword];
   "word_slice", [ce_word_slice_subword];
   "word_slice_alt", [ce_word_slice_alt_subword];
   "v2w", [GSYM n2w_v2n];
   "REVERSE", [ce_REVERSE_rev];
   (* through to_livesets and from_livesets (HOL4's compile_oracle), so   *)
   (* that the colourings of from_livesets can come from an oracle          *)
   "backend_compile", [GSYM compile_oracle]]);;

let ce_is_word_ty ty = try fst (dest_type ty) = "word" with Failure _ -> false;;

(* word (NUMERAL n): CHANGED_CONV WORD_WORD_CONV (words.ml) reduces n modulo  *)
(* 2 EXP dimindex(:N) and fails when nothing changes, that is for every word *)
(* literal in range (944k times in from_livesets of the empty program); the  *)
(* same conversion behind a test of n against the bound, cached per type    *)
let CE_WORD_WORD_CONV =
  let bounds = ref ([] : (hol_type * num) list) in
  let bound ty =
    try assoc ty !bounds with Failure _ ->
      let d = dest_numeral (rhs (concl (DIMINDEX_CONV
                (mk_comb(mk_const("dimindex",[ty,aty]),
                         mk_const("UNIV",[ty,aty])))))) in
      let b = power_num num_2 d in
      bounds := (ty,b) :: !bounds; b in
  let conv = CHANGED_CONV WORD_WORD_CONV in
  fun tm ->
    match tm with
      Comb(Const("word",ty),n) when is_numeral n ->
        let nty = hd (snd (dest_type (snd (dest_fun_ty ty)))) in
        if dest_numeral n </ bound nty then failwith "CE_WORD_WORD_CONV"
        else conv tm
    | _ -> conv tm;;

(* n DIV 2 of a numeral, the step of the sptree functions (3.2M times up to *)
(* the colourings of the empty program): BIT0 m and BIT1 m give m, by an    *)
(* instance of a theorem instead of NUM_DIV_CONV's division                 *)
let CE_DIV_CONV =
  let th0 = prove
   (`!n. NUMERAL (BIT0 n) DIV 2 = NUMERAL n`,
    GEN_TAC THEN GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [NUMERAL] THEN
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [BIT0] THEN
    GEN_REWRITE_TAC RAND_CONV [NUMERAL] THEN
    MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `0` THEN ARITH_TAC)
  and th1 = prove
   (`!n. NUMERAL (BIT1 n) DIV 2 = NUMERAL n`,
    GEN_TAC THEN GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [NUMERAL] THEN
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [BIT1] THEN
    GEN_REWRITE_TAC RAND_CONV [NUMERAL] THEN
    MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `1` THEN ARITH_TAC)
  and two = `2` in
  fun tm ->
    match tm with
      Comb(Comb(Const("DIV",_),Comb(Const("NUMERAL",_),m)),d) when d = two ->
        (match m with
           Comb(Const("BIT0",_),n) -> SPEC n th0
         | Comb(Const("BIT1",_),n) -> SPEC n th1
         | _ -> NUM_DIV_CONV tm)
    | _ -> NUM_DIV_CONV tm;;

(* equality: of words by WORD_EQ_CONV, of other values by ml_parseLib's *)
let CE_EQ_CONV tm =
  match tm with
    Comb(Comb(Const("=",_),l),_) when ce_is_word_ty (type_of l) -> WORD_EQ_CONV tm
  | _ -> MLP_EQ_CONV tm;;

(* the constants evaluated by conversions, whose definitions stay out *)
let ce_handled =
  setify ("dimindex" :: "num_of_int" ::
          map (fun (p,_) -> mlp_head_name p) word_red_conv_list);;

(* the parser (parse_cml_input) runs as in ml_parseLib's mlp_parse_cs: by  *)
(* its overrides (the PEG interpreter's equations, the grammar's rules      *)
(* evaluated once) and its conversions for the lexer                        *)
let ce_closure (roots:term list) =
  mlp_with_overrides (!ce_overrides @ mlp_parser_overrides ())
    (fun () -> mlp_closure ~handled:(ce_handled @ ("get_token" :: mlp_char_preds)) roots);;

(* ------------------------------------------------------------------------- *)
(* Case splitting.  mlp_closure gives many functions one equation by cases, *)
(*   f x1 .. xn = CASE xi b1 .. bm,                                          *)
(* whose arguments (an accumulator, a configuration) are then under the      *)
(* binders of the branches bj: every call instantiates them under each      *)
(* binder, and the capture checks of INST traverse their values there      *)
(* (get_prefs, of 21k nodes in the register allocator's input).  Such an     *)
(* equation becomes one equation per constructor C of xi's type,             *)
(*   f x1 .. (C v1 .. vk) .. xn = bj v1 .. vk   (beta-reduced),              *)
(* again on the new right sides (nested cases on the new variables), with    *)
(* at most ce_split_cap equations from one.  Each is proved from the         *)
(* original (INST, the case constant's clause, BETA_CONV); a case on a       *)
(* computed value (case f x of ..) is left as it is.  The theorems of the   *)
(* evaluations are the same (to_livesets of the empty program's functions:  *)
(* 2 to 4.7 times faster).                                                   *)
(* ------------------------------------------------------------------------- *)

let ce_split_cap = ref 64;;

let rec ce_beta_head tm =
  if is_comb tm then (RATOR_CONV ce_beta_head THENC TRY_CONV BETA_CONV) tm
  else REFL tm;;

(* the case information and the scrutinee of an equation by cases *)
let ce_split_scrutinee eq =
  let l,r = dest_eq eq in
  let h,args = strip_comb r in
  match h,args with
    Const(n,_), (Var(_,_) as s) :: _ ->
      let ctab,_ = kit_case_tables () in
      (try let ci = Hashtbl.find ctab n in
           if mem s (frees l) && length args = 1 + length ci.ci_pats
           then Some (ci,s) else None
       with Not_found -> None)
  | _ -> None;;

(* the equations of |- l = r (no outer quantifiers) by the constructors *)
let ce_split_one th =
  match ce_split_scrutinee (concl th) with
    None -> None
  | Some (ci,s) ->
      let ty = type_of s in
      let avoid = ref (frees (concl th)) in
      Some (map (fun (vs,pat) ->
          let tyi = type_match (type_of pat) ty [] in
          let pat = inst tyi pat and vs = map (inst tyi) vs in
          let vs' = map (fun v -> let v' = variant !avoid v in avoid := v' :: !avoid; v') vs in
          let th1 = INST [vsubst (zip vs' vs) pat, s] th in
          CONV_RULE (RAND_CONV (GEN_REWRITE_CONV I [ci.ci_def] THENC ce_beta_head)) th1)
        ci.ci_pats);;

let rec ce_split_all n th =
  if n > !ce_split_cap then [th] else
  match (try ce_split_one th with Failure _ -> None) with
    None -> [th]
  | Some cls ->
      let cls' = flat (map (ce_split_all (n + length cls)) cls) in
      if length cls' > !ce_split_cap then cls else cls';;

let ce_split_thm th =
  let cs = map SPEC_ALL (CONJUNCTS (SPEC_ALL th)) in
  let cs = flat (map (fun c -> try ce_split_all 0 c with Failure _ -> [c]) cs) in
  end_itlist CONJ (map GEN_ALL cs);;

(* ------------------------------------------------------------------------- *)
(* Lambda lifting: an abstraction of a right side that has free variables    *)
(* (pattern variables of the left side) becomes a new constant applied to    *)
(* them, c p1 .. pk, with the equation c p1 .. pk x1 .. xm = body (itself    *)
(* lifted).  Instantiating a rule then substitutes under no binder, so the   *)
(* capture checks of INST never traverse the values of the arguments.       *)
(* ------------------------------------------------------------------------- *)

let ce_lift_count = ref 0;;
let ce_lift_memo : (term, thm list) Hashtbl.t = Hashtbl.create 1000;;

let rec ce_lift_eqn (th:thm) : thm list =
  let l,r = dest_eq (concl th) in
  let pv = frees l in
  let rec find t acc = match t with
      Abs _ -> if exists (fun v -> mem v pv) (frees t) &&
                  not (exists (aconv t) acc) then t :: acc else acc
    | Comb(f,x) -> find x (find f acc)
    | _ -> acc in
  let abss = rev (find r []) in
  if abss = [] then [th] else
  let lift (th,auxs) a =
    let ps = filter (fun v -> vfree_in v a) pv in
    let xs,body = strip_abs a in
    incr ce_lift_count;
    let name = "ce_lift_" ^ string_of_int !ce_lift_count in
    let cty = itlist (fun v ty -> mk_fun_ty (type_of v) ty) ps (type_of a) in
    let def = new_definition (mk_eq(mk_var(name,cty), list_mk_abs(ps,a))) in
    let eq_a = RIGHT_BETAS ps def in      (* c ps = a *)
    let th' = CONV_RULE (RAND_CONV (SUBS_CONV [SYM eq_a])) th in
    let aux = RIGHT_BETAS xs eq_a in   (* c ps xs = body *)
    th', aux :: auxs in
  let th',auxs = itlist (fun a acc -> lift acc a) (rev abss) (th,[]) in
  (* replacing one abstraction may leave a new one in another (an arm      *)
  (* alpha-equivalent to a part of a bigger arm): lifted again             *)
  let main = if concl th' = concl th then [th'] else ce_lift_eqn th' in
  main @ flat (map ce_lift_eqn (rev auxs));;

let ce_lift_thm (th:thm) =
  try Hashtbl.find ce_lift_memo (concl th) with Not_found ->
  let cs = map SPEC_ALL (CONJUNCTS (SPEC_ALL th)) in
  let r = flat (map (fun c -> try ce_lift_eqn c with Failure _ -> [c]) cs) in
  Hashtbl.add ce_lift_memo (concl th) r; r;;

let ce_lifting = ref true;;

let ce_new_compset (ths:thm list) =
  let ths = map (fun th -> try ce_split_thm th with Failure _ -> th) ths in
  let ths = if !ce_lifting then flat (map ce_lift_thm ths) else ths in
  let cs = Mlp_compute.new_compset mlp_bool_rules in
  Mlp_compute.set_skip cs `COND: bool -> A -> A -> A` (Some 1);
  Mlp_compute.add_conv (`(=):A->A->bool`,2,CE_EQ_CONV) cs;
  List.iter (fun (pat,cv) ->
      let c,args = strip_comb pat in
      let cv = if fst (dest_const c) = "DIV" then CE_DIV_CONV else cv in
      Mlp_compute.add_conv (c,length args,cv) cs)
    (num_red_conv_list @ int_red_conv_list);
  Mlp_compute.add_conv (`ORD`,1,MLP_ORD_CONV) cs;
  Mlp_compute.add_conv (`CHR`,1,MLP_CHR_CONV) cs;
  List.iter (fun (pat,cv) ->
      let c,args = strip_comb pat in
      match fst (dest_const c) with
        "=" -> ()
      | "word" -> Mlp_compute.add_conv (c,length args,CE_WORD_WORD_CONV) cs
      | _ -> Mlp_compute.add_conv (c,length args,cv) cs)
    word_red_conv_list;
  Mlp_compute.add_conv (`dimindex:(A->bool)->num`,1,DIMINDEX_CONV) cs;
  Mlp_compute.add_thms [NUM_OF_INT_OF_NUM] cs;
  Mlp_compute.add_thms ths cs;
  List.iter (fun n -> Mlp_compute.add_conv (mk_const(n,[]),1,MLP_CHAR_PRED_CONV) cs)
    mlp_char_preds;
  Mlp_compute.add_conv (`get_token`,1,MLP_GET_TOKEN_CONV) cs;
  Mlp_compute.set_skip cs `optmax:(A->A->A)->(A)option->(A)option->(A)option` (Some 0);
  (* the case constants evaluate their scrutinee only, then the branch     *)
  (* taken, as COND (call-by-value evaluates the arguments of a constant:   *)
  (* a branch that is no abstraction, such as the NONE branch of           *)
  (* from_livesets' match oracle_colour_ok .., would be evaluated anyway:   *)
  (* there the register allocator)                                          *)
  let ctab,_ = kit_case_tables () in
  Hashtbl.iter (fun _ ci ->
      try Mlp_compute.set_skip cs ci.ci_case (Some 1) with Failure _ -> ()) ctab;
  cs;;

(* the constants of a result that are neither constructors nor literals:  *)
(* empty when the evaluation reached a value                              *)
(* (mlp_consts_of visits a shared subterm once, by a table of physical     *)
(* terms; Hashtbl.hash looks at a few levels of a term only, so the cells    *)
(* of a long list, such as the characters of the output, collide there.     *)
(* Here the spines of lists are walked by a loop, characters (ASCII and    *)
(* eight booleans) are skipped, and the rest goes to mlp_consts_of.)         *)
let ce_consts_of (tm:term) =
  let seen = Mlp_phys.create 1000 and names = Hashtbl.create 100 in
  let is_bool t = match t with Const(("T"|"F"),_) -> true | _ -> false in
  let is_char t =
    match strip_comb t with
      Const("ASCII",_), bs -> length bs = 8 && forall is_bool bs
    | _ -> false in
  let rec go t =
    match t with
      Comb(Comb(Const("CONS",_),_),_) ->
        Hashtbl.replace names "CONS" ();
        let rec spine t =
          match t with
            Comb(Comb(Const("CONS",_),h),tl) -> elem h; spine tl
          | _ -> go t in
        spine t
    | _ -> elem t
  and elem t =
    if is_char t then (Hashtbl.replace names "ASCII" (); Hashtbl.replace names "T" ();
                       Hashtbl.replace names "F" ())
    else if not (Mlp_phys.mem seen t) then
    begin
      Mlp_phys.replace seen t ();
      match t with
        Const(n,_) -> Hashtbl.replace names n ()
      | Comb(Comb(Const("CONS",_),_),_) -> go t
      | Comb(f,x) -> elem f; go x
      | Abs(_,b) -> go b
      | Var _ -> ()
    end in
  go tm;
  Hashtbl.fold (fun n () l -> n :: l) names [];;

let ce_stuck (tm:term) =
  setify (filter (fun n -> not (mlp_is_constructor n || mem n mlp_literal_consts))
                 (ce_consts_of tm));;

(* |- tm = v, with a compset for the closure of tm; fails if tm does not   *)
(* evaluate to a value (listing the constants left), or after lim seconds  *)
(* of CPU time (0.0: no limit)                                              *)
let ce_eval ?(lim=0.0) (tm:term) =
  let ths,_ = ce_closure [tm] in
  let cs = ce_new_compset ths in
  let old = !mlp_time_limit in
  mlp_time_limit := lim;
  let th = try mlp_eval cs tm with e -> (mlp_time_limit := old; raise e) in
  mlp_time_limit := old;
  let r = rhs (concl th) in
  match ce_stuck r with
    [] -> th
  | l -> failwith ("ce_eval: evaluation stuck at " ^ String.concat ", " l);;

(* ------------------------------------------------------------------------- *)
(* The entry point of the lightcake executable: HOL4's compile_32           *)
(* (compilerScript.sml) for the target ag32, the only target of the port    *)
(* (parse_target_32 is not ported: the --target flag is not read), and with *)
(* the empty prelude (the basis library, HOL4's basis, is not loaded:       *)
(* --exclude_prelude has no effect).  The result is the pair of the output  *)
(* (the ag32 code as text, or the --explore output) and the error text.     *)
(* ------------------------------------------------------------------------- *)

let lightcake_ag32_export_def = cake_def
  `lightcake_ag32_export (ffis:ffiname list) bytes (data:int32 list) =
     ag32_export (ffinames_to_string_list ffis) bytes data [] (ARB:1) (ARB:1) (ARB:1)`;;

let lightcake_compile_def = cake_def
  `lightcake_compile cl input =
     match parse_top_config cl with
       INR err -> (misc_List [],error_to_str (ConfigError err))
     | INL topconf ->
         let (sexp,prelude,typeinfer,onlyprinttypes,sexpprint,mainret,nowarn) = topconf in
         (match extend_conf cl ag32_backend_config with
            INR err -> (misc_List [],error_to_str (ConfigError err))
          | INL ext_conf ->
              let conf = compiler_config_REC infer_init_config ext_conf ag32_config
                           sexp prelude typeinfer onlyprinttypes sexpprint in
              let (res,td) = compiler_compile conf [] input in
              let (out,err) = format_compiler_result lightcake_ag32_export res in
              (add_tap_output td out,err))`;;

(* the output and the error text as two mlstrings *)
let lightcake_main_def = cake_def
  `lightcake_main cl input =
     let (out,err) = lightcake_compile cl input in
     (mlstring_concat (append out),err)`;;

(* ------------------------------------------------------------------------- *)
(* The same with the register colourings of an oracle col: col is the      *)
(* col_oracle of the word_to_word configuration, which word_alloc checks    *)
(* (oracle_colour_ok) and uses where the check succeeds, as HOL4's in-logic  *)
(* compilations do with the colourings of reg_allocComputeLib.  CakeML's     *)
(* correctness theorem holds for every oracle; the code differs from        *)
(* lightcake_main's where the colourings differ from those of the            *)
(* allocator (IRC).                                                         *)
(* ------------------------------------------------------------------------- *)

let lightcake_compile_col_def = cake_def
  `lightcake_compile_col cl input (col:((num spt)option)list) =
     match parse_top_config cl with
       INR err -> (misc_List [],error_to_str (ConfigError err))
     | INL topconf ->
         let (sexp,prelude,typeinfer,onlyprinttypes,sexpprint,mainret,nowarn) = topconf in
         (match extend_conf cl ag32_backend_config with
            INR err -> (misc_List [],error_to_str (ConfigError err))
          | INL ext_conf ->
              let ext_conf = backend_config_word_to_word_conf_fupd
                  (\w. word_to_word_config_col_oracle_fupd (combin_K col) w) ext_conf in
              let conf = compiler_config_REC infer_init_config ext_conf ag32_config
                           sexp prelude typeinfer onlyprinttypes sexpprint in
              let (res,td) = compiler_compile conf [] input in
              let (out,err) = format_compiler_result lightcake_ag32_export res in
              (add_tap_output td out,err))`;;

let lightcake_main_col_def = cake_def
  `lightcake_main_col cl input col =
     let (out,err) = lightcake_compile_col cl input col in
     (mlstring_concat (append out),err)`;;

(* ------------------------------------------------------------------------- *)
(* Evaluation with the oracle of colour_oracle.ml, in three steps:          *)
(* 1. mk col (a term with the oracle col) for a variable col, stopped at     *)
(*    from_livesets: |- mk col = r, r with from_livesets asm lv inside, lv   *)
(*    the value of to_livesets (nothing before reads col);                   *)
(* 2. col := the colourings of lv (co_oracle), by INST;                      *)
(* 3. from_livesets asm lv on its own, put in place in r (PATH_CONV), then  *)
(*    the rest of r.                                                         *)
(* Without a from_livesets in r (an error before the backend, --explore:    *)
(* to_target_all reads the oracle itself), col := [] and mk [] is evaluated *)
(* without a stop.                                                           *)
(* ------------------------------------------------------------------------- *)

let ce_is_from_livesets h =
  match h with Const("from_livesets",_) -> true | _ -> false;;

module Ce_phys = Hashtbl.Make(struct type t = term let equal = (==) let hash = Hashtbl.hash end);;

(* the path (PATH_CONV) to the first subterm with p, visiting shared       *)
(* subterms once                                                             *)
let ce_find_path p tm =
  let seen = Ce_phys.create 10000 in
  let rec go tm =
    if Ce_phys.mem seen tm then None else
    (Ce_phys.add seen tm ();
     if p tm then Some "" else
     match tm with
       Comb(f,x) ->
         (match go f with Some s -> Some ("l" ^ s)
          | None -> (match go x with Some s -> Some ("r" ^ s) | None -> None))
     | Abs(_,b) -> (match go b with Some s -> Some ("b" ^ s) | None -> None)
     | _ -> None) in
  go tm;;

let ce_is_from_livesets_app tm =
  is_comb tm && ce_is_from_livesets (fst (strip_comb tm)) &&
  length (snd (strip_comb tm)) = 2;;

(* called with the name of each step *)
let ce_progress = ref (fun (_:string) -> ());;

(* lim: the limit of each of the evaluations (mlp_eval) *)
let ce_eval_col ?(lim=0.0) (mk:term -> term) =
  let colv = mk_var("lightcake_col", co_oracle_ty) in
  let tm = mk colv in
  let ths,_ = ce_closure [tm] in
  let cs = ce_new_compset ths in
  let old = !mlp_time_limit in
  mlp_time_limit := lim;
  let finish th =
    let r = rhs (concl th) in
    match ce_stuck r with
      [] -> th
    | l -> failwith ("ce_eval: evaluation stuck at " ^ String.concat ", " l) in
  let run () =
    let th1 = mlp_eval ~stop:ce_is_from_livesets cs tm in
    !ce_progress "livesets";
    match ce_find_path ce_is_from_livesets_app (rhs (concl th1)) with
      None ->
        let nil = mk_list([], `:(num spt)option`) in
        if vfree_in colv (rhs (concl th1)) then mlp_eval cs (mk nil)
        else INST [nil, colv] th1
    | Some path ->
        let fl = follow_path path (rhs (concl th1)) in
        let orc = co_oracle (rand fl) in
        !ce_progress "colourings";
        let th2 = INST [orc, colv] th1 in
        let fl2 = follow_path path (rhs (concl th2)) in
        let th3 = mlp_eval cs fl2 in
        !ce_progress "from_livesets";
        let th4 = CONV_RULE (RAND_CONV (PATH_CONV path (K th3))) th2 in
        let th5 = TRANS th4 (mlp_eval cs (rhs (concl th4))) in
        !ce_progress "output";
        th5 in
  let th = try run () with e -> (mlp_time_limit := old; raise e) in
  mlp_time_limit := old;
  finish th;;
