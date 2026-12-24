(* ========================================================================= *)
(* compiler_eval: evaluation of the CakeML compiler's functions inside the   *)
(* logic, for the lightcake executable (src/driver/lightcake.ml).  Not a    *)
(* port of a HOL4 file: HOL4 runs the compiler with EVAL (or cv_compute);    *)
(* here it runs with the dependency-closure compsets of                     *)
(* translator/ml_parseLib_core.ml (mlp_closure), which the parser of the     *)
(* basis scripts uses, with three additions:                                 *)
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

needs "translator/ml_parseLib_core.ml";;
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

(* ------------------------------------------------------------------------- *)
(* The sptree functions on numeral keys by the bits of the key: a step of     *)
(* lookup, insert, delete or lrnext at a key K = NUMERAL (BIT1 m) or        *)
(* K = NUMERAL (BIT0 (.. (BIT1 n))) is one rewrite (and, for an even key, a  *)
(* step of n - 1), in place of K = 0, the COND, EVEN K, its COND, K - 1 and  *)
(* (K - 1) DIV 2 (eight steps).  The definitions stay for the key 0 and the   *)
(* even keys outside these forms.                                            *)
(* ------------------------------------------------------------------------- *)

let ce_bit_conv =
  let c = REWR_CONV BIT0_THM ORELSEC REWR_CONV BIT1_THM in
  TOP_DEPTH_CONV (fun t -> if frees t = [] then failwith "ce_bit_conv" else c t);;

let ce_bit_prove tm =
  let div r = MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC r THEN ARITH_TAC in
  prove (tm, CONV_TAC ce_bit_conv THEN
    FIRST (map (fun t -> t THEN NO_TAC)
      [ARITH_TAC; REWRITE_TAC[EVEN; EVEN_ADD]; CONV_TAC NUM_REDUCE_CONV;
       div `0`; div `1`]));;

(* the keys K, with |- K = 0 <=> F (T for K = 0), |- EVEN K <=> b, |- (K - 1) DIV 2 = K', *)
(* in the order in which the rules are tried (the most frequent first).     *)
(* K' is a canonical numeral for a canonical K (no BIT0 _0), except for the *)
(* last, K' = NUMERAL (BIT0 (BIT0 (BIT1 n))) - 1 by CE_SUB_CONV.                   *)
let ce_bit_keys =
  let nm t = mk_comb (`NUMERAL`,t) and b0 t = mk_comb (`BIT0`,t)
  and b1 t = mk_comb (`BIT1`,t) and m = `m:num` and n = `n:num` and z = `_0` in
  let key (k,k',b) =
    nm k, map ce_bit_prove
         [mk_eq (mk_eq (nm k,`0`), if k = z then `T` else `F`);
          mk_eq (mk_comb (`EVEN`,nm k), b);
          mk_eq (mk_binop `(DIV)` (mk_binop `(-):num->num->num` (nm k) `1`) `2`, k')] in
  map key
   [b1 m, nm m, `F`;
    z, nm z, `T`;
    b0 (b1 (b1 n)), nm (b0 (b1 n)), `T`;
    b0 (b1 (b0 n)), nm (b0 (b0 n)), `T`;
    b0 (b1 z), nm z, `T`;
    b0 (b0 (b1 (b1 n))), nm (b1 (b0 (b1 n))), `T`;
    b0 (b0 (b1 (b0 n))), nm (b1 (b0 (b0 n))), `T`;
    b0 (b0 (b1 z)), nm (b1 z), `T`;
    b0 (b0 (b0 (b1 n))), mk_binop `(-):num->num->num` (nm (b0 (b0 (b1 n)))) `1`, `T`];;

(* the clauses of th whose right side is a COND on k = 0, k a variable of   *)
(* the left side, at each of the keys                                       *)
let ce_bit_clauses (th:thm) =
  let cls = map SPEC_ALL (CONJUNCTS (SPEC_ALL th)) in
  let one cl =
    let l,r = dest_eq (concl cl) in
    match r with
      Comb(Comb(Comb(Const("COND",_),Comb(Comb(Const("=",_),(Var(_,_) as k)),z)),_),_)
        when z = `0` && mem k (snd (strip_comb l)) ->
        let avoid = frees (concl cl) in
        map (fun (key,lems) ->
            let vs = frees key in
            let vs' = map (variant avoid) vs in
            let s = zip vs' vs in
            let key = vsubst s key and lems = map (INST s) lems in
            let th1 = INST [key,k] cl in
            GEN_ALL (CONV_RULE (RAND_CONV (PURE_REWRITE_CONV (lems @ [COND_CLAUSES]))) th1))
          ce_bit_keys
    | _ -> [] in
  (* by key, then clause; added in the reverse order of the trials *)
  let per = map one cls in
  let per = filter (fun l -> l <> []) per in
  if per = [] then [] else
  rev (flat (map (fun i -> map (fun l -> el i l) per)
                 (0 -- (length ce_bit_keys - 1))));;

(* the definition first: the later clauses are tried first (add_in_db) *)
let ce_bit_override name (def:thm) =
  name, def :: ce_bit_clauses def;;

let ce_sptree_overrides () =
  [ce_bit_override "lookup" lookup_def;
   ce_bit_override "insert" insert_def;
   ce_bit_override "delete" delete_def;
   ce_bit_override "lrnext" lrnext_def];;

ce_overrides := !ce_overrides @ ce_sptree_overrides ();;

let ce_is_word_ty ty = try fst (dest_type ty) = "word" with Failure _ -> false;;

(* a hash of a term that looks at up to 256 nodes (Hashtbl.hash at 10) *)
let ce_term_hash (tm:term) =
  let n = ref 0 in
  let rec go h t =
    if !n > 256 then h else (incr n;
    match t with
      Comb(f,x) -> go (go (h * 31 + 1) f) x
    | Const(c,_) -> h * 31 + Hashtbl.hash c
    | Var(v,_) -> h * 31 + Hashtbl.hash v + 7
    | Abs(v,b) -> go (h * 31 + 3) b) in
  go 0 tm land max_int;;

module Ce_tbl = Hashtbl.Make(struct type t = term let equal = (=) let hash = ce_term_hash end);;

(* a memo of a conversion: the theorem of an earlier call on the same term *)
(* (the numeral and word conversions are called on few distinct terms: the *)
(* same additions, comparisons and word operations again and again)        *)
let ce_conv_memo (conv:conv) : conv =
  let tbl = Ce_tbl.create 4096 in
  fun tm ->
    try Ce_tbl.find tbl tm with Not_found ->
      let th = conv tm in Ce_tbl.add tbl tm th; th;;

let ce_sub_memo = ce_conv_memo NUM_SUB_CONV;;
let ce_div_memo = ce_conv_memo NUM_DIV_CONV;;
let ce_num_eq_memo = ce_conv_memo NUM_EQ_CONV;;
let ce_word_eq_memo = ce_conv_memo WORD_EQ_CONV;;

(* word (NUMERAL n): CHANGED_CONV WORD_WORD_CONV (words.ml) reduces n modulo  *)
(* 2 EXP dimindex(:N) and fails when nothing changes, that is for every word *)
(* literal in range (944k times in from_livesets of the empty program); the  *)
(* same conversion behind a test of n against the bound: the number of the  *)
(* binary digits of n (BIT0 and BIT1) against dimindex(:N), cached per type *)
let CE_WORD_WORD_CONV =
  let bits = ref ([] : (hol_type * int) list) in
  let nbits ty =
    try assoc ty !bits with Failure _ ->
      let d = dest_numeral (rhs (concl (DIMINDEX_CONV
                (mk_comb(mk_const("dimindex",[ty,aty]),
                         mk_const("UNIV",[ty,aty])))))) in
      let d = Num.int_of_num d in
      bits := (ty,d) :: !bits; d in
  let conv = CHANGED_CONV WORD_WORD_CONV in
  let rec len b k =
    match b with
      Comb(Const(("BIT0"|"BIT1"),_),b') -> len b' (k+1)
    | _ -> k in
  fun tm ->
    match tm with
      Comb(Const("word",Tyapp("fun",[_;Tyapp("word",[nty])])),
           Comb(Const("NUMERAL",_),b)) ->
        if len b 0 <= nbits nty then failwith "CE_WORD_WORD_CONV"
        else conv tm
    | _ -> conv tm;;

(* the steps of the sptree functions on numerals, n DIV 2, EVEN n and n - 1 *)
(* (3.2M times each up to the colourings of the empty program), by         *)
(* instances of theorems on the last bit of n (BIT0 m or BIT1 m) instead of *)
(* NUM_DIV_CONV's division, NUM_EVEN_CONV and NUM_SUB_CONV (INST, not SPEC, *)
(* which beta-reduces: 0.1 against 1 us)                                    *)
let CE_DIV_CONV =
  let th0 = SPEC_ALL (prove
   (`!n. NUMERAL (BIT0 n) DIV 2 = NUMERAL n`,
    GEN_TAC THEN GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [NUMERAL] THEN
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [BIT0] THEN
    GEN_REWRITE_TAC RAND_CONV [NUMERAL] THEN
    MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `0` THEN ARITH_TAC))
  and th1 = SPEC_ALL (prove
   (`!n. NUMERAL (BIT1 n) DIV 2 = NUMERAL n`,
    GEN_TAC THEN GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [NUMERAL] THEN
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [BIT1] THEN
    GEN_REWRITE_TAC RAND_CONV [NUMERAL] THEN
    MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `1` THEN ARITH_TAC))
  and zero = NUM_DIV_CONV `0 DIV 2`
  and two = `2` and nv = `n:num` in
  fun tm ->
    match tm with
      Comb(Comb(Const("DIV",_),Comb(Const("NUMERAL",_),m)),d) when d = two ->
        (match m with
           Comb(Const("BIT0",_),n) -> INST [n,nv] th0
         | Comb(Const("BIT1",_),n) -> INST [n,nv] th1
         | Const("_0",_) -> zero
         | _ -> ce_div_memo tm)
    | _ -> ce_div_memo tm;;

let CE_EVEN_CONV =
  let th0 = EQT_INTRO (SPEC_ALL (prove
   (`!n. EVEN (NUMERAL (BIT0 n))`,
    GEN_TAC THEN GEN_REWRITE_TAC RAND_CONV [NUMERAL] THEN
    GEN_REWRITE_TAC RAND_CONV [BIT0] THEN REWRITE_TAC[EVEN_ADD])))
  and th1 = EQF_INTRO (SPEC_ALL (prove
   (`!n. ~EVEN (NUMERAL (BIT1 n))`,
    GEN_TAC THEN GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [NUMERAL] THEN
    GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [BIT1] THEN
    REWRITE_TAC[EVEN; EVEN_ADD])))
  and zero = NUM_EVEN_CONV `EVEN 0`
  and nv = `n:num` in
  fun tm ->
    match tm with
      Comb(Const("EVEN",_),Comb(Const("NUMERAL",_),Comb(Const("BIT0",_),n))) ->
        INST [n,nv] th0
    | Comb(Const("EVEN",_),Comb(Const("NUMERAL",_),Const("_0",_))) -> zero
    | Comb(Const("EVEN",_),Comb(Const("NUMERAL",_),Comb(Const("BIT1",_),n))) ->
        INST [n,nv] th1
    | _ -> NUM_EVEN_CONV tm;;

(* n - 1: for n = BIT1 m, m not _0 (n odd and n > 1: BIT0 m is then the   *)
(* numeral of n - 1), and for an even n = BIT0^t (BIT1 m) (the keys of the *)
(* even steps of ce_sptree_overrides), BIT1^t (BIT0 m), by a theorem per t  *)
(* (made once, from SUC (BIT1^t (BIT0 m)) = BIT0^t (BIT1 m)), or for m = _0  *)
(* the ground theorem of 2^t - 1, per t                                     *)
let CE_SUB_CONV =
  let th1 = SPEC_ALL (prove
   (`!n. NUMERAL (BIT1 n) - 1 = NUMERAL (BIT0 n)`,
    GEN_TAC THEN GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [NUMERAL] THEN
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [BIT1] THEN
    GEN_REWRITE_TAC RAND_CONV [NUMERAL] THEN
    GEN_REWRITE_TAC RAND_CONV [BIT0] THEN ARITH_TAC))
  and c0 = SPEC_ALL (prove (`!m. SUC (BIT0 m) = BIT1 m`, REWRITE_TAC[BIT0; BIT1]))
  and cs = SPEC_ALL (prove (`!x. SUC (BIT1 x) = BIT0 (SUC x)`,
                            REWRITE_TAC[BIT0; BIT1] THEN ARITH_TAC))
  and cl = prove
   (`!a b. SUC a = b ==> NUMERAL b - 1 = NUMERAL a`,
    REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [NUMERAL] THEN
    GEN_REWRITE_TAC RAND_CONV [NUMERAL] THEN REWRITE_TAC[SUC_SUB1])
  and oneone = NUM_SUB_CONV `1 - 1`
  and one = `1` and nv = `n:num` and mv = `m:num` and xv = `x:num` and b0 = `BIT0` in
  let gen = Array.make 128 None and pow = Array.make 128 None in
  (* |- NUMERAL (BIT0^t (BIT1 m)) - 1 = NUMERAL (BIT1^t (BIT0 m)) *)
  let get_gen t =
    match gen.(t) with Some th -> th | None ->
      let rec suc t = if t = 0 then c0 else
        let th = suc (t-1) in
        TRANS (INST [rand (lhs (concl th)), xv] cs) (AP_TERM b0 th) in
      let th = MATCH_MP cl (suc t) in
      gen.(t) <- Some th; th in
  let get_pow t tm =
    match pow.(t) with Some th -> th | None ->
      let th = NUM_SUB_CONV tm in pow.(t) <- Some th; th in
  let rec count k t =
    match k with
      Comb(Const("BIT0",_),k') -> count k' (t+1)
    | Comb(Const("BIT1",_),m) -> t, m
    | _ -> 0, k in
  fun tm ->
    match tm with
      Comb(Comb(Const("-",_),Comb(Const("NUMERAL",_),k)),d) when d = one ->
        (match k with
           Comb(Const("BIT1",_),Const("_0",_)) -> oneone
         | Comb(Const("BIT1",_),n) -> INST [n,nv] th1
         | _ ->
             let t,m = count k 0 in
             if t = 0 || t >= 128 then ce_sub_memo tm else
             (match m with
                Const("_0",_) -> get_pow t tm
              | _ -> INST [m,mv] (get_gen t)))
    | _ -> ce_sub_memo tm;;

(* the word conversions on literals, with their theorems instantiated at   *)
(* the types of an occurrence and the sizes evaluated once per type (the    *)
(* conversions of words.ml evaluate dimindex and 2 EXP dimindex at every    *)
(* call, by DIMINDEX_CONV and NUM_EXP_CONV for the sizes other than 1-4, 8, *)
(* 16, ..), and with arguments in range by theorems without their MOD       *)
let ce_size_conv =
  (* the reduction of closed subterms only: the numeral conversions can    *)
  (* raise Match_failure on a variable, as on MIN (NUMERAL q) 32             *)
  let num_ty = `:num` in
  DEPTH_CONV DIMINDEX_CONV THENC
  ONCE_DEPTH_CONV (fun t ->
    if frees t = [] && type_of t = num_ty then CHANGED_CONV NUM_REDUCE_CONV t
    else failwith "ce_size_conv");;

let ce_memo (f:'a->'b) =
  let tbl = Hashtbl.create 16 in
  fun x -> try Hashtbl.find tbl x with Not_found ->
    let r = f x in Hashtbl.add tbl x r; r;;

(* |- a < b for the numerals a < b *)
let ce_num_lt =
  let lt = `(<):num->num->bool` in
  fun a b -> EQT_ELIM (NUM_LT_CONV (mk_comb (mk_comb (lt,a),b)));;

(* a MOD b for numerals, by MOD_LT when a < b *)
let CE_MOD_CONV =
  let pth = SPEC_ALL MOD_LT and mv = `m:num` and nv = `n:num` in
  fun tm ->
    match tm with
      Comb(Comb(Const("MOD",_),a),b) ->
        if dest_numeral a </ dest_numeral b then
          let th = INST [a,mv; b,nv] pth in MP th (ce_num_lt a b)
        else NUM_MOD_CONV tm
    | _ -> failwith "CE_MOD_CONV";;

(* 2 EXP p, memoized *)
let CE_EXP2_CONV = ce_memo NUM_EXP_CONV;;

let ce_word_spec (pth:thm) =
  let c0 = repeat rator (lhs (snd (strip_forall (concl pth)))) in
  let pty = type_of c0 in
  ce_memo (fun ty ->
    CONV_RULE (RAND_CONV ce_size_conv)
      (SPEC_ALL (INST_TYPE (type_match pty ty []) pth)));;

let ce_is_numeral tm = match tm with Comb(Const("NUMERAL",_),_) -> true | _ -> false;;

let CE_WORD_JOIN_CONV =
  let pth = prove
   (`!x y. (word_join:(M)word->(N)word->(P)word) (word x) (word y) =
       word((2 EXP dimindex(:N) * x MOD 2 EXP dimindex(:M) +
             y MOD 2 EXP dimindex(:N)) MOD 2 EXP dimindex(:P))`,
    REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_JOIN; VAL_WORD; MOD_MOD_REFL]) in
  let xv = `x:num` and yv = `y:num` in
  let spec0 = ce_word_spec pth in
  let spec = ce_memo (fun ty ->
    let th = spec0 ty in
    let r = rand (rand (concl th)) in
    let k3 = rand r and s = lhand r in
    let k1 = lhand (lhand s) and k2 = rand (rand (lhand s)) in
    let inr =
      if dest_numeral k1 */ dest_numeral k2 <=/ dest_numeral k3 then
        let cnd = mk_conj (mk_binop `(<):num->num->bool` xv k2,
                           mk_binop `(<):num->num->bool` yv k1) in
        let rhs' = mk_comb (rator (rand (concl th)),
                            mk_binop `(+):num->num->num`
                              (mk_binop `( * ):num->num->num` k1 xv) yv) in
        Some (prove (mk_imp (cnd, mk_eq (lhs (concl th), rhs')),
          STRIP_TAC THEN REWRITE_TAC[th] THEN AP_TERM_TAC THEN
          ASM_SIMP_TAC[MOD_LT] THEN
          TRY (MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC)))
      else None in
    th, inr, k1, k2) in
  let gconv = RAND_CONV
    (LAND_CONV (BINOP2_CONV (RAND_CONV CE_MOD_CONV THENC NUM_MULT_CONV)
                            CE_MOD_CONV THENC NUM_ADD_CONV) THENC CE_MOD_CONV)
  and iconv = RAND_CONV (LAND_CONV NUM_MULT_CONV THENC NUM_ADD_CONV) in
  fun tm ->
    match tm with
      Comb(Comb(Const("word_join",ty),Comb(Const("word",_),m)),
           Comb(Const("word",_),n)) when ce_is_numeral m && ce_is_numeral n ->
        let th,inr,k1,k2 = spec ty in
        (match inr with
           Some ith when dest_numeral m </ dest_numeral k2 &&
                         dest_numeral n </ dest_numeral k1 ->
             let th = INST [m,xv; n,yv] ith in
             let th = MP th (CONJ (ce_num_lt m k2) (ce_num_lt n k1)) in
             TRANS th (iconv (rand (concl th)))
         | _ ->
             let th = INST [m,xv; n,yv] th in
             TRANS th (gconv (rand (concl th))))
    | _ -> failwith "CE_WORD_JOIN_CONV";;

let CE_WORD_SUBWORD_CONV =
  let pth = prove
   (`!x p q. word_subword (word x:M word) (p,q):N word =
       word((x MOD 2 EXP dimindex(:M) DIV 2 EXP p) MOD
            2 EXP MIN q (dimindex (:N)))`,
    REWRITE_TAC[word_subword; GSYM MOD_MOD_EXP_MIN; VAL_WORD] THEN
    REWRITE_TAC[WORD_EQ; CONG; MOD_MOD_REFL]) in
  let xv = `x:num` and pv = `p:num` and qv = `q:num` in
  let spec = ce_word_spec pth in
  let minexp = ce_memo (fun t ->
    (RAND_CONV NUM_MIN_CONV THENC NUM_EXP_CONV) t) in
  let conv = RAND_CONV
    (BINOP2_CONV (BINOP2_CONV CE_MOD_CONV CE_EXP2_CONV THENC NUM_DIV_CONV)
                 minexp THENC CE_MOD_CONV) in
  fun tm ->
    match tm with
      Comb(Comb(Const("word_subword",ty),Comb(Const("word",_),m)),
           Comb(Comb(Const(",",_),p),q))
        when ce_is_numeral m && ce_is_numeral p && ce_is_numeral q ->
        let th = INST [m,xv; p,pv; q,qv] (spec ty) in
        TRANS th (conv (rand (concl th)))
    | _ -> failwith "CE_WORD_SUBWORD_CONV";;

let CE_WORD_ZX_CONV =
  let pth = prove
   (`!x. (word_zx:M word->N word) (word x) =
         word (x MOD (2 EXP (MIN (dimindex(:M)) (dimindex(:N)))))`,
    REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD] THEN
    MESON_TAC[MOD_MOD_EXP_MIN; MOD_MOD_REFL]) in
  let spec = ce_word_spec pth in
  let xv = `x:num` in
  fun tm ->
    match tm with
      Comb(Const("word_zx",ty),Comb(Const("word",_),n)) when ce_is_numeral n ->
        let th = INST [n,xv] (spec ty) in
        TRANS th (RAND_CONV CE_MOD_CONV (rand (concl th)))
    | _ -> failwith "CE_WORD_ZX_CONV";;

let CE_WORD_VAL_CONV =
  let pth = prove
   (`!x. val(word x:N word) = x MOD 2 EXP dimindex(:N)`,
    REWRITE_TAC[VAL_WORD]) in
  let spec = ce_word_spec pth in
  let xv = `x:num` in
  fun tm ->
    match tm with
      Comb(Const("val",ty),Comb(Const("word",_),n)) when ce_is_numeral n ->
        let th = INST [n,xv] (spec ty) in
        TRANS th (CE_MOD_CONV (rand (concl th)))
    | _ -> failwith "CE_WORD_VAL_CONV";;

(* the conditions of the theorems of the conversions: a conjunction of     *)
(* a < b and ~(a < b) of numerals                                          *)
let rec ce_prove_lts tm =
  match tm with
    Comb(Comb(Const("/\\",_),l),r) -> CONJ (ce_prove_lts l) (ce_prove_lts r)
  | Comb(Const("~",_),t) -> EQF_ELIM (NUM_LT_CONV t)
  | _ -> EQT_ELIM (NUM_LT_CONV tm);;

(* word_ile and word_ilt of literals in range, by comparisons of numerals   *)
(* in one of four cases, whether each is below 2 EXP (dimindex(:N) - 1)    *)
(* (WORD_ILE_CONV and WORD_ILT_CONV go through ival and integers: 165 us)  *)
let CE_WORD_ICMP_CONV =
  let tac =
    REPEAT STRIP_TAC THEN REWRITE_TAC[word_ile; word_ilt; irelational2; ival] THEN
    ASM_SIMP_TAC[VAL_WORD; MOD_LT] THEN ASM_REWRITE_TAC[INT_OF_NUM_POW] THEN
    REWRITE_TAC[INT_ARITH `!a b c:int. a - c <= b - c <=> a <= b`;
                INT_ARITH `!a b c:int. a - c < b - c <=> a < b`;
                INT_LE_SUB_LADD; INT_LE_SUB_RADD; INT_LT_SUB_LADD;
                INT_LT_SUB_RADD; INT_OF_NUM_ADD; INT_OF_NUM_LE; INT_OF_NUM_LT] THEN
    ASM_ARITH_TAC in
  let thms =
    [`x < 2 EXP dimindex(:N) /\ y < 2 EXP dimindex(:N) /\
      x < 2 EXP (dimindex(:N) - 1) /\ y < 2 EXP (dimindex(:N) - 1)
      ==> (word_ile (word x:N word) (word y) <=> x <= y)`;
     `x < 2 EXP dimindex(:N) /\ y < 2 EXP dimindex(:N) /\
      x < 2 EXP (dimindex(:N) - 1) /\ ~(y < 2 EXP (dimindex(:N) - 1))
      ==> (word_ile (word x:N word) (word y) <=> F)`;
     `x < 2 EXP dimindex(:N) /\ y < 2 EXP dimindex(:N) /\
      ~(x < 2 EXP (dimindex(:N) - 1)) /\ y < 2 EXP (dimindex(:N) - 1)
      ==> (word_ile (word x:N word) (word y) <=> T)`;
     `x < 2 EXP dimindex(:N) /\ y < 2 EXP dimindex(:N) /\
      ~(x < 2 EXP (dimindex(:N) - 1)) /\ ~(y < 2 EXP (dimindex(:N) - 1))
      ==> (word_ile (word x:N word) (word y) <=> x <= y)`;
     `x < 2 EXP dimindex(:N) /\ y < 2 EXP dimindex(:N) /\
      x < 2 EXP (dimindex(:N) - 1) /\ y < 2 EXP (dimindex(:N) - 1)
      ==> (word_ilt (word x:N word) (word y) <=> x < y)`;
     `x < 2 EXP dimindex(:N) /\ y < 2 EXP dimindex(:N) /\
      x < 2 EXP (dimindex(:N) - 1) /\ ~(y < 2 EXP (dimindex(:N) - 1))
      ==> (word_ilt (word x:N word) (word y) <=> F)`;
     `x < 2 EXP dimindex(:N) /\ y < 2 EXP dimindex(:N) /\
      ~(x < 2 EXP (dimindex(:N) - 1)) /\ y < 2 EXP (dimindex(:N) - 1)
      ==> (word_ilt (word x:N word) (word y) <=> T)`;
     `x < 2 EXP dimindex(:N) /\ y < 2 EXP dimindex(:N) /\
      ~(x < 2 EXP (dimindex(:N) - 1)) /\ ~(y < 2 EXP (dimindex(:N) - 1))
      ==> (word_ilt (word x:N word) (word y) <=> x < y)`] in
  let thms = Array.of_list (map (fun t -> prove (t, tac)) thms) in
  let pty = `:N` in
  (* per word type: the eight theorems with the sizes evaluated, and the    *)
  (* bounds 2 EXP (dimindex(:N) - 1) and 2 EXP dimindex(:N)                 *)
  let spec = ce_memo (fun ty ->
    let ths = Array.map (fun th ->
      CONV_RULE ce_size_conv (INST_TYPE [ty,pty] th)) thms in
    let cnd = conjuncts (lhand (concl ths.(0))) in
    let k = dest_numeral (rand (hd cnd)) and h = dest_numeral (rand (el 2 cnd)) in
    ths, h, k) in
  let xv = `x:num` and yv = `y:num` in
  fun tm ->
    match tm with
      Comb(Comb(Const(op,fty),Comb(Const("word",_),x)),Comb(Const("word",_),y))
        when (op = "word_ile" || op = "word_ilt") && ce_is_numeral x &&
             ce_is_numeral y ->
        let ty = hd (snd (dest_type (fst (dest_fun_ty fty)))) in
        let ths,h,k = spec ty in
        let a = dest_numeral x and b = dest_numeral y in
        if not (a </ k && b </ k) then failwith "CE_WORD_ICMP_CONV" else
        let i = (if op = "word_ile" then 0 else 4) +
                (if a </ h then 0 else 2) + (if b </ h then 0 else 1) in
        let th = INST [x,xv; y,yv] ths.(i) in
        let th = MP th (ce_prove_lts (lhand (concl th))) in
        (match rand (concl th) with
           Const(_,_) -> th
         | r -> TRANS th (NUM_REL_CONV r))
    | _ -> failwith "CE_WORD_ICMP_CONV";;

(* the equality of two numerals by their bits, low bits first *)
let CE_NUM_EQ_CONV =
  let p = `p:num` and q = `q:num` in
  let pr tac t = SPEC_ALL (prove (t, tac)) in
  let bits = REWRITE_TAC[NUMERAL; BIT0; BIT1] THEN ARITH_TAC
  and parity = REWRITE_TAC[NUMERAL; BIT0; BIT1; EQ_CLAUSES] THEN
    REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o AP_TERM `EVEN`) THEN
    REWRITE_TAC[EVEN; EVEN_ADD] in
  let b00 = pr bits `!p q. (NUMERAL (BIT0 p) = NUMERAL (BIT0 q)) <=> (NUMERAL p = NUMERAL q)`
  and b11 = pr bits `!p q. (NUMERAL (BIT1 p) = NUMERAL (BIT1 q)) <=> (NUMERAL p = NUMERAL q)`
  and b01 = pr parity `!p q. (NUMERAL (BIT0 p) = NUMERAL (BIT1 q)) <=> F`
  and b10 = pr parity `!p q. (NUMERAL (BIT1 p) = NUMERAL (BIT0 q)) <=> F`
  and z1 = pr (REWRITE_TAC[BIT1_THM; ARITH_RULE `!n. ~(0 = SUC n)`])
             `!q. (NUMERAL _0 = NUMERAL (BIT1 q)) <=> F`
  and o1 = pr (REWRITE_TAC[BIT1_THM; NOT_SUC]) `!p. (NUMERAL (BIT1 p) = NUMERAL _0) <=> F`
  and z0 = pr (REWRITE_TAC[BIT0_THM] THEN MESON_TAC[ADD_EQ_0])
             `!q. (NUMERAL _0 = NUMERAL (BIT0 q)) <=> (NUMERAL _0 = NUMERAL q)`
  and o0 = pr (REWRITE_TAC[BIT0_THM; ADD_EQ_0])
             `!p. (NUMERAL (BIT0 p) = NUMERAL _0) <=> (NUMERAL p = NUMERAL _0)`
  and refl = SPEC_ALL (prove (`!p:num. (p = p) <=> T`, REWRITE_TAC[])) in
  (* a and b the bodies of two different canonical numerals *)
  let rec go a b =
    match a, b with
      Comb(Const("BIT0",_),a'), Comb(Const("BIT0",_),b') ->
        TRANS (INST [a',p; b',q] b00) (go a' b')
    | Comb(Const("BIT1",_),a'), Comb(Const("BIT1",_),b') ->
        TRANS (INST [a',p; b',q] b11) (go a' b')
    | Comb(Const("BIT0",_),a'), Comb(Const("BIT1",_),b') -> INST [a',p; b',q] b01
    | Comb(Const("BIT1",_),a'), Comb(Const("BIT0",_),b') -> INST [a',p; b',q] b10
    | Const("_0",_), Comb(Const("BIT1",_),b') -> INST [b',q] z1
    | Comb(Const("BIT1",_),a'), Const("_0",_) -> INST [a',p] o1
    | Const("_0",_), Comb(Const("BIT0",_),b') -> TRANS (INST [b',q] z0) (go a b')
    | Comb(Const("BIT0",_),a'), Const("_0",_) -> TRANS (INST [a',p] o0) (go a' b)
    | _ -> failwith "CE_NUM_EQ_CONV" in
  fun tm ->
    match tm with
      Comb(Comb(Const("=",_),(Comb(Const("NUMERAL",_),a) as l)),
           Comb(Const("NUMERAL",_),b)) ->
        if compare a b = 0 then INST [l,p] refl else go a b
    | _ -> failwith "CE_NUM_EQ_CONV";;

(* k = 0 and 0 = k for a numeral k = BIT0^t (BIT1 p): an instance of a     *)
(* theorem per t, made by CE_NUM_EQ_CONV on the pattern                      *)
let CE_NUM_EQ0_CONV =
  let pv = `p:num` and b0 = `BIT0` and b1 = `BIT1` and nm = `NUMERAL` and z = `0` in
  let rec bits t x = if t = 0 then x else mk_comb (b0, bits (t-1) x) in
  let lt = Array.make 128 None and rt = Array.make 128 None in
  let get arr t left =
    match arr.(t) with Some th -> th | None ->
      let k = mk_comb (nm, bits t (mk_comb (b1, pv))) in
      let th = CE_NUM_EQ_CONV (if left then mk_eq (k,z) else mk_eq (z,k)) in
      arr.(t) <- Some th; th in
  let rec count k t =
    match k with
      Comb(Const("BIT0",_),k') -> count k' (t+1)
    | Comb(Const("BIT1",_),p) -> t, p
    | _ -> failwith "CE_NUM_EQ0_CONV" in
  fun tm ->
    match tm with
      Comb(Comb(Const("=",_),Comb(Const("NUMERAL",_),a)),Comb(Const("NUMERAL",_),b)) ->
        let arr,k,left = match a, b with
            _, Const("_0",_) -> lt, a, true
          | Const("_0",_), _ -> rt, b, false
          | _ -> failwith "CE_NUM_EQ0_CONV" in
        let t,p = count k 0 in
        if t >= 128 then failwith "CE_NUM_EQ0_CONV" else INST [p,pv] (get arr t left)
    | _ -> failwith "CE_NUM_EQ0_CONV";;

(* equality: of numerals by p = p <=> T, CE_NUM_EQ0_CONV for k = 0 and      *)
(* 0 = k (the tests of the sptree functions' other clauses), NUM_EQ_CONV   *)
(* otherwise; of words by WORD_EQ_CONV (both memoised); of other values by *)
(* ml_parseLib's                                                            *)
let CE_EQ_CONV =
  let refl = SPEC_ALL (prove (`!p:num. (p = p) <=> T`, REWRITE_TAC[]))
  and pv = `p:num` in
  fun tm ->
    match tm with
      Comb(Comb(Const("=",Tyapp("fun",[Tyapp("num",[]);_])),
                (Comb(Const("NUMERAL",_),a) as l)),Comb(Const("NUMERAL",_),b)) ->
        if compare a b = 0 then INST [l,pv] refl else
        (match a, b with
           _, Const("_0",_) | Const("_0",_), _ ->
             (try CE_NUM_EQ0_CONV tm with Failure _ -> ce_num_eq_memo tm)
         | _ -> ce_num_eq_memo tm)
    | Comb(Comb(Const("=",_),l),_) when ce_is_word_ty (type_of l) -> ce_word_eq_memo tm
    | _ -> MLP_EQ_CONV tm;;

(* ------------------------------------------------------------------------- *)
(* Memoized constants: an application c v1 .. vn to values, evaluated once  *)
(* (by the compset itself, with c's memo switched off meanwhile) and its     *)
(* theorem reused: the encoder (ag32_enc: lab_to_target encodes the same     *)
(* instructions again and again, each with word_subword, word_join, ..),     *)
(* byte_to_string (export, 100k bytes of 256 values) and lrnext.             *)
(* ------------------------------------------------------------------------- *)

let ce_memo_consts = ref ["ag32_enc",1; "byte_to_string",1; "lrnext",1];;

(* one table per constant, kept from one compset to the next (batch mode) *)
let ce_memo_tbls = (Hashtbl.create 8 : (string, thm Ce_tbl.t * bool ref) Hashtbl.t);;

let ce_memo_conv (csr:Mlp_compute.compset option ref) name =
  let tbl,busy =
    try Hashtbl.find ce_memo_tbls name with Not_found ->
      let r = Ce_tbl.create 4096, ref false in Hashtbl.add ce_memo_tbls name r; r in
  fun tm ->
    if !busy then failwith "ce_memo_conv" else
    try Ce_tbl.find tbl tm with Not_found ->
      match !csr with
        None -> failwith "ce_memo_conv"
      | Some cs ->
          busy := true;
          let th = try mlp_eval cs tm with e -> (busy := false; raise e) in
          busy := false;
          Ce_tbl.add tbl tm th; th;;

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

(* the word conversions, memoised: one memo per constant, kept from one     *)
(* compset to the next                                                      *)
let ce_word_convs = Hashtbl.create 64;;

let ce_word_conv n (cv:conv) =
  try Hashtbl.find ce_word_convs n with Not_found ->
    let c = match n with
        "word_join" -> CE_WORD_JOIN_CONV ORELSEC cv
      | "word_subword" -> CE_WORD_SUBWORD_CONV ORELSEC cv
      | "word_zx" -> CE_WORD_ZX_CONV ORELSEC cv
      | "val" -> CE_WORD_VAL_CONV ORELSEC cv
      | "word_ile" | "word_ilt" -> CE_WORD_ICMP_CONV ORELSEC cv
      | _ -> cv in
    let m = ce_conv_memo c in
    Hashtbl.add ce_word_convs n m; m;;

(* the memos of the other numeral conversions, kept likewise *)
let ce_num_convs = Hashtbl.create 16;;

let ce_num_conv n (cv:conv) =
  try Hashtbl.find ce_num_convs n with Not_found ->
    let m = ce_conv_memo cv in Hashtbl.add ce_num_convs n m; m;;

let ce_new_compset (ths:thm list) =
  let ths = map (fun th -> try ce_split_thm th with Failure _ -> th) ths in
  let ths = if !ce_lifting then flat (map ce_lift_thm ths) else ths in
  let cs = Mlp_compute.new_compset mlp_bool_rules in
  Mlp_compute.set_skip cs `COND: bool -> A -> A -> A` (Some 1);
  (* EQ: the conversion of = first, then the rules of = (REFL_CLAUSE, which  *)
  (* fails on every equation of two different values, and EQ_CLAUSES)       *)
  Mlp_compute.scrub_const cs `(=):A->A->bool`;
  Mlp_compute.add_conv (`(=):A->A->bool`,2,CE_EQ_CONV) cs;
  Mlp_compute.add_thms
    (filter (fun th -> mlp_head_name (lhs (snd (strip_forall
       (concl (hd (CONJUNCTS th)))))) = "=") mlp_bool_rules @ [REFL_CLAUSE]) cs;
  List.iter (fun (pat,cv) ->
      let c,args = strip_comb pat in
      let cv = match fst (dest_const c) with
          "DIV" -> CE_DIV_CONV | "EVEN" -> CE_EVEN_CONV | "-" -> CE_SUB_CONV
        | "MOD" | "MAX" | "+" | "*" | "SUC" as n -> ce_num_conv n cv
        | _ -> cv in
      Mlp_compute.add_conv (c,length args,cv) cs)
    (num_red_conv_list @ int_red_conv_list);
  Mlp_compute.add_conv (`ORD`,1,MLP_ORD_CONV) cs;
  Mlp_compute.add_conv (`CHR`,1,MLP_CHR_CONV) cs;
  List.iter (fun (pat,cv) ->
      let c,args = strip_comb pat in
      match fst (dest_const c) with
        "=" -> ()
      | "word" -> Mlp_compute.add_conv (c,length args,CE_WORD_WORD_CONV) cs
      | n -> Mlp_compute.add_conv (c,length args,ce_word_conv n cv) cs)
    word_red_conv_list;
  Mlp_compute.add_conv (`dimindex:(A->bool)->num`,1,DIMINDEX_CONV) cs;
  Mlp_compute.add_thms [NUM_OF_INT_OF_NUM] cs;
  (* before the equations, which they would follow (add_in_db) *)
  let csr = ref None in
  List.iter (fun (n,k) ->
      try Mlp_compute.add_conv (mk_const(n,[]),k,ce_memo_conv csr n) cs
      with Failure _ -> ()) !ce_memo_consts;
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
  csr := Some cs;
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
(* export's split16 (the lines of 16 bytes of the output) on a list of 16   *)
(* or more elements and on each of the 15 shorter lengths, by one equation  *)
(* (TAKE 16 and DROP 16 take 16 steps each otherwise)                       *)
(* ------------------------------------------------------------------------- *)

let ce_split16_eqs =
  let xs n = List.init n (fun i -> "(x" ^ string_of_int (i+1) ^ ":A)") in
  let lst n = "[" ^ String.concat ";" (xs n) ^ "]" in
  let cons n tl = List.fold_right (fun x acc -> "CONS " ^ x ^ " (" ^ acc ^ ")") (xs n) tl in
  let unfold =
    GEN_REWRITE_TAC LAND_CONV [split16_def] THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
    REPEAT (CHANGED_TAC (REWRITE_TAC[TAKE_DEF; DROP_DEF; TAKE_0; DROP_0] THEN
                         CONV_TAC NUM_REDUCE_CONV)) in
  let long = prove (parse_term
    ("split16 (f:A list->B app_list) (" ^ cons 16 "rest:A list" ^
     ") = SmartAppend (f " ^ lst 16 ^ ") (split16 f rest)"), unfold) in
  let short n = prove (parse_term
    ("split16 (f:A list->B app_list) " ^ lst n ^ " = SmartAppend (f " ^ lst n ^ ") Nil"),
    unfold THEN GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [split16_def] THEN
    REWRITE_TAC[]) in
  long :: List.init 15 (fun i -> short (i + 1)) @ [CONJUNCT1 split16_def];;

ce_overrides := !ce_overrides @ ["split16", ce_split16_eqs];;

(* ------------------------------------------------------------------------- *)
(* mlstring_concat (append l), the output text, of the app_list l of        *)
(* mlstrings in one pass: ce_cat appends the strings of l, from the right,  *)
(* in place of append's APPEND of the lists of mlstrings, then MAP and FLAT *)
(* (3 steps per string of the output)                                       *)
(* ------------------------------------------------------------------------- *)

let ce_catl_def = cake_def
  `(ce_catl [] (acc:string) = acc) /\
   (ce_catl (CONS (implode s) t) acc = APPEND s (ce_catl t acc))`;;

let ce_cat_def = cake_def
  `(ce_cat (Nil:mlstring app_list) (acc:string) = acc) /\
   (ce_cat (misc_List xs) acc = ce_catl xs acc) /\
   (ce_cat (misc_Append l1 l2) acc = ce_cat l1 (ce_cat l2 acc))`;;

(* the function of mlstring_concat_def: \s. case s of implode x => x *)
let ce_cat_unimp =
  let r = rhs (snd (strip_forall (concl mlstring_concat_def))) in
  rand (rator (rand (rand r)));;

let ce_catl_thm = prove
 (vsubst [ce_cat_unimp, `f:mlstring->string`]
   `!xs acc. ce_catl xs acc = APPEND (FLAT (MAP f xs)) acc`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[ce_catl_def; MAP; FLAT; APPEND];
    CASES_ON `h:mlstring` THEN
    ASM_REWRITE_TAC[ce_catl_def; MAP; FLAT; BETA_THM; mlstring_case_def;
                    GSYM APPEND_ASSOC]]);;

let ce_cat_thm = prove
 (`!l. mlstring_concat (append l) = implode (ce_cat l [])`,
  SUBGOAL_THEN
    (vsubst [ce_cat_unimp, `f:mlstring->string`]
      `!l acc. ce_cat l acc = APPEND (FLAT (MAP f (append l))) acc`)
    (fun th -> REWRITE_TAC[mlstring_concat_def; th; APPEND_NIL]) THEN
  MATCH_MP_TAC app_list_INDUCT THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[ce_cat_def; append_thm; ce_catl_thm; MAP; FLAT; APPEND;
                  MAP_APPEND; FLAT_APPEND; GSYM APPEND_ASSOC]);;

(* lightcake_main_col with mlstring_concat (append out) by ce_cat *)
let ce_main_col_cat =
  let th = PURE_REWRITE_RULE[ce_cat_thm] lightcake_main_col_def in
  if concl th = concl lightcake_main_col_def then failwith "ce_main_col_cat" else th;;

ce_overrides := !ce_overrides @ ["lightcake_main_col", [ce_main_col_cat]];;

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
  (* get_stack_only (the forced stack variables of to_livesets_0's data) *)
  (* is read only where an oracle colouring fails the check (the          *)
  (* allocator of the logic then runs): its applications are left         *)
  (* unevaluated, and evaluated at the end if one of them is still there  *)
  let is_gso h = match h with Const("get_stack_only",_) -> true | _ -> false in
  let has_gso th = mem "get_stack_only" (ce_consts_of (rhs (concl th))) in
  let rest th = if has_gso th then TRANS th (mlp_eval cs (rhs (concl th))) else th in
  let run () =
    let th1 = mlp_eval ~stop:(fun h -> ce_is_from_livesets h || is_gso h) cs tm in
    !ce_progress "livesets";
    match ce_find_path ce_is_from_livesets_app (rhs (concl th1)) with
      None ->
        let nil = mk_list([], `:(num spt)option`) in
        if vfree_in colv (rhs (concl th1)) then mlp_eval cs (mk nil)
        else rest (INST [nil, colv] th1)
    | Some path ->
        let fl = follow_path path (rhs (concl th1)) in
        let orc = co_oracle (rand fl) in
        !ce_progress "colourings";
        let th2 = INST [orc, colv] th1 in
        let fl2 = follow_path path (rhs (concl th2)) in
        let th3 = mlp_eval ~stop:is_gso cs fl2 in
        !ce_progress "from_livesets";
        let th4 = CONV_RULE (RAND_CONV (PATH_CONV path (K th3))) th2 in
        let th5 = TRANS th4 (mlp_eval ~stop:is_gso cs (rhs (concl th4))) in
        !ce_progress "output";
        rest th5 in
  let th = try run () with e -> (mlp_time_limit := old; raise e) in
  mlp_time_limit := old;
  finish th;;
