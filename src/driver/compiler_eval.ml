(* ========================================================================= *)
(* compiler_eval: evaluation of the CakeML compiler's functions inside the   *)
(* logic, for the lightcake executable (src/driver/lightcake.ml).  Not a    *)
(* port of a HOL4 file: HOL4 runs the compiler with EVAL (or cv_compute);    *)
(* here it runs with the dependency-closure compsets of                     *)
(* translator/ml_parseLib.ml (mlp_closure), which the parser of the basis    *)
(* scripts uses, with two additions:                                         *)
(* - HOL Light's conversions for the word operations (word_red_conv_list of *)
(*   Library/words.ml), DIMINDEX_CONV and num_of_int (&n) = n, in place of   *)
(*   the definitions of these constants, whose right sides are not values    *)
(*   (val w is a sum over the bits of w, word_and v w a word_of_bits ..);    *)
(* - executable equations for constants whose definitions are not          *)
(*   (ce_overrides): op_requires_names (bvi_to_data's op_requires_names_eqn, *)
(*   by cases), the HOL4 bit-field operations word_bits, word_slice and      *)
(*   word_slice_alt (as word_subword), and v2w (bitstring's n2w_v2n).        *)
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
(* The compset.                                                              *)
(* ------------------------------------------------------------------------- *)

let ce_inference_consts = ["unifDef_unify"; "walkstar"; "o_f"];;

let ce_overrides = ref
  (map (fun n -> n,[]) ce_inference_consts @
  ["op_requires_names", [op_requires_names_eqn];
   "word_bits", [ce_word_bits_subword];
   "word_slice", [ce_word_slice_subword];
   "word_slice_alt", [ce_word_slice_alt_subword];
   "v2w", [GSYM n2w_v2n]]);;

let ce_is_word_ty ty = try fst (dest_type ty) = "word" with Failure _ -> false;;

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

let ce_new_compset (ths:thm list) =
  let cs = Mlp_compute.new_compset mlp_bool_rules in
  Mlp_compute.set_skip cs `COND: bool -> A -> A -> A` (Some 1);
  Mlp_compute.add_conv (`(=):A->A->bool`,2,CE_EQ_CONV) cs;
  List.iter (fun (pat,cv) ->
      let c,args = strip_comb pat in Mlp_compute.add_conv (c,length args,cv) cs)
    (num_red_conv_list @ int_red_conv_list);
  Mlp_compute.add_conv (`ORD`,1,MLP_ORD_CONV) cs;
  Mlp_compute.add_conv (`CHR`,1,MLP_CHR_CONV) cs;
  List.iter (fun (pat,cv) ->
      let c,args = strip_comb pat in
      if fst (dest_const c) <> "=" then Mlp_compute.add_conv (c,length args,cv) cs)
    word_red_conv_list;
  Mlp_compute.add_conv (`dimindex:(A->bool)->num`,1,DIMINDEX_CONV) cs;
  Mlp_compute.add_thms [NUM_OF_INT_OF_NUM] cs;
  Mlp_compute.add_thms ths cs;
  List.iter (fun n -> Mlp_compute.add_conv (mk_const(n,[]),1,MLP_CHAR_PRED_CONV) cs)
    mlp_char_preds;
  Mlp_compute.add_conv (`get_token`,1,MLP_GET_TOKEN_CONV) cs;
  Mlp_compute.set_skip cs `optmax:(A->A->A)->(A)option->(A)option->(A)option` (Some 0);
  cs;;

(* the constants of a result that are neither constructors nor literals:  *)
(* empty when the evaluation reached a value                              *)
let ce_stuck (tm:term) =
  setify (filter (fun n -> not (mlp_is_constructor n || mem n mlp_literal_consts))
                 (mlp_consts_of tm));;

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
