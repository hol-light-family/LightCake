(* ========================================================================= *)
(* data_to_word_call_tree: AnyArith_call_tree of HOL4 compiler/backend/     *)
(* data_to_wordScript.sml (CakeML v3479), the call graph of the stubs from  *)
(* AnyArith (b1 = b2 = F), with the evaluation of the bignum stubs          *)
(* (generated_bignum_stubs_eq, word_bignumScript.sml) and check_stubs_length *)
(* that come before it.  On its own (prototype) so that bin/lightcake,       *)
(* whose evaluation uses none of them, does not evaluate them.               *)
(* ========================================================================= *)

needs "compiler/backend/data_to_word.ml";;
needs "compiler/backend/word_depth.ml";;

type_invention_error := true;;

(* From word_bignumScript.sml and data_to_wordScript.sml, here rather than  *)
(* in word_bignum.ml and data_to_word.ml: generated_bignum_stubs_eq and     *)
(* check_stubs_length, which only proofs use (bin/lightcake does not        *)
(* evaluate the stubs, about 4 s).                                          *)

(* HOL4: EVAL ``generated_bignum_stubs n`` |> SIMP_RULE std_ss              *)
(* [GSYM ADD_ASSOC].  The evaluation below is HOL Light's call-by-value     *)
(* Compute (HOL4's computeLib) with the definitions used by                 *)
(* generated_bignum_stubs, numeral arithmetic, and an equality test for the *)
(* ground terms of the datatypes (distinctness and injectivity, as HOL4's   *)
(* EVAL); backend_common_word_shift (:A) is not unfolded.  The result lists *)
(* the 23 stubs n, n + 22, ..., n + 1 with their code.                      *)

let WORDP3AUX_stubs_cs =
  let cs = Compute.bool_compset () in
  Compute.set_skip cs `COND: bool -> A -> A -> A` (Some 1);
  num_compute_add_convs cs;
  Compute.add_conv (`(=):A->A->bool`,2,WORDP3AUX_EQ_CONV) cs;
  Compute.add_thms
    ([generated_bignum_stubs_def; word_bignum_compile_def; has_compiled_def;
      ALOOKUP_THM; code_acc_next_def; install_def; word_bignum_compile_exp_def;
      TempIn1_def; TempIn2_def; TempOut_def; SeqTemp_def; SeqTempImm_def;
      SeqTempImmNot_def; SeqIndex_def; div_location_def; DivCode_def;
      LoadRegs_def; SaveRegs_def; list_insert_def; insert_def; MAP;
      LET_END_DEF; case_def "option"; case_def "prod"; case_def "sum";
      case_def "reg_imm"; case_def "address"] @ !WORDP3AUX_code_defs) cs;
  cs;;

let generated_bignum_stubs_eq =
  CONV_RULE (RAND_CONV (REWRITE_CONV[GSYM ADD_ASSOC] THENC NUM_REDUCE_CONV))
    (Compute.CBV_CONV WORDP3AUX_stubs_cs
       `generated_bignum_stubs n:(num#num#(A)wl_prog)list`);;

let check_stubs_length = prove
 (`!c. word_num_stubs + LENGTH (data_to_word_stubs (:A) c) = data_num_stubs`,
  REWRITE_TAC[data_to_word_stubs_def; LENGTH_APPEND; LENGTH;
              generated_bignum_stubs_eq; LENGTH_MAP] THEN
  REWRITE_TAC[word_num_stubs_def; data_num_stubs_def; stack_num_stubs_def] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* compute bignum call graph: HOL4 th_FF, th_FT, th_TF, th_TT are EVAL of  *)
(*   full_call_graph AnyArith_location                                     *)
(*     (fromAList (stubs (:'a) (data_conf with <| call_empty_ffi := b1;    *)
(*                                              has_longdiv := b2 |>)))     *)
(* for the four values of b1 and b2.  Here the evaluation is HOL Light's    *)
(* call-by-value Compute (HOL4's computeLib) with the definitions that the *)
(* call graph of the stubs reachable from AnyArith_location needs (the     *)
(* code of the other stubs stays unevaluated), numeral arithmetic, the      *)
(* record accessors of the updated configuration, and an equality test for *)
(* the ground terms of the datatypes (distinctness and injectivity, as     *)
(* HOL4's EVAL).                                                            *)

let D2WAUX_call_graph_cs =
  let cs = Compute.bool_compset () in
  Compute.set_skip cs `COND: bool -> A -> A -> A` (Some 1);
  num_compute_add_convs cs;
  Compute.add_conv (`(=):A->A->bool`,2,WORDP3AUX_EQ_CONV) cs;
  Compute.add_conv (`LET:(A->B)->A->B`,2,let_CONV) cs;
  Compute.add_thms
    ([full_call_graph_def; call_graph_def; mk_Branch_def;
      data_to_word_stubs_def; generated_bignum_stubs_eq;
      fromAList_def; insert_def; lookup_def; delete_def; mk_BN_def; mk_BS_def;
      sptree_size_def; APPEND; MAP; MEM; LENGTH; K_THM; LET_END_DEF;
      case_def "option"; case_def "prod";
      (record_info "data_to_word_config").ri_accfupds;
      AnyArith_code_def; data_to_word_Replicate_code_def; LongDiv_code_def;
      LongDiv1_code_def; data_to_word_list_Seq_def; AddNumSize_def;
      AnyHeader_def; AllocVar_def; SilentFFI_def] @ D2WAUX_location_defs) cs;
  cs;;

let D2WAUX_call_graph_th b1 b2 =
  Compute.WEAK_CBV_CONV D2WAUX_call_graph_cs
   (vsubst [b1,`b1:bool`; b2,`b2:bool`]
     `full_call_graph AnyArith_location
        (fromAList (data_to_word_stubs (:A)
           (data_to_word_config_call_empty_ffi_fupd (combin_K b1)
              (data_to_word_config_has_longdiv_fupd (combin_K b2) data_conf))))`);;

let D2WAUX_th_FF = D2WAUX_call_graph_th `F` `F`;;

let AnyArith_call_tree_def = new_definition
  (mk_eq(`AnyArith_call_tree:call_tree`, rand(concl D2WAUX_th_FF)));;

(* structure_le and AnyArith_call_tree_thm, which need the call graph for *)
(* the other three values of b1 and b2, are in data_to_word_part2.ml       *)
