(* Load the whole port and check it: loadt "check.ml";; prints CHECK_OK if every *)
(* file of make.ml loaded, HOL Light's three axioms are the only axioms and the  *)
(* headline theorems are the statements of compile_correct_statement.ml      *)
(* (and of the statement files of the ag32 target, Pancake, Candle and the    *)
(* example programs).                                                         *)

loadt "make.ml";;

let check_files = ["vocab.ml"; "rich_list.ml"; "list.ml"; "basic.ml"; "finite_map.ml"; "alist.ml"; "sptree.ml"; "words4.ml"; "ternaryComparisons.ml"; "toto.ml"; "comparison.ml"; "binary_ieee.ml"; "machine_ieee.ml"; "string4.ml"; "numposrep.ml"; "ASCIInumbers.ml"; "bitstring.ml"; "llist.ml"; "lprefix_lub.ml"; "path.ml"; "set_sep.ml"; "sorting.ml"; "mergesort.ml"; "bag.ml"; "misc_p1.ml"; "misc_p2.ml"; "namespace.ml"; "namespaceProps.ml"; "pattern_common.ml"; "location.ml"; "grammar.ml"; "NTproperties.ml"; "peg.ml"; "pegexec.ml"; "gcd.ml"; "regexp_compiler.ml"; "tailrec.ml"; "spt_closure.ml"; "int_bitwise.ml"; "state_transformer.ml"; "misc_p3.ml"; "misc.ml"; "backend_common.ml"; "gc_shared.ml"; "balanced_map.ml"; "simpleSexp.ml"; "simpleSexpPEG.ml"; "simpleSexpParse.ml"; "db_vars.ml"; "backendProps.ml"; "mloption.ml"; "mllist.ml"; "mlstring.ml"; "parmove.ml"; "copying_gc.ml"; "term.ml"; "subst.ml"; "walk.ml"; "walkstar.ml"; "collapse.ml"; "unifDef.ml"; "unifProps.ml"; "transfer.ml"; "fmsp.ml"; "cps.ml"; "rmfmap.ml"; "tcallUnif.ml"; "ffi.ml"; "mlvector.ml"; "mlint.ml"; "mlsexp.ml"; "tokens.ml"; "multiword.ml"; "mc_multiword.ml"; "lexer_fun.ml"; "tokenUtils.ml"; "gen_gc.ml"; "gen_gc_partial.ml"; "gram.ml"; "gramProps.ml"; "sem1aux_tfl.ml"; "ast.ml"; "fpSem.ml"; "semanticPrimitives.ml"; "lexer_impl.ml"; "export.ml"; "jsonLang.ml"; "export_ag32.ml"; "export_x64.ml"; "export_arm7.ml"; "export_arm8.ml"; "export_riscv.ml"; "export_mips.ml"; "asm.ml"; "asmSem.ml"; "asmProps.ml"; "typeSystem.ml"; "cmlPEG.ml"; "cmlNTProps.ml"; "evaluate.ml"; "closLang.ml"; "flatLang.ml"; "pattern_semantics.ml"; "stackLang.ml"; "labLang.ml"; "typeSoundInvariants.ml"; "ml_monadBase.ml"; "reg_alloc.ml"; "linear_scan.ml"; "wordLang.ml"; "bvl.ml"; "semanticPrimitivesProps.ml"; "bvl_jump.ml"; "word_cse.ml"; "pegSound.ml"; "bvl_const.ml"; "word_simp.ml"; "stack_remove.ml"; "stack_names.ml"; "bvi.ml"; "dataLang.ml"; "lab_filter.ml"; "primTypes.ml"; "primTypes_sem.ml"; "word_inst.ml"; "word_copy.ml"; "fromSexp_p1.ml"; "fromSexp.ml"; "fromSexp_alt.ml"; "closSem.ml"; "word_bignum.ml"; "infer_t.ml"; "unify.ml"; "bvi_let.ml"; "bvl_handle.ml"; "flatSem.ml"; "clos_mti.ml"; "il1aux_mutual.ml"; "clos_call.ml"; "clos_ticks.ml"; "clos_letop.ml"; "clos_fvs.ml"; "clos_op.ml"; "clos_known.ml"; "clos_number.ml"; "clos_annotate.ml"; "clos_to_bvl.ml"; "word_unreach.ml"; "cmlPtreeConversion.ml"; "lab_to_target.ml"; "bvi_inline.ml"; "flat_elim.ml"; "bvl_inline.ml"; "typeSysProps.ml"; "word_remove.ml"; "bvi_tailrec.ml"; "wordConvs.ml"; "stack_rawcall.ml"; "data_simp.ml"; "word_elim.ml"; "bvlSem.ml"; "bvi_tmc.ml"; "data_live.ml"; "wordSem.ml"; "weakening.ml"; "word_alloc.ml"; "targetSem.ml"; "word_depth.ml"; "data_space.ml"; "evaluateProps.ml"; "reg_allocProof.ml"; "bvi_to_data.ml"; "clos_interp.ml"; "bvl_to_bvi.ml"; "infer.ml"; "bviSem.ml"; "primSemEnv.ml"; "flat_to_clos.ml"; "labSem.ml"; "flatProps.ml"; "pattern_exh.ml"; "pattern_comp.ml"; "flat_pattern.ml"; "stackSem.ml"; "word_to_word.ml"; "pegComplete.ml"; "semantics.ml"; "flat_elimProof.ml"; "source_let.ml"; "source_to_flat.ml"; "cmlParse.ml"; "displayLang.ml"; "source_to_source.ml"; "data_to_word.ml"; "data_to_word_call_tree.ml"; "data_to_word_part2.ml"; "gc_combined.ml"; "closProps.ml"; "presLang.ml"; "inferProps.ml"; "stack_alloc.ml"; "wordProps.ml"; "word_bignumProof.ml"; "clos_constantProof.ml"; "typeSound.ml"; "clos_knownProps.ml"; "word_to_stack.ml"; "flat_patternProof.ml"; "dataSem.ml"; "semanticsProps.ml"; "stackProps.ml"; "bvlProps.ml"; "word_simpProof.ml"; "clos_fvsProof.ml"; "stack_to_lab.ml"; "stack_namesProof.ml"; "data_to_word_memoryProof_p1.ml"; "clos_callProof.ml"; "clos_numberProof.ml"; "bviProps.ml"; "linear_scanProof.ml"; "word_gcFunctions.ml"; "backend.ml"; "data_to_word_memoryProof_p2.ml"; "bvl_jumpProof.ml"; "stack_rawcallProof.ml"; "bvl_constProof.ml"; "clos_mtiProof.ml"; "dataProps.ml"; "bvl_handleProof.ml"; "backend_passes.ml"; "source_evalProof.ml"; "word_allocProof_p1.ml"; "bvi_letProof.ml"; "clos_annotateProof.ml"; "data_to_word_memoryProof_p3.ml"; "data_to_word_memoryProof_p4.ml"; "lab_filterProof.ml"; "source_letProof.ml"; "source_to_sourceProof.ml"; "data_to_word_memoryProof_p5.ml"; "data_to_word_memoryProof_p6.ml"; "word_allocProof_p2.ml"; "clos_ticksProof.ml"; "bvl_inlineProof.ml"; "word_depthProof.ml"; "clos_letopProof.ml"; "data_to_word_memoryProof_p7.ml"; "targetProps.ml"; "labProps.ml"; "word_allocProof.ml"; "bvi_inlineProof.ml"; "libext.ml"; "balanced_map_part2.ml"; "mlmap.ml"; "panLang.ml"; "panLexer.ml"; "panPEG.ml"; "panPtreeConversion.ml"; "errorMonad.ml"; "errorLogMonad.ml"; "panStatic_err.ml"; "panStatic.ml"; "pan_simp.ml"; "pan_structs.ml"; "pan_globals.ml"; "pan_common.ml"; "crepLang.ml"; "crep_inline.ml"; "pan_to_crep.ml"; "loopLang.ml"; "loop_call.ml"; "loop_live.ml"; "crep_arith.ml"; "crep_to_loop.ml"; "loop_to_word.ml"; "pan_to_word.ml"; "pan_to_target.ml"; "pan_passes.ml"; "compiler.ml"; "compiler_pancake.ml"; "word_to_stackProof_p1.ml"; "clos_opProof.ml"; "data_to_word_memoryProof.ml"; "x64_config.ml"; "word_to_stackProof_p2.ml"; "lab_to_targetProof_p1.ml"; "word_removeProof.ml"; "clos_interpProof.ml"; "word_to_stackProof_p3.ml"; "lab_to_targetProof_p2.ml"; "envRel.ml"; "arm8_config.ml"; "lab_to_targetProof_p3.ml"; "stack_removeProof.ml"; "lab_to_targetProof_p4.ml"; "word_unreachProof.ml"; "lab_to_targetProof.ml"; "type_dCanon.ml"; "data_to_word_gcProof_p1.ml"; "data_to_word_gcProof_p2.ml"; "word_instProof.ml"; "arm7_config.ml"; "word_to_stackProof_p4.ml"; "infer_eSound.ml"; "word_cseProof.ml"; "data_simpProof.ml"; "data_to_word_gcProof_p3.ml"; "data_to_word_gcProof.ml"; "data_to_word_bignumProof.ml"; "data_to_word_assignProof_p1.ml"; "data_to_word_assignProof_p2.ml"; "data_to_word_assignProof_p3.ml"; "data_to_word_assignProof_p4.ml"; "data_to_word_assignProof_p5.ml"; "data_to_word_assignProof_p6.ml"; "data_to_word_assignProof.ml"; "mips_config.ml"; "wordConvsProof.ml"; "source_to_flatProof_p1.ml"; "infer_eComplete.ml"; "word_to_stackProof.ml"; "bvi_tailrecProof.ml"; "type_eDeterm.ml"; "data_liveProof.ml"; "data_spaceProof.ml"; "inferSound.ml"; "word_copyProof.ml"; "riscv_config.ml"; "inferComplete.ml"; "source_to_flatProof_p2.ml"; "word_elimProof.ml"; "source_to_flatProof.ml"; "bvi_tmcProof.ml"; "ag32_config.ml"; "bvl_to_bviProof_p1.ml"; "bvl_to_bviProof_p2.ml"; "clos_knownProof.ml"; "word_to_wordProof.ml"; "stack_to_labProof_p1.ml"; "bvl_to_bviProof.ml"; "bvi_to_dataProof.ml"; "flat_to_closProof.ml"; "stack_allocProof_p1.ml"; "stack_allocProof_p2.ml"; "stack_allocProof.ml"; "clos_to_bvlProof_p1.ml"; "clos_to_bvlProof_p2.ml"; "clos_to_bvlProof_p3.ml"; "clos_to_bvlProof.ml"; "data_to_wordProof.ml"; "stack_to_labProof_p2.ml"; "stack_to_labProof.ml"; "backendProof_p1.ml"; "backendProof_p2.ml"; "backendProof.ml"; "compile_correct_statement.ml"; "compilerProof.ml"; "ag32.ml"; "ag32_target.ml"; "ag32_targetProof.ml"; "ag32_compile_correct_statement.ml"; "ag32_configProof.ml"; "holSyntaxLib.ml"; "setSpec.ml"; "setModel.ml"; "llist_part2.ml"; "panSem.ml"; "pan_commonProps.ml"; "loopSem.ml"; "itreeTau.ml"; "holSyntax.ml"; "holSyntaxExtra_p1.ml"; "holSyntaxExtra_p2.ml"; "holSyntaxExtra_p3.ml"; "holSyntaxExtra_p4.ml"; "holSyntaxExtra_p5.ml"; "holSyntaxExtra_p6.ml"; "holSyntaxExtra_p7.ml"; "holSyntaxExtra_p8.ml"; "holSyntaxExtra.ml"; "loopProps.ml"; "pan_itreeSem.ml"; "holBoolSyntax.ml"; "loop_to_wordProof.ml"; "pan_itreeProps.ml"; "holAxiomsSyntax.ml"; "loop_callProof.ml"; "holSemantics.ml"; "holSemanticsExtra.ml"; "crepSem.ml"; "holBool.ml"; "holConservative.ml"; "littleTheoriesSyntax.ml"; "holSoundness.ml"; "panProps.ml"; "holExtension.ml"; "holAxioms.ml"; "holConsistency.ml"; "loop_liveProof.ml"; "holLightConsistency.ml"; "pan_simpProof.ml"; "pan_globalsProof.ml"; "candle_logic_statement.ml"; "littleTheoriesSyntaxOldSystem_p1.ml"; "littleTheoriesSyntaxOldSystem_p2.ml"; "littleTheoriesSyntaxOldSystem_p3.ml"; "littleTheoriesSyntaxOldSystem_p4.ml"; "littleTheoriesSyntaxOldSystem_p5.ml"; "littleTheoriesSyntaxOldSystem_p6.ml"; "littleTheoriesSyntaxOldSystem_p7.ml"; "littleTheoriesSyntaxOldSystem.ml"; "littleTheoriesSyntaxNewSystem.ml"; "pan_structsProof.ml"; "crepProps.ml"; "crep_arithProof.ml"; "crep_inlineProof.ml"; "crep_to_loopProof.ml"; "pan_itreeEquivProof.ml"; "pan_to_crepProof.ml"; "pan_to_wordProof.ml"; "pan_to_target_statement.ml"; "pan_to_targetProof.ml"; "Marshalling.ml"; "mlprettyprinter.ml"; "mlset.ml"; "typeDecToPP.ml"; "rat.ml"; "mlrat.ml"; "alist_tree.ml"; "alist_treeLib.ml"; "compute_syntax.ml"; "compute_syntaxProof.ml"; "evaluate_dec.ml"; "ml_prog.ml"; "ml_progLib.ml"; "ml_progSyntaxOkLib.ml"; "ast_extras.ml"; "ml_parseLib_core.ml"; "ml_parseLib.ml"; "ml_translator.ml"; "holKernel.ml"; "perms.ml"; "ml_optimise.ml"; "holKernelProof.ml"; "print_thm.ml"; "runtime_check.ml"; "compute_eval.ml"; "cfFFIType.ml"; "cfHeapsBase.ml"; "cfHeaps.ml"; "cfStore.ml"; "cfLetAuto.ml"; "compute_exec.ml"; "compute_evalProof.ml"; "compute_execProof.ml"; "compute.ml"; "ml_translatorSyntax.ml"; "ml_translatorLib.ml"; "computeProof.ml"; "basisFunctionsLib.ml"; "std_prelude.ml"; "cfDiv.ml"; "RuntimeProg.ml"; "OptionProg.ml"; "ListProg.ml"; "VectorProg.ml"; "StringProg.ml"; "mlbasicsProg.ml"; "IntProg.ml"; "ml_monad_translatorBase.ml"; "ml_monadStore.ml"; "ml_monad_translator.ml"; "addPrettyPrintersLib.ml"; "PrettyPrinterProg.ml"; "RatProg.ml"; "CharProg.ml"; "Word64Prog.ml"; "Word8Prog.ml"; "Word8ArrayProg.ml"; "ArrayProg.ml"; "ml_monadBaseLib.ml"; "MapProg.ml"; "SetProg.ml"; "runtime_checkLib.ml"; "HashtableProg.ml"; "CommandLineProg.ml"; "ml_monadStoreLib.ml"; "ml_monad_translatorLib.ml"; "ml_monad_translator_interfaceLib.ml"; "DoubleProg.ml"; "MarshallingProg.ml"; "TextIOProg.ml"; "SexpProg.ml"; "basisProg.ml"; "UnsafeProg.ml"; "ml_hol_kernel_funsProg.ml"; "candle_kernelProg.ml"; "candle_kernel_vals.ml"; "candle_prover_inv.ml"; "candle_kernel_perms.ml"; "candle_kernel_funs.ml"; "candle_prover_evaluate.ml"; "candle_basis_evaluate.ml"; "candle_prover_statement.ml"; "candle_prover_semantics.ml"; "clFFI.ml"; "cfNormalise.ml"; "binary_ieee_part2.ml"; "binary_ieeeProps.ml"; "runtimeFFI.ml"; "fsFFI.ml"; "DoubleProg_part2.ml"; "cfHeapsBaseSyntax.ml"; "ConseqConv.ml"; "cfTacticsBaseLib.ml"; "cfHol4TermOrder.ml"; "evarsConseqConvLib.ml"; "cfHeapsBaseLib.ml"; "cfApp.ml"; "fsFFIProps.ml"; "cfHeapsLib.ml"; "cf_p1.ml"; "cf_p2.ml"; "cf_p3.ml"; "cf_p4.ml"; "cf.ml"; "cfTactics.ml"; "eqSolveRewriteLib.ml"; "xcf.ml"; "cfMain.ml"; "cfSyntax.ml"; "cfAppSyntax.ml"; "cfComputeLib.ml"; "xcf_lib.ml"; "cfAppLib.ml"; "cfTacticsLib.ml"; "cfDiv_part2_p1.ml"; "cfDiv_part2_p2.ml"; "cfDiv_part2.ml"; "cfDivLib.ml"; "cfMonad.ml"; "ListProg_part2.ml"; "cfLetAutoLib.ml"; "ListProof.ml"; "Word8Prog_part2.ml"; "mlbasicsProg_part2.ml"; "ArrayProof.ml"; "HashtableProof.ml"; "UnsafeProof.ml"; "Word8ArrayProof.ml"; "RuntimeProof.ml"; "CommandLineProof.ml"; "MarshallingProg_part2.ml"; "TextIOProof_p1.ml"; "basis_ffi.ml"; "basis_ffiLib.ml"; "helloProg.ml"; "hello_semantics_statement.ml"; "echoProg.ml"; "echo_semantics_statement.ml"; "echo_semantics_prog.ml"; "splitwords.ml"; "TextIOProof_p2.ml"; "TextIOProof_p3.ml"; "TextIOProof_p4.ml"; "TextIOProof_p5.ml"; "TextIOProof_p6.ml"; "SexpProg_part2.ml"; "catProg.ml"; "cat_semantics_thm_statement.ml"; "cat_semantics_prog.ml"; "basisProg_part2.ml"; "wordcountProg.ml"; "wordcount_semantics_statement.ml"; "wordcount_semantics_prog.ml"; "hello_semantics_prog.ml"];;

let check_missing = filter (fun f -> not (exists (fun (g,_) -> g = f) (!loaded_files))) check_files;;
List.iter (fun f -> print_string ("NOT LOADED " ^ f ^ "\n")) check_missing;;
Printf.printf "AXIOMS_COUNT %d\n%!" (List.length (axioms()));;
List.iter (fun th -> print_string ("AXIOM " ^ string_of_term (concl th) ^ "\n")) (axioms());;

(* The headline theorems: no hypotheses, and their conclusions are the        *)
(* statements of src/compiler/proofs/compile_correct_statement.ml.            *)
let check_headline =
  hyp compilerProof_compile_correct = [] &&
  aconv (concl compilerProof_compile_correct) compile_correct_statement &&
  hyp compile_correct_safe_for_space = [] &&
  aconv (concl compile_correct_safe_for_space) compile_correct_safe_for_space_statement;;
Printf.printf "HEADLINE %b\n%!" check_headline;;

(* The ag32 headline theorem: no hypotheses, and its conclusion is the       *)
(* statement of src/compiler/backend/ag32/proofs/                             *)
(* ag32_compile_correct_statement.ml.                                         *)
let check_headline_ag32 =
  hyp ag32_compile_correct = [] &&
  aconv (concl ag32_compile_correct) ag32_compile_correct_statement;;
Printf.printf "HEADLINE_AG32 %b\n%!" check_headline_ag32;;

(* The Pancake headline theorem: no hypotheses, and its conclusion is the   *)
(* statement of src/pancake/proofs/pan_to_target_statement.ml.               *)
let check_headline_pancake =
  hyp pan_to_target_compile_semantics = [] &&
  aconv (concl pan_to_target_compile_semantics) pan_to_target_compile_semantics_statement;;
Printf.printf "HEADLINE_PANCAKE %b\n%!" check_headline_pancake;;

(* The Candle headline theorems: no hypotheses, and their conclusions are   *)
(* the statements of src/candle/standard/semantics/candle_logic_statement.ml. *)
let check_headline_candle =
  hyp proves_sound = [] && aconv (concl proves_sound) proves_sound_statement &&
  hyp extends_consistent = [] && aconv (concl extends_consistent) extends_consistent_statement &&
  hyp hol_consistent = [] && aconv (concl hol_consistent) hol_consistent_statement &&
  hyp hol_light_consistent = [] && aconv (concl hol_light_consistent) hol_light_consistent_statement &&
  true;;
Printf.printf "HEADLINE_CANDLE %b\n%!" check_headline_candle;;

(* The Candle prover headline theorems: no hypotheses, and their           *)
(* conclusions are the statements of src/candle/prover/                   *)
(* candle_prover_statement.ml.                                              *)
let check_headline_candle_prover =
  hyp semantics_thm = [] &&
  aconv (concl semantics_thm) candle_prover_semantics_statement &&
  hyp semantics_thm_strong = [] &&
  aconv (concl semantics_thm_strong) candle_prover_semantics_strong_statement;;
Printf.printf "HEADLINE_CANDLE_PROVER %b\n%!" check_headline_candle_prover;;

(* The Hello World headline theorems: no hypotheses, and their conclusions    *)
(* are the statements of src/examples/hello_semantics_statement.ml and        *)
(* src/examples/hello_semantics_prog.ml.                                      *)
let check_headline_hello =
  hyp hello_semantics = [] &&
  aconv (concl hello_semantics) hello_semantics_statement &&
  hyp hello_semantics_prog = [] &&
  aconv (concl hello_semantics_prog) hello_semantics_prog_statement;;
Printf.printf "HEADLINE_HELLO %b\n%!" check_headline_hello;;

(* The echo headline theorems: no hypotheses, and their conclusions are the   *)
(* statements of src/examples/echo_semantics_statement.ml and                 *)
(* src/examples/echo_semantics_prog.ml.                                       *)
let check_headline_echo =
  hyp echo_semantics = [] &&
  aconv (concl echo_semantics) echo_semantics_statement &&
  hyp echo_semantics_prog = [] &&
  aconv (concl echo_semantics_prog) echo_semantics_prog_statement;;
Printf.printf "HEADLINE_ECHO %b\n%!" check_headline_echo;;

(* The cat headline theorems: no hypotheses, and their conclusions are the    *)
(* statements of src/examples/cat_semantics_thm_statement.ml and              *)
(* src/examples/cat_semantics_prog.ml.                                        *)
let check_headline_cat =
  hyp cat_semantics_thm = [] &&
  aconv (concl cat_semantics_thm) cat_semantics_thm_statement &&
  hyp cat_semantics_prog = [] &&
  aconv (concl cat_semantics_prog) cat_semantics_prog_statement;;
Printf.printf "HEADLINE_CAT %b\n%!" check_headline_cat;;

(* The wordcount headline theorems: no hypotheses, and their conclusions are  *)
(* the statements of src/examples/wordcount_semantics_statement.ml and        *)
(* src/examples/wordcount_semantics_prog.ml.                                  *)
let check_headline_wordcount =
  hyp wordcount_semantics = [] &&
  aconv (concl wordcount_semantics) wordcount_semantics_statement &&
  hyp wordcount_semantics_prog = [] &&
  aconv (concl wordcount_semantics_prog) wordcount_semantics_prog_statement;;
Printf.printf "HEADLINE_WORDCOUNT %b\n%!" check_headline_wordcount;;

print_string (if check_missing = [] && List.length (axioms()) = 3 && check_headline && check_headline_ag32 && check_headline_pancake && check_headline_candle && check_headline_candle_prover
                 && check_headline_hello && check_headline_echo && check_headline_cat && check_headline_wordcount
              then "CHECK_OK\n" else "CHECK_FAILED\n");;
