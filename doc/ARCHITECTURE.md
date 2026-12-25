# LightCake: architecture

How LightCake is organised: the structure of the compiler that it ports, the other parts of
the port, the files, and how to load them. What is proved about them is in
`doc/CORRECTNESS.md`; how the HOL4 sources became HOL Light files is in
`doc/PORTING-FROM-CANDLE.md`.

## The compiler

The compiler is CakeML's, as definitions in the logic: `src/compiler/compiler.ml` defines
`compiler_compile` (HOL4's `compile`), which takes a compiler configuration, a prelude and the
program text, and returns the machine code and data, or a parse, type or assembler error. It
is a front end, which turns text into the abstract syntax of `src/semantics/ast.ml`, followed
by the backend (`backend_compile`, `src/compiler/backend/backend.ml`), which compiles the
abstract syntax through eight intermediate languages to a target machine.

**Front end.**

- Lexing: `src/semantics/lexer_fun.ml` (the lexer's specification and functions) and
  `src/compiler/parsing/lexer_impl.ml` (the lexer that the compiler runs), over the tokens of
  `src/semantics/tokens.ml`.
- Parsing: the grammar of CakeML's concrete syntax (`src/semantics/gram.ml`), a PEG for it
  (`src/compiler/parsing/cmlPEG.ml`, run by the PEG interpreter of `src/hol4/pegexec.ml`) and
  the conversion of parse trees to abstract syntax (`src/semantics/cmlPtreeConversion.ml`);
  `src/compiler/parsing/cmlParse.ml` puts them together.
- Type inference: `src/compiler/inference/infer.ml`, Hindley-Milner inference over the
  unification of `src/compiler/inference/unify.ml` (the unifier of `src/hol4/unifDef.ml`,
  `walkstar.ml`, ...), checking the program against the declarative type system of
  `src/semantics/typeSystem.ml`.

**Backend.** Each language has its definition (`fooLang.ml`) and its semantics
(`src/compiler/backend/semantics/fooSem.ml`, see `doc/CORRECTNESS.md`). The compilation from
one language to the next is `foo_to_bar.ml`, and each language has its own optimisation
passes:

| language | definition | passes within the language | to the next |
|---|---|---|---|
| source (`ast`) | `src/semantics/ast.ml` | `source_let` (`source_to_source`) | `source_to_flat` |
| flatLang: no modules, constructors as numbers | `flatLang` | `flat_elim` (dead code), `flat_pattern` (pattern-match compilation, with `pattern_matching/`) | `flat_to_clos` |
| closLang: closures, multi-argument functions | `closLang` | `clos_mti`, `clos_number`, `clos_known`, `clos_call`, `clos_annotate`, `clos_ticks`, `clos_letop`, `clos_fvs` | `clos_to_bvl` |
| BVL: first-order, closures as values | `bvl` | `bvl_const`, `bvl_handle`, `bvl_inline`, `bvl_jump` | `bvl_to_bvi` |
| BVI: exception handlers only at calls | `bvi` | `bvi_let`, `bvi_tailrec`, `bvi_tmc`, `bvi_inline` | `bvi_to_data` |
| dataLang: imperative, with local variables | `dataLang` | `data_live`, `data_simp`, `data_space` | `data_to_word` |
| wordLang: machine words, memory, garbage collector | `wordLang` | `word_simp`, `word_inst`, `word_cse`, `word_copy`, `word_elim`, `word_remove`, `word_unreach`, `word_alloc` (register allocation, `reg_alloc/`) | `word_to_stack` |
| stackLang: an explicit stack | `stackLang` | `stack_alloc` (allocation and GC), `stack_remove`, `stack_names`, `stack_rawcall` | `stack_to_lab` |
| labLang: labels, assembly instructions | `labLang` | `lab_filter` | `lab_to_target` |

`data_to_word` also adds the runtime's stub functions: the garbage collector (whose
algorithms are verified in `src/compiler/backend/gc/`) and bignum arithmetic (`word_bignum.ml`, from the verified
multiword arithmetic of `src/hol4/multiword.ml` and `mc_multiword.ml`). `lab_to_target`
assembles the instructions with the target's encoder (`asm_config`,
`src/compiler/encoders/asm/asm.ml`), resolving the labels. `backend_passes.ml` restates the
compiler pass by pass, and `presLang.ml` displays the intermediate programs. The register
allocator can take its colouring from an oracle in the compiler configuration: the compiler
checks the colouring (`oracle_colour_ok`) and uses its own allocator if it is not valid.

**Targets.** Of CakeML's targets, ag32 ("Silver") is ported: its ISA
(`src/compiler/encoders/ag32/ag32.ml`, the definition that HOL4 generates with L3), its
encoder (`ag32_target.ml`), its configuration (`src/compiler/backend/ag32/ag32_config.ml`) and
its assembly output (`export_ag32.ml`, over `src/compiler/backend/export.ml`). The
configuration files of the other targets (`arm7/`, `arm8/`, `mips/`, `riscv/`, `x64/`) are
ported without their ISAs.

**The executable.** `bin/lightcake` (`src/driver/`, `doc/EXECUTABLES.md`) is HOL Light
compiled natively with the files of the compiler loaded. It runs the compiler by evaluating
its definitions in the logic, so each compilation is a theorem that the compiler's result is
the output text, and register allocation takes its colouring from an oracle outside the logic
(`src/driver/colour_oracle.ml`), which the compiler checks as above.

## The other parts

- **Pancake** (`src/pancake/`): CakeML's low-level language, compiled through crepLang and
  loopLang (`pan_to_crep`, `crep_to_loop`, `loop_to_word`) into wordLang, where it joins the
  CakeML backend; with its parser (`src/pancake/parser/`).
- **Candle** (`src/candle/`): HOL in HOL, the syntax, semantics and set-theoretic model of
  higher-order logic (`standard/syntax/`, `standard/semantics/`, `set-theory/`), the monadic
  HOL Light kernel (`standard/monadic/holKernel.ml`), its CakeML code (`standard/ml_kernel/`)
  and the Candle prover (`prover/`).
- **The translator** (`src/translator/`): CakeML's proof-producing translator from HOL
  functions to CakeML declarations, and its monadic variant (`monadic/`), with `ml_progLib`,
  which builds CakeML programs declaration by declaration.
- **Characteristic formulae** (`src/characteristic/`): CF, a separation logic for CakeML
  programs, and its tactics.
- **The basis library** (`src/basis/`): the CakeML code of the basis library, built with the
  translator and CakeML source text, with its CF specifications and the FFI models of the
  command line, the file system and the runtime (`basis_ffi.ml`, `fsFFI.ml`, `clFFI.ml`,
  `runtimeFFI.ml`).
- **Examples** (`src/examples/`): four of CakeML's example programs.
- **The library layer** (`src/hol4/`, `src/misc/`): the HOL4 theories that CakeML uses and
  HOL Light lacks (finite maps, sptree, words, lazy lists, PEGs, ...), and CakeML's
  `miscScript`.
- **The kit** (`src/kit/`): datatypes, definitions, tactics and the rest of the HOL4-style
  tooling that the port is written with (`doc/PORTING-FROM-CANDLE.md`).

## Contents

| directory | files |
|---|---|
| `src/kit/` | the proof kit (`doc/PORTING-FROM-CANDLE.md`, How the port is written) |
| `src/hol4/` | the HOL4 library layer (65 files): `alist`, `alist_tree`, `alist_treeLib`, `ASCIInumbers`, `bag`, `balanced_map`, `balanced_map_part2`, `basic`, `binary_ieee`, `binary_ieee_part2`, `binary_ieeeProps`, `bitstring`, `collapse`, `comparison`, `ConseqConv`, `cps`, `errorLogMonad`, `errorMonad`, `finite_map`, `fmsp`, `gcd`, `grammar`, `int_bitwise`, `itreeTau`, `libext`, `list`, `llist`, `llist_part2`, `location`, `lprefix_lub`, `machine_ieee`, `mc_multiword`, `mergesort`, `multiword`, `NTproperties`, `numposrep`, `path`, `peg`, `pegexec`, `rat`, `regexp_compiler`, `rich_list`, `rmfmap`, `set_sep`, `simpleSexp`, `simpleSexpParse`, `simpleSexpPEG`, `sorting`, `spt_closure`, `sptree`, `state_transformer`, `string4`, `subst`, `tailrec`, `tcallUnif`, `term`, `ternaryComparisons`, `toto`, `transfer`, `unifDef`, `unifProps`, `vocab`, `walk`, `walkstar`, `words4` |
| `src/misc/` | `misc`, `misc_p1`, `misc_p2`, `misc_p3` |
| `src/basis/pure/` | `mlint`, `mllist`, `mlmap`, `mloption`, `mlprettyprinter`, `mlrat`, `mlset`, `mlsexp`, `mlstring`, `mlvector` |
| `src/semantics/` | `ast`, `cmlPtreeConversion`, `evaluate`, `fpSem`, `gram`, `lexer_fun`, `namespace`, `primTypes`, `primTypes_sem`, `sem1aux_tfl`, `semanticPrimitives`, `semantics`, `tokenUtils`, `tokens`, `typeSystem` |
| `src/semantics/ffi/` | `ffi` |
| `src/semantics/proofs/` | `evaluateProps`, `gramProps`, `namespaceProps`, `primSemEnv`, `semanticPrimitivesProps`, `semanticsProps`, `typeSound`, `typeSoundInvariants`, `typeSysProps`, `weakening` |
| `src/compiler/parsing/` | `cmlPEG`, `cmlParse`, `fromSexp`, `fromSexp_alt`, `fromSexp_p1`, `lexer_impl` |
| `src/compiler/parsing/proofs/` | `cmlNTProps`, `pegComplete`, `pegSound` |
| `src/compiler/inference/` | `infer`, `inferProps`, `infer_t`, `unify` |
| `src/compiler/encoders/asm/` | `asm`, `asmProps`, `asmSem` |
| `src/translator/monadic/monad_base/` | `ml_monadBase`, `ml_monadBaseLib` |
| `src/compiler/backend/` | `backend`, `backend_common`, `backend_passes`, `bvi`, `bvi_inline`, `bvi_let`, `bvi_tailrec`, `bvi_tmc`, `bvi_to_data`, `bvl`, `bvl_const`, `bvl_handle`, `bvl_inline`, `bvl_jump`, `bvl_to_bvi`, `closLang`, `clos_annotate`, `clos_call`, `clos_fvs`, `clos_interp`, `clos_known`, `clos_letop`, `clos_mti`, `clos_number`, `clos_op`, `clos_ticks`, `clos_to_bvl`, `dataLang`, `data_live`, `data_simp`, `data_space`, `data_to_word`, `data_to_word_call_tree`, `data_to_word_part2`, `db_vars`, `displayLang`, `export`, `flatLang`, `flat_elim`, `flat_pattern`, `flat_to_clos`, `il1aux_mutual`, `jsonLang`, `labLang`, `lab_filter`, `lab_to_target`, `presLang`, `source_let`, `source_to_flat`, `source_to_source`, `stackLang`, `stack_alloc`, `stack_names`, `stack_rawcall`, `stack_remove`, `stack_to_lab`, `wordLang`, `word_alloc`, `word_bignum`, `word_copy`, `word_cse`, `word_depth`, `word_elim`, `word_inst`, `word_remove`, `word_simp`, `word_to_stack`, `word_to_word`, `word_unreach` |
| `src/compiler/backend/semantics/` | `backendProps`, `bviProps`, `bviSem`, `bvlProps`, `bvlSem`, `closProps`, `closSem`, `dataProps`, `dataSem`, `flatProps`, `flatSem`, `labProps`, `labSem`, `stackProps`, `stackSem`, `targetProps`, `targetSem`, `wordConvs`, `wordProps`, `wordSem` |
| `src/compiler/backend/gc/` | `copying_gc`, `gc_combined`, `gc_shared`, `gen_gc`, `gen_gc_partial` |
| `src/compiler/backend/reg_alloc/` | `linear_scan`, `parmove`, `reg_alloc` |
| `src/compiler/backend/reg_alloc/proofs/` | `linear_scanProof`, `reg_allocProof` |
| `src/compiler/backend/pattern_matching/` | `pattern_common`, `pattern_comp`, `pattern_exh`, `pattern_semantics` |
| `src/compiler/backend/proofs/` | `backendProof`, `backendProof_p1`, `backendProof_p2`, `bvi_inlineProof`, `bvi_letProof`, `bvi_tailrecProof`, `bvi_tmcProof`, `bvi_to_dataProof`, `bvl_constProof`, `bvl_handleProof`, `bvl_inlineProof`, `bvl_jumpProof`, `bvl_to_bviProof`, `bvl_to_bviProof_p1`, `bvl_to_bviProof_p2`, `clos_annotateProof`, `clos_callProof`, `clos_constantProof`, `clos_fvsProof`, `clos_interpProof`, `clos_knownProof`, `clos_knownProps`, `clos_letopProof`, `clos_mtiProof`, `clos_numberProof`, `clos_opProof`, `clos_ticksProof`, `clos_to_bvlProof`, `clos_to_bvlProof_p1`, `clos_to_bvlProof_p2`, `clos_to_bvlProof_p3`, `data_liveProof`, `data_simpProof`, `data_spaceProof`, `data_to_wordProof`, `data_to_word_assignProof`, `data_to_word_assignProof_p1`, `data_to_word_assignProof_p2`, `data_to_word_assignProof_p3`, `data_to_word_assignProof_p4`, `data_to_word_assignProof_p5`, `data_to_word_assignProof_p6`, `data_to_word_bignumProof`, `data_to_word_gcProof`, `data_to_word_gcProof_p1`, `data_to_word_gcProof_p2`, `data_to_word_gcProof_p3`, `data_to_word_memoryProof`, `data_to_word_memoryProof_p1`, `data_to_word_memoryProof_p2`, `data_to_word_memoryProof_p3`, `data_to_word_memoryProof_p4`, `data_to_word_memoryProof_p5`, `data_to_word_memoryProof_p6`, `data_to_word_memoryProof_p7`, `flat_elimProof`, `flat_patternProof`, `flat_to_closProof`, `lab_filterProof`, `lab_to_targetProof`, `lab_to_targetProof_p1`, `lab_to_targetProof_p2`, `lab_to_targetProof_p3`, `lab_to_targetProof_p4`, `source_evalProof`, `source_letProof`, `source_to_flatProof`, `source_to_flatProof_p1`, `source_to_flatProof_p2`, `source_to_sourceProof`, `stack_allocProof`, `stack_allocProof_p1`, `stack_allocProof_p2`, `stack_namesProof`, `stack_rawcallProof`, `stack_removeProof`, `stack_to_labProof`, `stack_to_labProof_p1`, `stack_to_labProof_p2`, `wordConvsProof`, `word_allocProof`, `word_allocProof_p1`, `word_allocProof_p2`, `word_bignumProof`, `word_copyProof`, `word_cseProof`, `word_depthProof`, `word_elimProof`, `word_gcFunctions`, `word_instProof`, `word_removeProof`, `word_simpProof`, `word_to_stackProof`, `word_to_stackProof_p1`, `word_to_stackProof_p2`, `word_to_stackProof_p3`, `word_to_stackProof_p4`, `word_to_wordProof`, `word_unreachProof` |
| `src/compiler/` | `compiler`, `compiler_pancake` |
| `src/compiler/backend/ag32/` | `ag32_config`, `export_ag32` |
| `src/compiler/backend/ag32/proofs/` | `ag32_compile_correct_statement`, `ag32_configProof` |
| `src/compiler/encoders/ag32/` | `ag32`, `ag32_target` |
| `src/compiler/encoders/ag32/proofs/` | `ag32_targetProof` |
| `src/compiler/backend/arm7/` | `arm7_config`, `export_arm7` |
| `src/compiler/backend/arm8/` | `arm8_config`, `export_arm8` |
| `src/compiler/backend/mips/` | `export_mips`, `mips_config` |
| `src/compiler/backend/riscv/` | `export_riscv`, `riscv_config` |
| `src/compiler/backend/x64/` | `export_x64`, `x64_config` |
| `src/compiler/inference/proofs/` | `envRel`, `inferComplete`, `inferSound`, `infer_eComplete`, `infer_eSound`, `type_dCanon`, `type_eDeterm` |
| `src/compiler/proofs/` | `compile_correct_statement`, `compilerProof` |
| `src/pancake/` | `crepLang`, `crep_arith`, `crep_inline`, `crep_to_loop`, `loopLang`, `loop_call`, `loop_live`, `loop_to_word`, `panLang`, `panStatic`, `panStatic_err`, `pan_common`, `pan_globals`, `pan_passes`, `pan_simp`, `pan_structs`, `pan_to_crep`, `pan_to_target`, `pan_to_word` |
| `src/pancake/parser/` | `panLexer`, `panPEG`, `panPtreeConversion` |
| `src/pancake/semantics/` | `crepProps`, `crepSem`, `loopProps`, `loopSem`, `panProps`, `panSem`, `pan_commonProps`, `pan_itreeProps`, `pan_itreeSem` |
| `src/pancake/proofs/` | `crep_arithProof`, `crep_inlineProof`, `crep_to_loopProof`, `loop_callProof`, `loop_liveProof`, `loop_to_wordProof`, `pan_globalsProof`, `pan_itreeEquivProof`, `pan_simpProof`, `pan_structsProof`, `pan_to_crepProof`, `pan_to_targetProof`, `pan_to_target_statement`, `pan_to_wordProof` |
| `src/candle/set-theory/` | `setModel`, `setSpec` |
| `src/candle/syntax-lib/` | `holSyntaxLib` |
| `src/candle/standard/syntax/` | `holAxiomsSyntax`, `holBoolSyntax`, `holConservative`, `holSyntax`, `holSyntaxExtra`, `holSyntaxExtra_p1`, `holSyntaxExtra_p2`, `holSyntaxExtra_p3`, `holSyntaxExtra_p4`, `holSyntaxExtra_p5`, `holSyntaxExtra_p6`, `holSyntaxExtra_p7`, `holSyntaxExtra_p8` |
| `src/candle/standard/syntax/little_theories/` | `littleTheoriesSyntax`, `littleTheoriesSyntaxNewSystem`, `littleTheoriesSyntaxOldSystem`, `littleTheoriesSyntaxOldSystem_p1`, `littleTheoriesSyntaxOldSystem_p2`, `littleTheoriesSyntaxOldSystem_p3`, `littleTheoriesSyntaxOldSystem_p4`, `littleTheoriesSyntaxOldSystem_p5`, `littleTheoriesSyntaxOldSystem_p6`, `littleTheoriesSyntaxOldSystem_p7` |
| `src/candle/standard/semantics/` | `candle_logic_statement`, `holAxioms`, `holBool`, `holConsistency`, `holExtension`, `holLightConsistency`, `holSemantics`, `holSemanticsExtra`, `holSoundness` |
| `src/translator/` | `evaluate_dec`, `ml_optimise`, `ml_parseLib`, `ml_parseLib_core`, `ml_prog`, `ml_progLib`, `ml_progSyntaxOkLib`, `ml_translator`, `ml_translatorLib`, `ml_translatorSyntax`, `std_prelude` |
| `src/translator/monadic/` | `cfMonad`, `ml_monadStore`, `ml_monadStoreLib`, `ml_monad_translator`, `ml_monad_translatorBase`, `ml_monad_translatorLib`, `ml_monad_translator_interfaceLib` |
| `src/characteristic/` | `cf`, `cfApp`, `cfAppLib`, `cfAppSyntax`, `cfComputeLib`, `cfDiv`, `cfDivLib`, `cfDiv_part2`, `cfDiv_part2_p1`, `cfDiv_part2_p2`, `cfFFIType`, `cfHeaps`, `cfHeapsBase`, `cfHeapsBaseLib`, `cfHeapsBaseSyntax`, `cfHeapsLib`, `cfHol4TermOrder`, `cfLetAuto`, `cfLetAutoLib`, `cfMain`, `cfNormalise`, `cfStore`, `cfSyntax`, `cfTactics`, `cfTacticsBaseLib`, `cfTacticsLib`, `cf_p1`, `cf_p2`, `cf_p3`, `cf_p4`, `eqSolveRewriteLib`, `evarsConseqConvLib`, `xcf`, `xcf_lib` |
| `src/compiler/printing/` | `typeDecToPP` |
| `src/basis/` | `ArrayProg`, `ArrayProof`, `CharProg`, `CommandLineProg`, `CommandLineProof`, `DoubleProg`, `DoubleProg_part2`, `HashtableProg`, `HashtableProof`, `IntProg`, `ListProg`, `ListProg_part2`, `ListProof`, `MapProg`, `Marshalling`, `MarshallingProg`, `MarshallingProg_part2`, `OptionProg`, `PrettyPrinterProg`, `RatProg`, `RuntimeProg`, `RuntimeProof`, `SetProg`, `SexpProg`, `SexpProg_part2`, `StringProg`, `TextIOProg`, `TextIOProof_p1`, `TextIOProof_p2`, `TextIOProof_p3`, `TextIOProof_p4`, `TextIOProof_p5`, `TextIOProof_p6`, `UnsafeProg`, `UnsafeProof`, `VectorProg`, `Word64Prog`, `Word8ArrayProg`, `Word8ArrayProof`, `Word8Prog`, `Word8Prog_part2`, `addPrettyPrintersLib`, `basisFunctionsLib`, `basisProg`, `basisProg_part2`, `basis_ffi`, `basis_ffiLib`, `clFFI`, `fsFFI`, `fsFFIProps`, `mlbasicsProg`, `mlbasicsProg_part2`, `runtimeFFI` |
| `src/candle/standard/monadic/` | `holKernel`, `holKernelProof` |
| `src/candle/standard/ml_kernel/` | `ml_hol_kernel_funsProg`, `print_thm`, `runtime_check`, `runtime_checkLib` |
| `src/candle/prover/compute/` | `compute`, `computeProof`, `compute_eval`, `compute_evalProof`, `compute_exec`, `compute_execProof`, `compute_syntax`, `compute_syntaxProof` |
| `src/candle/prover/` | `ast_extras`, `candle_basis_evaluate`, `candle_kernelProg`, `candle_kernel_funs`, `candle_kernel_perms`, `candle_kernel_vals`, `candle_prover_evaluate`, `candle_prover_inv`, `candle_prover_semantics`, `candle_prover_statement`, `perms` |
| `src/examples/` | `catProg`, `cat_semantics_prog`, `cat_semantics_thm_statement`, `echoProg`, `echo_semantics_prog`, `echo_semantics_statement`, `helloProg`, `hello_semantics_prog`, `hello_semantics_statement`, `splitwords`, `wordcountProg`, `wordcount_semantics_prog`, `wordcount_semantics_statement` |

The numbers of files, lines and theorems are in `doc/contents.tsv`. Everything loads in one
fresh HOL Light session with no axioms beyond HOL Light's three (`check.ml` shows it).

## Layout

    make.ml, check.ml     load / check everything (HOL Light started in this directory)
    src/prelude.ml        load path, HOL Light libraries, the kit
    src/kit/              datatypes and case constants, simpset and tactics, pattern
                          compilation, definitions with termination and induction, records,
                          printing
    src/hol4/             the HOL4 library theories CakeML uses
    src/<CakeML path>/    the CakeML theories, at the paths of the CakeML sources
    src/examples/         four example programs of CakeML's examples/, their statements and
                          the corollaries for semantics_prog
    src/driver/           bin/lightcake, the compiler as a native command-line program
                          (evaluation in the logic; see doc/EXECUTABLES.md)
    doc/                  architecture, correctness, porting notes, conventions,
                          executables, the naming tables, contents
    Makefile, tools/      the native build of bin/lightcake; tools/ag32/ag32sim.ml, the
                          simulator of ag32 code (bin/ag32sim, plain OCaml)
    tests/                tests of bin/lightcake (make test, make test-asm), and of
                          compiled programs run in bin/ag32sim (make test-ag32)
    .github/workflows/    CI: builds bin/lightcake against a pinned HOL Light and
                          runs the assembly tests

## Loading

You need HOL Light from commit `bef958f` (December 2026) or later: the port's proofs use the
SMT prover of HOL Light's core (`smt.ml`: `SMT_TAC`, `ASM_SMT_TAC`, `SMT`), and its
`Library/words.ml`, `Library/rstc.ml`, `Library/iter.ml` and `Library/floor.ml`. Start HOL Light in the root directory of this repository and load everything
with

    loadt "make.ml";;

or check it with

    loadt "check.ml";;

which loads `make.ml`, prints the number of axioms (3) and the list of axioms, checks the
headline theorems (`HEADLINE true`: no hypotheses, conclusions alpha-equivalent to the
statements of `compile_correct_statement.ml`; `HEADLINE_AG32 true`, `HEADLINE_PANCAKE true`,
`HEADLINE_CANDLE true` and `HEADLINE_CANDLE_PROVER true`: the same for
`ag32_compile_correct_statement.ml`, `pan_to_target_statement.ml`, `candle_logic_statement.ml`
and `candle_prover_statement.ml`; `HEADLINE_HELLO true`, `HEADLINE_ECHO true`,
`HEADLINE_CAT true` and `HEADLINE_WORDCOUNT true`: the same for each example's theorem and
its corollary for `semantics_prog`, against the statement files of `src/examples/` and the
files `*_semantics_prog.ml`) and ends with `CHECK_OK`. Everything loads in one HOL Light
session; `check.ml` was run this way with commit `18bf208` of HOL Light (12 December 2026)
in 1.55 hours. Earlier timings, before the port used SMT: 2.85 hours with commit `1cd9471` of
jrh13/hol-light (26 November 2026) and 2.81 hours with commit `e18b839` of
jargh/hol-light-dev; those commits predate `smt.ml` and no longer load the port.

After `loadt "src/prelude.ml";;` any single
file can be loaded on its own with `needs`, for example `needs "semantics/namespace.ml";;`
(paths relative to `src/`).

## HOL Light libraries after LightCake

All of LightCake lives in one HOL Light session, with one namespace for its about 15,000
constants, its theorems and its OCaml values, so a library loaded afterwards meets LightCake's
names. LightCake avoids the clashes that matter for HOL Light's main libraries:
- `make.ml` restores your settings of `use_file_raise_failure`, `type_invention_error` and
  `verbose` at its end (the port's files set `type_invention_error` to true and `verbose` to
  false), and removes the interface of
  `<<=`, `-->` and `##`, LightCake's notations for `isPREFIX`, `ml_Arrow` and `PAIR_MAP`, as
  HOL Light's own `realax.ml` does for its symbols: HOL Light's libraries use these symbols
  themselves. After `make.ml`, LightCake's theorems print `isPREFIX`, `ml_Arrow` and
  `PAIR_MAP`; `override_interface` brings a notation back.
- Constants that HOL Light's main libraries use as variables or define themselves carry a
  theory prefix: `combin_K` (HOL4's `K`), `PAIR_MAP` (HOL4's `##`), `mlstring_shrink`,
  `pegexec_EV`, `grammar_Lf`, `grammar_Nd`, `grammar_TOK`, `grammar_NT` and `ast_pat_size`.
  LightCake's OCaml values never rebind a top-level name of HOL Light, apart from the kit's
  deliberate replacements: the rewriting front ends (memoised nets, the same results),
  `parse_term`, `g`, `needs` and the METIS wrappers.

With that, the libraries of `Library/`, `Multivariate/`, `Complex/` and `Probability/` load after
LightCake: tested on HOL Light master with `Library/integer.ml`, `prime.ml`, `card.ml`,
`permutations.ml`, `pocklington.ml`, `ringtheory.ml`, `szemeredi.ml`, `poly.ml` and
`bitmatch.ml`, `Multivariate/vectors.ml` and `cauchy.ml`, `Complex/cpoly.ml` and
`Probability/expectation.ml`. A library takes about 1.5 to 2 times as long to load as in a plain
session (up to 5 times for small files): HOL Light's kernel looks up constants in a list, and
LightCake defines about 15,000 of them (the kit's parser avoids most of that cost for
quotations). The exception is `Library/llist.ml`: LightCake's `src/hol4/llist.ml` ports HOL4's
llistTheory, whose type `llist` and constants (`LNIL`, `LCONS`, `LHD`, `LTL`, `LNTH`, `LMAP`,
..., and `THE` and `OPTION_MAP` of `src/hol4/vocab.ml`) have the same names; use LightCake's
instead.

Outside these four directories, several of HOL Light's examples and side developments define
or use names that LightCake also defines, so they do not load after LightCake: `Logic/`,
`Arithmetic/`, `GL/` and `Autoformalization/` (formula constructors such as `Not`, `True`,
`Atom` and `Fn`, and `FV`, `functions`, `language`, `LEX`), `Model/` (HOL Light's own model of
the HOL logic, whose names Candle's syntax shares: `VARIANT`, `TYPE_SUBST`, `ACONV`, `VSUBST`,
`typeof`, `welltyped`, `|-`, ...), `Rqe/` (`Neg`, `Pos`, `Unknown`), `Sieve/` (`sptree`'s
`LN` and `BS`), `Jordan/` (`compose`), `Unity/` and `Functionspaces/` (their own `K`), and some
files of `Examples/` and `100/`. Two effects of the kit stay in force for later files:
`parse_term` reads each `_` of a quotation as its own variable (as HOL4 does), and `g`
compiles HOL4-style `match` expressions.
