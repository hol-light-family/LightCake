# LightCake: porting CakeML and Candle from HOL4

How CakeML's HOL4 development, Candle among it, became LightCake's HOL Light files: which
release, how scripts map to files, how definitions, proofs and names are rendered, what is not
ported, and whose work it is built on.

LightCake is not the CakeML project itself: for CakeML, its compiler and its HOL4 sources see
https://cakeml.org and https://github.com/CakeML/cakeml.

## Scripts and files

The port follows CakeML release v3479 (commit `e8eca63`, 2026-08-24). Every HOL4 script
`foo/barScript.sml` of the dependency closures of the headline theorems
(`doc/CORRECTNESS.md`) becomes a HOL Light file
`src/foo/bar.ml` with the same definitions and theorems, in the same order, with the same
names (made unique where HOL4 relies on theory-qualified names), and with proofs written
in HOL Light. Long scripts are split into consecutive parts `bar_p1.ml`, `bar_p2.ml`, ...,
and `bar.ml` then loads them (except for `TextIOProof`, whose six parts later files load
directly). The HOL4 tool libraries that the scripts call, `foo/barLib.sml`,
become OCaml files `src/foo/barLib.ml`. A basis script that mixes CakeML code with proofs
about it becomes two files: `bar.ml`, the code part, and `bar_part2.ml`, which loads later
(mostly after the CF tools), with the proofs.
Two scripts have a definition in a file of its own, so that `bin/lightcake` does not load
Pancake (about 230 s of its start-up): `compilerScript`'s `compile_pancake` is in
`src/compiler/compiler_pancake.ml`, and `panStaticScript`'s type `staterr`, which
`compiler.ml` needs, is in `src/pancake/panStatic_err.ml`.
For the same reason the end of `data_to_wordScript` is in two files of its own:
`AnyArith_call_tree` (an evaluation of the stubs' call graph, about 11 s) in
`src/compiler/backend/data_to_word_call_tree.ml`, which `dataSem.ml` needs (with
`check_stubs_length`, and `generated_bignum_stubs_eq` of `word_bignumScript`, an evaluation
of the bignum stubs that only proofs use), and
`structure_le` and `AnyArith_call_tree_thm` (the three other evaluations, about 25 s)
in `src/compiler/backend/data_to_word_part2.ml`.
`src/translator/ml_parseLib.ml` is the parser of `src/translator/ml_parseLib_core.ml` and
`add_cakeml`, which appends to `ml_progLib`'s program; `bin/lightcake` needs only the parser
and its evaluator, not `ml_progLib.ml` and what it loads (about 8 s).
`fromSexpScript` is in three parts: `src/compiler/parsing/fromSexp_p1.ml` and
`fromSexp.ml` (the fromSexp and toSexp halves) and, on its own because the compiler does not
use it, `fromSexp_alt.ml` (the translator-friendly versions and their `_intro` theorems,
about 5 s).
`primTypesScript`'s `add_to_sem_env` and `prim_sem_env` are in
`src/semantics/primTypes_sem.ml`, so that the compiler does not need `evaluate.ml`
(about 5 s).

The basis scripts that mix CakeML code with proofs about it are ported as two files each: the
code part (`basisProg`, `ListProg`, `mlbasicsProg`, `MarshallingProg`, `DoubleProg`, `SexpProg`,
`Word8Prog`: the definitions, translations and CakeML declarations, in HOL4's order and with
HOL4's names) and, in `basisProg_part2`, `ListProg_part2`, ..., the rest: the CF
specifications and the registrations for the CF tactics (for `DoubleProg` the lemmas about
floating-point numbers that need `binary_ieeeProps`). `cfDiv` of `characteristic/` is split in
the same way: `cfDiv.ml` declares the function `repeat` of the basis program, and
`cfDiv_part2.ml` has the theory (`doc/CORRECTNESS.md`, Divergence in CF). The headline
theorems do not need the following parts of `basis/` and `characteristic/`, which are ported
too: the proof scripts
`ArrayProof`, `HashtableProof` and `ListProof` (the specifications of the `Array` and
`Hashtable` modules and of `List.app`), the `Unsafe` module (`UnsafeProg`, `UnsafeProof`:
array, byte-array and vector operations without bounds checks; not part of the basis
program), and the theory part of `cfDiv` with `cfDivLib`. Not yet ported, of these two
directories: `DoubleFFI`, `MapProgLib`, `basis_cv` and the CF examples
(`characteristic/examples/` and `cf_examples_pmatch.sml`); none of the headline theorems needs
them either.

Not ported, because they need parts of CakeML outside the port: the entry points of
`compiler.ml` that choose the target machine from the command line (`parse_target_64/32`,
`compile_64/32`, `compile_pancake_64/32`, `full_compile_64/32`), and two set-relation lemmas of
HOL4's `miscScript.sml` (`domain_rrestrict_subset`, `range_rrestrict_subset`). The entry points
need the assembler configurations `x64_config`, `arm8_config`, `mips_config`, `riscv_config` and
`arm7_config` of HOL4's target theories, which are built on the L3 models of these ISAs (of the
targets only ag32 is ported).

## How the port is written

- **Case constants.** HOL4's `case x of C1 a => e1 | C2 b => e2` is the constant
  application `ty_CASE x (\a. e1) (\b. e2)`, with rewrite equations, a case-equality theorem
  (HOL4's `AllCaseEqs`) and a cases theorem for every datatype (`cake_type`). Case splits
  are rewriting. Definitions and statements may be written with HOL Light's `match` syntax
  (nested patterns, wildcards, first match wins); `src/kit/pmatch.ml` compiles every match
  into case constants before anything is defined or proved, and goals print with HOL4's
  case syntax.
- **Definitions.** `cake_def` and `cake_def_wf` make recursive definitions from clauses as
  HOL4's `Definition` does: each `_` is its own variable, overlapping clauses mean that the
  first match wins and are completed into the instances HOL4 derives, termination is proved
  automatically (HOL Light's analysis, else a size measure) or with HOL4's termination
  relation, and mutual recursion is allowed. Recursive calls under `case`, `MAP`, `ALL`, `EX`,
  `IMAGE`, `ITLIST`, `OPT_MMAP`, the option monad and `==>` get the contexts of HOL4's
  congruence rules, and the variables are quantified in HOL4's order.
  Every recursive definition gets a HOL4-style induction theorem (`cake_ind`) with one case per
  clause and one hypothesis per recursive call. Inductive relations (`cake_inductive`) get their
  rules and their induction, cases and strong induction theorems; the strong induction theorem
  has HOL4's form, with its conjunctions right-associated and the bound variables of its
  strengthened predicates named after the variables `a0`, `a1`, ... of its conclusion, so that
  it prints the same in every session (since update 018; the statements are equivalent to the
  earlier ones). Records (`cake_record`) get accessors, updates and their algebra; size
  functions are generated for every datatype.
- **Tactics.** HOL4-style tactics over a project simpset: `SIMP`, `FS`, `GVS`, `RW`,
  `CASES_ON`, `TOP_CASE_TAC`, `EVERY_CASE_TAC`, `INDUCT_ON`, `DRULE`, `IRULE`,
  `IMP_RES_TAC`, `PAIRARG_TAC`, ... so that a HOL4 proof can usually be followed step by step.
  They behave as HOL4's: the simplifier uses the assumptions (newest first), the listed
  theorems and the simpset in HOL4's order, makes rewrites from theorems as HOL4's does, and
  its default simpset has HOL4's arithmetic rewrites; `DRULE`, `IMP_RES_TAC`, `RES_TAC`,
  `ASM_EXISTS_TAC`, `IRULE_AT`, the renaming tactics and the abbreviations (HOL4's
  `Abbrev (v = t)`) follow HOL4's code. Since update 018 also: `QBY` is HOL4's `by` and `IRULE`
  HOL4's `irule` (one goal); the case tactics end with HOL4's tidy-up of the goal, `CASES_ON`
  first frees a variable that the goal's leading quantifiers bind, and after `HOL4_INDUCT_TAC`
  the arguments of a case that no induction hypothesis mentions stay quantified
  (`!h. P (h::t)`); the simplifier renames a bound variable that is free in the context (`x`
  becomes `x'`), tries the strict congruences (`SIMPL`, `SIMPR`, the one of `Abbrev`) first and
  fixes the free variables of the assumptions; `ARITH_ss` tries further arithmetic facts of the
  context and puts numeral factors first; `RW` breaks up the assumptions `~T` and `~F`; and the
  default simpset has HOL4's `EXCLUDED_MIDDLE`, the size definitions of the datatypes and
  HOL4's pred_set rewrites. The kit also has more of HOL4's tactics (`CONJ_ASM1_TAC`,
  `IMPL_KEEP_TAC`, `SPOSE_NOT_THEN`, `IF_CASES_TAC`, `PURE_TOP_CASE_TAC`, `GOAL_ASSUM`, ...)
  and HOL4's `diminish_srw_ss`, and it names its fresh variables `_v1`, `_v2`, ... after the
  terms they must avoid (the scheme of HOL Light's pull request #219), so that its tactics
  choose the same names in every session. The kit's behaviour of update 015 is kept as a
  legacy mode, `cake_with_legacy_kit`, which the steps of update 018 leave as it was (apart
  from the names of fresh variables, which reach no stored theorem): the translator's internal
  proofs, the kit's own automation (for example the termination and induction proofs of
  recursive definitions) and four rules whose results are stored as theorems (such as
  `do_app_cases`) run in it, so that the theorems they make (the translator's certificates and
  definitions among them) are the same as with update 015's kit. `doc/CONVENTIONS.md`
  describes these steps and lists the tactics with their HOL4 names and the differences from
  HOL4 that a porter must know.
- **Names.** One global namespace and no overloading: constants of the backend intermediate
  languages carry the language as a prefix (`clos_`, `bvl_`, `bvi_`, `data_`, `wl_` for
  wordLang, `stack_`, `lab_`, ...), other clashes and constants with short or common-word
  names the theory name (`sptree_union`, `misc_the`, `peg_nt`; since update 012 also in the HOL4
  library layer). `doc/names.tsv` maps every HOL4 type, constructor, constant, field and theorem of
  the closure to its HOL Light name; `doc/library_renames.tsv` lists the HOL4 library names that
  had to change (for example the theorems `arithmetic_MAX_LE` and `list_TAKE_TAKE_MIN` of
  `src/hol4/`, HOL4's `MAX_LE` and `TAKE_TAKE_MIN`, whose names lemmas of `word_to_stackProof`
  have). `src/hol4/basic.ml` has HOL4's `DISJOINT_INSERT'`, `DISJOINT_UNION_BOTH` and the
  `X_applied` forms of the pred_set theorems (`INSERT_applied`, `UNION_applied`,
  `IMAGE_applied`, ...), and `src/hol4/words4.ml` HOL4's `INT_NUM_CASES`, under HOL4's names.
  OCaml-level names do not clash with HOL Light's either (`doc/ARCHITECTURE.md`, HOL Light
  libraries after LightCake).
  HOL4 library notions that HOL Light already has use HOL Light's constants (`EVERY` is `ALL`,
  `LIST_REL` is `ALL2`, `set` is `set_of_list`, `FUNPOW f n x` is `ITER n f x`, `measure` is
  `MEASURE`, ...). HOL4's rationals are the subtype of HOL Light's reals of the rational numbers
  (`src/hol4/rat.ml`), with HOL4's names and theorems for what the basis library uses.
- **Translations.** The translator (`src/translator/ml_translatorLib.ml`), the monadic
  translator (`src/translator/monadic/`) and `ml_progLib` follow HOL4's algorithms step by step
  (the same certificate theorems, refinement invariants and generated names), so that the basis
  and Candle scripts port one to one, and the CakeML identifiers in the generated programs are
  HOL4's. CakeML source text in the basis scripts is parsed, as in HOL4, by evaluating CakeML's
  verified lexer and parser (`src/translator/ml_parseLib.ml`, with HOL Light's `Compute`).
  Pattern matching is translated from the case constants, not from HOL4's `PMATCH`
  restatements: the bodies of 27 kernel functions in `candle_code` are nested one-level `Mat`s
  where HOL4's have one `Mat` with nested patterns, and a few others may split cases in another
  order than HOL4's. The names, constructors, type stamps and exports of `candle_code` are
  HOL4's, and so is every theorem about it.
- **CF tactics.** The CF tactics (`xcf`, `xapp`, `xlet`, `xlet_auto`, `xsimpl`, `xpull`,
  `xmatch`, ...: `src/characteristic/cfTacticsLib.ml`, `cfLetAutoLib.ml`, `cfHeapsBaseLib.ml`
  and their companions, with the part of HOL4's `ConseqConv` that they use in
  `src/hol4/ConseqConv.ml`) follow HOL4's algorithms step by step, so that the specification
  proofs of the basis library and of the examples follow HOL4's tactic scripts step by step:
  the HOL4 script is in comments beside the steps, and where a step differs (mostly because of
  the kit's simplifier or of names of variables) the difference is commented. HOL4's `>-` and
  `THEN1` are `THENL [t; ALL_TAC]`. The evaluation in the CF tactics treats `EL` and the
  `type_num` constants of the semantics as HOL4's `the_compset` does (since update 018).
  Since update 019 these proofs, and those of the CF theories, use HOL4's own steps or the
  kit's features in place of most of the local workarounds that they had for differences of
  the kit that updates 016 and 018 removed (for example HOL4's `completeInduct_on` scripts in
  42 lemmas of `TextIOProof_p3`), and 15 of their files name the new variables of case splits
  as HOL4 does (`cake_hol4_case_names`; `doc/CONVENTIONS.md` lists them).
- **HOL4's TL.** HOL4's `TL []` is `[]`, HOL Light's is unspecified. Where a statement
  applies HOL4's `TL` to a list that may be empty, the port writes `DROP 1`, which is HOL4's
  `TL` on every list: in eight specifications of `TextIOProof` (`input1_spec_str`,
  `inputLineWith_spec_STR`, `inputLineTokens_spec_STR`, `inputLineTokens_spec_lines`,
  `inputLineWith_spec_lines_and_terminator`, `inputLine_spec_lines_and_terminator`,
  `inputLineWith_spec_lines` and `inputLine_spec_lines`). The example theorems keep `TL cl`:
  `wfcl cl` implies that `cl` is not empty.

`doc/CONVENTIONS.md` describes the conventions in detail.

## Credits

LightCake is a port: its definitions, theorem statements and names, and the structure of its
proofs, are those of the HOL4 developments it ports, and the credit for them belongs to their
authors.

- **CakeML** (https://cakeml.org, https://github.com/CakeML/cakeml) is developed by the CakeML
  team; the list of its contributors and of the papers about each part is on the CakeML web
  site. Among them: the original verified implementation (Kumar, Myreen, Norrish and Owens,
  "CakeML: A Verified Implementation of ML", POPL 2014), the compiler backend (Tan, Myreen,
  Kumar, Fox, Owens and Norrish, "The verified CakeML compiler backend", JFP 2019), the
  proof-producing translator (Myreen and Owens, "Proof-producing translation of higher-order
  logic into pure and stateful ML", JFP 2014), characteristic formulae (Guéneau, Myreen, Kumar
  and Norrish, "Verified Characteristic Formulae for CakeML", ESOP 2017), and the compilation
  to the Silver (ag32) processor (Lööw, Kumar, Tan, Myreen, Norrish, Abrahamsson and Fox,
  "Verified Compilation on a Verified Processor", PLDI 2019), and Pancake (Pohjola et al.,
  "Pancake: Verified Systems Programming Made Sweeter", PLOS 2023).
- **Candle**: HOL in HOL (Kumar, Arthan, Myreen and Owens, "Self-Formalisation of Higher-Order
  Logic", JAR 2016) and the Candle prover (Abrahamsson, Myreen, Kumar and Sewell, "Candle: A
  Verified Implementation of HOL Light", ITP 2022).
- **HOL4** (https://hol-theorem-prover.org): the library theories of `src/hol4/` follow
  HOL4's, and the kit follows the behaviour of HOL4's tools.
- **HOL Light** (John Harrison, https://github.com/jrh13/hol-light), in which everything is
  proved, with its SMT prover, `Library/words.ml` and the other libraries that the port uses.
- An earlier, generated port of the same scope by Freek Wiedijk
  (https://github.com/cverified/cakeml-hol-light) was a useful reference for HOL Light
  renderings of the CakeML definitions and for the naming table.

## Licence

The port is BSD-3-Clause licensed (`LICENSE`). Its definitions, theorem statements and names
follow the CakeML sources (BSD-3-Clause, `LICENSE-CakeML`) and, in `src/hol4/`, the HOL4
library theories (BSD, `LICENSE-HOL4`).
