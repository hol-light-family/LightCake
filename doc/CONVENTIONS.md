# Conventions of LightCake, the HOL Light port of CakeML

## Files
- One HOL Light file per HOL4 script: `cakeml/foo/barScript.sml` becomes `src/foo/bar.ml`,
  with the same blocks in the same order. HOL4 library theories are in `src/hol4/`; the
  vocabulary they share is `src/hol4/vocab.ml`.
- A file starts with a header comment naming the HOL4 script it ports, then the `needs` of the
  files whose names it uses (paths relative to `src/`; `src/prelude.ml` puts `src/` on the load
  path and loads the kit).
- Every definition is made with HOL Light's principles (`define_type`, recursive and inductive
  definitions, `new_specification`), every theorem is proved, and no file adds an axiom.

## Names
- The backend intermediate languages prefix their types, constructors and constants with
  the language: `clos_`, `bvl_`, `bvi_`, `data_`, `flat_`, `stack_`, `lab_`, `asm_`, `target_`,
  and `wl_` for wordLang. The source language (`semantics/`) keeps HOL4's names. Other theories,
  the HOL4 library theories of `src/hol4/` included, prefix a name with the theory name where it
  clashes, and also where it is short or a common word or variable name (`parmove_step`,
  `clos_annotate_shift`, `infer_read`, `sptree_union`, `misc_the`, `peg_nt`): all files are
  loaded into one session, where a constant would capture every later variable of the same
  name, also in files that do not load it, and a short constant name would take namespace from
  every user of the library. `doc/names.tsv` is the table (columns: file, theory, kind, HOL4
  name, HOL Light name, reason); `doc/library_renames.tsv` lists the HOL4 library names that
  changed.
- Record fields: the accessor of field `f` of record type `r` is `r_f`, its update `r_f_fupd`
  (HOL4 `x with f := v` is `r_f_fupd (combin_K v) x`, HOL4's `K` being `combin_K`); the literal
  `<| f1 := v1; ... |>` is `r_REC v1 ...` with the fields in declaration order.
- OCaml-level names. Every file of the port is loaded into one session, so a top-level OCaml
  binding of the port (a theorem, a tactic, a conversion, a table) replaces every earlier binding
  of the same name for all later files and for the user. No file rebinds a top-level name of
  HOL Light (its core, the module signatures it includes, such as the kernel's, and the
  libraries the port loads): a HOL4 theorem named like a HOL Light value gets its theory prefix
  (`typeSysProps_type_subst`, not `type_subst`, which would hide the kernel function;
  `integer_int_mod`, as `Library/ringtheory.ml` uses `int.ml`'s `int_mod`), and so does a
  theorem whose name a tool function of the port takes (`holSyntaxExtra`'s `trans` is
  `hol_trans`). The kit's deliberate replacements of HOL Light functions are the only
  exceptions: the rewriting front ends (memoised nets, the same results), `parse_term` (each
  `_` is its own variable, and `match` is compiled into case constants), `g`, `needs` (it
  records the file being loaded for the per-file simpsets, so code that wraps `needs` must be
  bound after the prelude) and the METIS wrappers. Tactics of the kit whose HOL4 behaviour
  differs from a HOL Light tactic of the same name get another name (`HOL4_IMP_RES_THEN`,
  `HOL4_SELECT_ELIM_TAC`, `CAKE_REWRITE_TAC`), and HOL4's `REVERSE` tactical is `REVERSE_TAC`,
  as `REVERSE` is HOL Light's definition of list reversal.
- Definition theorems are `NAME_def`, induction theorems `NAME_ind` (`cake_ind "NAME"`).
- HOL4 library notions use HOL Light's constants where they mean the same (`ALL`, `EX`, `ALL2`,
  `set_of_list`, `UNIONS`, `BUTLAST`, `list_of_seq`, `ITLIST` for `FOLDR` with its arguments
  reordered, `ITER` for `FUNPOW`, `minimal` for `LEAST`, `MEASURE` for `measure`, curried
  `ZIP`); the others keep their HOL4 names, prefixed where the rule above says so. A HOL4
  theorem whose name HOL Light already uses for another statement gets the theory name as a
  prefix (for example `list_MEM_EL`), and so does one whose name another file of the port uses
  for another statement: HOL4's arithmetic `MAX_LE` and list `TAKE_TAKE_MIN` are
  `arithmetic_MAX_LE` and `list_TAKE_TAKE_MIN` in `src/hol4/`, as `word_to_stackProof` has
  lemmas of its own with those names.
- HOL4's `Num` is `num_of_int`. They agree on non-negative integers; on negative ones HOL4's
  `Num` is the absolute value and `num_of_int` is unspecified. Every use in the semantics is
  guarded by a sign test, except dataLang's `space_consumed`, whose negative cases compiled
  code never reaches.

## Writing definitions and statements
- `cake_type "ty = C1 num | C2 ty (ty list)"` defines a datatype with its case constant
  `ty_CASE`, `case_eq "ty"` (HOL4's case_eq), the cases theorem and the size function
  `ty_size` (one size argument per type variable; `type_size_def "ty"`, `size_aux_eqs "ty"`).
  The sizes are HOL4's: `list_size f (h::t) = 1 + f h + list_size f t`,
  `pair_size f g (a,b) = 1 + f a + g b` (`min_pair_size` without the `1 +`).
- HOL4 `case` expressions are written with `match` and compiled into case constants and
  conditionals (HOL4 semantics: each `_` is independent, numeral and other literal patterns are
  equality tests, an unmatched value is `ARB`). `CASE_TERM` compiles a statement:
  `prove(CASE_TERM `...`, tac)`. HOL Light's paired `let (a,b) = e in t` becomes
  `pair_CASE e (\a b. t)` in the same way.
- `cake_def tm` for definitions with automatic termination (HOL Light's own analysis, else the
  size of one argument or of all of them, as HOL4's `Define`); `cake_def_wf R tac tm` with
  HOL4's termination relation `R` on the tupled arguments (on their sum `INL`/`INR` for mutual
  recursion), built from `MEASURE` (HOL4's `measure`), `inv_image` and `LEX`; `tac` proves each termination
  condition (`TERM_TAC` handles size measures). `cake_ind "f"` is the induction theorem.
- Clauses follow HOL4: each `_` is a separate variable (`(_:num)` is a typed wildcard);
  overlapping clauses mean that the first match wins and are completed into the instances that
  no earlier clause matches, as HOL4 does (literal patterns other than `0` must not overlap).
  Recursive calls under `MAP`, `ALL`, `EX`, `IMAGE`, `ITLIST`, `OPT_MMAP`, `OPTION_MAP`,
  `OPTION_BIND`, `OPTION_IGNORE_BIND` and `==>` get the contexts of HOL4's congruence rules
  (`MEM y l`, `y IN s`, `o = SOME y`, the antecedent); `cake_register_admissible` adds a rule
  for another constant. A recursive call in an arm of a case expression gets the context
  scrutinee = pattern, as with HOL4's case congruence rules (a rule for each case constant).
  The variables of a definition are quantified in HOL4's order (left to right).
  `cake_def_clauses [`c1`; `c2`]` takes clauses parsed one by one (a variable name may then
  have different types in different clauses, as in HOL4).
- Mutual recursion: the functions of one definition are encoded as one function on the sum of
  their argument tuples; any number of functions is allowed, and the induction theorem has one
  predicate per function.
- `sem1aux_def tm` and `sem1aux_def_wf R tac tm` (`src/semantics/sem1aux_tfl.ml`) take the same
  clauses as `cake_def` and `cake_def_wf` and prove the same clause theorems, with a
  clause-shaped induction theorem, but compile the clauses into one case tree before the
  recursion package sees them, as HOL4's TFL does. They are much
  faster for long definitions with catch-all clauses (the evaluate functions of the semantics).
- `cake_record "r" ["f1","ty1"; ...]` for records; `cake_inductive tm` for inductive relations
  (rules, induction, cases, strong induction). The strong induction theorem has HOL4's form
  (IndDefRules): its conjunctions are right-associated, and the bound variables of the
  strengthened predicates are named after the variables `a0`, `a1`, ... of its conclusion, so it
  prints the same in every session (since update 018; the statements are equivalent to the
  earlier ones). The strong induction theorems that `src/hol4/peg.ml` and `src/hol4/llist.ml`
  derive with HOL Light's `derive_strong_induction`, and the one proved in
  `src/compiler/inference/unify.ml`, keep HOL Light's form.

## Proofs
- Proofs follow the HOL4 proofs, written in HOL Light with the kit's tactics, which follow HOL4's
  code: `SIMP` (simp), `FS` (rfs, see below), `RFS` (fs), `GVS` (gvs), `GS` (gs), `RW` (rw),
  `CASES_ON` (Cases_on), `PAIR_CASES_ON` (PairCases_on), `TOP_CASE_TAC`, `CASE_TAC`,
  `FULL_CASE_TAC`, `EVERY_CASE_TAC`, `PAIRARG_TAC`, `INDUCT_ON` (Induct_on), `HOL4_INDUCT_TAC` and
  `HOL4_INDUCT_ON` (Induct and Induct_on with HOL4's goals), `REC_IND_TAC` (recInduct), `DRULE`,
  `DXRULE`, `DRULE_ALL`, `DRULE_AT`, `IRULE`, `IRULE_AT` (irule_at), `ASM_EXISTS_TAC`
  (asm_exists_tac), `GOAL_ASSUM_DRULE_TAC` (goal_assum drule), `IMP_RES_TAC`, `RES_TAC`,
  `FULL_RES_TAC`, `SUFF_TAC`, `SAME_RUN_TAC` (the qpat_abbrev_tac/qsuff_tac idiom for two runs
  from equal states), `DECIDE_TAC`, `RENAME1` / `RENAME_TAC` (rename1, rename), and the
  string-quoted `QEXISTS_TAC`, `QSUFF_TAC`, `QPAT_X_ASSUM`, `QSPEC_THEN`, `QCASES_ON`;
  `COND_CASE_EQ` and `all_case_eqs()` are HOL4's `bool_case_eq` and `AllCaseEqs()`; the markers
  `ARITH_ss`, `ONCE th` and `ELIM_UNCURRY` can be put in any kit simp list. HOL Light's own
  tactics are used freely.
- Further HOL4 tactics: `GVS_ASM` (gvs on the assumptions only), `QREFINE_TAC` / `QREFINEL_TAC`
  (qrefine), `DEP_REWRITE_TAC` (dep_rewrite), `ONELINE` (oneline), `NAMED_CASES_ON`
  (namedCases_on), `QINDUCT_ON` (Induct_on, also on a bound variable), `QINDUCT_ON_TERM`
  (Induct_on a term), `COMPLETE_INDUCT_ON` (completeInduct_on), `TOP_CASE_NOPAIR_TAC` (HOL4's
  TOP_CASE_TAC), `DRULE_ALL_THEN`, `MP_CANON`, `GEN_EXISTS_TAC`, `MATCH_RENAME_TAC` /
  `MATCH_ASSUM_RENAME_TAC` (qmatch_rename_tac, qmatch_assum_rename_tac), `QBY` and
  `QSUFFICES_BY` (`"t" by tac`, `"t" suffices_by tac`), `COOPER_TAC` (intLib's COOPER_TAC, for
  goals without quantifiers), HOL4's conversions `RESORT_EXISTS_CONV`, `SWAP_EXISTS_CONV`,
  `iffLR`, `iffRL`, `STRIP_QUANT_CONV`, `QUANT_CONV`, `FORK_CONV`, `LHS_CONV`, `RHS_CONV`,
  `HO_REWR_CONV`, `LIST_FORALL_SIMP_CONV` and `REVERSE_TAC` (HOL4's REVERSE), and the simp-list
  markers `ARITH_LIN_ss` (HOL4's arithmetic normalisation, with cut-off subtraction), `NOT_ss`
  (HOL4's NOT_ss: De Morgan and friends), `RECORD_SELFID_ss` (`r with f := r.f = r`), `CONGR th`
  (HOL4's Cong), `IGNASM "pat"` (HOL4's IgnAsm), `SIMPL t` / `SIMPR t` (HOL4's SimpL, SimpR) and
  `LIST_EQ_ss` (HOL4's LIST_EQ_ss). HOL4's named simpsets are `bool_ss`, `std_ss`, `arith_ss`,
  `list_ss ()`, `srw_ss ()` and `SQI_ss ss`, for `CAKE_SIMPLIFY_CONV ss thl` and the tactics
  `SIMP_TAC_SS ss thl` (simp_tac), `ASM_SIMP_TAC_SS` (asm_simp_tac), `FULL_SIMP_TAC_SS`
  (full_simp_tac) and `REV_FULL_SIMP_TAC_SS` (rev_full_simp_tac). The comments in
  `src/kit/tactics.ml` and `src/kit/simp.ml` describe them.
- Since update 018 also HOL4's `CONJ_ASM1_TAC` and `CONJ_ASM2_TAC` (conj_asm1_tac,
  conj_asm2_tac), `IMPL_KEEP_TAC` (impl_keep_tac), `SPOSE_NOT_THEN` (spose_not_then),
  `HOL4_HINT_EXISTS_TAC` (hint_exists_tac; HOL Light's `HINT_EXISTS_TAC` is another tactic),
  `QHDTM_X_ASSUM` and `QHDTM_ASSUM` (qhdtm_x_assum, qhdtm_assum), `GOAL_ASSUM ttac` (goal_assum),
  `PURE_TOP_CASE_TAC`, `PURE_CASE_TAC` and `PURE_FULL_CASE_TAC` (the case splits without the
  tidy-up below), `IF_CASES_TAC`, `sort_vars`, `SWAP_FORALL_CONV`, `diminish_srw_ss ["ABBREV"]`
  (HOL4's: the simpset of the current file without HOL4's ABBREV_ss), and the theorems
  `INT_NUM_CASES` (integerTheory's), `DISJOINT_INSERT'`, `DISJOINT_UNION_BOTH` and the `X_applied`
  forms of pred_setTheory (`INSERT_applied`, `UNION_applied`, `IMAGE_applied`, ...). HOL4's
  `COMPLETE_INDUCTION` is HOL Light's `num_WF`, `CLOSED_PAIR_EQ` is `PAIR_EQ` and `ntac n tac` is
  `REPLICATE_TAC n tac`.
- Abbreviations are HOL4's: `MATCH_GOALSUB_ABBREV_TAC` / `MATCH_ASMSUB_ABBREV_TAC`
  (qmatch_goalsub_abbrev_tac, qmatch_asmsub_abbrev_tac), `QABBREV_TAC` (qabbrev_tac),
  `QPAT_ABBREV_TAC` (qpat_abbrev_tac), `MATCH_ABBREV_TAC` and `MATCH_ASSUM_ABBREV_TAC` replace a
  term `t` by `v` and assume `Abbrev (v = t)` (HOL4's markerTheory), which the kit's
  simplification uses as the rewrite `t = v`, simplifies only in `t` (a strict congruence, as
  HOL4's `Abbrev_CONG`: when `t` does not change, the abbreviation is left as it is) and never
  eliminates;
  `UNABBREV_ALL_TAC`, `QUNABBREV_TAC "v"` and `ABBR "v"` (HOL4's Abbr, in a kit simp list) undo
  them. HOL Light's own `ABBREV_TAC` and `EXPAND_TAC` work with `t = v` and do not see `Abbrev`
  assumptions.
- In particular, as in HOL4: `DRULE` and its relatives use HOL4's `MP_CANON` form (every
  quantifier outermost, the remaining antecedents one conjunction); `IMP_RES_TAC` and `RES_TAC`
  use HOL4's `RES_CANON` (iffs both ways, conjunctive antecedents in both orders) and add their
  results with HOL4's checking strip (a result `F`, the goal or the negation of an assumption
  closes the goal); `ASM_EXISTS_TAC` is CakeML's asm_exists_tac (the first conjunct only, which
  stays in the goal); `IRULE_AT` is HOL4's irule_at (the theorem's antecedents first, the
  remaining existentials in HOL4's order); `QPAT_X_ASSUM` tries every matching assumption; the
  renaming and abbreviation patterns match first order; the tactics that substitute leave the
  assumption theorems without the substituted equations as hidden hypotheses, so that the case
  splits and `GEN_TAC` choose HOL4's names; the simplification uses HOL4's rewrite maker (a rule
  with a variable only on its right side is used as `(l = r) <=> T`, an iff whose left side is an
  equation also flipped) and HOL4's default rewrites (the arithmetic rewrites with `MIN`, `MAX`,
  `DIV`, `MOD` and subtraction, shifts by 0, integer casts of numerals, `NOT_IMP`,
  `x IN set_of_list l` as `MEM x l`, `CHR n` as a character literal, the unwinding of `!`),
  `ARITH_ss` normalises linear sums, and `GVS`, `GVS_ASM` and `RW` eliminate the greater variable
  of an equation of two variables (HOL4's orient).
- Since update 018 also as in HOL4: the strong induction theorems of `cake_inductive` have HOL4's
  form (see Writing definitions and statements), so the HOL4 proofs that use them carry over
  directly; `QBY` is HOL4's by (the strip of the new fact may close the goal or split it);
  `HOL4_INDUCT_TAC` and `HOL4_INDUCT_ON` leave the arguments of a case that no induction hypothesis
  mentions quantified (`!h. P (h::t)`), and `HOL4_INDUCT_TAC` renames an induction variable that is
  also free in an assumption; `CASES_ON`, `QCASES_ON` and `NAMED_CASES_ON` first free a variable
  that the goal's leading quantifiers bind, and `QCASES_ON` types its term by the goal's subterms
  when the goal's free variables do not; `TOP_CASE_TAC`, `CASE_TAC`, `FULL_CASE_TAC` and
  `EVERY_CASE_TAC` end with HOL4's tidy-up of the goal (`bool_ss` and the case rewrites: trivial
  lets reduced, `?y. y = t /\ P y` unwound); `IRULE` is HOL4's irule (`IRULE_CANON`: one goal, the
  conjunction of the antecedents, those with variables of their own grouped under existentials, in
  HOL4's order up to the names of constants, see below); the simplification renames a bound variable
  that is free in the context before it simplifies under it (`x` becomes `x'`), tries the strict
  congruences (`SIMPL`, `SIMPR`, the one of `Abbrev`) before the others, and gets the assumptions as
  `ASSUME`s of their conclusions, so their free variables are fixed; `ARITH_ss` tries all the
  arithmetic facts of the context when those that share atoms with a relation do not decide it, a
  contradiction among them included, and puts a numeral factor first (`2 * n`); `RW` breaks up the
  assumptions `~T` and `~F`; the default simpset has HOL4's `EXCLUDED_MIDDLE`, the size definitions
  of the datatypes and HOL4's pred_set rewrites with their `X_applied` forms; the evaluation of the
  CF tactics unfolds `EL n l` only for a numeral or `SUC` index (HOL4's `EL_restricted`), as HOL4's
  `the_compset` does, and knows every `type_num` constant of the semantics.
- The kit's fresh variables are named `_v1`, `_v2`, ... after the terms they must avoid (the
  scheme of HOL Light's genvars in its pull request #219), not after a counter of the session, so
  the kit's tactics give the same names in every session (`NAMED_CASES_ON "p" ["a _ c"]` gives
  `(a,_v1,c)`); none of these names reaches a stored theorem.
- The behaviour of update 015 is the legacy mode: `cake_with_legacy_kit (fun () -> ...)` runs a
  computation with that kit. The translator's internal proofs (see Translations), the kit's own
  automation (`TERM_TAC`, the proofs inside `cake_def`, `ONELINE`, `FULL_RES_TAC`, `SAME_RUN_TAC`)
  and four top-level rules whose stored statements depend on the simplifier's normal form
  (`do_app_cases`, `constrain_op_success`, `SEVPAUX_thunk_op_cases`, `cat_spec`) run in it; proofs
  do not. For proofs written for the old behaviour the kit keeps it under other names:
  `ASM_EXISTS_SEARCH_TAC` (the earlier `ASM_EXISTS_TAC`: witnesses for as many conjuncts as
  possible, the matched ones dropped) and `RES_TAC_SINGLE`, `IMP_RES_TAC_SINGLE` (one order of
  conjunctive antecedents, much faster than `RES_CANON` for many conjuncts); `RVEQ_TAC` and
  `VAR_EQ_TAC` keep the earlier orientation (the left variable of an equation of two variables
  goes), and `HOL4_RVEQ_TAC` and `HOL4_VAR_EQ_TAC` are HOL4's rveq and VAR_EQ_TAC. The steps of
  update 018 towards HOL4 (above) are made in the default mode only: the legacy mode, and with it
  the translator, the kit's own automation and those four rules, behaves as before (apart from the
  names of fresh variables), and the new tactics work in either mode.
- HOL4's names for the new variables of case splits (`h` and `t` for a list, `x` for an option, `n`
  for a number, `q` and `r` for a pair, for another datatype the first letter of each argument's
  type) are opt-in, per file: `cake_hol4_case_names ()` at its start. Fifteen files use them:
  `ArrayProof`, `HashtableProof`, `ListProof`, `UnsafeProof`, `cfDiv_part2_p1` and `_p2`, and, since
  update 019, `TextIOProof_p1`, `_p2`, `_p3`, `_p5`, `_p6`, `SexpProg_part2`,
  `MarshallingProg_part2`, `wordcountProg` and `cfMonad`; edits there see HOL4's names. The other
  files keep `define_type`'s `a0`, `a1`, ..., which their proofs use.
- Differences from HOL4 that a porter must know: `NOT_ss` is opt-in (of its rules only `NOT_IMP` is
  in the default simpset); `LIST_EQ_ss` is opt-in; HOL4's `NORMEQ_ss` is not adopted (an assumption
  `0 = t` rewrites `0`: write such facts as `t = 0`), and `diminish_srw_ss` knows only the fragments
  `ABBREV` and `NORMEQ`; `ARITH_ss` does not decide a whole leftover linear formula as HOL4's does,
  and it moves numeral factors but does not sort other products (HOL4's `MUL_CANON_CONV` does); the
  default simpset lacks HOL4's pred_set rewrites about constants defined after the kit (`count`,
  `COMPL`, ...) and those whose statement HOL Light's sets library does not have; `COOPER_TAC` is
  for goals without quantifiers (HOL Light's `Examples/cooper.ml` decides all of Presburger
  arithmetic); there is no counterpart of HOL4's `EVAL_TAC` (HOL Light's `EVAL_TAC` is another
  tactic): rewrite with the definitions involved; `CASES_ON` does not split an integer as HOL4's
  `Cases_on` does (with `INT_NUM_CASES`): split with `INT_NUM_CASES` itself; an assumption theorem
  whose free variables are in none of its hypotheses (from `ASSUME_TAC` of a theorem with free
  variables) acts as a general rule for `IRULE_AT`, where HOL4's assumptions fix their variables
  (use `IRULE_AT pos o ASSUME o concl`; the simplification fixes them, as HOL4's); HOL Light renames
  a bound variable only against variables of the same name and type, so nested bound variables can
  be named `x`, `x'` and `x` (of another type) where HOL4 has `x`, `x'` and `x''`; the port loads
  with HOL Light's `type_invention_error` set (`src/prelude.ml`), so a bound variable whose type
  nothing fixes, also a vacuous one, needs a type annotation in the term of a tactic; `RW` with
  `FUN_EQ_THM` (HOL4's `rw [FUN_EQ_THM]`) on an equation of sets can leave more goals than HOL4's:
  use `EXTENSION` there; `IRULE` and `IRULE_AT` order the antecedents (and the renaming tactics
  their bindings of terms of equal size) by HOL Light's constant names, so where the port renamed a
  constant that heads an antecedent (`ml_CHAR` for `CHAR`, names with a theory prefix such as
  `TextIOProof_OUTSTREAM`) the order of the new goal can differ from HOL4's: follow the goal rather
  than the order of HOL4's `conj_tac` and `qexists_tac` steps (the CF tools' own irule orders as
  HOL4's).
- Quoted terms of the string-quoted tactics are OCaml strings: a backslash followed by a space
  is a space, so write `/\\` for conjunction (the kit reads a lone `/` as `/\` when the string
  does not typecheck otherwise, with a warning), and `\\n` for a lambda over `n`.
- The kit's `FS` simplifies the assumptions oldest first and `RFS` newest first: HOL4's fs takes
  the newest first, so HOL4's fs corresponds to `RFS` and its rfs to `FS`. At one term the
  rewrites of the context come first, the newest assumption first, then the listed theorems in
  their order, then the simpset's own, as in HOL4; `ONCE th` is used once for each assumption and
  once on the goal in `FS` and `RFS` (HOL4's fs and rfs), once per call in the other tactics.
- Theorems that HOL4 marks `[simp]` are added to the project simpset with `cake_add_simps`
  when later proofs rely on them. The project simpset is per file, as HOL4's srw_ss is per theory:
  a file sees the registrations of its `needs` closure, so in an interactive session call
  `cake_begin "path/of/file.ml";;` (relative to `src/`) after loading the prerequisites, and the
  simplifier sees the rules the file gets when it is loaded.
- The kit's simplifier tactics use HOL Light's simplifier without its `satisfy_prover` (part of
  `basic_ss` since November 2026), as HOL4's default simpsets have no `SATISFY_ss`. HOL Light's
  own `SIMP_TAC` and `ASM_SIMP_TAC` keep it.
- HOL Light's `SIMP_CONV`, `SIMP_TAC`, `ASM_SIMP_TAC` and the other names of its simplifier are
  HOL Light's own: the kit does not redefine them. The kit's tactics (`SIMP`, `FS`, `RFS`, `GVS`,
  `GS`, `RW`) run HOL Light's simplifier with the kit's strategy, which renames a bound variable
  named like a free variable of the context before it simplifies under it, as HOL4's simplifier
  does (the legacy mode gives up the rewriting with the old name at once instead), and stops a
  rewrite chain that returns to a term it passed; `CAKE_SIMP_TAC`, `CAKE_ASM_SIMP_TAC` and
  `CAKE_SIMPLIFY_CONV` are HOL Light's `SIMP_TAC`, `ASM_SIMP_TAC` and `SIMPLIFY_CONV` on that
  strategy, for the goals on which HOL Light's simplifier does not terminate. `CAKE_REWRITE_TAC`,
  `CAKE_REWRITE_CONV` and `CAKE_REWRITE_RULE` rewrite with the case-constant equations of the
  kit's datatypes as well as HOL Light's basic rewrites.

## Translations
- The proof-producing translator (`src/translator/ml_translatorLib.ml`, HOL4's
  ml_translatorLib), the monadic translator (`src/translator/monadic/`), the program state of
  `src/translator/ml_progLib.ml` (HOL4's ml_progLib) and the CakeML parser of the basis
  scripts (`src/translator/ml_parseLib.ml`: `add_cakeml` and `process_topdecs` parse CakeML
  text by evaluating CakeML's verified lexer and parser with `Compute`) follow HOL4's
  algorithms step by step: the same certificate theorems, refinement invariants and generated
  names, so that the basis and Candle scripts port one to one.
- HOL Light has no theory database: the translator keeps its state in OCaml tables, and a
  translation file starts with `translation_extends "THY";;` (or `translation_reset ();;`) and
  ends with `finalise_translation ();;`.
- The theorems the translator saves (HOL4's save_thm: `f_v_thm`, `f_side_def`, ...) are kept by
  name, `tr_fetch "f_v_thm"` giving the newest save of the name (HOL4's fetch in the saving
  script), and by translation and name, `tr_fetch_thy "ListProg" "map_1_v_thm"` giving HOL4's
  `ListProg.map_1_v_thm`; the translation is the base name of the translation file. Several
  translations save theorems of the same name (`map_1_v_thm` is saved by `ListProg`, `SetProg`,
  `MapProg`, `VectorProg` and `ml_hol_kernel_funsProg`): write `tr_fetch_thy` where the HOL4
  script names the theory. The CF tactics (`xspec`, `xapp`, `xlet_auto`) find a translator
  specification in every translation that the current file loads, in the order of HOL4's
  `DB.matchp`, as HOL4 sees every theory of the ancestry.
- The translator's own uses of the kit (its simplifications, tactics and definitions, also in the
  monadic translator and in `ml_prog`'s two top-level rules) run in the kit's legacy mode
  (`cake_with_legacy_kit`, see Proofs), so that the certificates, side conditions and side
  definitions are those of update 015 whatever the kit's default behaviour. Proofs in translation
  files (side conditions, `update_precondition` goals) use the kit as it is. New translator code
  wraps the whole body of each function that calls the kit in `cake_with_legacy_kit (fun () ->
  ...)`, so that building its tactics and running them are both in legacy mode.
- Generated names are HOL4's: per translated function `f` the closure `f_v` with `f_v_def`,
  the certificate `f_v_thm`, the side condition `f_side` with `f_side_def`; per registered type
  the refinement invariant `FOO_TYPE` with `FOO_TYPE_def`; ml_progLib's abbreviations
  `THY_env_N` and `THY_st_N`. All files share one session, so if a generated name is taken,
  every name generated for that function gets the theory name as a prefix
  (`ListProg_filter_v`: sptree has `filter_v`), and a side-condition constant made a second
  time under the same HOL4 name becomes `THY_f_side` (`StringProg_collate_aux_side`; the
  theorem keeps HOL4's name). `doc/reserved_generated.tsv` lists the generated names that
  later files use. The translator takes the HOL4 names of the port's types and constants from two
  tables of `src/translator/ml_translatorSyntax.ml`, generated from `doc/names.tsv` (types) and
  `doc/ident_map.tsv` (the constants, constructors and fields whose HOL Light names differ from
  HOL4's): `UnsafeProg_vsub` is HOL4's `vsub`, so its translation makes `vsub_v`, `vsub_v_thm`
  and `vsub_side`.
- The CakeML identifiers (the names of values, constructors and modules in generated programs)
  are HOL4's, whatever the HOL Light names: `doc/ident_map.tsv` maps the HOL Light names that
  differ back to them.
- Pattern matching is translated from the case constants (`ty_CASE`): nested patterns give
  nested one-level `Mat` expressions, where HOL4's PMATCH route gives one `Mat` with nested
  patterns (PMATCH is not ported). The Candle kernel's code differs from HOL4's in this way in
  27 functions; the theorems about it keep HOL4's statements.
- HOL Light gives no value to the cases that no clause of a definition covers: a partial
  function's certificate has the precondition `pattern_complete`, as HOL4's has when TFL's
  definition contains `ARB`. Bound variables that the translator invents are named
  `v1`, `v2`, ... (HOL4's names contain a session counter). HOL4's `case v of () => e` is
  `one_CASE v e`.
- The translator numbers the arguments of a translated function from the right, HOL4's from the
  left (HOL Light's `GEN_ALL` quantifies in order of first occurrence, HOL4's by name), which shows
  in the certificates whose preconditions name the arguments: `mlbasicsProg`'s `mod_1_v_thm` is
  `ml_PRECONDITION (~(v1 = &0)) ==> (ml_Eq ml_INT v2 --> ml_Eq ml_INT v1 --> ml_INT)
  integer_int_mod mod_1_v`, with the dividend `v2`, where HOL4's has the dividend `v1` and the
  divisor `v2`. The CF tactic `xapp` orders its existentials as HOL4's does (`?H2 v2 v1`), so for
  such a certificate with two arguments HOL4's witnesses are given in the other order.
- The certificates of `MapProg` have the type variables of the port's definitions (`K` and `A`
  for the key and value types of `mlmap`) where HOL4's have `'a` and `'b`; where the existentials
  of `xapp` clash with the types of a goal, instantiate the specification's types first
  (`INST_TYPE`).
- The CF heap notation keeps HOL4's infixes where HOL Light's lexer takes them (`*+`, `==>>`,
  `==+>`, `~~>>`, `~~>`); HOL4's `==v>`, `==e>`, `==f>`, `==d>` are the constants
  `SEP_IMPPOSTv`, `SEP_IMPPOSTe`, `SEP_IMPPOSTf`, `SEP_IMPPOSTd`.
- `src/translator/ml_progSyntaxOkLib.ml` proves `prog_syntax_ok` of a program by evaluation, as
  HOL4 does with EVAL: `ml_prog_syntax_ok_rule th`, for the definition `th` of a program constant
  (`|- c = [d1; ...; dn]`), gives `|- prog_syntax_ok c` (the program term is not rewritten), and
  `ML_PROG_SYNTAX_OK_CONV` is the evaluation itself. The `*_semantics_prog` examples and
  `candle_prover_semantics` use it.
- Comments of the translator, basis and CF files refer to the design decisions of these parts
  of the port: D2 (a basis script that mixes CakeML code with CF specifications is ported as
  two files: `XProg.ml`, the code part, and `XProg_part2.ml`, which loads later with the rest:
  the CF specifications, or for `DoubleProg` the lemmas that need `binary_ieeeProps`; in the
  same way `characteristic/cfDiv.ml` declares the function `repeat`, and `cfDiv_part2.ml`, in
  two parts `cfDiv_part2_p1.ml` and `cfDiv_part2_p2.ml`, has the theory of `cfDivScript.sml`),
  D4 (the CakeML identifiers are HOL4's), D5 (pattern matching is translated from the case
  constants; PMATCH is not ported), D6 (`rat` is a subtype of `real`), D8 (the corollary
  `semantics_thm_strong` without the hypothesis `prog_syntax_ok candle_code`).
