(* ========================================================================= *)
(* helloProg: port of HOL4 examples/helloProgScript.sml (CakeML v3479).      *)
(* Hello World example, printing to standard output.                        *)
(*                                                                           *)
(* The headline hello_semantics is HOL4's theorem, with its free variables  *)
(* quantified; its statement is the OCaml term hello_semantics_statement of *)
(* hello_semantics_statement.ml (with the notions it uses and the files     *)
(* that define them).  That file loads this one first (the statement        *)
(* mentions hello_prog, defined here by prove_sem_thm) and ends with the    *)
(* check, failing loudly otherwise, that the theorem has no hypotheses and  *)
(* that its conclusion is alpha-equivalent to the statement term.           *)
(*                                                                           *)
(* Notes on the rendering:                                                   *)
(* - HOL4's Quote add_cakeml block is add_cakeml_at with HOL4's source       *)
(*   position (line 12), so that the locations in the program are HOL4's.   *)
(* - HOL4's script-level val st is EX1AUX_st; ^(fetch_v "hello" st) is the   *)
(*   closure constant hello_v; app is cfApp_app, &P is set_sep_cond P, star *)
(*   is STAR, () is one, add_stdout fs s is TextIOProof_add_stdo 1 "stdout"  *)
(*   fs s, the mlstring literal is implode of the string, fs with numchars  *)
(*   := l is IO_fs_numchars_fupd (combin_K l) fs.                            *)
(* - hello_whole_prog_spec: a local workaround for a kit issue and HOL4's    *)
(*   Abbr and MP_CANON in HOL Light terms (comment there).                   *)
(* - HOL4's val name, code_const_name and spec are written in the call of   *)
(*   prove_sem_thm (no OCaml bindings of such common names).                 *)
(* ========================================================================= *)

needs "misc/misc.ml";;
needs "basis/basis_ffiLib.ml";;
needs "translator/ml_progLib.ml";;
needs "translator/ml_translatorLib.ml";;
needs "translator/ml_parseLib.ml";;
needs "basis/basisProg.ml";;
needs "basis/basisFunctionsLib.ml";;
needs "characteristic/cfApp.ml";;
needs "characteristic/cfHeapsBase.ml";;
needs "characteristic/xcf_lib.ml";;
needs "characteristic/cfTacticsLib.ml";;
needs "basis/fsFFI.ml";;
needs "basis/TextIOProof_p1.ml";;
needs "basis/basis_ffi.ml";;

type_invention_error := true;;

translation_extends "basisProg";;

add_cakeml_at (12,18) {|
  fun hello u = TextIO.print "Hello World!\n"
|};;

let EX1AUX_st = get_ml_prog_state ();;

let hello_spec = prove
 (`cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) hello_v
     [Conv NONE []]
     (STDIO fs)
     (POSTv uv. set_sep_cond (UNIT_TYPE one uv) STAR
                STDIO (TextIOProof_add_stdo 1 "stdout" fs (implode "Hello World!\n")))`,
  xcf "hello" EX1AUX_st THEN xapp THEN xsimpl);;

(* HOL4: qmatch_goalsub_abbrev_tac with the pattern fs1 = _ with numchars   *)
(* := _.  The kit's MATCH_GOALSUB_ABBREV_TAC rejects this match, since the  *)
(* wildcard's term contains the bound fs': here the abbreviation that       *)
(* HOL4's tactic makes, by                                                  *)
(* ABBREV_TAC.  HOL4's Abbr fs1 in the simp list: the abbreviation          *)
(* substituted back and removed (HOL4's simp uses the assumptions, so it    *)
(* must not stay).  HOL4's MP_CANON: the antecedents conjoined              *)
(* (REWRITE_RULE[IMP_IMP]; the free variables p and fs of hello_spec stay   *)
(* free, so that match_mp_tac leaves ?H2 as in HOL4)                         *)
let hello_whole_prog_spec = prove
 (`whole_prog_spec hello_v cl fs NONE
     ((=) (TextIOProof_add_stdo 1 "stdout" fs (implode "Hello World!\n")))`,
  RW[whole_prog_spec_def] THEN
  ABBREV_TAC `fs1 = TextIOProof_add_stdo 1 "stdout" fs (implode "Hello World!\n")` THEN
  QEXISTS_TAC "fs1" THEN
  QPAT_X_ASSUM "_ = fs1" (SUBST1_TAC o SYM) THEN
  SIMP[GSYM add_stdo_with_numchars; with_same_numchars] THEN
  MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] (MATCH_MP app_wgframe hello_spec)) THEN
  xsimpl);;

(* HOL4: Theorem hello_semantics = prove_sem_thm name code_const_name spec, *)
(* with name = "hello", code_const_name = "hello_prog" and spec =            *)
(* hello_whole_prog_spec; its free variables quantified (cl, fs, ext)        *)
let hello_semantics =
  GENL [`cl:(mlstring)list`; `fs:IO_fs`;
        `ext:ffiname->(mlstring)list#IO_fs->byte list->byte list->
             ((mlstring)list#IO_fs)oracle_result`]
    (prove_sem_thm "hello" "hello_prog" hello_whole_prog_spec);;

(* the program constant made by prove_sem_thm (HOL4 hello_prog_def; the     *)
(* printer shows its right side as <the program hello_prog>)                *)
let hello_prog_def = ml_prog_fetch "hello_prog_def";;

finalise_translation ();;
