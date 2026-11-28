(* ========================================================================= *)
(* echoProg: port of HOL4 examples/echoProgScript.sml (CakeML v3479).        *)
(* echo program example: print the command line arguments.                  *)
(*                                                                           *)
(* The headline echo_semantics is HOL4's theorem, with its free variables   *)
(* quantified; its statement is the OCaml term echo_semantics_statement of  *)
(* echo_semantics_statement.ml (with the notions it uses and the files that *)
(* define them).  That file loads this one first (the statement mentions    *)
(* echo_prog, defined here by prove_sem_thm) and ends with the check,       *)
(* failing loudly otherwise, that the theorem has no hypotheses and that    *)
(* its conclusion is alpha-equivalent to the statement term.                *)
(*                                                                           *)
(* Notes on the rendering (as in helloProg.ml):                              *)
(* - HOL4's Quote add_cakeml block is add_cakeml_at with HOL4's source       *)
(*   position (line 12), so that the locations in the program are HOL4's.   *)
(* - HOL4's script-level val st is EX1AUX_echo_st; ^(fetch_v "echo" st) is  *)
(*   the closure constant echo_v; app is cfApp_app, &P is set_sep_cond P,  *)
(*   star is STAR, () is one, add_stdout fs s is TextIOProof_add_stdo 1     *)
(*   "stdout" fs s, the mlstring literal is implode of the string, s1 ^ s2  *)
(*   is strcat s1 s2, fs with numchars := l is IO_fs_numchars_fupd          *)
(*   (combin_K l) fs.                                                        *)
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
needs "characteristic/cfLetAutoLib.ml";;
needs "basis/fsFFI.ml";;
needs "basis/CommandLineProof.ml";;
needs "basis/TextIOProof_p1.ml";;
needs "basis/basis_ffi.ml";;

type_invention_error := true;;

translation_extends "basisProg";;

add_cakeml_at (12,18) {|
  fun echo u =
      let
        val cl = CommandLine.arguments ()
        val cls = String.concatWith " " cl
        val ok = TextIO.print cls
      in TextIO.output1 TextIO.stdOut #"\n" end
|};;

let EX1AUX_echo_st = get_ml_prog_state ();;

(* HOL4's script step by step; HOL4's tactics as the kit and the CF tools    *)
(* write them: Cases_on t >- tac is QCASES_ON "t" THENL [tac; ALL_TAC], with *)
(* reverse the other order; >- is THENL [t; ALL_TAC]; fs is                 *)
(* the kit's RFS and simp its SIMP (with ARITH_LIN_ss, HOL4's arithmetic);   *)
(* instantiate is cf_instantiate; SWAP_EXISTS_CONV is the rewrite with      *)
(* SWAP_EXISTS_THM at the top (HOL Light has no SWAP_EXISTS_CONV);           *)
(* unabbrev_all_tac (one abbreviation, fs') is its equation substituted     *)
(* back and removed (the kit has no unabbrev_all_tac)                        *)
let echo_spec = prove
 (`cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) echo_v
     [Conv NONE []]
     (STDIO fs STAR COMMANDLINE cl)
     (POSTv uv. set_sep_cond (UNIT_TYPE one uv) STAR
                STDIO (TextIOProof_add_stdo 1 "stdout" fs
                         (strcat (concatWith (implode " ") (TL cl)) (implode "\n"))) STAR
                COMMANDLINE cl)`,
  xcf "echo" EX1AUX_echo_st THEN
  QCASES_ON "~STD_streams fs" THENL [RFS[ARITH_LIN_ss; STDIO_def] THEN xpull; ALL_TAC] THEN
  xlet_auto THENL [xcon THEN xsimpl; ALL_TAC] THEN
  QCASES_ON "wfcl cl" THENL [ALL_TAC; RFS[ARITH_LIN_ss; COMMANDLINE_def] THEN xpull] THEN
  QBY "~NULL cl" (RFS[ARITH_LIN_ss; wfcl_def; NULL_EQ]) THEN
  xlet_auto THENL [xsimpl; ALL_TAC] THEN
  xlet_auto THENL [xsimpl; ALL_TAC] THEN
  xlet ("POSTv uv. set_sep_cond (UNIT_TYPE one uv) STAR COMMANDLINE cl STAR " ^
        "STDIO (TextIOProof_add_stdo 1 \"stdout\" fs (concatWith (implode \" \") (TL cl)))")
  THENL
   [xapp THEN xsimpl THEN cf_instantiate THEN xsimpl THEN
    QEXISTS_TAC "COMMANDLINE cl" THEN xsimpl THEN
    QEXISTS_TAC "fs" THEN xsimpl;
    ALL_TAC] THEN
  xapp_spec output1_stdout_spec THEN xsimpl THEN
  MATCH_GOALSUB_ABBREV_TAC "STDIO fs'" THEN
  CONV_TAC (GEN_REWRITE_CONV I [SWAP_EXISTS_THM]) THEN QEXISTS_TAC "fs'" THEN
  QPAT_X_ASSUM "_ = fs'" (SUBST_ALL_TAC o SYM) THEN
  xsimpl THEN RFS[ARITH_LIN_ss] THEN
  IMP_RES_TAC STD_streams_stdout THEN
  SIMP[ARITH_LIN_ss; chr_to_str_def] THEN
  IMP_RES_TAC add_stdo_o THEN xsimpl);;

(* as hello_whole_prog_spec (helloProg.ml): HOL4's qmatch_goalsub_abbrev_tac *)
(* with the pattern fs1 = _ with numchars := _ is rejected by the kit's      *)
(* MATCH_GOALSUB_ABBREV_TAC (the wildcard's term contains the bound fs'):    *)
(* the abbreviation it makes, by                                             *)
(* ABBREV_TAC; Abbr fs1 in the simp list is the abbreviation substituted     *)
(* back and removed; MP_CANON is REWRITE_RULE[IMP_IMP] (the free variables   *)
(* of echo_spec stay free, so that match_mp_tac leaves ?H2 as in HOL4)       *)
let echo_whole_prog_spec = prove
 (`whole_prog_spec echo_v cl fs NONE
     ((=) (TextIOProof_add_stdo 1 "stdout" fs
             (strcat (concatWith (implode " ") (TL cl)) (implode "\n"))))`,
  RW[whole_prog_spec_def] THEN
  ABBREV_TAC `fs1 = TextIOProof_add_stdo 1 "stdout" fs
                      (strcat (concatWith (implode " ") (TL cl)) (implode "\n"))` THEN
  QEXISTS_TAC "fs1" THEN
  QPAT_X_ASSUM "_ = fs1" (SUBST1_TAC o SYM) THEN
  SIMP[GSYM add_stdo_with_numchars; with_same_numchars] THEN
  MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] (MATCH_MP app_wgframe echo_spec)) THEN
  xsimpl);;

(* HOL4: Theorem echo_semantics = prove_sem_thm "echo" "echo_prog"           *)
(* echo_whole_prog_spec; its free variables quantified (cl, fs, ext)         *)
let echo_semantics =
  GENL [`cl:(mlstring)list`; `fs:IO_fs`;
        `ext:ffiname->(mlstring)list#IO_fs->byte list->byte list->
             ((mlstring)list#IO_fs)oracle_result`]
    (prove_sem_thm "echo" "echo_prog" echo_whole_prog_spec);;

(* the program constant made by prove_sem_thm (HOL4 echo_prog_def; the      *)
(* printer shows its right side as <the program echo_prog>)                 *)
let echo_prog_def = ml_prog_fetch "echo_prog_def";;

finalise_translation ();;
