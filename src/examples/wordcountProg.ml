(* ========================================================================= *)
(* wordcountProg: port of HOL4 examples/wordcountProgScript.sml (CakeML      *)
(* v3479).  Simple wordcount program, to demonstrate use of CF.  The         *)
(* implementation is very far from optimal efficiency: it reads in all the  *)
(* lines from the file, then splits them into words, then takes the lengths *)
(* of those word lists.  A more efficient implementation is possible even  *)
(* in CakeML.                                                                *)
(*                                                                           *)
(* The headline wordcount_semantics is HOL4's theorem, with its free        *)
(* variables quantified; its statement is the OCaml term                     *)
(* wordcount_semantics_statement of wordcount_semantics_statement.ml, which *)
(* loads this file first (the statement mentions wordcount_prog, defined    *)
(* here by prove_sem_thm) and ends with the check, failing loudly           *)
(* otherwise, that the theorem has no hypotheses and that its conclusion is *)
(* alpha-equivalent to the statement term.                                   *)
(*                                                                           *)
(* Notes on the rendering (as in helloProg.ml, echoProg.ml, catProg.ml):     *)
(* - HOL4's Quote add_cakeml blocks are add_cakeml_at with HOL4's source     *)
(*   positions (lines 26 and 62).                                            *)
(* - HOL4's fetch_v NAME (get_ml_prog_state()) is the closure constant       *)
(*   NAME_v; app is cfApp_app, &P is set_sep_cond P, star is STAR, () is    *)
(*   one, add_stdout fs s is TextIOProof_add_stdo 1 "stdout" fs s, the      *)
(*   mlstring literal is implode of the string, concat is mlstring_concat,  *)
(*   mlint toString is toString, fs.numchars is IO_fs_numchars fs,          *)
(*   lines_of is fsFFIProps_lines_of, stdin_content is                       *)
(*   TextIOProof_stdin_content, hasFreeFD fs is written out (fsFFIProps).    *)
(* - HOL4's temp_delsimps of NORMEQ_CONV: the kit has no such conversion in *)
(*   its simpset.                                                            *)
(* ========================================================================= *)

needs "misc/misc.ml";;
needs "basis/basis_ffiLib.ml";;
needs "translator/ml_progLib.ml";;
needs "translator/ml_translatorLib.ml";;
needs "translator/ml_translator.ml";;
needs "translator/ml_parseLib.ml";;
needs "basis/basisProg.ml";;
needs "basis/basisFunctionsLib.ml";;
needs "characteristic/cfApp.ml";;
needs "characteristic/cfHeapsBase.ml";;
needs "characteristic/xcf_lib.ml";;
needs "characteristic/cfTacticsLib.ml";;
needs "characteristic/cfLetAutoLib.ml";;
needs "basis/fsFFI.ml";;
needs "basis/fsFFIProps.ml";;
needs "basis/CommandLineProof.ml";;
needs "basis/TextIOProg.ml";;
needs "basis/TextIOProof_p1.ml";;
needs "basis/TextIOProof_p6.ml";;
needs "basis/basis_ffi.ml";;
needs "examples/splitwords.ml";;

type_invention_error := true;;

translation_extends "basisProg";;

let wc_lines_def = cake_def
  `wc_lines lines = SUM (MAP ((LENGTH:(mlstring)list->num) o splitwords) lines)`;;

let _ = translate splitwords_def;;
let _ = translate wc_lines_def;;

(* HOL4: TODO: move *)
add_cakeml_at (26,18) {|
  fun inputLinesFrom fnameopt =
    case fnameopt of
      None => Some (TextIO.inputLinesStdIn #"\n")
    | Some fname => TextIO.inputLinesFile #"\n" fname;
|};;

(* HOL4's unabbrev_all_tac and qunabbrev_tac for the named abbreviations    *)
(* (the kit has none): each equation t = v of ABBREV_TAC, v one of the      *)
(* names, substituted back and removed                                       *)
let EX1AUX_WC_UNABBREV_TAC (names:string list) : tactic =
  REPEAT (FIRST_X_ASSUM (SUBST_ALL_TAC o SYM o
    check (fun th -> let c = concl th in is_eq c && is_var (rhs c) &&
                     mem (fst (dest_var (rhs c))) names)));;

(* HOL4's script step by step.  The char literal #"\n" of the program is     *)
(* HOL Light's ASCII literal here, the lemmas lines_of_gen_lines_of and      *)
(* all_lines_file_gen_all_lines_file are stated with CHR 10 (the port's      *)
(* convention for HOL4's #"\n"): their forms with the literal, by            *)
(* ml_parseLib's MLP_CHR_CONV, are given to HOL4's fs and to the simp after  *)
(* xsimpl; first_x_assum                                                     *)
(* (irule_at Any) is FIRST_X_ASSUM (IRULE_AT Any)                            *)
let inputLinesFrom_spec = prove
 (CASE_TERM
  `OPTION_TYPE FILENAME fo fov /\
   (IS_SOME fo ==>
    CARD (set_of_list (MAP FST (IO_fs_infds fs))) < MIN (IO_fs_maxFD fs) (256 EXP 8)) /\
   (IS_NONE fo ==> ?text. TextIOProof_stdin_content fs = SOME text) ==>
   cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) inputLinesFrom_v
     [fov] (STDIO fs)
     (POSTv sv. set_sep_cond (OPTION_TYPE (LIST_TYPE STRING_TYPE)
        (if IS_SOME fo ==> inFS_fname fs (THE fo)
         then SOME (match fo with
                      NONE -> fsFFIProps_lines_of (implode (THE (TextIOProof_stdin_content fs)))
                    | SOME f -> all_lines_file fs f)
         else NONE) sv) STAR
        STDIO (if IS_SOME fo then fs else fastForwardFD fs 0))`,
  REPEAT STRIP_TAC THEN xcf "inputLinesFrom" (get_ml_prog_state ()) THEN
  QCASES_ON "fo" THEN RFS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"] THEN xmatch THENL
   [xlet_auto THEN xsimpl THEN
    xcon THEN xsimpl THEN
    RFS[ARITH_LIN_ss; CONV_RULE (ONCE_DEPTH_CONV MLP_CHR_CONV) lines_of_gen_lines_of];
    ALL_TAC] THEN
  xapp THEN xsimpl THEN
  FIRST_X_ASSUM (IRULE_AT Any) THEN
  SIMP[ARITH_LIN_ss] THEN
  FIRST_X_ASSUM (IRULE_AT Any) THEN
  xsimpl THEN
  SIMP[ARITH_LIN_ss; CONV_RULE (ONCE_DEPTH_CONV MLP_CHR_CONV) all_lines_file_gen_all_lines_file]);;
let _ = cf_save_spec "wordcountProg" "inputLinesFrom_spec" inputLinesFrom_spec;;

add_cakeml_at (62,18) {|
  fun wordcount u =
      case inputLinesFrom
             (case CommandLine.arguments() of [fname] => Some fname | _ => None)
      of Some lines =>
        (TextIO.print (Int.toString (wc_lines lines)); TextIO.output1 TextIO.stdOut #" ";
         TextIO.print (Int.toString (List.length lines)); TextIO.output1 TextIO.stdOut #"\n")
|};;

let wordcount_precond_def = cake_def
  `wordcount_precond cl fs contents fs' <=>
     match cl with
       [_; fname] ->
         CARD (set_of_list (MAP FST (IO_fs_infds fs))) < MIN (IO_fs_maxFD fs) (256 EXP 8) /\
         (?ino. ALOOKUP (IO_fs_files fs) fname = SOME ino /\
                ALOOKUP (IO_fs_inode_tbl fs) (File ino) = SOME contents /\
                fs' = fs)
     | _ ->
         TextIOProof_stdin_content fs = SOME contents /\
         fs' = fastForwardFD fs 0`;;

(* HOL4's variable name contens kept *)
let wordcount_precond_numchars = prove
 (`wordcount_precond cl fs contens fs' ==> IO_fs_numchars fs' = IO_fs_numchars fs`,
  RW[wordcount_precond_def] THEN EVERY_CASE_TAC THEN RFS[ARITH_LIN_ss]);;

(* HOL4's script step by step. Renderings: Cases_on with HOL4's names h, t,  *)
(* t' is NAMED_CASES_ON (the kit's CASES_ON names a0, a1); reverse conj_tac  *)
(* >- t is CONJ_TAC THENL [ALL_TAC; t]; HOL4's EVAL_TAC on the validate_pat  *)
(* side conditions of xmatch is the CF compset's eval_tac (cfTacticsLib), on *)
(* OPTION_TYPE NONE (a constructor value) the rewriting with                 *)
(* OPTION_TYPE_def; Abbr, qunabbrev_tac and unabbrev_all_tac are             *)
(* EX1AUX_WC_UNABBREV_TAC; metis_tac with the assumptions is ASM_MESON_TAC;  *)
(* the two xlet_auto on Int.toString are xlet_auto_spec with IntProg's       *)
(* certificate toString_v_thm (TOOL ISSUE: the translator's saved theorem    *)
(* tostring_v_thm of IntProg is replaced in ml_translatorLib's table by the  *)
(* one of the same name of RatProg, so xlet_auto finds no specification for  *)
(* tostring_v; HOL4's DB keeps both). The end of the proof: after the string *)
(* normalisation (toString_thm, strcat_def, concat_def, wc_lines_def,        *)
(* chr_to_str_def) the two sides are APPEND terms of other shapes than       *)
(* HOL4's (its qmatch_abbrev_tac s1 ++ " " ++ s2 = t1 ++ " " ++ t2 and the   *)
(* suffices s1 = t1 /\ s2 = t2), so the suffices is stated on the two counts *)
(* (the arguments of num_to_dec_string) and proved by rewriting; HOL4's rveq *)
(* and its two conjuncts follow                                              *)
let wordcount_spec = prove
 (`wordcount_precond cl fs contents fs'
   ==>
   cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) wordcount_v
     [uv] (STDIO fs STAR COMMANDLINE cl)
     (POSTv uv. set_sep_cond (UNIT_TYPE one uv) STAR
                STDIO (TextIOProof_add_stdo 1 "stdout" fs'
                  (mlstring_concat [toString (&(LENGTH (TOKENS isSpace contents)));
                                    implode " ";
                                    toString (&(LENGTH (splitlines contents)));
                                    implode "\n"])) STAR
                COMMANDLINE cl)`,
  SIMP[ARITH_LIN_ss; mlstring_concat_def] THEN
  STRIP_TAC THEN
  xcf "wordcount" (get_ml_prog_state ()) THEN
  xlet_auto THENL [xcon THEN xsimpl; ALL_TAC] THEN
  xlet_auto THENL [xsimpl; ALL_TAC] THEN
  QCASES_ON "wfcl cl" THENL [ALL_TAC; FS[ARITH_LIN_ss; COMMANDLINE_def] THEN xpull] THEN
  QCASES_ON "STD_streams fs" THENL [ALL_TAC; RFS[ARITH_LIN_ss; STDIO_def] THEN xpull] THEN
  xlet ("POSTv fov. set_sep_cond (OPTION_TYPE FILENAME " ^
        "(match TL cl with [fname] -> SOME fname | _ -> NONE) fov) STAR " ^
        "COMMANDLINE cl STAR STDIO fs")
  THENL
   [xmatch THEN
    RFS[ARITH_LIN_ss; wfcl_def] THEN
    NAMED_CASES_ON "cl" ["";"h t"] THEN RFS[ARITH_LIN_ss] THEN
    NAMED_CASES_ON "t" ["";"h' t'"] THEN RFS[ARITH_LIN_ss; LIST_TYPE_def] THENL
     [CONJ_TAC THENL [ALL_TAC; eval_tac THEN RW[]] THEN
      CONJ_TAC THENL [ALL_TAC; eval_tac THEN RW[]] THEN
      xcon THEN xsimpl THEN
      REWRITE_TAC[tr_fetch "OPTION_TYPE_def"];
      ALL_TAC] THEN
    NAMED_CASES_ON "t'" ["";"h'' t''"] THEN RFS[ARITH_LIN_ss; LIST_TYPE_def] THENL
     [CONJ_TAC THENL [ALL_TAC; eval_tac THEN RW[]] THEN
      xcon THEN
      xsimpl THEN
      RW[tr_fetch "OPTION_TYPE_def"] THEN
      RW[FILENAME_def] THEN
      RFS[ARITH_LIN_ss; validArg_def];
      ALL_TAC] THEN
    CONJ_TAC THENL [ALL_TAC; eval_tac THEN RW[]] THEN
    CONJ_TAC THENL [ALL_TAC; eval_tac THEN RW[]] THEN
    xcon THEN
    xsimpl THEN
    RW[tr_fetch "OPTION_TYPE_def"];
    ALL_TAC] THEN
  xlet_auto THENL
   [xsimpl THEN
    RFS[ARITH_LIN_ss; wordcount_precond_def; wfcl_def] THEN
    NAMED_CASES_ON "cl" ["";"h t"] THEN RFS[ARITH_LIN_ss] THEN
    NAMED_CASES_ON "t" ["";"h' t'"] THEN RFS[ARITH_LIN_ss] THEN
    NAMED_CASES_ON "t'" ["";"h'' t''"] THEN RFS[ARITH_LIN_ss];
    ALL_TAC] THEN
  MATCH_ASMSUB_ABBREV_TAC "OPTION_TYPE _ fo fov" THEN
  MATCH_ASMSUB_ABBREV_TAC "OPTION_TYPE _ so sv" THEN
  QBY "?lines. so = SOME lines"
    (RFS[ARITH_LIN_ss; wordcount_precond_def; wfcl_def] THEN
     NAMED_CASES_ON "cl" ["";"h t"] THEN RFS[ARITH_LIN_ss] THEN
     EX1AUX_WC_UNABBREV_TAC ["so"] THEN SIMP[ARITH_LIN_ss] THEN
     SIMP[ARITH_LIN_ss; IS_SOME_EXISTS] THEN
     EX1AUX_WC_UNABBREV_TAC ["fo"] THEN SIMP[ARITH_LIN_ss] THEN
     SIMP([ARITH_LIN_ss] @ [case_eq "list"]) THEN
     STRIP_TAC THEN RFS[ARITH_LIN_ss] THEN
     SIMP[ARITH_LIN_ss; inFS_fname_def]) THEN
  EX1AUX_WC_UNABBREV_TAC ["so"] THEN RFS[ARITH_LIN_ss] THEN
  xmatch THEN RFS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"] THEN
  CONJ_TAC THENL [ALL_TAC; eval_tac THEN RFS[ARITH_LIN_ss]] THEN
  xlet_auto THENL [xsimpl; ALL_TAC] THEN
  xlet_auto_spec (Some (cf_spec `:FFI` Translator_spec toString_v_thm)) THENL [xsimpl; ALL_TAC] THEN
  xlet_auto THENL [xsimpl; ALL_TAC] THEN
  MATCH_GOALSUB_ABBREV_TAC "STDIO fs''" THEN
  xlet_auto_spec (Some (SPEC `fs'':IO_fs` (GEN `fs:IO_fs` output1_stdout_spec))) THENL
   [xsimpl; ALL_TAC] THEN
  xlet_auto THENL [xsimpl; ALL_TAC] THEN
  xlet_auto_spec (Some (cf_spec `:FFI` Translator_spec toString_v_thm)) THENL [xsimpl; ALL_TAC] THEN
  xlet_auto THENL [xsimpl; ALL_TAC] THEN
  xapp_spec output1_stdout_spec THEN xsimpl THEN
  EX1AUX_WC_UNABBREV_TAC ["fs''"] THEN
  CONV_TAC (GEN_REWRITE_CONV I [SWAP_EXISTS_THM]) THEN
  MATCH_GOALSUB_ABBREV_TAC "STDIO fs''" THEN
  QEXISTS_TAC "fs''" THEN xsimpl THEN
  EX1AUX_WC_UNABBREV_TAC ["fs''"] THEN SIMP[ARITH_LIN_ss] THEN
  DEP_REWRITE_TAC[GEN_ALL add_stdo_o] THEN
  REPEAT (CONJ_TAC THENL
    [ASM_MESON_TAC[STD_streams_add_stdout; STD_streams_stdout; STD_streams_fastForwardFD;
                   ARITH_RULE `~(0 = 1) /\ ~(0 = 2)`];
     ALL_TAC]) THEN
  MATCH_GOALSUB_ABBREV_TAC "STDIO (_ output) ==>> STDIO (_ output') STAR cf_GC" THEN
  SUFF_TAC `output:mlstring = output'` THENL
   [EX1AUX_WC_UNABBREV_TAC ["fo"] THEN
    RFS([ARITH_LIN_ss; wordcount_precond_def; IS_SOME_EXISTS] @ [case_eq "list"]) THEN
    NAMED_CASES_ON "cl" ["";"h t"] THEN RFS[ARITH_LIN_ss; wfcl_def] THEN
    RW[] THEN RFS[ARITH_LIN_ss] THEN RVEQ_TAC THEN xsimpl THEN
    NAMED_CASES_ON "t" ["";"h' t'"] THEN RFS[ARITH_LIN_ss] THEN xsimpl THEN
    NAMED_CASES_ON "t'" ["";"h'' t''"] THEN RFS[ARITH_LIN_ss] THEN xsimpl;
    ALL_TAC] THEN
  EX1AUX_WC_UNABBREV_TAC ["output"; "output'"] THEN SIMP[ARITH_LIN_ss] THEN
  RFS[ARITH_LIN_ss; toString_thm; strcat_def; mlstring_concat_def] THEN
  SIMP[ARITH_LIN_ss; wc_lines_def; chr_to_str_def] THEN
  QSUFFICES_BY ("SUM (MAP (LENGTH o splitwords) lines) = LENGTH (TOKENS isSpace contents) /\\ " ^
                "LENGTH lines = LENGTH (splitlines contents)")
    (STRIP_TAC THEN ASM_REWRITE_TAC[GSYM APPEND_ASSOC; APPEND]) THEN
  RVEQ_TAC THEN
  CONJ_TAC THENL
   [ALL_TAC;
    SIMP[ARITH_LIN_ss; all_lines_file_def; fsFFIProps_lines_of_def] THEN
    RFS[ARITH_LIN_ss; wordcount_precond_def] THEN
    NAMED_CASES_ON "cl" ["";"h t"] THEN RFS[ARITH_LIN_ss; wfcl_def] THEN
    NAMED_CASES_ON "t" ["";"h' t'"] THEN RFS[ARITH_LIN_ss] THEN
    NAMED_CASES_ON "t'" ["";"h'' t''"] THEN RFS[ARITH_LIN_ss]] THEN
  SIMP[ARITH_LIN_ss; GSYM MAP_MAP_o; GSYM LENGTH_FLAT] THEN
  RFS[ARITH_LIN_ss; wordcount_precond_def] THEN
  NAMED_CASES_ON "cl" ["";"h t"] THEN RFS[ARITH_LIN_ss; wfcl_def] THEN
  NAMED_CASES_ON "t" ["";"h' t'"] THEN RFS[ARITH_LIN_ss] THEN
  TRY (NAMED_CASES_ON "t'" ["";"h'' t''"] THEN RFS[ARITH_LIN_ss]) THEN
  SIMP[ARITH_LIN_ss; all_lines_file_def; splitwords_lines_of; splitwords_def;
       TOKENS_eq_tokens_sym]);;

(* HOL4's steps as hello_whole_prog_spec's (helloProg.ml); disch_then        *)
(* assume_tac is DISCH_TAC, pop_assum (assume_tac o SYM) is POP_ASSUM        *)
(* (ASSUME_TAC o SYM)                                                        *)
let wordcount_whole_prog_spec = prove
 (`wordcount_precond cl fs contents fs'
   ==>
   whole_prog_spec wordcount_v cl fs NONE
     ((=) (TextIOProof_add_stdo 1 "stdout" fs'
             (mlstring_concat [toString (&(LENGTH (TOKENS isSpace contents)));
                               implode " ";
                               toString (&(LENGTH (splitlines contents)));
                               implode "\n"])))`,
  DISCH_TAC THEN
  IMP_RES_TAC wordcount_precond_numchars THEN
  POP_ASSUM (ASSUME_TAC o SYM) THEN
  SIMP[whole_prog_spec_def] THEN
  ABBREV_TAC `fs1 = TextIOProof_add_stdo 1 "stdout" fs'
                      (mlstring_concat [toString (&(LENGTH (TOKENS isSpace contents)));
                                        implode " ";
                                        toString (&(LENGTH (splitlines contents)));
                                        implode "\n"])` THEN
  QEXISTS_TAC "fs1" THEN
  QPAT_X_ASSUM "_ = fs1" (SUBST1_TAC o SYM) THEN
  SIMP[GSYM add_stdo_with_numchars; with_same_numchars] THEN
  MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] (MATCH_MP app_wgframe (UNDISCH wordcount_spec))) THEN
  xsimpl);;

(* HOL4: Theorem wordcount_semantics = prove_sem_thm "wordcount"             *)
(* "wordcount_prog" wordcount_whole_prog_spec; its free variables quantified *)
(* in the order of their first occurrence (cl, fs, contents, fs', ext)       *)
let wordcount_semantics =
  GENL [`cl:(mlstring)list`; `fs:IO_fs`; `contents:(char)list`; `fs':IO_fs`;
        `ext:ffiname->(mlstring)list#IO_fs->byte list->byte list->
             ((mlstring)list#IO_fs)oracle_result`]
    (prove_sem_thm "wordcount" "wordcount_prog" wordcount_whole_prog_spec);;

(* the program constant made by prove_sem_thm (HOL4 wordcount_prog_def; the *)
(* printer shows its right side as <the program wordcount_prog>)            *)
let wordcount_prog_def = ml_prog_fetch "wordcount_prog_def";;

finalise_translation ();;
