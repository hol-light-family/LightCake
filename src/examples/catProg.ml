(* ========================================================================= *)
(* catProg: port of HOL4 examples/catProgScript.sml (CakeML v3479).          *)
(* cat program example: concatenate and print lines from files.  Simple     *)
(* version that operates one character at a time.                           *)
(*                                                                           *)
(* The headline cat_semantics_thm is HOL4's theorem, with its free          *)
(* variables quantified; its statement is the OCaml term                     *)
(* cat_semantics_thm_statement of cat_semantics_thm_statement.ml, which     *)
(* loads this file first (the statement mentions cat_prog, defined here by  *)
(* prove_sem_thm) and ends with the check, failing loudly otherwise, that   *)
(* the theorem has no hypotheses and that its conclusion is alpha-          *)
(* equivalent to the statement term.                                         *)
(*                                                                           *)
(* Notes on the rendering (as in helloProg.ml and echoProg.ml):              *)
(* - HOL4's Quote add_cakeml blocks are add_cakeml_at with HOL4's source     *)
(*   positions (lines 16, 23, 30, 34, 40).                                   *)
(* - HOL4's script-level val st is EX1AUX_cat_st; app is cfApp_app, &P is   *)
(*   set_sep_cond P, star is STAR, () is one, add_stdout fs s is            *)
(*   TextIOProof_add_stdo 1 "stdout" fs s, INSTREAM_STR is                   *)
(*   TextIOProof_INSTREAM_STR, the mlstring literal is implode of the        *)
(*   string, toString of a character is chr_to_str, fs.files is             *)
(*   IO_fs_files fs, fs.inode_tbl is IO_fs_inode_tbl fs, hasFreeFD fs is     *)
(*   written out (fsFFIProps), concat is mlstring_concat.                    *)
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

type_invention_error := true;;

translation_extends "basisProg";;

add_cakeml_at (16,18) {|
  fun print_stream is =
    case TextIO.input1 is of
      None => ()
    | Some c => (TextIO.output1 TextIO.stdOut c; print_stream is)
|};;

add_cakeml_at (23,18) {|
  fun do_onefile fname = let
    val is = TextIO.openIn fname
  in print_stream is; TextIO.closeIn is end
|};;

(* Prints one file, ignoring it if it does not exist. *)
add_cakeml_at (30,18) {|
  fun cat1 f = do_onefile f handle TextIO.BadFileName => ()
|};;

add_cakeml_at (34,18) {|
  fun cat fnames = case fnames of
    [] => ()
  | f::fs => (do_onefile f; cat fs)
|};;

add_cakeml_at (40,18) {|
  fun cat_main _ = cat (CommandLine.arguments())
|};;

let EX1AUX_cat_st = get_ml_prog_state ();;

(* HOL4's unabbrev_all_tac for the named abbreviations (the kit has none):  *)
(* each equation t = v of ABBREV_TAC, v one of the names, substituted back  *)
(* and removed                                                               *)
let EX1AUX_CAT_UNABBREV_TAC (names:string list) : tactic =
  REPEAT (FIRST_X_ASSUM (SUBST_ALL_TAC o SYM o
    check (fun th -> let c = concl th in is_eq c && is_var (rhs c) &&
                     mem (fst (dest_var (rhs c))) names)));;

(* HOL4's script step by step (renderings as in echoProg.ml: Induct_on and   *)
(* Induct are HOL4_INDUCT_ON and HOL4_INDUCT_TAC, qexistsl is QEXISTS_TAC of *)
(* each witness, drule_then assume_tac is DRULE_THEN ASSUME_TAC, the empty   *)
(* string literal is the empty list ""); the specs proved here are saved for *)
(* xapp under HOL4's theory and names (cf_save_spec, HOL4's theorem DB)      *)
let print_stream_spec = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) is fs fd s.
     cfApp_app p print_stream_v [is]
       (STDIO fs STAR TextIOProof_INSTREAM_STR fd is s fs)
       (POSTv u.
          STDIO (TextIOProof_add_stdo 1 "stdout" (fastForwardFD fs fd) (implode s)) STAR
          TextIOProof_INSTREAM_STR fd is "" (fastForwardFD fs fd) STAR
          set_sep_cond (UNIT_TYPE one u))`,
  HOL4_INDUCT_ON "s" THEN REPEAT STRIP_TAC THEN
  xcf "print_stream" EX1AUX_cat_st THENL
   [ONCE_REWRITE_TAC[STDIO_STD_streams] THEN xpull THEN
    DRULE INSTREAM_STR_fd_neq THEN DISCH_THEN (fun th -> ONCE_REWRITE_TAC[th]) THEN xpull THEN
    xlet ("POSTv chv. SEP_EXISTS k. STDIO (forwardFD fs fd k) STAR " ^
          "TextIOProof_INSTREAM_STR fd is \"\" (forwardFD fs fd k) STAR " ^
          "set_sep_cond (OPTION_TYPE ml_CHAR NONE chv)") THENL
     [xapp_spec input1_spec_str THEN
      MAP_EVERY QEXISTS_TAC ["set_sep_emp"; "\"\""; "fs"; "fd"] THEN xsimpl;
      ALL_TAC] THEN
    GVS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"] THEN
    xmatch THEN xcon THEN xsimpl THEN
    SIMP[ARITH_LIN_ss] THEN
    DEP_REWRITE_TAC[add_stdout_nil; STD_streams_fastForwardFD] THEN xsimpl THEN
    SIMP[ARITH_LIN_ss; INSTREAM_STR_fastForwardFD];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[STDIO_STD_streams] THEN xpull THEN
  DRULE INSTREAM_STR_fd_neq THEN DISCH_THEN (fun th -> ONCE_REWRITE_TAC[th]) THEN xpull THEN
  RENAME_TAC ["TextIOProof_INSTREAM_STR _ _ (CONS c rest)"] THEN
  xlet ("POSTv chv. SEP_EXISTS k. STDIO (forwardFD fs fd k) STAR " ^
        "TextIOProof_INSTREAM_STR fd is rest (forwardFD fs fd k) STAR " ^
        "set_sep_cond (OPTION_TYPE ml_CHAR (SOME c) chv)") THENL
   [xapp_spec input1_spec_str THEN
    MAP_EVERY QEXISTS_TAC ["set_sep_emp"; "CONS c rest"; "fs"; "fd"] THEN xsimpl;
    ALL_TAC] THEN
  GVS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"] THEN
  xmatch THEN
  xlet ("POSTv uv. set_sep_cond (UNIT_TYPE one uv) STAR " ^
        "STDIO (TextIOProof_add_stdo 1 \"stdout\" (forwardFD fs fd k) (chr_to_str c)) STAR " ^
        "TextIOProof_INSTREAM_STR fd is rest (forwardFD fs fd k)") THENL
   [xapp_spec output1_stdOut_spec THEN
    MAP_EVERY QEXISTS_TAC
      ["TextIOProof_INSTREAM_STR fd is rest (forwardFD fs fd k)"; "forwardFD fs fd k"; "c"] THEN
    SIMP[ARITH_LIN_ss] THEN xsimpl;
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[INSTREAM_STR_get_file_content] THEN xpull THEN
  xapp THEN
  MAP_EVERY QEXISTS_TAC
    ["set_sep_emp";
     "TextIOProof_add_stdo 1 \"stdout\" (forwardFD fs fd k) (chr_to_str c)"; "fd"] THEN
  xsimpl THEN
  QBY "STD_streams (forwardFD fs fd k)"
    (DEP_REWRITE_TAC[STD_streams_forwardFD] THEN SIMP[ARITH_LIN_ss]) THEN
  QBY "STD_streams (fastForwardFD fs fd)"
    (DEP_REWRITE_TAC[STD_streams_fastForwardFD] THEN SIMP[ARITH_LIN_ss]) THEN
  CONJ_TAC THENL
   [DEP_REWRITE_TAC[INSTREAM_STR_add_stdout] THEN SIMP[ARITH_LIN_ss] THEN xsimpl; ALL_TAC] THEN
  CONJ_TAC THENL
   [DEP_REWRITE_TAC[STD_streams_add_stdout] THEN SIMP[ARITH_LIN_ss]; ALL_TAC] THEN
  DEP_REWRITE_TAC[GSYM add_stdout_fastForwardFD] THEN
  CONJ_TAC THENL [SIMP[ARITH_LIN_ss]; ALL_TAC] THEN
  DEP_REWRITE_TAC[fastForwardFD_forwardFD] THEN
  CONJ_TAC THENL [SIMP[ARITH_LIN_ss]; ALL_TAC] THEN
  DRULE STD_streams_stdout THEN STRIP_TAC THEN
  DRULE_THEN ASSUME_TAC add_stdo_o THEN SIMP[ARITH_LIN_ss] THEN
  SIMP[ARITH_LIN_ss; implode_cons_str] THEN xsimpl THEN
  DEP_REWRITE_TAC[INSTREAM_STR_add_stdout] THEN
  SIMP[ARITH_LIN_ss] THEN xsimpl);;
let _ = cf_save_spec "catProg" "print_stream_spec" print_stream_spec;;

(* drule_all_then assume_tac is DRULE_ALL then DISCH_TAC (the kit has no     *)
(* DRULE_ALL_THEN); the names fd1, fs1, fs2 are HOL4's subscripted ones;     *)
(* unabbrev_all_tac is EX1AUX_CAT_UNABBREV_TAC of the three abbreviations  *)
let do_onefile_spec = prove
 (`FILENAME fnm fnv /\
   CARD (set_of_list (MAP FST (IO_fs_infds fs))) < MIN (IO_fs_maxFD fs) (256 EXP 8)
   ==>
   cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) do_onefile_v [fnv]
     (STDIO fs)
     (POSTve
       (\u. SEP_EXISTS content.
              set_sep_cond (UNIT_TYPE one u) STAR
              set_sep_cond (file_content fs fnm = SOME content) STAR
              STDIO (TextIOProof_add_stdo 1 "stdout" fs (implode content)))
       (\e. set_sep_cond (BadFileName_exn e) STAR
            set_sep_cond (~inFS_fname fs fnm) STAR
            STDIO fs))`,
  REPEAT STRIP_TAC THEN xcf "do_onefile" EX1AUX_cat_st THEN
  ONCE_REWRITE_TAC[STDIO_consistentFS] THEN xpull THEN
  ONCE_REWRITE_TAC[STDIO_STD_streams] THEN xpull THEN
  DRULE_THEN ASSUME_TAC STD_streams_nextFD THEN
  DRULE_THEN ASSUME_TAC nextFD_maxFD THEN
  QCASES_ON "inFS_fname fs fnm" THENL
   [DRULE_ALL inFS_fname_file_content_SOME THEN STRIP_TAC THEN
    RENAME_TAC ["file_content _ _ = SOME content"] THEN
    DRULE_ALL validFileFD_nextFD THEN DISCH_TAC THEN
    xlet_auto_spec (Some openIn_spec_str) THENL [xsimpl; ALL_TAC] THEN
    MATCH_GOALSUB_ABBREV_TAC "TextIOProof_INSTREAM_STR fd1 _ _ fs1" THEN
    xlet ("POSTv u. STDIO (TextIOProof_add_stdo 1 \"stdout\" (fastForwardFD fs1 fd1) " ^
          "(implode content)) STAR TextIOProof_INSTREAM_STR fd1 is \"\" (fastForwardFD fs1 fd1) " ^
          "STAR set_sep_cond (UNIT_TYPE one u)") THENL
     [xapp THEN MAP_EVERY QEXISTS_TAC ["set_sep_emp"; "content"; "fs1"; "fd1"] THEN xsimpl;
      ALL_TAC] THEN
    xapp_spec closeIn_spec_str THEN xsimpl THEN
    MATCH_GOALSUB_ABBREV_TAC "STDIO fs2" THEN
    MAP_EVERY QEXISTS_TAC ["set_sep_emp"; "\"\""; "fs2"; "fd1"] THEN xsimpl THEN
    EX1AUX_CAT_UNABBREV_TAC ["fs2"; "fs1"; "fd1"] THEN SIMP[ARITH_LIN_ss] THEN
    CONJ_TAC THENL
     [DEP_REWRITE_TAC[INSTREAM_STR_add_stdout; STD_streams_fastForwardFD;
                      STD_streams_openFileFS] THEN
      xsimpl;
      ALL_TAC] THEN
    DEP_REWRITE_TAC[STD_streams_add_stdout] THEN
    SIMP[ARITH_LIN_ss; consistentFS_add_stdout] THEN
    DEP_REWRITE_TAC[add_stdout_fastForwardFD; STD_streams_openFileFS] THEN
    SIMP[ARITH_LIN_ss; GSYM add_stdo_ADELKEY; openFileFS_ADELKEY_nextFD] THEN
    xsimpl;
    ALL_TAC] THEN
  xlet_auto_spec (Some openIn_STDIO_spec) THENL [xsimpl; ALL_TAC] THEN
  xsimpl);;
let _ = cf_save_spec "catProg" "do_onefile_spec" do_onefile_spec;;

let file_contents_def = cake_def
  `file_contents fnm fs =
     implode (THE (ALOOKUP (IO_fs_inode_tbl fs) (File (THE (ALOOKUP (IO_fs_files fs) fnm)))))`;;

(* HOL4's fsFFITheory.inode_distinct is distinctness "inode"; metis_tac with *)
(* the assumptions is ASM_MESON_TAC                                          *)
let file_contents_add_stdout = prove
 (`STD_streams fs ==>
   file_contents fnm (TextIOProof_add_stdo 1 "stdout" fs out) = file_contents fnm fs`,
  RW[file_contents_def; TextIOProof_add_stdo_def; TextIOProof_up_stdo_def; fsFFI_fsupdate_def] THEN
  CASE_TAC THEN CASE_TAC THEN
  SIMP[ARITH_LIN_ss; AFUPDKEY_ALOOKUP] THEN
  TOP_CASE_TAC THEN RW[] THEN
  ASM_MESON_TAC[STD_streams_def; option_INJ; PAIR; FST; distinctness "inode"]);;

let catfiles_string_def = cake_def
  `catfiles_string fs fns = mlstring_concat (MAP (\fnm. file_contents fnm fs) fns)`;;

(* HOL4 [local].  Renderings: fs with HOL4's srw_ss, which has NOT_ss, is   *)
(* RFS with the NOT_ss marker; HOL4's res_tac closes the goal when a        *)
(* resolvent contradicts an assumption (CHECK_ASSUME_TAC), the kit's RES_TAC *)
(* not: ASM_MESON_TAC[] after it; SimpR (==>>) in the simp list             *)
(* (the simplification of the right side of the entailment only) is         *)
(* CAKE_SIMP_CONV on that side, with the assumptions (the kit has no SimpR) *)
let cat_spec0 = prove
 (`!fns fnsv fs.
     LIST_TYPE FILENAME fns fnsv /\
     ALL (inFS_fname fs) fns /\
     CARD (set_of_list (MAP FST (IO_fs_infds fs))) < MIN (IO_fs_maxFD fs) (256 EXP 8)
     ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) cat_v [fnsv]
       (STDIO fs)
       (POSTv u. set_sep_cond (UNIT_TYPE one u) STAR
                 STDIO (TextIOProof_add_stdo 1 "stdout" fs (catfiles_string fs fns)))`,
  HOL4_INDUCT_TAC THEN REPEAT STRIP_TAC THEN xcf "cat" EX1AUX_cat_st THEN
  RFS[ARITH_LIN_ss; LIST_TYPE_def] THEN
  (QCASES_ON "STD_streams fs" THENL [ALL_TAC; RFS[ARITH_LIN_ss; STDIO_def] THEN xpull]) THENL
   [xmatch THEN xret THEN SIMP[ARITH_LIN_ss; catfiles_string_def; file_contents_def] THEN
    IMP_RES_TAC STD_streams_stdout THEN IMP_RES_TAC add_stdo_nil THEN xsimpl;
    ALL_TAC] THEN
  QCASES_ON "consistentFS fs" THENL
   [ALL_TAC;
    RFS[ARITH_LIN_ss; STDIO_def; IOFS_def; wfFS_def] THEN xpull THEN
    RFS[ARITH_LIN_ss; NOT_ss; consistentFS_def] THEN RES_TAC THEN ASM_MESON_TAC[]] THEN
  xmatch THEN
  progress inFS_fname_ALOOKUP_EXISTS THEN
  xlet_auto_spec (Some (SPEC_ALL do_onefile_spec)) THENL [xsimpl; xsimpl; ALL_TAC] THEN
  xapp THEN xsimpl THEN
  RW[catfiles_string_def] THEN
  MATCH_GOALSUB_ABBREV_TAC "STDIO fs0" THEN
  CONV_TAC (GEN_REWRITE_CONV I [SWAP_EXISTS_THM]) THEN QEXISTS_TAC "fs0" THEN xsimpl THEN
  IMP_RES_TAC STD_streams_stdout THEN IMP_RES_TAC add_stdo_o THEN
  QPAT_X_ASSUM "_ = fs0" (SUBST_ALL_TAC o SYM) THEN SIMP[ARITH_LIN_ss] THEN
  ASM (fun asms -> CONV_TAC (RAND_CONV (CAKE_SIMP_CONV
         (ARITH_LIN_ss :: ONCE file_contents_def :: concat_cons :: asms)))) [] THEN
  SIMP[ARITH_LIN_ss; file_contents_add_stdout] THEN xsimpl THEN
  GVS([ARITH_LIN_ss; file_content_def] @ all_case_eqs ()) THEN xsimpl);;

(* HOL4: cat_spec0 |> SIMP_RULE (srw_ss()) [] *)
let cat_spec = CAKE_SIMP_RULE [] cat_spec0;;
let _ = cf_save_spec "catProg" "cat_spec" cat_spec;;

let catfile_string_def = cake_def
  `catfile_string fs fnm =
     if inFS_fname fs fnm then file_contents fnm fs else implode ""`;;

let cat1_spec = prove
 (`!fnm fnmv.
     FILENAME fnm fnmv /\
     CARD (set_of_list (MAP FST (IO_fs_infds fs))) < MIN (IO_fs_maxFD fs) (256 EXP 8) ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) cat1_v [fnmv]
       (STDIO fs)
       (POSTv u. set_sep_cond (UNIT_TYPE one u) STAR
                 STDIO (TextIOProof_add_stdo 1 "stdout" fs (catfile_string fs fnm)))`,
  REPEAT STRIP_TAC THEN xcf "cat1" EX1AUX_cat_st THEN
  xhandle ("POSTve (\\u. SEP_EXISTS content. set_sep_cond (UNIT_TYPE one u) STAR " ^
           "set_sep_cond (file_content fs fnm = SOME content) STAR " ^
           "STDIO (TextIOProof_add_stdo 1 \"stdout\" fs (implode content))) " ^
           "(\\e. set_sep_cond (BadFileName_exn e) STAR set_sep_cond (~inFS_fname fs fnm) STAR " ^
           "STDIO fs)") THEN
  RFS[ARITH_LIN_ss] THENL
   [xapp THEN RFS[ARITH_LIN_ss];
    xsimpl THEN REPEAT STRIP_TAC THEN
    GVS([ARITH_LIN_ss; file_content_def] @ all_case_eqs ()) THEN
    IMP_RES_TAC ALOOKUP_SOME_inFS_fname THEN
    SIMP[ARITH_LIN_ss; catfile_string_def; file_contents_def] THEN xsimpl;
    ALL_TAC] THEN
  RFS[ARITH_LIN_ss; BadFileName_exn_def] THEN xcases THEN xret THEN xsimpl THEN
  SIMP[ARITH_LIN_ss; catfile_string_def] THEN
  QCASES_ON "STD_streams fs" THENL [ALL_TAC; RFS[ARITH_LIN_ss; STDIO_def] THEN xsimpl] THEN
  IMP_RES_TAC STD_streams_stdout THEN IMP_RES_TAC add_stdo_nil THEN xsimpl);;
let _ = cf_save_spec "catProg" "cat1_spec" cat1_spec;;

(* HOL4's Cases_on cl names the head and tail h, t, the kit's a0, a1; the   *)
(* later steps do not use the names; EVERY_MAP and EVERY_MEM are            *)
(* hol4/list.ml's                                                            *)
let cat_main_spec = prove
 (`ALL (inFS_fname fs) (TL cl) /\
   CARD (set_of_list (MAP FST (IO_fs_infds fs))) < MIN (IO_fs_maxFD fs) (256 EXP 8)
   ==>
   cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) cat_main_v
     [Conv NONE []]
     (STDIO fs STAR COMMANDLINE cl)
     (POSTv uv. set_sep_cond (UNIT_TYPE one uv) STAR
                (STDIO (TextIOProof_add_stdo 1 "stdout" fs (catfiles_string fs (TL cl))) STAR
                 COMMANDLINE cl))`,
  STRIP_TAC THEN xcf "cat_main" EX1AUX_cat_st THEN
  xmatch THEN
  xlet_auto THENL [xcon THEN xsimpl; ALL_TAC] THEN
  QCASES_ON "wfcl cl" THENL [ALL_TAC; SIMP[ARITH_LIN_ss; COMMANDLINE_def] THEN xpull] THEN
  RFS[ARITH_LIN_ss; wfcl_def] THEN
  xlet_auto THENL [xsimpl; ALL_TAC] THEN
  xapp THEN
  cf_instantiate THEN
  xsimpl THEN
  RFS[ARITH_LIN_ss; EVERY_MAP; EVERY_MEM] THEN
  MATCH_MP_TAC LIST_TYPE_mono THEN
  SIMP[ARITH_LIN_ss; MAP_TL; NULL_EQ] THEN
  cf_instantiate THEN
  QCASES_ON "cl" THEN RFS[ARITH_LIN_ss] THEN
  SIMP[ARITH_LIN_ss; MEM_MAP; FILENAME_def; PULL_EXISTS] THEN
  RFS[ARITH_LIN_ss; validArg_def; EVERY_MEM]);;
let _ = cf_save_spec "catProg" "cat_main_spec" cat_main_spec;;

(* as hello_whole_prog_spec (helloProg.ml): the ABBREV_TAC workaround for    *)
(* the kit's MATCH_GOALSUB_ABBREV_TAC, Abbr as substitution plus removal,    *)
(* MP_CANON as REWRITE_RULE[IMP_IMP]; disch_then assume_tac is DISCH_TAC     *)
let cat_whole_prog_spec = prove
 (`ALL (inFS_fname fs) (TL cl) /\
   CARD (set_of_list (MAP FST (IO_fs_infds fs))) < MIN (IO_fs_maxFD fs) (256 EXP 8) ==>
   whole_prog_spec cat_main_v cl fs NONE
     ((=) (TextIOProof_add_stdo 1 "stdout" fs (catfiles_string fs (TL cl))))`,
  DISCH_TAC THEN
  SIMP[whole_prog_spec_def] THEN
  ABBREV_TAC `fs1 = TextIOProof_add_stdo 1 "stdout" fs (catfiles_string fs (TL cl))` THEN
  QEXISTS_TAC "fs1" THEN
  QPAT_X_ASSUM "_ = fs1" (SUBST1_TAC o SYM) THEN
  SIMP[GSYM add_stdo_with_numchars; with_same_numchars] THEN
  MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] (MATCH_MP app_wgframe (UNDISCH cat_main_spec))) THEN
  xsimpl);;

(* HOL4: Theorem cat_semantics_thm = prove_sem_thm "cat_main" "cat_prog"   *)
(* cat_whole_prog_spec; its free variables quantified in the order of their *)
(* first occurrence (fs, cl, ext)                                            *)
let cat_semantics_thm =
  GENL [`fs:IO_fs`; `cl:(mlstring)list`;
        `ext:ffiname->(mlstring)list#IO_fs->byte list->byte list->
             ((mlstring)list#IO_fs)oracle_result`]
    (prove_sem_thm "cat_main" "cat_prog" cat_whole_prog_spec);;

(* the program constant made by prove_sem_thm (HOL4 cat_prog_def; the       *)
(* printer shows its right side as <the program cat_prog>)                  *)
let cat_prog_def = ml_prog_fetch "cat_prog_def";;

finalise_translation ();;
