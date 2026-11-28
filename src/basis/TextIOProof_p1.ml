(* ========================================================================= *)
(* TextIOProof_p1: port of HOL4 basis/TextIOProofScript.sml (CakeML v3479),  *)
(* part 1 of 6 (HOL4 lines 1-1776): proofs about the code in                 *)
(* the TextIO module.  The heap predicates IOFS and STDIO, the refinement    *)
(* invariants FILENAME, FD, INSTREAM, OUTSTREAM, REF_NUM and                 *)
(* INSTREAM_BUFFERED, the standard streams (stdo, up_stdo, add_stdo, stdin), *)
(* and the specifications raw_openIn .. print_err (all that helloProg       *)
(* needs).  Parts 2-6 follow in HOL4's order.                                *)
(*                                                                           *)
(* Plain layer: the theorems whose HOL4 proofs use no CF                    *)
(* tactic (xcf, xapp, xlet, xsimpl, ...; hclean, hchange). CF layer: the    *)
(* 20 specifications proved with the CF tools in HOL4                       *)
(* (raw_openIn_spec .. print_err_spec, EvalM_print), with HOL4's statements *)
(* and HOL4's tactic scripts                                                *)
(* step by step; each local difference from HOL4's step has a comment at    *)
(* the step. The helper tactics of the                                      *)
(* CF layer have the prefix BAS6SAUX_ (the section before raw_openIn_spec). *)
(* Every spec is registered for xapp with cf_save_spec (HOL4 save_thm;      *)
(* xapp looks them up in HOL4's order).                                     *)
(*                                                                           *)
(* Notation (as in fsFFIProps.ml and cfHeapsBase.ml): record fields          *)
(* IO_fs_infds fs, ..., updates IO_fs_infds_fupd (HOL4 fs with infds        *)
(* updated_by f is IO_fs_infds_fupd f fs, with numchars := ll is            *)
(* IO_fs_numchars_fupd (combin_K ll) fs); HOL4's star on heap predicates is *)
(* STAR, its ampersand and cond are set_sep_cond, emp is set_sep_emp; IO,   *)
(* IOx, W8ARRAY, REF are cf_IO, cf_IOx, cf_W8ARRAY, cf_REF; the mlstring    *)
(* literal of HOL4 (French quotes) is implode of the string, s1 ^ s2 is     *)
(* strcat s1 s2, toString of a character is chr_to_str; HOL4's #"c" is CHR  *)
(* of its code; n2w is word, w2n val, word8 byte; the option monad syntax    *)
(* is written out.  HOL4's Overloads are written out where they are used:   *)
(* stdout = TextIOProof_stdo 1 "stdout", stderr = TextIOProof_stdo 2         *)
(* "stderr", up_stdout = TextIOProof_up_stdo 1, up_stderr =                  *)
(* TextIOProof_up_stdo 2, add_stdout = TextIOProof_add_stdo 1 "stdout",     *)
(* add_stderr = TextIOProof_add_stdo 2 "stderr", hasFreeFD fs = CARD        *)
(* (set_of_list (MAP FST (IO_fs_infds fs))) < MIN (IO_fs_maxFD fs) (256 EXP *)
(* 8) (fsFFIProps), TypeStamp_InstreamBuffered = TypeStamp (implode         *)
(* "InstreamBuffered") 35.  Names from doc/names.tsv: stdo,                 *)
(* up_stdo, add_stdo, stdin, up_stdin, get_stdin, FD, INSTREAM, OUTSTREAM,  *)
(* the INSTREAM_BUFFERED predicates, print and print_err have the prefix   *)
(* TextIOProof_.                                                             *)
(* The model operations of fsFFI have the prefix fsFFI_ (fsFFI_fsupdate,    *)
(* fsFFI_get_file_content, ...), fsFFIProps' line functions fsFFIProps_.     *)
(* - HOL4's temp_delsimps of NORMEQ_CONV and TAKE_LENGTH_ID_rwt2: the kit   *)
(*   has no file-local deletion; the proofs here do not rely on it.          *)
(* - HOL4 [simp] theorems are registered with cake_add_simps after them;    *)
(*   HOL4's [hprop_inj] and [xlet_auto_match] (the registries of xlet_auto,  *)
(*   cfLetAutoLib.ml) are export_frame_thms [X] and export_match_thms [X]    *)
(*   right after the theorem X.                                              *)
(* - Helpers that are not HOL4 theorems have the prefix BAS6PAUX_.          *)
(* - Proofs that do not follow HOL4's steps (each has a comment): HOL4's    *)
(*   metis_tac uses the assumptions (ASM_MESON_TAC here); UNIQUE_STDIO and *)
(*   STDIO_HPROP_INJ (no AC rewriting of the stars: GSYM STAR_ASSOC, and    *)
(*   STDIO fs2 = STDIO fs1 when the four fields agree); filename_tac (MESON *)
(*   with BAS6PAUX_EqualityType_STRING_TYPE); the stdout/stderr descriptor  *)
(*   facts of STD_streams (BAS6PAUX_STD_streams_inode_fd, _STD_streams_stdo)*)
(*   for HOL4's metis steps; up_stdout/up_stderr_fastForwardFD (the general*)
(*   BAS6PAUX_up_stdo_fastForwardFD); stdout_add_stderr, stderr_add_stdout *)
(*   (the explicit update BAS6PAUX_up_stdo_SOME); SEG_APPEND3 (SEG as TAKE  *)
(*   of DROP); instream_buffered_inv_alt (assumptions chosen by pattern).   *)
(* ========================================================================= *)

needs "misc/misc.ml";;
needs "characteristic/cfLetAuto.ml";;
needs "translator/monadic/monad_base/ml_monadBase.ml";;
needs "translator/ml_translator.ml";;
needs "translator/monadic/ml_monad_translator.ml";;
needs "basis/pure/mlstring.ml";;
needs "basis/fsFFI.ml";;
needs "basis/fsFFIProps.ml";;
needs "basis/Word8Prog.ml";;
needs "basis/TextIOProg.ml";;
needs "basis/MarshallingProg.ml";;
needs "basis/Marshalling.ml";;
needs "translator/ml_translatorLib.ml";;
needs "translator/ml_progLib.ml";;
needs "basis/basisFunctionsLib.ml";;
needs "characteristic/cfHeapsBaseLib.ml";;
needs "characteristic/cfTacticsBaseLib.ml";;
needs "characteristic/xcf_lib.ml";;
needs "characteristic/cfTacticsLib.ml";;
needs "characteristic/cfLetAutoLib.ml";;
needs "characteristic/cfMain.ml";;
needs "basis/MarshallingProg_part2.ml";;
needs "basis/mlbasicsProg_part2.ml";;
needs "basis/Word8ArrayProof.ml";;
needs "translator/monadic/cfMonad.ml";;

type_invention_error := true;;

(* HOL4: val _ = translation_extends "TextIOProg" (the CF tactics read the  *)
(* program state of TextIOProg; the plain layer does not change it)         *)
translation_extends "TextIOProg";;

(* ------------------------------------------------------------------------- *)
(* heap predicate for the file-system state                                  *)
(* ------------------------------------------------------------------------- *)

let IOFS_iobuff_def = cake_def
  `IOFS_iobuff =
     SEP_EXISTS v. cf_W8ARRAY iobuff_loc v STAR set_sep_cond (LENGTH v >= 2052)`;;

let IOFS_def = cake_def
  `IOFS fs = cf_IOx fs_ffi_part fs STAR IOFS_iobuff STAR set_sep_cond (wfFS fs)`;;

(* Used for read_into where the target buffer is specified *)
let IOFS_WO_iobuff_def = cake_def
  `IOFS_WO_iobuff fs = cf_IOx fs_ffi_part fs STAR set_sep_cond (wfFS fs)`;;

let UNIQUE_IOFS = prove
 (`!s. VALID_HEAP s ==>
       !fs1 fs2 H1 H2. (IOFS fs1 STAR H1) s /\ (IOFS fs2 STAR H2) s ==> fs1 = fs2`,
  RW[IOFS_def; cf_IOx_def; fs_ffi_part_def; GSYM STAR_ASSOC; fsFFI_encode_def] THEN
  IMP_RES_TAC FRAME_UNIQUE_IO THEN
  (* HOL4's simp proves ?pn. pn = .. \/ .. ; here EXISTS_OR_THM *)
  FS[IO_fs_component_equality; EXISTS_OR_THM]);;

(* Proof: the FFI part is in the IOx conjunct of IOFS (FFI_part_hprop_STAR  *)
(* twice), instead of HOL4's unfolding of every conjunct and SPLIT_SUBSET   *)
let IOFS_FFI_part_hprop = prove
 (`FFI_part_hprop (IOFS fs)`,
  REWRITE_TAC[IOFS_def] THEN
  MATCH_MP_TAC FFI_part_hprop_STAR THEN DISJ1_TAC THEN
  MATCH_MP_TAC FFI_part_hprop_STAR THEN DISJ1_TAC THEN
  RW[cf_IO_def; FFI_part_hprop_def; cf_IOx_def; fs_ffi_part_def; SEP_CLAUSES;
     SEP_EXISTS_THM; cond_STAR] THEN
  FS[set_sep_one_def]);;

let IOFS_iobuff_HPROP_INJ = prove
 (`!fs1 fs2. HPROP_INJ (IOFS fs1) (IOFS fs2) (fs2 = fs1)`,
  RW[HPROP_INJ_def; IOFS_def; GSYM STAR_ASSOC; SEP_CLAUSES; SEP_EXISTS_THM;
     cf_HCOND_EXTRACT] THEN
  FS[IOFS_def; cf_IOx_def; fs_ffi_part_def] THEN
  EQ_TAC THEN REPEAT DISCH_TAC THEN IMP_RES_TAC FRAME_UNIQUE_IO THEN
  FS[EXISTS_OR_THM]);;
let _ = export_frame_thms [IOFS_iobuff_HPROP_INJ];;

(* "end-user" property *)
(* abstracts away the lazy list and ensure that standard streams are opened *)
(* on their respective standard fds at the right position                   *)

let STDIO_def = cake_def
  `STDIO fs =
     (SEP_EXISTS ll. IOFS (IO_fs_numchars_fupd (combin_K ll) fs)) STAR
     set_sep_cond (STD_streams fs)`;;

let STDIO_STD_streams = prove
 (`STDIO fs = STDIO fs STAR set_sep_cond (STD_streams fs)`,
  QCASES_ON "STD_streams fs" THEN SIMP[STDIO_def; SEP_CLAUSES]);;

let STDIO_consistentFS = prove
 (`STDIO fs = STDIO fs STAR set_sep_cond (consistentFS fs)`,
  QCASES_ON "consistentFS fs" THEN SIMP[SEP_CLAUSES] THEN
  SIMP[FUN_EQ_THM; SEP_F_def] THEN REPEAT STRIP_TAC THEN
  GVS[STDIO_def; IOFS_def; wfFS_def; set_sep_cond_def; STAR_def; SEP_EXISTS_THM;
      consistentFS_def] THEN
  RES_TAC);;

(* Used by the monadic translator.  HOL4: STDIO fs * &hasFreeFD fs *)
let MONAD_IO_def = cake_def
  `MONAD_IO fs =
     STDIO fs STAR
     set_sep_cond (CARD (set_of_list (MAP FST (IO_fs_infds fs))) <
                   MIN (IO_fs_maxFD fs) (256 EXP 8))`;;

let STDIO_numchars = prove
 (`STDIO (IO_fs_numchars_fupd (combin_K x) fs) = STDIO fs`,
  RW[STDIO_def; GSYM STD_streams_numchars]);;

let STDIO_bumpFD = prove
 (`STDIO (fsFFI_bumpFD fd fs n) = STDIO (forwardFD fs fd n)`,
  RW[bumpFD_forwardFD; STDIO_numchars]);;
let _ = cake_add_simps [STDIO_bumpFD];;

let UNIQUE_STDIO = prove
 (`!s. VALID_HEAP s ==>
       !fs1 fs2 H1 H2. (STDIO fs1 STAR H1) s /\ (STDIO fs2 STAR H2) s ==>
         IO_fs_infds fs1 = IO_fs_infds fs2 /\ IO_fs_files fs1 = IO_fs_files fs2 /\
         IO_fs_maxFD fs1 = IO_fs_maxFD fs2 /\
         IO_fs_inode_tbl fs1 = IO_fs_inode_tbl fs2`,
  (* HOL4 rewrites with STAR_COMM, STAR_ASSOC and cond_STAR to pull the    *)
  (* condition out (its AC order), then swaps once; here the heaps are put *)
  (* in the shape IOFS _ STAR _ with GSYM STAR_ASSOC                        *)
  RW[STDIO_def; SEP_CLAUSES; SEP_EXISTS_THM; GSYM STAR_ASSOC] THEN
  IMP_RES_TAC UNIQUE_IOFS THEN
  FS[IO_fs_component_equality]);;

(* weak injection theorem.  HOL4 unfolds STAR, SPLIT and cond in both       *)
(* directions; here through STDIO fs2 = STDIO fs1 when the four fields      *)
(* agree, and UNIQUE_STDIO                                                   *)
let STDIO_HPROP_INJ = prove
 (`HPROP_INJ (STDIO fs1) (STDIO fs2)
     (IO_fs_infds fs1 = IO_fs_infds fs2 /\ IO_fs_files fs1 = IO_fs_files fs2 /\
      IO_fs_maxFD fs1 = IO_fs_maxFD fs2 /\
      IO_fs_inode_tbl fs1 = IO_fs_inode_tbl fs2)`,
  REWRITE_TAC[HPROP_INJ_def; GSYM STAR_ASSOC; cf_HCOND_EXTRACT] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `IO_fs_infds fs1 = IO_fs_infds fs2 /\ IO_fs_files fs1 = IO_fs_files fs2 /\
    IO_fs_maxFD fs1 = IO_fs_maxFD fs2 /\
    IO_fs_inode_tbl fs1 = IO_fs_inode_tbl fs2 ==> STDIO fs2 = STDIO fs1`
  ASSUME_TAC THENL
   [STRIP_TAC THEN REWRITE_TAC[STDIO_def; STD_streams_def] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `!ll. IO_fs_numchars_fupd (combin_K ll) fs2 =
                       IO_fs_numchars_fupd (combin_K ll) fs1`
      (fun th -> REWRITE_TAC[th]) THEN
    FS[IO_fs_component_equality];
    ALL_TAC] THEN
  EQ_TAC THENL [DISCH_TAC; STRIP_TAC THEN ASM_MESON_TAC[]] THEN
  MP_TAC(SPEC `s:heap` UNIQUE_STDIO) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`fs1:IO_fs`; `fs2:IO_fs`; `G1:hprop`; `G2:hprop`]) THEN
  ASM_MESON_TAC[]);;
let _ = export_frame_thms [STDIO_HPROP_INJ];;

(* ------------------------------------------------------------------------- *)
(* refinement invariant for filenames                                        *)
(* ------------------------------------------------------------------------- *)

let FILENAME_def = cake_def
  `FILENAME s sv <=>
     STRING_TYPE s sv /\ ~MEM (CHR 0) (explode s) /\ strlen s < 256 * 256`;;

(* HOL4: metis_tac[FILENAME_def, EqualityType_NUM_BOOL, EqualityType_def]; *)
(* METIS_TAC with those runs away (memory): MESON with the STRING_TYPE      *)
(* conjunct of EqualityType_NUM_BOOL, unfolded                              *)
let BAS6PAUX_EqualityType_STRING_TYPE = prove
 (`(!x1 v1. STRING_TYPE x1 v1 ==> no_closures v1) /\
   (!x1 v1 x2 v2. STRING_TYPE x1 v1 /\ STRING_TYPE x2 v2 ==> (v1 = v2 <=> x1 = x2)) /\
   (!x1 v1 x2 v2. STRING_TYPE x1 v1 /\ STRING_TYPE x2 v2 ==> types_match v1 v2)`,
  REWRITE_TAC[GSYM EqualityType_def; EqualityType_NUM_BOOL]);;

let filename_tac = MESON_TAC[FILENAME_def; BAS6PAUX_EqualityType_STRING_TYPE];;

let FILENAME_UNICITY_R = prove
 (`!f fv fv'. FILENAME f fv ==> (FILENAME f fv' <=> fv' = fv)`,
  filename_tac);;
let _ = export_match_thms [FILENAME_UNICITY_R];;

let FILENAME_UNICITY_L = prove
 (`!f f' fv. FILENAME f fv ==> (FILENAME f' fv <=> f' = f)`,
  filename_tac);;
let _ = export_match_thms [FILENAME_UNICITY_L];;

let FILENAME_STRING_UNICITY_R = prove
 (`!f fv fv'. FILENAME f fv ==> (STRING_TYPE f fv' <=> fv' = fv)`,
  filename_tac);;
let _ = export_match_thms [FILENAME_STRING_UNICITY_R];;

let FILENAME_STRING_UNICITY_L = prove
 (`!f f' fv. FILENAME f fv ==> (STRING_TYPE f' fv <=> f' = f)`,
  filename_tac);;
let _ = export_match_thms [FILENAME_STRING_UNICITY_L];;

let STRING_FILENAME_UNICITY_R = prove
 (`!f fv fv'. STRING_TYPE f fv ==>
     (FILENAME f fv' <=> fv' = fv /\ ~MEM (CHR 0) (explode f) /\ strlen f < 256 * 256)`,
  filename_tac);;
let _ = export_match_thms [STRING_FILENAME_UNICITY_R];;

let STRING_FILENAME_UNICITY_L = prove
 (`!f f' fv. STRING_TYPE f fv ==>
     (FILENAME f' fv <=> f' = f /\ ~MEM (CHR 0) (explode f) /\ strlen f < 256 * 256)`,
  filename_tac);;
let _ = export_match_thms [STRING_FILENAME_UNICITY_L];;

(* exception refinement invariant lemmas *)

let BadFileName_UNICITY = prove
 (`!v1 v2. BadFileName_exn v1 ==> (BadFileName_exn v2 <=> v2 = v1)`,
  FS[BadFileName_exn_def]);;
let _ = export_match_thms [BadFileName_UNICITY];;

let InvalidFD_UNICITY = prove
 (`!v1 v2. InvalidFD_exn v1 ==> (InvalidFD_exn v2 <=> v2 = v1)`,
  FS[InvalidFD_exn_def]);;
let _ = export_match_thms [InvalidFD_UNICITY];;

let EndOfFile_UNICITY = prove
 (`!v1 v2. EndOfFile_exn v1 ==> (EndOfFile_exn v2 <=> v2 = v1)`,
  FS[EndOfFile_exn_def]);;
let _ = export_match_thms [EndOfFile_UNICITY];;

let IllegalArgument_UNICITY = prove
 (`!v1 v2. IllegalArgument_exn v1 ==> (IllegalArgument_exn v2 <=> v2 = v1)`,
  FS[IllegalArgument_exn_def]);;
let _ = export_match_thms [IllegalArgument_UNICITY];;

(* ------------------------------------------------------------------------- *)
(* convenient functions for standard output/error                            *)
(* n.b. numchars is ignored                                                  *)
(* ------------------------------------------------------------------------- *)

let TextIOProof_stdo_def = cake_def
  `TextIOProof_stdo fd name fs out <=>
     ALOOKUP (IO_fs_infds fs) fd = SOME (UStream (implode name),WriteMode,strlen out) /\
     ALOOKUP (IO_fs_inode_tbl fs) (UStream (implode name)) = SOME (explode out)`;;

(* HOL4: Overload stdout = stdo 1 "stdout", stderr = stdo 2 "stderr"        *)
(* (written out, see the header)                                             *)

let stdo_UNICITY_R = prove
 (`!fd name fs out out'.
     TextIOProof_stdo fd name fs out ==> (TextIOProof_stdo fd name fs out' <=> out = out')`,
  RW[TextIOProof_stdo_def] THEN EQ_TAC THEN RW[explode_11]);;
let _ = export_match_thms [stdo_UNICITY_R];;

let TextIOProof_up_stdo_def = cake_def
  `TextIOProof_up_stdo fd fs out = fsFFI_fsupdate fs fd 0 (strlen out) (explode out)`;;

(* HOL4: Overload up_stdout = up_stdo 1, up_stderr = up_stdo 2 (written out) *)

let stdo_numchars = prove
 (`TextIOProof_stdo fd name (IO_fs_numchars_fupd (combin_K l) fs) out <=>
   TextIOProof_stdo fd name fs out`,
  RW[TextIOProof_stdo_def]);;

let up_stdo_numchars = prove
 (`IO_fs_numchars (TextIOProof_up_stdo fd fs x) = IO_fs_numchars fs`,
  RW[TextIOProof_up_stdo_def; fsFFI_fsupdate_def] THEN
  CASE_TAC THEN CASE_TAC THEN RW[]);;
let _ = cake_add_simps [up_stdo_numchars];;

let fsupdate_files = prove
 (`IO_fs_files (fsFFI_fsupdate fs fd k pos c) = IO_fs_files fs`,
  FS[fsFFI_fsupdate_def] THEN CASE_TAC THEN CASE_TAC THEN FS[]);;
let _ = cake_add_simps [fsupdate_files];;

let up_stdo_files = prove
 (`IO_fs_files (TextIOProof_up_stdo fd fs x) = IO_fs_files fs`,
  FS[TextIOProof_up_stdo_def; fsFFI_fsupdate_def] THEN CASE_TAC THEN CASE_TAC THEN FS[]);;
let _ = cake_add_simps [up_stdo_files];;

let up_stdo_maxFD = prove
 (`IO_fs_maxFD (TextIOProof_up_stdo fd fs x) = IO_fs_maxFD fs`,
  RW[TextIOProof_up_stdo_def; fsFFI_fsupdate_def] THEN
  CASE_TAC THEN CASE_TAC THEN RW[]);;
let _ = cake_add_simps [up_stdo_maxFD];;

let up_stdo_with_numchars = prove
 (`TextIOProof_up_stdo fd (IO_fs_numchars_fupd (combin_K ns) fs) x =
   IO_fs_numchars_fupd (combin_K ns) (TextIOProof_up_stdo fd fs x)`,
  RW[TextIOProof_up_stdo_def; fsupdate_numchars]);;

let TextIOProof_add_stdo_def = cake_def
  `TextIOProof_add_stdo fd nm fs out =
     TextIOProof_up_stdo fd fs (strcat (@init. TextIOProof_stdo fd nm fs init) out)`;;

(* HOL4: Overload add_stdout = add_stdo 1 "stdout", add_stderr = add_stdo 2 *)
(* "stderr" (written out)                                                    *)

let stdo_add_stdo = prove
 (`TextIOProof_stdo fd nm fs init ==>
   TextIOProof_stdo fd nm (TextIOProof_add_stdo fd nm fs out) (strcat init out)`,
  RW[TextIOProof_add_stdo_def] THEN
  HOL4_SELECT_ELIM_TAC THEN RW[] THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  IMP_RES_TAC stdo_UNICITY_R THEN RVEQ_TAC THEN
  FS[TextIOProof_up_stdo_def; TextIOProof_stdo_def; fsFFI_fsupdate_def; AFUPDKEY_ALOOKUP]);;

let up_stdo_unchanged = prove
 (`!fs out. TextIOProof_stdo fd nm fs out ==> TextIOProof_up_stdo fd fs out = fs`,
  FS[TextIOProof_up_stdo_def; TextIOProof_stdo_def; fsupdate_unchanged;
     fsFFI_get_file_content_def; PULL_EXISTS]);;

let stdo_up_stdo = prove
 (`!fs out out'. TextIOProof_stdo fd nm fs out ==>
                 TextIOProof_stdo fd nm (TextIOProof_up_stdo fd fs out') out'`,
  RW[TextIOProof_up_stdo_def; TextIOProof_stdo_def; fsFFI_fsupdate_def; AFUPDKEY_ALOOKUP;
     PULL_EXISTS] THEN
  RW[]);;

let add_stdo_nil = prove
 (`TextIOProof_stdo fd nm fs out ==> TextIOProof_add_stdo fd nm fs (implode "") = fs`,
  RW[TextIOProof_add_stdo_def] THEN
  HOL4_SELECT_ELIM_TAC THEN
  ASM_MESON_TAC[up_stdo_unchanged]);;

let add_stdout_nil = prove
 (`STD_streams fs ==> TextIOProof_add_stdo 1 "stdout" fs (implode "") = fs`,
  STRIP_TAC THEN
  IRULE add_stdo_nil THEN
  FS[STD_streams_def; TextIOProof_stdo_def] THEN
  QREFINE_TAC "implode x" THEN SIMP[]);;

let add_stdo_o = prove
 (`TextIOProof_stdo fd nm fs out ==>
   TextIOProof_add_stdo fd nm (TextIOProof_add_stdo fd nm fs x1) x2 =
   TextIOProof_add_stdo fd nm fs (strcat x1 x2)`,
  RW[TextIOProof_add_stdo_def] THEN
  HOL4_SELECT_ELIM_TAC THEN RW[] THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  HOL4_SELECT_ELIM_TAC THEN RW[] THENL [ASM_MESON_TAC[stdo_up_stdo]; ALL_TAC] THEN
  IMP_RES_TAC stdo_UNICITY_R THEN RVEQ_TAC THEN
  RENAME1 "TextIOProof_stdo _ _ (TextIOProof_up_stdo _ _ _) l" THEN
  QBY "l = strcat out x1" (ASM_MESON_TAC[stdo_UNICITY_R; stdo_up_stdo]) THEN
  RVEQ_TAC THEN RFS[TextIOProof_up_stdo_def]);;

let add_stdo_numchars = prove
 (`IO_fs_numchars (TextIOProof_add_stdo fd nm fs x) = IO_fs_numchars fs`,
  RW[TextIOProof_add_stdo_def]);;
let _ = cake_add_simps [add_stdo_numchars];;

let add_stdo_maxFD = prove
 (`IO_fs_maxFD (TextIOProof_add_stdo fd nm fs x) = IO_fs_maxFD fs`,
  RW[TextIOProof_add_stdo_def]);;
let _ = cake_add_simps [add_stdo_maxFD];;

let add_stdo_with_numchars = prove
 (`TextIOProof_add_stdo fd nm (IO_fs_numchars_fupd (combin_K ns) fs) x =
   IO_fs_numchars_fupd (combin_K ns) (TextIOProof_add_stdo fd nm fs x)`,
  RW[TextIOProof_add_stdo_def; stdo_numchars; up_stdo_with_numchars]);;

let up_stdo_MAP_FST_infds = prove
 (`MAP FST (IO_fs_infds (TextIOProof_up_stdo fd fs out)) = MAP FST (IO_fs_infds fs)`,
  RW[TextIOProof_up_stdo_def]);;
let _ = cake_add_simps [up_stdo_MAP_FST_infds];;

let add_stdo_MAP_FST_infds = prove
 (`MAP FST (IO_fs_infds (TextIOProof_add_stdo fd nm fs out)) = MAP FST (IO_fs_infds fs)`,
  RW[TextIOProof_add_stdo_def]);;
let _ = cake_add_simps [add_stdo_MAP_FST_infds];;

let up_stdo_MAP_FST_files = prove
 (`MAP FST (IO_fs_files (TextIOProof_up_stdo fd fs out)) = MAP FST (IO_fs_files fs)`,
  RW[TextIOProof_up_stdo_def]);;
let _ = cake_add_simps [up_stdo_MAP_FST_files];;

let up_stdo_MAP_FST_inode_tbl = prove
 (`MAP FST (IO_fs_inode_tbl (TextIOProof_up_stdo fd fs out)) =
   MAP FST (IO_fs_inode_tbl fs)`,
  RW[TextIOProof_up_stdo_def]);;
let _ = cake_add_simps [up_stdo_MAP_FST_inode_tbl];;

let add_stdo_MAP_FST_inode_tbl = prove
 (`MAP FST (IO_fs_inode_tbl (TextIOProof_add_stdo fd nm fs out)) =
   MAP FST (IO_fs_inode_tbl fs)`,
  RW[TextIOProof_add_stdo_def]);;
let _ = cake_add_simps [add_stdo_MAP_FST_inode_tbl];;

let inFS_fname_add_stdo = prove
 (`inFS_fname (TextIOProof_add_stdo fd nm fs out) = inFS_fname fs`,
  RW[inFS_fname_def; FUN_EQ_THM] THEN
  REWRITE_TAC[TextIOProof_add_stdo_def; TextIOProof_up_stdo_def; fsupdate_files]);;
let _ = cake_add_simps [inFS_fname_add_stdo];;

let STD_streams_stdout = prove
 (`STD_streams fs ==> ?out. TextIOProof_stdo 1 "stdout" fs out`,
  RW[STD_streams_def; TextIOProof_stdo_def] THEN RW[] THEN
  ASM_MESON_TAC[explode_implode; strlen_implode]);;

let STD_streams_stderr = prove
 (`STD_streams fs ==> ?out. TextIOProof_stdo 2 "stderr" fs out`,
  RW[STD_streams_def; TextIOProof_stdo_def] THEN RW[] THEN
  ASM_MESON_TAC[explode_implode; strlen_implode]);;

let STD_streams_add_stdout = prove
 (`STD_streams fs ==> STD_streams (TextIOProof_add_stdo 1 "stdout" fs out)`,
  RW[] THEN
  IMP_RES_TAC STD_streams_stdout THEN
  RW[TextIOProof_add_stdo_def] THEN
  HOL4_SELECT_ELIM_TAC THEN
  RW[] THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  RW[TextIOProof_up_stdo_def] THEN
  MATCH_MP_TAC STD_streams_fsupdate THEN RW[]);;

let STD_streams_add_stderr = prove
 (`STD_streams fs ==> STD_streams (TextIOProof_add_stdo 2 "stderr" fs out)`,
  RW[] THEN
  IMP_RES_TAC STD_streams_stderr THEN
  RW[TextIOProof_add_stdo_def] THEN
  HOL4_SELECT_ELIM_TAC THEN
  RW[] THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  RW[TextIOProof_up_stdo_def] THEN
  MATCH_MP_TAC STD_streams_fsupdate THEN RW[]);;

let fsupdate_add_stdout_implode = prove
 (`STD_streams fs /\ fsFFI_get_file_content fs 1 = SOME (content,pos) ==>
   fsFFI_fsupdate fs 1 0 (pos + LENGTH s) (insert_atI s pos content) =
   TextIOProof_add_stdo 1 "stdout" fs (implode s)`,
  REPEAT STRIP_TAC THEN
  DRULE STD_streams_stdout THEN REPEAT STRIP_TAC THEN
  SIMP[TextIOProof_add_stdo_def] THEN
  HOL4_SELECT_ELIM_TAC THEN
  (* HOL4: first_assum (irule_at (Pos hd)) on the conjunct ?x. stdo .. x *)
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN RVEQ_TAC THEN
  GVS[TextIOProof_stdo_def; TextIOProof_up_stdo_def; fsFFI_get_file_content_def] THEN
  (* HOL4: strlen out = LENGTH (explode out) by fs [], substituted (GVS    *)
  (* keeps the other name of the contents here)                            *)
  REWRITE_TAC[GSYM LENGTH_explode; insert_atI_end]);;

let fsupdate_add_stdout_str = prove
 (`STD_streams fs /\ fsFFI_get_file_content fs 1 = SOME (content,pos) ==>
   fsFFI_fsupdate fs 1 0 (pos + 1) (insert_atI [c] pos content) =
   TextIOProof_add_stdo 1 "stdout" fs (chr_to_str c)`,
  REPEAT STRIP_TAC THEN
  DRULE_ALL fsupdate_add_stdout_implode THEN
  DISCH_THEN (QSPEC_THEN "[c]" ASSUME_TAC) THEN
  GVS[chr_to_str_def]);;

let fsupdate_add_stderr_implode = prove
 (`STD_streams fs /\ fsFFI_get_file_content fs 2 = SOME (content,pos) ==>
   fsFFI_fsupdate fs 2 0 (pos + LENGTH s) (insert_atI s pos content) =
   TextIOProof_add_stdo 2 "stderr" fs (implode s)`,
  REPEAT STRIP_TAC THEN
  DRULE STD_streams_stderr THEN REPEAT STRIP_TAC THEN
  SIMP[TextIOProof_add_stdo_def] THEN
  HOL4_SELECT_ELIM_TAC THEN
  (* HOL4: first_assum (irule_at (Pos hd)) on the conjunct ?x. stdo .. x *)
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN RVEQ_TAC THEN
  GVS[TextIOProof_stdo_def; TextIOProof_up_stdo_def; fsFFI_get_file_content_def] THEN
  (* HOL4: strlen out = LENGTH (explode out) by fs [], substituted (GVS    *)
  (* keeps the other name of the contents here)                            *)
  REWRITE_TAC[GSYM LENGTH_explode; insert_atI_end]);;

let fsupdate_add_stderr = prove
 (`STD_streams fs /\ fsFFI_get_file_content fs 2 = SOME (content,pos) ==>
   fsFFI_fsupdate fs 2 0 (pos + strlen s) (insert_atI (explode s) pos content) =
   TextIOProof_add_stdo 2 "stderr" fs s`,
  QBY "s = implode (explode s)" (SIMP[]) THEN
  POP_ASSUM SUBST_ALL_TAC THEN
  REWRITE_TAC[strlen_implode; explode_implode] THEN
  (* HOL4: rewrite_tac [fsupdate_add_stderr_implode] (the goal is an instance) *)
  MATCH_ACCEPT_TAC fsupdate_add_stderr_implode);;

let validFD_up_stdo = prove
 (`fsFFI_validFD fd (TextIOProof_up_stdo fd' fs out) <=> fsFFI_validFD fd fs`,
  RW[TextIOProof_up_stdo_def]);;
let _ = cake_add_simps [validFD_up_stdo];;

let validFD_add_stdo = prove
 (`fsFFI_validFD fd (TextIOProof_add_stdo fd' nm fs out) <=> fsFFI_validFD fd fs`,
  RW[TextIOProof_add_stdo_def]);;
let _ = cake_add_simps [validFD_add_stdo];;

let validFileFD_up_stdo = prove
 (`validFileFD fd (IO_fs_infds (TextIOProof_up_stdo fd' fs out)) <=>
   validFileFD fd (IO_fs_infds fs)`,
  RW[TextIOProof_up_stdo_def]);;
let _ = cake_add_simps [validFileFD_up_stdo];;

let validFileFD_add_stdo = prove
 (`validFileFD fd (IO_fs_infds (TextIOProof_add_stdo fd' nm fs out)) <=>
   validFileFD fd (IO_fs_infds fs)`,
  RW[TextIOProof_add_stdo_def]);;
let _ = cake_add_simps [validFileFD_add_stdo];;

let consistentFS_add_stdout = prove
 (`consistentFS (TextIOProof_add_stdo 1 "stdout" fs s) = consistentFS fs`,
  SIMP[consistentFS_def; TextIOProof_add_stdo_def]);;
let _ = cake_add_simps [consistentFS_add_stdout];;

let up_stdo_ADELKEY = prove
 (`~(fd = fd') ==>
   TextIOProof_up_stdo fd (IO_fs_infds_fupd (ADELKEY fd') fs) out =
   IO_fs_infds_fupd (ADELKEY fd') (TextIOProof_up_stdo fd fs out)`,
  RW[TextIOProof_up_stdo_def; fsupdate_ADELKEY]);;

let stdo_ADELKEY = prove
 (`~(fd = fd') ==>
   TextIOProof_stdo fd nm (IO_fs_infds_fupd (ADELKEY fd') fs) = TextIOProof_stdo fd nm fs`,
  RW[TextIOProof_stdo_def; FUN_EQ_THM; ALOOKUP_ADELKEY]);;

let add_stdo_ADELKEY = prove
 (`~(fd = fd') ==>
   TextIOProof_add_stdo fd nm (IO_fs_infds_fupd (ADELKEY fd') fs) out =
   IO_fs_infds_fupd (ADELKEY fd') (TextIOProof_add_stdo fd nm fs out)`,
  RW[TextIOProof_add_stdo_def; up_stdo_ADELKEY; stdo_ADELKEY]);;

(* the inode of stdout (stderr) is at descriptor 1 (2) only; used for       *)
(* HOL4's metis_tac[STD_streams_def,SOME_11,PAIR,FST,SND] steps             *)
let BAS6PAUX_STD_streams_inode_fd = prove
 (`STD_streams fs ==>
   (!fd ino y z. ALOOKUP (IO_fs_infds fs) 1 = SOME (ino,y) /\
                 ALOOKUP (IO_fs_infds fs) fd = SOME (ino,z) ==> fd = 1) /\
   (!fd ino y z. ALOOKUP (IO_fs_infds fs) 2 = SOME (ino,y) /\
                 ALOOKUP (IO_fs_infds fs) fd = SOME (ino,z) ==> fd = 2)`,
  REWRITE_TAC[STD_streams_def] THEN STRIP_TAC THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN CONJ_TAC THEN
  MAP_EVERY X_GEN_TAC [`fd:num`; `ino:inode`; `m1:mode`; `o1:num`; `m2:mode`; `o2:num`] THEN
  STRIP_TAC THENL
   [QPAT_X_ASSUM "!fd md off. ALOOKUP _ fd = SOME (UStream (implode \"stdout\"),md,off) <=> _"
      (fun th -> MP_TAC(SPECL [`1`; `WriteMode`; `LENGTH (out:char list)`] th) THEN
                 MP_TAC(SPECL [`fd:num`; `m2:mode`; `o2:num`] th));
    QPAT_X_ASSUM "!fd md off. ALOOKUP _ fd = SOME (UStream (implode \"stderr\"),md,off) <=> _"
      (fun th -> MP_TAC(SPECL [`2`; `WriteMode`; `LENGTH (err:char list)`] th) THEN
                 MP_TAC(SPECL [`fd:num`; `m2:mode`; `o2:num`] th))] THEN
  ASM_REWRITE_TAC[SOME_11; PAIR_EQ] THEN MESON_TAC[]);;

let get_file_content_add_stdout = prove
 (`STD_streams fs /\ ~(fd = 1) ==>
   fsFFI_get_file_content (TextIOProof_add_stdo 1 "stdout" fs out) fd =
   fsFFI_get_file_content fs fd`,
  RW[fsFFI_get_file_content_def; TextIOProof_add_stdo_def; TextIOProof_up_stdo_def;
     fsFFI_fsupdate_def] THEN
  CASE_TAC THEN CASE_TAC THEN SIMP[AFUPDKEY_ALOOKUP] THEN
  TOP_CASE_TAC THEN FS[] THEN
  PAIRARG_TAC THEN FS[] THEN
  CASE_TAC THENL [ASM_MESON_TAC[BAS6PAUX_STD_streams_inode_fd]; ALL_TAC] THEN
  CASE_TAC);;

let get_mode_add_stdo = prove
 (`get_mode (TextIOProof_add_stdo fd nm fs x) fd' = get_mode fs fd'`,
  RW[get_mode_def; TextIOProof_add_stdo_def; TextIOProof_up_stdo_def; fsFFI_fsupdate_def] THEN
  TOP_CASE_TAC THEN RW[] THEN
  TOP_CASE_TAC THEN RW[] THEN
  SIMP[AFUPDKEY_ALOOKUP] THEN
  TOP_CASE_TAC THEN RW[]);;
let _ = cake_add_simps [get_mode_add_stdo];;

let get_mode_bumpFD = prove
 (`get_mode (fsFFI_bumpFD fd fs n) fd' = get_mode fs fd'`,
  RW[get_mode_def; fsFFI_bumpFD_def; AFUPDKEY_ALOOKUP] THEN
  TOP_CASE_TAC THEN RW[]);;
let _ = cake_add_simps [get_mode_bumpFD];;

let linesFD_add_stdout = prove
 (`STD_streams fs /\ ~(fd = 1) ==>
   fsFFIProps_linesFD (TextIOProof_add_stdo 1 "stdout" fs out) fd =
   fsFFIProps_linesFD fs fd`,
  RW[fsFFIProps_linesFD_def; get_file_content_add_stdout]);;

let get_file_content_add_stderr = prove
 (`STD_streams fs /\ ~(fd = 2) ==>
   fsFFI_get_file_content (TextIOProof_add_stdo 2 "stderr" fs err) fd =
   fsFFI_get_file_content fs fd`,
  RW[fsFFI_get_file_content_def; TextIOProof_add_stdo_def; TextIOProof_up_stdo_def;
     fsFFI_fsupdate_def] THEN
  CASE_TAC THEN CASE_TAC THEN SIMP[AFUPDKEY_ALOOKUP] THEN
  TOP_CASE_TAC THEN FS[] THEN
  PAIRARG_TAC THEN FS[] THEN
  CASE_TAC THENL [ASM_MESON_TAC[BAS6PAUX_STD_streams_inode_fd]; ALL_TAC] THEN
  CASE_TAC);;

let linesFD_add_stderr = prove
 (`STD_streams fs /\ ~(fd = 2) ==>
   fsFFIProps_linesFD (TextIOProof_add_stdo 2 "stderr" fs err) fd =
   fsFFIProps_linesFD fs fd`,
  RW[fsFFIProps_linesFD_def; get_file_content_add_stderr]);;

let up_stdo_forwardFD = prove
 (`~(fd = fd') ==>
   TextIOProof_up_stdo fd' (forwardFD fs fd n) out =
   forwardFD (TextIOProof_up_stdo fd' fs out) fd n`,
  RW[forwardFD_def; TextIOProof_up_stdo_def; fsFFI_fsupdate_def; AFUPDKEY_ALOOKUP] THEN
  CASE_TAC THEN CASE_TAC THEN RW[] THEN
  REPEAT(AP_TERM_TAC ORELSE AP_THM_TAC) THEN
  MATCH_MP_TAC AFUPDKEY_comm THEN RW[]);;

(* HOL4 proves up_stdout_fastForwardFD and up_stderr_fastForwardFD by a     *)
(* case analysis of the descriptor, its inode and the stream descriptor;   *)
(* here by the general BAS6PAUX_up_stdo_fastForwardFD, through the cases  *)
(* of fastForwardFD and the explicit update of up_stdo                     *)
let BAS6PAUX_fastForwardFD_cases = prove
 (`!fs fd ino md off c.
   (ALOOKUP (IO_fs_infds fs) fd = NONE ==> fastForwardFD fs fd = fs) /\
   (ALOOKUP (IO_fs_infds fs) fd = SOME (ino,md,off) /\
    ALOOKUP (IO_fs_inode_tbl fs) ino = NONE ==> fastForwardFD fs fd = fs) /\
   (ALOOKUP (IO_fs_infds fs) fd = SOME (ino,md,off) /\
    ALOOKUP (IO_fs_inode_tbl fs) ino = SOME c ==>
    fastForwardFD fs fd = IO_fs_infds_fupd (AFUPDKEY fd (I ## I ## MAX (LENGTH c))) fs)`,
  REPEAT GEN_TAC THEN REPEAT CONJ_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[fastForwardFD_def; OPTION_BIND_DEF; misc_the_def] THEN
  CAKE_REWRITE_TAC[] THEN ASM_REWRITE_TAC[OPTION_BIND_DEF; misc_the_def]);;

let BAS6PAUX_up_stdo_SOME = prove
 (`!fs fd ino md off out.
   ALOOKUP (IO_fs_infds fs) fd = SOME (ino,md,off) ==>
   TextIOProof_up_stdo fd fs out =
   IO_fs_inode_tbl_fupd (combin_K (AFUPDKEY ino (combin_K (explode out)) (IO_fs_inode_tbl fs)))
     (IO_fs_infds_fupd (combin_K (AFUPDKEY fd (I ## I ## combin_K (strlen out)) (IO_fs_infds fs)))
        fs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[TextIOProof_up_stdo_def; fsFFI_fsupdate_def] THEN
  CAKE_REWRITE_TAC[] THEN
  REWRITE_TAC[IO_fs_component_equality] THEN FS[LDROP_THM; THE_DEF]);;

let BAS6PAUX_fastForwardFD_unchanged = prove
 (`!fs fd ino md off c.
   ALOOKUP (IO_fs_infds fs) fd = SOME (ino,md,off) /\
   ALOOKUP (IO_fs_inode_tbl fs) ino = SOME c /\ LENGTH c <= off ==>
   fastForwardFD fs fd = fs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[BAS6PAUX_fastForwardFD_cases] THEN
  REWRITE_TAC[IO_fs_component_equality] THEN FS[] THEN
  MATCH_MP_TAC AFUPDKEY_unchanged THEN
  ASM_SIMP_TAC[FORALL_PAIR_THM; SOME_11; PAIR_EQ; PAIR_MAP_THM; I_THM] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[MAX] THEN ASM_ARITH_TAC);;

let BAS6PAUX_up_stdo_fastForwardFD = prove
 (`!fs k ino0 md0 c0 fd out.
   ALOOKUP (IO_fs_infds fs) k = SOME (ino0,md0,LENGTH c0) /\
   ALOOKUP (IO_fs_inode_tbl fs) ino0 = SOME c0 /\
   (!fd' y. ALOOKUP (IO_fs_infds fs) fd' = SOME (ino0,y) ==> fd' = k) ==>
   TextIOProof_up_stdo k (fastForwardFD fs fd) out =
   fastForwardFD (TextIOProof_up_stdo k fs out) fd`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `fs' = TextIOProof_up_stdo k fs out` THEN
  SUBGOAL_THEN
   `fs' = IO_fs_inode_tbl_fupd
            (combin_K (AFUPDKEY ino0 (combin_K (explode out)) (IO_fs_inode_tbl fs)))
            (IO_fs_infds_fupd
              (combin_K (AFUPDKEY k (I ## I ## combin_K (strlen out)) (IO_fs_infds fs))) fs)`
  ASSUME_TAC THENL
   [EXPAND_TAC "fs'" THEN MATCH_MP_TAC BAS6PAUX_up_stdo_SOME THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `fd:num = k` THENL
   [(* the descriptor of the stream itself: neither fastForwardFD moves it *)
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `fastForwardFD fs k = fs` SUBST1_TAC THENL
     [MATCH_MP_TAC BAS6PAUX_fastForwardFD_unchanged THEN
      MAP_EVERY EXISTS_TAC [`ino0:inode`; `md0:mode`; `LENGTH (c0:char list)`; `c0:char list`] THEN
      ASM_REWRITE_TAC[LE_REFL];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC BAS6PAUX_fastForwardFD_unchanged THEN
    MAP_EVERY EXISTS_TAC [`ino0:inode`; `md0:mode`; `strlen out`; `explode out`] THEN
    SIMP[AFUPDKEY_ALOOKUP; LENGTH_explode; PAIR_MAP_THM; I_THM; K_THM];
    ALL_TAC] THEN
  (* another descriptor: its inode is not the stream's, the updates commute *)
  SUBGOAL_THEN `ALOOKUP (IO_fs_infds fs') fd = ALOOKUP (IO_fs_infds fs) fd /\
                (!ino. ~(ino = ino0) ==>
                       ALOOKUP (IO_fs_inode_tbl fs') ino = ALOOKUP (IO_fs_inode_tbl fs) ino)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN SIMP[AFUPDKEY_ALOOKUP] THEN
    CONJ_TAC THENL [CASE_TAC THEN SIMP[]; REPEAT STRIP_TAC THEN CASE_TAC THEN SIMP[]];
    ALL_TAC] THEN
  QCASES_ON "ALOOKUP (IO_fs_infds fs) fd" THENL
   [SUBGOAL_THEN `fastForwardFD fs fd = fs /\ fastForwardFD fs' fd = fs'`
      (fun th -> REWRITE_TAC[th]) THENL
     [CONJ_TAC THEN MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL BAS6PAUX_fastForwardFD_cases)) THEN
      ASM_REWRITE_TAC[];
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  RENAME1 "ALOOKUP (IO_fs_infds fs) fd = SOME v" THEN PAIR_CASES_ON `v:inode#mode#num` THEN
  SUBGOAL_THEN `~(v0:inode = ino0)` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  QCASES_ON "ALOOKUP (IO_fs_inode_tbl fs) v0" THENL
   [SUBGOAL_THEN `fastForwardFD fs fd = fs /\ fastForwardFD fs' fd = fs'`
      (fun th -> REWRITE_TAC[th]) THENL
     [MP_TAC(ISPECL [`fs:IO_fs`; `fd:num`; `v0:inode`; `v1:mode`; `v2:num`; `[]:char list`]
               BAS6PAUX_fastForwardFD_cases) THEN
      MP_TAC(ISPECL [`fs':IO_fs`; `fd:num`; `v0:inode`; `v1:mode`; `v2:num`; `[]:char list`]
               BAS6PAUX_fastForwardFD_cases) THEN
      SIMP[];
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  RENAME1 "ALOOKUP (IO_fs_inode_tbl fs) v0 = SOME c" THEN
  SUBGOAL_THEN
   `fastForwardFD fs fd =
      IO_fs_infds_fupd (AFUPDKEY fd (I ## I ## MAX (LENGTH (c:char list)))) fs /\
    fastForwardFD fs' fd =
      IO_fs_infds_fupd (AFUPDKEY fd (I ## I ## MAX (LENGTH (c:char list)))) fs'`
    (fun th -> REWRITE_TAC[th]) THENL
   [MP_TAC(ISPECL [`fs:IO_fs`; `fd:num`; `v0:inode`; `v1:mode`; `v2:num`; `c:char list`]
             BAS6PAUX_fastForwardFD_cases) THEN
    MP_TAC(ISPECL [`fs':IO_fs`; `fd:num`; `v0:inode`; `v1:mode`; `v2:num`; `c:char list`]
             BAS6PAUX_fastForwardFD_cases) THEN
    SIMP[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`IO_fs_infds_fupd (AFUPDKEY fd (I ## I ## MAX (LENGTH (c:char list)))) fs`;
                 `k:num`; `ino0:inode`; `md0:mode`; `LENGTH (c0:char list)`; `out:mlstring`]
         BAS6PAUX_up_stdo_SOME) THEN
  ANTS_TAC THENL [SIMP[AFUPDKEY_ALOOKUP]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[IO_fs_component_equality] THEN SIMP[] THEN
  MATCH_MP_TAC AFUPDKEY_comm THEN ASM_MESON_TAC[]);;

let BAS6PAUX_STD_streams_stdo = prove
 (`STD_streams fs ==>
   (?c. ALOOKUP (IO_fs_infds fs) 1 = SOME (UStream (implode "stdout"),WriteMode,LENGTH c) /\
        ALOOKUP (IO_fs_inode_tbl fs) (UStream (implode "stdout")) = SOME c) /\
   (?c. ALOOKUP (IO_fs_infds fs) 2 = SOME (UStream (implode "stderr"),WriteMode,LENGTH c) /\
        ALOOKUP (IO_fs_inode_tbl fs) (UStream (implode "stderr")) = SOME c)`,
  REWRITE_TAC[STD_streams_def] THEN STRIP_TAC THEN CONJ_TAC THENL
   [EXISTS_TAC `out:char list`; EXISTS_TAC `err:char list`] THEN
  ASM_REWRITE_TAC[]);;

let up_stdout_fastForwardFD = prove
 (`STD_streams fs ==>
   TextIOProof_up_stdo 1 (fastForwardFD fs fd) out =
   fastForwardFD (TextIOProof_up_stdo 1 fs out) fd`,
  DISCH_TAC THEN MATCH_MP_TAC BAS6PAUX_up_stdo_fastForwardFD THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BAS6PAUX_STD_streams_stdo) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BAS6PAUX_STD_streams_inode_fd) THEN
  ASM_MESON_TAC[]);;

let up_stderr_fastForwardFD = prove
 (`STD_streams fs ==>
   TextIOProof_up_stdo 2 (fastForwardFD fs fd) out =
   fastForwardFD (TextIOProof_up_stdo 2 fs out) fd`,
  DISCH_TAC THEN MATCH_MP_TAC BAS6PAUX_up_stdo_fastForwardFD THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BAS6PAUX_STD_streams_stdo) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BAS6PAUX_STD_streams_inode_fd) THEN
  ASM_MESON_TAC[]);;

let stdo_forwardFD = prove
 (`~(fd = fd') ==>
   (TextIOProof_stdo fd' nm (forwardFD fs fd n) out <=> TextIOProof_stdo fd' nm fs out)`,
  RW[TextIOProof_stdo_def; forwardFD_def; AFUPDKEY_ALOOKUP] THEN
  CASE_TAC);;

let stdo_fastForwardFD = prove
 (`~(fd = fd') ==>
   (TextIOProof_stdo fd' nm (fastForwardFD fs fd) out <=> TextIOProof_stdo fd' nm fs out)`,
  RW[TextIOProof_stdo_def; fastForwardFD_def; AFUPDKEY_ALOOKUP] THEN
  BAS4AUX_FF_CASES_TAC "fs" "fd" THEN
  FS[AFUPDKEY_ALOOKUP] THEN RW[] THEN
  CASE_TAC);;

let add_stdo_forwardFD = prove
 (`~(fd = fd') ==>
   TextIOProof_add_stdo fd' nm (forwardFD fs fd n) out =
   forwardFD (TextIOProof_add_stdo fd' nm fs out) fd n`,
  RW[TextIOProof_add_stdo_def; stdo_forwardFD; up_stdo_forwardFD]);;

let add_stdout_lineForwardFD = prove
 (`STD_streams fs /\ ~(fd = 1) ==>
   TextIOProof_add_stdo 1 "stdout" (fsFFIProps_lineForwardFD fs fd) out =
   fsFFIProps_lineForwardFD (TextIOProof_add_stdo 1 "stdout" fs out) fd`,
  RW[fsFFIProps_lineForwardFD_def; get_file_content_add_stdout] THEN
  CASE_TAC THEN CASE_TAC THEN
  RW[] THEN PAIRARG_TAC THEN FS[add_stdo_forwardFD]);;

let add_stdout_fastForwardFD = prove
 (`STD_streams fs /\ ~(fd = 1) ==>
   TextIOProof_add_stdo 1 "stdout" (fastForwardFD fs fd) out =
   fastForwardFD (TextIOProof_add_stdo 1 "stdout" fs out) fd`,
  RW[TextIOProof_add_stdo_def; up_stdout_fastForwardFD; stdo_fastForwardFD]);;

let add_stderr_lineForwardFD = prove
 (`STD_streams fs /\ ~(fd = 2) ==>
   TextIOProof_add_stdo 2 "stderr" (fsFFIProps_lineForwardFD fs fd) out =
   fsFFIProps_lineForwardFD (TextIOProof_add_stdo 2 "stderr" fs out) fd`,
  RW[fsFFIProps_lineForwardFD_def; get_file_content_add_stderr] THEN
  CASE_TAC THEN CASE_TAC THEN
  RW[] THEN PAIRARG_TAC THEN FS[add_stdo_forwardFD]);;

let add_stderr_fastForwardFD = prove
 (`STD_streams fs /\ ~(fd = 2) ==>
   TextIOProof_add_stdo 2 "stderr" (fastForwardFD fs fd) out =
   fastForwardFD (TextIOProof_add_stdo 2 "stderr" fs out) fd`,
  RW[TextIOProof_add_stdo_def; up_stderr_fastForwardFD; stdo_fastForwardFD]);;

(* HOL4's isFile o FST: the Overload isFile written out *)
let FILTER_File_add_stdo = prove
 (`TextIOProof_stdo fd nm fs init ==>
   FILTER ((\inode. ?fnm. inode = File fnm) o FST)
     (IO_fs_inode_tbl (TextIOProof_add_stdo fd nm fs out)) =
   FILTER ((\inode. ?fnm. inode = File fnm) o FST) (IO_fs_inode_tbl fs)`,
  RW[TextIOProof_add_stdo_def; TextIOProof_up_stdo_def; fsFFI_fsupdate_def] THEN
  CASE_TAC THEN CASE_TAC THEN FS[] THEN
  MATCH_MP_TAC FILTER_EL_EQ THEN SIMP[] THEN
  MATCH_ASMSUB_RENAME_TAC "_ = SOME (k,_)" THEN
  X_GEN_TAC `n:num` THEN
  SIMP[GSYM IMP_IMP] THEN STRIP_TAC THEN
  ASM_CASES_TAC `FST (EL n (IO_fs_inode_tbl fs)) = k` THENL
   [ALL_TAC; SIMP[EL_AFUPDKEY_unchanged]] THEN
  SIMP[FST_EL_AFUPDKEY; GSYM IMP_IMP] THEN
  (* HOL4: fs[stdo_def]; FS leaves UStream (implode nm) = k unsubstituted *)
  GVS[TextIOProof_stdo_def]);;

let FILTER_File_add_stdout = prove
 (`STD_streams fs ==>
   FILTER ((\inode. ?fnm. inode = File fnm) o FST)
     (IO_fs_inode_tbl (TextIOProof_add_stdo 1 "stdout" fs out)) =
   FILTER ((\inode. ?fnm. inode = File fnm) o FST) (IO_fs_inode_tbl fs)`,
  MESON_TAC[STD_streams_stdout; FILTER_File_add_stdo]);;

let FILTER_File_add_stderr = prove
 (`STD_streams fs ==>
   FILTER ((\inode. ?fnm. inode = File fnm) o FST)
     (IO_fs_inode_tbl (TextIOProof_add_stdo 2 "stderr" fs out)) =
   FILTER ((\inode. ?fnm. inode = File fnm) o FST) (IO_fs_inode_tbl fs)`,
  MESON_TAC[STD_streams_stderr; FILTER_File_add_stdo]);;

(* Note: more general versions of the following 4 theorems can be proved   *)
(* for stdo, but requires assumption to ensure that the file descriptors   *)
(* do not overlap (HOL4 comment).  HOL4 splits every case of the updates   *)
(* and instantiates STD_streams' descriptor facts with generated names;    *)
(* here the update is made explicit (BAS6PAUX_up_stdo_SOME).                *)
let stdout_add_stderr = prove
 (`STD_streams fs /\ TextIOProof_stdo 1 "stdout" fs out ==>
   TextIOProof_stdo 1 "stdout" (TextIOProof_add_stdo 2 "stderr" fs err) out`,
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BAS6PAUX_STD_streams_stdo) THEN
  REWRITE_TAC[TextIOProof_add_stdo_def] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP BAS6PAUX_up_stdo_SOME th]) THEN
  RFS[TextIOProof_stdo_def; AFUPDKEY_ALOOKUP; injectivity "char"]);;

let stderr_add_stdout = prove
 (`STD_streams fs /\ TextIOProof_stdo 2 "stderr" fs err ==>
   TextIOProof_stdo 2 "stderr" (TextIOProof_add_stdo 1 "stdout" fs out) err`,
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BAS6PAUX_STD_streams_stdo) THEN
  REWRITE_TAC[TextIOProof_add_stdo_def] THEN
  UNDISCH_TAC `ALOOKUP (IO_fs_infds fs) 1 =
               SOME (UStream (implode "stdout"),WriteMode,LENGTH (c:char list))` THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP BAS6PAUX_up_stdo_SOME th]) THEN
  RFS[TextIOProof_stdo_def; AFUPDKEY_ALOOKUP; injectivity "char"]);;

let add_stdout_inj = prove
 (`TextIOProof_add_stdo 1 "stdout" fs1 out1 = TextIOProof_add_stdo 1 "stdout" fs2 out2 /\
   TextIOProof_stdo 1 "stdout" fs1 out /\ TextIOProof_stdo 1 "stdout" fs2 out ==>
   out1 = out2`,
  RW[] THEN
  QBY "TextIOProof_stdo 1 \"stdout\" (TextIOProof_add_stdo 1 \"stdout\" fs1 out1) (strcat out out1)"
    (ASM_MESON_TAC[stdo_add_stdo]) THEN
  QBY "TextIOProof_stdo 1 \"stdout\" (TextIOProof_add_stdo 1 \"stdout\" fs2 out2) (strcat out out2)"
    (ASM_MESON_TAC[stdo_add_stdo]) THEN
  FS[IO_fs_component_equality] THEN
  RW[] THEN FS[TextIOProof_stdo_def] THEN
  GVS[]);;

let add_stderr_inj = prove
 (`TextIOProof_add_stdo 2 "stderr" fs1 err1 = TextIOProof_add_stdo 2 "stderr" fs2 err2 /\
   TextIOProof_stdo 2 "stderr" fs1 err /\ TextIOProof_stdo 2 "stderr" fs2 err ==>
   err1 = err2`,
  RW[] THEN
  QBY "TextIOProof_stdo 2 \"stderr\" (TextIOProof_add_stdo 2 \"stderr\" fs1 err1) (strcat err err1)"
    (ASM_MESON_TAC[stdo_add_stdo]) THEN
  QBY "TextIOProof_stdo 2 \"stderr\" (TextIOProof_add_stdo 2 \"stderr\" fs2 err2) (strcat err err2)"
    (ASM_MESON_TAC[stdo_add_stdo]) THEN
  FS[IO_fs_component_equality] THEN
  RW[] THEN FS[TextIOProof_stdo_def] THEN
  GVS[]);;

(* ------------------------------------------------------------------------- *)
(* standard input                                                            *)
(* ------------------------------------------------------------------------- *)

let TextIOProof_stdin_def = cake_def
  `TextIOProof_stdin fs inp pos <=>
     ALOOKUP (IO_fs_infds fs) 0 = SOME (UStream (implode "stdin"),ReadMode,pos) /\
     ALOOKUP (IO_fs_inode_tbl fs) (UStream (implode "stdin")) = SOME inp`;;

let TextIOProof_up_stdin_def = cake_def
  `TextIOProof_up_stdin inp pos fs = fsFFI_fsupdate fs 0 0 pos inp`;;

let TextIOProof_get_stdin_def = cake_def
  `TextIOProof_get_stdin fs =
     let (inp,pos) = (@(inp,pos). TextIOProof_stdin fs inp pos) in DROP pos inp`;;

let stdin_11 = prove
 (`TextIOProof_stdin fs i1 p1 /\ TextIOProof_stdin fs i2 p2 ==> i1 = i2 /\ p1 = p2`,
  RW[TextIOProof_stdin_def] THEN FS[]);;

let stdin_get_file_content = prove
 (`TextIOProof_stdin fs inp pos ==> fsFFI_get_file_content fs 0 = SOME (inp,pos)`,
  RW[TextIOProof_stdin_def; fsFFI_get_file_content_def]);;

let stdin_forwardFD = prove
 (`TextIOProof_stdin fs inp pos ==>
   TextIOProof_stdin (forwardFD fs fd n) inp (if fd = 0 then pos + n else pos)`,
  RW[TextIOProof_stdin_def; forwardFD_def] THEN
  SIMP[AFUPDKEY_ALOOKUP; ARITH_ss]);;

let stdin_get_stdin = prove
 (`TextIOProof_stdin fs inp pos ==> TextIOProof_get_stdin fs = DROP pos inp`,
  RW[TextIOProof_get_stdin_def] THEN
  HOL4_SELECT_ELIM_TAC THEN
  RW[EXISTS_PAIR_THM; FORALL_PAIR_THM] THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  PAIRARG_TAC THEN FS[] THEN
  IMP_RES_TAC stdin_11 THEN FS[]);;

let get_stdin_forwardFD = prove
 (`TextIOProof_stdin fs inp pos ==>
   TextIOProof_get_stdin (forwardFD fs fd n) =
   if fd = 0 then DROP n (TextIOProof_get_stdin fs) else TextIOProof_get_stdin fs`,
  STRIP_TAC THEN
  IMP_RES_TAC stdin_get_stdin THEN
  IMP_RES_TAC stdin_forwardFD THEN
  (* HOL4: qspecl_then [n,fd]; IMP_RES_TAC quantifies them as fd, n here *)
  FIRST_X_ASSUM(QSPECL_THEN ["fd"; "n"] MP_TAC) THEN
  STRIP_TAC THEN
  SIMP[DROP_DROP_T] THEN
  IMP_RES_TAC stdin_get_stdin THEN
  (* HOL4's rw has ARITH_ss; RW leaves a goal with ~T assumed (FS[]) *)
  RW[ARITH_LIN_ss] THEN FS[]);;

let linesFD_splitlines_get_stdin = prove
 (`TextIOProof_stdin fs inp pos ==>
   MAP (\l. APPEND l [CHR 10]) (splitlines (TextIOProof_get_stdin fs)) =
   fsFFIProps_linesFD fs 0`,
  RW[fsFFIProps_linesFD_def] THEN
  IMP_RES_TAC stdin_get_stdin THEN
  FS[TextIOProof_stdin_def; fsFFI_get_file_content_def]);;

(* file descriptors are encoded on 8 bytes *)
let TextIOProof_FD_def = cake_def
  `TextIOProof_FD fd fdv <=>
     STRING_TYPE (implode (MAP (CHR o val) (n2w8 fd))) fdv /\ fd < 256 EXP 8`;;

let TextIOProof_INSTREAM_def = cake_def
  `TextIOProof_INSTREAM fd fdv <=>
     INSTREAM_TYPE (Instream (implode (MAP (CHR o val) (n2w8 fd)))) fdv /\
     fd < 256 EXP 8`;;

let TextIOProof_OUTSTREAM_def = cake_def
  `TextIOProof_OUTSTREAM fd fdv <=>
     OUTSTREAM_TYPE (Outstream (implode (MAP (CHR o val) (n2w8 fd)))) fdv /\
     fd < 256 EXP 8`;;

(* HOL4: fs[INSTREAM_def, n2w8_def, raw_stdin_v_thm, GSYM raw_stdIn_def] *)
let INSTREAM_stdin = prove
 (`TextIOProof_INSTREAM 0 raw_stdin_v`,
  REWRITE_TAC[TextIOProof_INSTREAM_def; GSYM raw_stdIn_def; tr_fetch "raw_stdin_v_thm"] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let OUTSTREAM_stdout = prove
 (`TextIOProof_OUTSTREAM 1 stdout_v`,
  REWRITE_TAC[TextIOProof_OUTSTREAM_def; GSYM stdOut_def; tr_fetch "stdout_v_thm"] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let OUTSTREAM_stderr = prove
 (`TextIOProof_OUTSTREAM 2 stderr_v`,
  REWRITE_TAC[TextIOProof_OUTSTREAM_def; GSYM stdErr_def; tr_fetch "stderr_v_thm"] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let REF_NUM_def = cake_def
  `REF_NUM loc n = SEP_EXISTS v. cf_REF loc v STAR set_sep_cond (ml_NUM n v)`;;

let instream_buffered_inv_def = cake_def
  `instream_buffered_inv r w bcontent (bactive:byte list) <=>
     1028 <= LENGTH bcontent /\
     LENGTH bcontent < 256 EXP 2 /\
     4 <= w /\
     4 <= r /\
     r <= LENGTH bcontent /\
     w <= LENGTH bcontent /\
     r <= w /\
     LENGTH bactive = w - r /\
     LENGTH bactive < LENGTH bcontent /\
     bactive = TAKE (w - r) (DROP r bcontent)`;;
(* (HOL4: a commented-out conjunct bactive = [] <=> r = w) *)

let instream_buffered_inv_alt = prove
 (`instream_buffered_inv r w bcontent bactive <=>
   ?old unused.
     bcontent = APPEND (APPEND old bactive) unused /\
     1028 <= LENGTH bcontent /\
     LENGTH bcontent < 256 EXP 2 /\
     4 <= LENGTH old /\
     LENGTH (APPEND old bactive) = w /\
     LENGTH old = r`,
  (* HOL4: reverse eq_tac; here the two directions in HOL Light's order;   *)
  (* HOL4's rw/gvs have ARITH_ss; the HOL4 step pop_assum mp_tac takes the *)
  (* assumption r <= w, chosen by its pattern here; LESS_EQ_EXISTS's p is d *)
  EQ_TAC THEN GVS[instream_buffered_inv_def] THENL
   [STRIP_TAC THEN
    QPAT_X_ASSUM "r <= LENGTH bcontent" ASSUME_TAC THEN
    DRULE LESS_EQ_LENGTH THEN STRIP_TAC THEN GVS[] THEN
    QEXISTS_TAC "ys1" THEN GVS[DROP_LENGTH_APPEND] THEN
    QPAT_X_ASSUM "LENGTH ys1 <= w" MP_TAC THEN
    REWRITE_TAC[LESS_EQ_EXISTS] THEN STRIP_TAC THEN GVS[] THEN
    QBY "d <= LENGTH ys2" (GVS[]) THEN
    DRULE LESS_EQ_LENGTH THEN STRIP_TAC THEN GVS[TAKE_LENGTH_APPEND];
    RW[] THEN GVS[ARITH_ss] THEN
    ONCE_REWRITE_TAC[GSYM APPEND_ASSOC] THEN
    REWRITE_TAC[DROP_LENGTH_APPEND; TAKE_LENGTH_APPEND]]);;

(* HOL4: Overload TypeStamp_InstreamBuffered = TypeStamp (implode           *)
(* "InstreamBuffered") 35 (not used by the theory)                           *)

let TextIOProof_INSTREAM_BUFFERED_def = cake_def
  `TextIOProof_INSTREAM_BUFFERED bactive is =
     SEP_EXISTS rr r wr w buff bcontent fd fdv.
       set_sep_cond (is = Conv instreambuffered_con_stamp [fdv; rr; wr; buff] /\
                     TextIOProof_INSTREAM fd fdv /\
                     instream_buffered_inv r w bcontent bactive) STAR
       REF_NUM rr r STAR
       REF_NUM wr w STAR
       cf_W8ARRAY buff bcontent`;;

let TextIOProof_INSTREAM_BUFFERED_FD_def = cake_def
  `TextIOProof_INSTREAM_BUFFERED_FD bactive fd is =
     SEP_EXISTS rr r wr w buff bcontent fdv.
       set_sep_cond (is = Conv instreambuffered_con_stamp [fdv; rr; wr; buff] /\
                     TextIOProof_INSTREAM fd fdv /\
                     instream_buffered_inv r w bcontent bactive) STAR
       REF_NUM rr r STAR
       REF_NUM wr w STAR
       cf_W8ARRAY buff bcontent`;;

let TextIOProof_INSTREAM_BUFFERED_BL_FD_def = cake_def
  `TextIOProof_INSTREAM_BUFFERED_BL_FD bcontent bactive fd is =
     SEP_EXISTS rr r wr w buff fdv.
       set_sep_cond (is = Conv instreambuffered_con_stamp [fdv; rr; wr; buff] /\
                     TextIOProof_INSTREAM fd fdv /\
                     instream_buffered_inv r w bcontent bactive) STAR
       REF_NUM rr r STAR
       REF_NUM wr w STAR
       cf_W8ARRAY buff bcontent`;;

let TextIOProof_INSTREAM_BUFFERED_BL_FD_RW_def = cake_def
  `TextIOProof_INSTREAM_BUFFERED_BL_FD_RW bcontent bactive fd r w is =
     SEP_EXISTS rr wr buff fdv.
       set_sep_cond (is = Conv instreambuffered_con_stamp [fdv; rr; wr; buff] /\
                     TextIOProof_INSTREAM fd fdv /\
                     instream_buffered_inv r w bcontent bactive) STAR
       REF_NUM rr r STAR
       REF_NUM wr w STAR
       cf_W8ARRAY buff bcontent`;;

(* ------------------------------------------------------------------------- *)
(* -- (HOL4: the specifications of the TextIO functions start here)          *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Local workarounds for the CF proofs below (differences of the kit from    *)
(* HOL4's tactics; each use has a                                             *)
(* comment).  HOL4's >- / THEN1 is THENL [t; ALL_TAC], its                   *)
(* ntac n is REPLICATE_TAC n, qid_spec_tac `v` is SPEC_TAC(`v`,`v`), its     *)
(* fs / rfs / simp / rw are RFS / FS / SIMP / RW with the ARITH_ss marker     *)
(* (ARITH_LIN_ss where HOL4's linear normalisation matters), EVAL_TAC is     *)
(* simplification with the definitions it evaluates (no project EVAL yet),   *)
(* char_BIJ is CHR_ORD and ORD_CHR, Cases_on a list with HOL4's names is     *)
(* NAMED_CASES_ON .. [""; "h t"], Cases_on an llist is MP_TAC (ISPEC ..      *)
(* llist_CASES) THEN STRIP_TAC (then POP_ASSUM SUBST_ALL_TAC for a variable), *)
(* HOL4's pairarg_tac on a triple is PAIRARG_TAC twice, and string literal   *)
(* equations need injectivity "char" (HOL4's srw_ss decides them).           *)
(* ------------------------------------------------------------------------- *)

(* HOL4's assumptions are terms; here the assumption theorems can carry      *)
(* hypotheses with eliminated variables (after SUBST_ALL_TAC-based steps),   *)
(* which the kit's q-tactics count as goal variables: the assumptions are    *)
(* made plain ASSUMEs, their theorems put back                               *)
(* by PROVE_HYP in the justification                                         *)
let BAS6SAUX_CLEAN_ASM_TAC : tactic = fun (asl,w) ->
  let asl' = map (fun (l,th) -> (l, ASSUME (concl th))) asl in
  (null_meta, [asl',w],
   fun i ths -> itlist (fun (_,a) th -> PROVE_HYP (INSTANTIATE_ALL i a) th) asl (hd ths));;

(* HOL4 RESORT_EXISTS_CONV f: the outer existentials ?x1 .. xn. b reordered *)
(* to f [x1; ..; xn] (HOL4's CONV_TAC (RESORT_EXISTS_CONV List.rev))        *)
let BAS6SAUX_RESORT_EXISTS_CONV (f:term list -> term list) : conv = fun tm ->
  EXISTS_PERM_CONV (f (fst (strip_exists tm))) tm;;

(* HOL4 qunabbrev_tac `v` / unabbrev_all_tac / Abbr`v` for the abbreviations *)
(* made by the tactics below (ABBREV_TAC: an assumption t = v): each named   *)
(* abbreviation is removed and v replaced by t in the goal and the           *)
(* assumptions.  A name no longer free in the goal is skipped: the kit's RW  *)
(* and GVS eliminate an abbreviation t = v as a variable equation (HOL4's    *)
(* Abbrev assumptions are protected from that), so it may be expanded       *)
(* already.                                                                  *)
let BAS6SAUX_UNABBREV_TAC (names:string list) : tactic =
  MAP_EVERY (fun s (asl,w as g) ->
      let fr = itlist (fun (_,th) acc -> union (frees (concl th)) acc) asl (frees w) in
      if not (exists (fun v -> fst (dest_var v) = s) fr) then ALL_TAC g else
      FIRST_X_ASSUM (fun th ->
        let t = concl th in
        if is_eq t && is_var (rhs t) && fst (dest_var (rhs t)) = s
        then SUBST_ALL_TAC (SYM th) else failwith "BAS6SAUX_UNABBREV_TAC") g) names;;

(* First-order matching as HOL4's raw_match (Q.sml's rename and abbrev     *)
(* tactics use it): pattern variables not in fixed match any term without   *)
(* the target's bound variables, the same term at every occurrence; fixed  *)
(* variables and constants match themselves (types by type_match).  HOL     *)
(* Light's term_match also matches higher-order (catfs fs against a term    *)
(* with fs inside gives catfs := \fs. ..), HOL4's raw_match does not.        *)
(* Returns the (term, variable) bindings and the type instantiation.        *)
let BAS6SAUX_FO_MATCH (fixed:term list) (pat:term) (t:term) =
  let rec go bvs pat t ((ti,tyi) as env) =
    match pat,t with
      Var(_,_),_ when exists (fun (p,_) -> p = pat) bvs ->
        if snd (find (fun (p,_) -> p = pat) bvs) = t then env else failwith "FO_MATCH"
    | Var(_,ty),_ when not (mem pat fixed) ->
        if exists (fun (_,b) -> vfree_in b t) bvs then failwith "FO_MATCH: bound" else
        let tyi' = type_match ty (type_of t) tyi in
        (match (try Some (fst (find (fun (_,v) -> v = pat) ti)) with Failure _ -> None) with
           Some t0 -> if aconv t0 t then (ti,tyi') else failwith "FO_MATCH"
         | None -> ((t,pat)::ti,tyi'))
    | Var(_,_),_ -> if pat = t then env else failwith "FO_MATCH"
    | Const(n,ty),Const(n',ty') ->
        if n = n' then (ti, type_match ty ty' tyi) else failwith "FO_MATCH"
    | Comb(f,x),Comb(f',x') -> go bvs x x' (go bvs f f' env)
    | Abs(v,b),Abs(v',b') ->
        let tyi' = type_match (type_of v) (type_of v') tyi in
        go ((v,v')::bvs) b b' (ti,tyi')
    | _ -> failwith "FO_MATCH" in
  let ti,tyi = go [] pat t ([],[]) in
  map (fun (t,v) -> t, inst tyi v) ti, tyi;;

(* HOL4 qpat_abbrev_tac `v = pat` (markerLib.PAT_ABBREV_TAC): the first     *)
(* subterm of the goal (pre-order, operator first, as HOL4's gen_find_term) *)
(* that pat matches (pat parsed in the goal's context; its variables free   *)
(* in the goal are fixed, the others match anything; no variable bound      *)
(* around the subterm in the match) is abbreviated as v (ABBREV_TAC: the    *)
(* term is replaced by v in the goal and the assumptions, t = v assumed;    *)
(* HOL4 assumes Abbrev (v = t)); first-order matching (HOL4's raw_match)    *)
let BAS6SAUX_QPAT_ABBREV_TAC (s:string) : tactic = fun (asl,w as g) ->
  let fv = itlist (fun (_,th) acc -> union (frees (concl th)) acc) asl (frees w) in
  let eq = kit_parse_in fv s in
  let l,r = dest_eq eq in
  let rvs = frees r in
  let fixed = intersect rvs fv in
  let finder bvs t =
    if exists (fun v -> mem v rvs) bvs then None else
    try let ti,tyi = BAS6SAUX_FO_MATCH fixed r t in
        if exists (fun (res,_) -> exists (fun b -> vfree_in b res) bvs) ti then None
        else Some (t,tyi)
    with Failure _ -> None in
  let rec find bvs t =
    match finder bvs t with
      Some x -> Some x
    | None ->
        (match t with
           Comb(f,x) -> (match find bvs f with Some y -> Some y | None -> find bvs x)
         | Abs(v,b) -> find (v::bvs) b
         | _ -> None) in
  match find [] w with
    None -> failwith "BAS6SAUX_QPAT_ABBREV_TAC: no matching term found"
  | Some (t,tyi) ->
      let l' = variant (union fv rvs) (inst tyi l) in
      ABBREV_TAC (mk_eq (l',t)) g;;

(* HOL4 qmatch_goalsub_abbrev_tac `pat` as the kit's MATCH_GOALSUB_ABBREV_TAC *)
(* (the first subterm, pre-order, that pat matches; its variables not free  *)
(* in the goal and not named _.. are abbreviated), with HOL4's rule for     *)
(* bound variables: only the abbreviated variables' terms must be free of    *)
(* the variables bound around the subterm; a wildcard may match a term with *)
(* them (the kit rejects such a match, so HOL4's _ STAR _ STAR IOx _ fs'    *)
(* cannot match a postcondition POSTv uv. &(..uv..) STAR ..); the goal's     *)
(* variables are those of the assumptions' conclusions and the goal (HOL4's) *)
(* and the matching is first-order (HOL4's raw_match: BAS6SAUX_FO_MATCH)    *)
let BAS6SAUX_MATCH_GOALSUB_ABBREV_TAC (s:string) : tactic = fun (asl,w as g) ->
  let fr = itlist (fun (_,th) acc -> union (frees (concl th)) acc) asl (frees w) in
  let pat = kit_parse_in fr s in
  let fixed = intersect (frees pat) fr in
  let binds = tryfind (fun (t,bvs) ->
      let ti,_ = BAS6SAUX_FO_MATCH fixed pat t in
      let ti = filter (fun (_,v) -> not (kit_is_uscore v)) ti in
      if exists (fun (t,_) -> exists (fun b -> vfree_in b t) bvs) ti
      then failwith "bound variable" else
      let b = filter (fun (t,v) -> not (t = v)) ti in
      if b = [] then failwith "nothing to abbreviate" else b)
    (kit_rename_places ["sg0"] g) in
  MAP_EVERY (fun (t,v) -> if is_var t then ALL_TAC else ABBREV_TAC (mk_eq(v,t))) binds g;;

(* HOL4 completeInduct_on `M` (numLib, BasicProvers.primInduct) for a term M *)
(* whose variables are bound by the goal's leading quantifiers: those are    *)
(* freed (FREEUP: the other leading variables quantified again in their     *)
(* order), v = M is introduced (v a new variable), the variables of M (HOL4  *)
(* free_vars order: reverse first occurrence) and v are quantified, and     *)
(* complete induction (num_WF, HOL4 COMPLETE_INDUCTION) assumes the          *)
(* hypothesis !m. m < v ==> !vars. m = M ==> ..                              *)
let BAS6SAUX_COMPLETE_INDUCT_ON (s:string) : tactic = fun (asl,w as g) ->
  let fr = itlist (fun (_,th) acc -> union (frees (concl th)) acc) asl (frees w) in
  let vs,_ = strip_forall w in
  let m = kit_parse_in (vs @ fr) s in
  let mvs = frees m in
  let tofree = filter (fun v -> mem v mvs) vs in
  let rebind = filter (fun v -> not (mem v tofree)) vs in
  let first_occ =
    let rec go acc t = match t with
        Var _ -> if mem t acc then acc else t :: acc
      | Const _ -> acc
      | Comb(f,x) -> go (go acc f) x
      | Abs(v,b) -> let acc' = go acc b in acc' in
    go [] m in
  let hol4_frees = filter (fun v -> mem v mvs) first_occ in
  let nv = variant (union fr vs) (mk_var("v",type_of m)) in
  let ex = EXISTS (mk_exists(nv,mk_eq(nv,m)),m) (REFL m) in
  (MAP_EVERY X_GEN_TAC vs THEN
   MAP_EVERY (fun v -> SPEC_TAC(v,v)) (rev rebind) THEN
   X_CHOOSE_THEN nv MP_TAC ex THEN
   MAP_EVERY (fun v -> SPEC_TAC(v,v)) hol4_frees THEN
   SPEC_TAC(nv,nv) THEN
   MATCH_MP_TAC num_WF THEN BETA_TAC THEN X_GEN_TAC nv THEN DISCH_TAC) g;;

(* HOL4 qpat_assum `pat` ttac (Q.PAT_ASSUM, which is FIRST_ASSUM over the   *)
(* matching assumptions): the matching assumptions are tried newest first   *)
(* until ttac succeeds; the kit's QPAT_ASSUM gives ttac the first match     *)
(* only.  The pattern is read as the kit reads it.                          *)
let BAS6SAUX_QPAT_ASSUM (s:string) (ttac:thm_tactic) : tactic = fun g ->
  let pat,fixed = kit_qpat s g in
  FIRST_ASSUM (fun th -> if can (term_match fixed pat) (concl th) then ttac th
                         else failwith "BAS6SAUX_QPAT_ASSUM") g;;

(* HOL4's imp_res_tac takes a theorem !xs. A ==> (B <=> C) in its RES_CANON  *)
(* form, the two implications A ==> B ==> C and A ==> C ==> B; the kit's     *)
(* IMP_RES_TAC keeps the iff, whose resolvent then                           *)
(* rewrites the facts B away.  This gives IMP_RES_TAC HOL4's form            *)
let BAS6SAUX_IFF_RES_CANON (th:thm) : thm =
  let th1 = SPEC_ALL th in
  let a,b = dest_imp (concl th1) in
  let lr,rl = EQ_IMP_RULE (UNDISCH th1) in
  CONJ (GEN_ALL (DISCH a lr)) (GEN_ALL (DISCH a rl));;

(* HOL4's script step by step; the local workarounds have                    *)
(* comments in place.                                                        *)
let raw_openIn_spec = prove
 (`!s sv fs.
     FILENAME s sv /\
     CARD (set_of_list (MAP FST (IO_fs_infds fs))) < MIN (IO_fs_maxFD fs) (256 EXP 8) ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       TextIO_raw_openIn_v [sv]
       (IOFS fs)
       (POSTve
          (\fdv. set_sep_cond (TextIOProof_INSTREAM (fsFFI_nextFD fs) fdv /\
                               fsFFI_validFD (fsFFI_nextFD fs)
                                 (fsFFI_openFileFS s fs ReadMode 0) /\
                               inFS_fname fs s) STAR
                 IOFS (fsFFI_openFileFS s fs ReadMode 0))
          (\e. set_sep_cond (BadFileName_exn e /\ ~inFS_fname fs s) STAR IOFS fs))`,
  (* HOL4: rw [] >> qpat_abbrev_tac `Q = POSTve _ _` >> simp [IOFS_def, fs_ffi_part_def,  *)
  (* IOx_def, IO_def] >> xpull >> qunabbrev_tac `Q`: the precondition only is simplified   *)
  RW[ARITH_LIN_ss] THEN
  CONV_TAC (RATOR_CONV (RAND_CONV (CAKE_SIMP_CONV [ARITH_LIN_ss; IOFS_def; fs_ffi_part_def;
                                                   cf_IOx_def; cf_IO_def]))) THEN
  xpull THEN REPEAT STRIP_TAC THEN
  xcf_with_def (ml_prog_fetch "TextIO_raw_openIn_v_def") THEN
  RFS[ARITH_LIN_ss; FILENAME_def; strlen_def; IOFS_def; IOFS_iobuff_def] THEN
  (* HOL4: REVERSE (Cases_on `consistentFS fs`) >- (xpull >> fs [wfFS_def]) *)
  QCASES_ON "consistentFS fs" THENL [ALL_TAC; xpull THEN RFS[ARITH_LIN_ss; wfFS_def]] THEN
  xpull THEN RENAME_TAC ["cf_W8ARRAY _ fnm0"] THEN
  BAS6SAUX_MATCH_GOALSUB_ABBREV_TAC "catfs fs STAR _" THEN
  (* HOL4: rpt (xlet_auto >- xsimpl) *)
  REPEAT (xlet_auto THENL [xsimpl THEN NO_TAC; ALL_TAC]) THEN
  BAS6SAUX_MATCH_GOALSUB_ABBREV_TAC "cf_W8ARRAY _ fd0" THEN
  BAS6SAUX_CLEAN_ASM_TAC THEN MATCH_GOALSUB_RENAME_TAC "cf_W8ARRAY loc fd0" THEN
  BAS6SAUX_MATCH_GOALSUB_ABBREV_TAC "catfs fs' STAR _" THEN
  QCASES_ON "inFS_fname fs s" THENL
   [xlet "POSTv u2. set_sep_cond (UNIT_TYPE one u2 /\\ fsFFI_nextFD fs < IO_fs_maxFD fs /\\ fsFFI_validFD (fsFFI_nextFD fs) (fsFFI_openFileFS s fs ReadMode 0)) STAR cf_W8ARRAY loc (CONS (word 0) (n2w8 (fsFFI_nextFD fs))) STAR cf_W8ARRAY iobuff_loc fnm0 STAR catfs fs'" THENL
     [BAS6SAUX_UNABBREV_TAC ["catfs"; "fs'"] THEN SIMP[ARITH_LIN_ss] THEN
      xffi THEN xsimpl THEN
      QEXISTS_TAC "APPEND (MAP (word o ORD) (explode s)) [word 0]" THEN
      RFS[ARITH_LIN_ss; strcat_thm] THEN
      SIMP[ARITH_LIN_ss; fs_ffi_part_def; cf_IOx_def; cf_IO_def] THEN
      BAS6SAUX_MATCH_GOALSUB_ABBREV_TAC "cf_FFI_part st f ns" THEN
      CONV_TAC (BAS6SAUX_RESORT_EXISTS_CONV rev) THEN
      MAP_EVERY QEXISTS_TAC ["events"; "ns"; "f"; "st"] THEN xsimpl THEN
      BAS6SAUX_UNABBREV_TAC ["f"; "st"; "ns"; "fd0"] THEN
      (* HOL4's REPLICATE_compute is not needed here; LESS_MOD is MOD_LT *)
      SIMP[ARITH_LIN_ss; mk_ffi_next_def; ffi_open_in_def; getNullTermStr_add_null; MEM_MAP;
           ORD_BOUND; ORD_eq_0; dimword_8; MAP_MAP_o; o_DEF; CHR_ORD; ORD_CHR; chr_to_str_def;
           strcat_thm; LENGTH_explode; LUPDATE_compute; explode_implode; injectivity "char";
           MOD_LT] THEN
      IMP_RES_TAC inFS_fname_ALOOKUP_EXISTS THEN IMP_RES_TAC nextFD_ltX THEN
      (* HOL4 csimp (CONJ_ss): SIMP *)
      SIMP[ARITH_LIN_ss; fsFFI_openFileFS_def; fsFFI_openFile_def; fsFFI_validFD_def] THEN
      RFS[ARITH_LIN_ss; STRING_TYPE_def] THEN xsimpl THEN
      BAS6SAUX_QPAT_ABBREV_TAC "new_events = APPEND events _" THEN
      QEXISTS_TAC "new_events" THEN xsimpl;
      ALL_TAC] THEN
    REPLICATE_TAC 2 (xlet_auto THENL [xsimpl; ALL_TAC]) THEN
    xlet_auto THENL [xsimpl THEN IMP_RES_TAC WORD_UNICITY_R THEN RFS[ARITH_LIN_ss]; ALL_TAC] THEN
    xif THEN cf_instantiate THEN
    xlet_auto THENL [xsimpl THEN RFS[ARITH_LIN_ss; LENGTH_n2w8]; ALL_TAC] THEN
    xcon THEN SIMP[ARITH_LIN_ss; TextIOProof_INSTREAM_def] THEN xsimpl THEN
    RFS[ARITH_LIN_ss; tr_fetch "INSTREAM_TYPE_def"] THEN
    BAS6SAUX_UNABBREV_TAC ["fd0"] THEN
    RFS[ARITH_LIN_ss; EL_LUPDATE; LENGTH_explode; LENGTH_n2w8; TAKE_LENGTH_ID_rwt] THEN
    IMP_RES_TAC nextFD_ltX THEN BAS6SAUX_UNABBREV_TAC ["fs'"] THEN
    RFS[ARITH_LIN_ss; wfFS_openFile; liveFS_openFileFS];
    ALL_TAC] THEN
  xlet "POSTv u2. set_sep_cond (UNIT_TYPE one u2) STAR catfs fs STAR cf_W8ARRAY iobuff_loc fnm0 STAR cf_W8ARRAY loc (LUPDATE (word 1) 0 fd0)" THENL
   [BAS6SAUX_UNABBREV_TAC ["catfs"; "fs'"] THEN SIMP[ARITH_LIN_ss] THEN xffi THEN xsimpl THEN
    SIMP[ARITH_LIN_ss; fs_ffi_part_def; cf_IOx_def; cf_IO_def] THEN
    BAS6SAUX_MATCH_GOALSUB_ABBREV_TAC "cf_FFI_part st f ns" THEN
    CONV_TAC (BAS6SAUX_RESORT_EXISTS_CONV rev) THEN
    MAP_EVERY QEXISTS_TAC ["events"; "ns"; "f"; "st"] THEN xsimpl THEN
    QEXISTS_TAC "APPEND (MAP (word o ORD) (explode s)) [word 0]" THEN RFS[ARITH_LIN_ss; strcat_thm] THEN
    BAS6SAUX_UNABBREV_TAC ["f"; "st"; "ns"; "fd0"] THEN
    SIMP[ARITH_LIN_ss; mk_ffi_next_def; ffi_open_in_def; getNullTermStr_add_null; MEM_MAP; ORD_BOUND;
         ORD_eq_0; dimword_8; MAP_MAP_o; o_DEF; CHR_ORD; ORD_CHR; chr_to_str_def; strcat_thm;
         implode_explode; LENGTH_explode; injectivity "char"; MOD_LT] THEN
    RFS[ARITH_LIN_ss; not_inFS_fname_openFile; STRING_TYPE_def] THEN xsimpl THEN
    BAS6SAUX_QPAT_ABBREV_TAC "new_events = APPEND events _" THEN QEXISTS_TAC "new_events" THEN xsimpl;
    ALL_TAC] THEN
  (xlet_auto THENL [xsimpl; ALL_TAC]) THEN RFS[ARITH_LIN_ss] THEN
  (* HOL4's xlet_auto rewrites the assumptions with Abbrev_def (xlet_simp_spec), so the   *)
  (* abbreviation fd0 unfolds in the side condition 0 < LENGTH fd0; the kit's            *)
  (* abbreviations are equations t = v: unabbreviated here                               *)
  (xlet_auto THENL [xsimpl THEN BAS6SAUX_UNABBREV_TAC ["fd0"] THEN SIMP[ARITH_LIN_ss]; ALL_TAC]) THEN
  (* HOL4's imp_res_tac resolves the iff fully and accepts the goal (CHECK_ASSUME_TAC) *)
  (xlet_auto THENL [xsimpl THEN IMP_RES_TAC WORD_UNICITY_R THEN ASM_MESON_TAC[]; ALL_TAC]) THEN
  xif THENL [BAS6SAUX_UNABBREV_TAC ["fd0"] THEN FS[ARITH_LIN_ss; EL_LUPDATE; HD_LUPDATE]; ALL_TAC] THEN
  xlet_auto THENL [xcon THEN xsimpl; ALL_TAC] THEN xraise THEN xsimpl THEN
  BAS6SAUX_UNABBREV_TAC ["fd0"] THEN SIMP[ARITH_LIN_ss; BadFileName_exn_def; LENGTH_explode]);;
let _ = cf_save_spec "TextIOProof" "raw_openIn_spec" raw_openIn_spec;;

(* STDIO version *)
(* HOL4's script step by step *)
let raw_openIn_STDIO_spec = prove
 (`!s sv fs.
     FILENAME s sv /\
     CARD (set_of_list (MAP FST (IO_fs_infds fs))) < MIN (IO_fs_maxFD fs) (256 EXP 8) ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       TextIO_raw_openIn_v [sv]
       (STDIO fs)
       (POSTve
          (\fdv. set_sep_cond (TextIOProof_INSTREAM (fsFFI_nextFD fs) fdv /\
                               fsFFI_validFD (fsFFI_nextFD fs)
                                 (fsFFI_openFileFS s fs ReadMode 0) /\
                               inFS_fname fs s) STAR
                 STDIO (fsFFI_openFileFS s fs ReadMode 0))
          (\e. set_sep_cond (BadFileName_exn e /\ ~inFS_fname fs s) STAR STDIO fs))`,
  RW[ARITH_LIN_ss; STDIO_def] THEN xpull THEN xapp_spec raw_openIn_spec THEN
  MAP_EVERY QEXISTS_TAC ["set_sep_emp"; "s"; "IO_fs_numchars_fupd (combin_K ll) fs"] THEN
  xsimpl THEN RW[ARITH_LIN_ss] THEN QEXISTS_TAC "ll" THEN RFS[ARITH_LIN_ss; openFileFS_fupd_numchars] THEN
  xsimpl THEN RW[ARITH_LIN_ss] THEN
  RFS[ARITH_LIN_ss; nextFD_numchars; nextFD_numchars; openFileFS_fupd_numchars; STD_streams_openFileFS] THEN
  RFS[ARITH_LIN_ss; GSYM validFD_numchars; GSYM openFileFS_fupd_numchars; inFS_fname_numchars]);;
let _ = cf_save_spec "TextIOProof" "raw_openIn_STDIO_spec" raw_openIn_STDIO_spec;;

(* openOut, openAppend here (HOL4 comment) *)

(* HOL4's script step by step.  Local workarounds: HOL4's                  *)
(* Cases_on with HOL4's names (NAMED_CASES_ON), the hidden hypotheses       *)
(* cleaned first (BAS6SAUX_CLEAN_ASM_TAC); injectivity "char" decides the   *)
(* FFI names' string equations (HOL4's srw_ss does); HOL4's cases_on `fs`   *)
(* >> fs [recordtype_IO_fs_seldef_infds_fupd_def] is QCASES_ON and RFS (the *)
(* record updates are in the simpset); CaseEq "bool" is COND_CASE_EQ.       *)
let raw_closeIn_spec = prove
 (`!fdw fdv fs.
     TextIOProof_INSTREAM fdw fdv ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       TextIO_raw_closeIn_v [fdv]
       (IOFS fs)
       (POSTve
          (\u. set_sep_cond (UNIT_TYPE one u /\ validFileFD fdw (IO_fs_infds fs)) STAR
               IOFS (IO_fs_infds_fupd (ADELKEY fdw) fs))
          (\e. set_sep_cond (InvalidFD_exn e /\ ~validFileFD fdw (IO_fs_infds fs)) STAR
               IOFS fs))`,
  (* HOL4: rw [] >> qpat_abbrev_tac `Q = POSTve _ _` >> simp [IOFS_def, fs_ffi_part_def,  *)
  (* IOx_def, IO_def] >> xpull >> qunabbrev_tac `Q`: the precondition only is simplified   *)
  RW[ARITH_LIN_ss] THEN
  CONV_TAC (RATOR_CONV (RAND_CONV (CAKE_SIMP_CONV [ARITH_LIN_ss; IOFS_def; fs_ffi_part_def;
                                                   cf_IOx_def; cf_IO_def]))) THEN
  xpull THEN REPEAT STRIP_TAC THEN
  xcf_with_def (ml_prog_fetch "TextIO_raw_closeIn_v_def") THEN
  RFS[ARITH_LIN_ss; IOFS_def; IOFS_iobuff_def; TextIOProof_INSTREAM_def] THEN xpull THEN
  (* HOL4 cases_on `buf` names the head and tail h t *)
  RENAME_TAC ["cf_W8ARRAY _ buf"] THEN NAMED_CASES_ON "buf" [""; "h t"] THEN
  RFS[ARITH_LIN_ss; LUPDATE_def] THEN
  xlet_auto THENL [xsimpl; ALL_TAC] THEN RFS[ARITH_LIN_ss; get_in_def] THEN
  xlet "POSTv uv. set_sep_cond (UNIT_TYPE one uv) STAR cf_W8ARRAY iobuff_loc (CONS (if validFileFD fdw (IO_fs_infds fs) then word 0 else word 1) t) STAR cf_IOx fs_ffi_part (if validFileFD fdw (IO_fs_infds fs) then IO_fs_infds_fupd (ADELKEY fdw) fs else fs)" THENL
   [xffi THEN SIMP[ARITH_LIN_ss; IOFS_def; fs_ffi_part_def; cf_IOx_def; cf_IO_def] THEN
    BAS6SAUX_MATCH_GOALSUB_ABBREV_TAC "cf_FFI_part st f ns" THEN xsimpl THEN
    BAS6SAUX_MATCH_GOALSUB_ABBREV_TAC "cf_FFI_part (_ fs') f ns" THEN
    CONV_TAC (BAS6SAUX_RESORT_EXISTS_CONV rev) THEN
    MAP_EVERY QEXISTS_TAC ["events"; "ns"; "f"; "st"] THEN xsimpl THEN
    QEXISTS_TAC "n2w8 fdw" THEN RFS[ARITH_LIN_ss; TextIOProof_FD_def] THEN
    (* HOL4 unabbrev_all_tac *)
    BAS6SAUX_UNABBREV_TAC ["fs'"; "st"; "f"; "ns"] THEN
    SIMP[ARITH_LIN_ss; validFileFD_def] THEN
    (* HOL4 Cases_on `ALOOKUP fs.infds fdw` names the SOME case's value x *)
    BAS6SAUX_CLEAN_ASM_TAC THEN
    NAMED_CASES_ON "ALOOKUP (IO_fs_infds fs) fdw" [""; "x"] THEN RFS[ARITH_LIN_ss] THEN
    TRY (PAIR_CASES_ON `x:inode#mode#num`) THEN
    RFS[ARITH_LIN_ss; mk_ffi_next_def; ffi_close_def; getNullTermStr_insert_atI; ORD_BOUND;
        ORD_eq_0; option_eq_some; dimword_8; MAP_MAP_o; o_DEF; CHR_ORD; ORD_CHR; w82n_n2w8;
        LENGTH_n2w8; implode_explode; LENGTH_explode; fsFFI_closeFD_def; LUPDATE_def;
        injectivity "char"] THEN
    QCASES_ON "fs" THEN RFS[ARITH_LIN_ss] THEN
    IMP_RES_TAC ALOOKUP_NONE THEN RW[ARITH_LIN_ss] THEN
    RFS[ARITH_LIN_ss; liveFS_def; STRING_TYPE_def] THEN xsimpl THEN
    BAS6SAUX_QPAT_ABBREV_TAC "new_events = APPEND events _" THEN
    QEXISTS_TAC "new_events" THEN xsimpl;
    ALL_TAC] THEN
  REPLICATE_TAC 3 (xlet_auto THENL [xsimpl; ALL_TAC]) THEN
  xif THENL [xcon THEN RFS[ARITH_LIN_ss; COND_CASE_EQ] THEN xsimpl; ALL_TAC] THEN
  xlet_auto THENL [xcon THEN xsimpl; ALL_TAC] THEN
  xraise THEN RFS[ARITH_LIN_ss; InvalidFD_exn_def; IOFS_def; COND_CASE_EQ] THEN xsimpl);;
let _ = cf_save_spec "TextIOProof" "raw_closeIn_spec" raw_closeIn_spec;;

(* HOL4's script step by step.  Local workarounds: HOL4's                  *)
(* Cases_on with HOL4's names (NAMED_CASES_ON), the hidden hypotheses       *)
(* cleaned first (BAS6SAUX_CLEAN_ASM_TAC); injectivity "char" decides the   *)
(* FFI names' string equations (HOL4's srw_ss does); HOL4's cases_on `fs`   *)
(* >> fs [recordtype_IO_fs_seldef_infds_fupd_def] is QCASES_ON and RFS (the *)
(* record updates are in the simpset); CaseEq "bool" is COND_CASE_EQ.       *)
let closeOut_spec = prove
 (`!fdw fdv fs.
     TextIOProof_OUTSTREAM fdw fdv ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       TextIO_closeOut_v [fdv]
       (IOFS fs)
       (POSTve
          (\u. set_sep_cond (UNIT_TYPE one u /\ validFileFD fdw (IO_fs_infds fs)) STAR
               IOFS (IO_fs_infds_fupd (ADELKEY fdw) fs))
          (\e. set_sep_cond (InvalidFD_exn e /\ ~validFileFD fdw (IO_fs_infds fs)) STAR
               IOFS fs))`,
  (* HOL4: rw [] >> qpat_abbrev_tac `Q = POSTve _ _` >> simp [IOFS_def, fs_ffi_part_def,  *)
  (* IOx_def, IO_def] >> xpull >> qunabbrev_tac `Q`: the precondition only is simplified   *)
  RW[ARITH_LIN_ss] THEN
  CONV_TAC (RATOR_CONV (RAND_CONV (CAKE_SIMP_CONV [ARITH_LIN_ss; IOFS_def; fs_ffi_part_def;
                                                   cf_IOx_def; cf_IO_def]))) THEN
  xpull THEN REPEAT STRIP_TAC THEN
  xcf_with_def (ml_prog_fetch "TextIO_closeOut_v_def") THEN
  RFS[ARITH_LIN_ss; IOFS_def; IOFS_iobuff_def; TextIOProof_OUTSTREAM_def] THEN xpull THEN
  (* HOL4 cases_on `buf` names the head and tail h t *)
  RENAME_TAC ["cf_W8ARRAY _ buf"] THEN NAMED_CASES_ON "buf" [""; "h t"] THEN
  RFS[ARITH_LIN_ss; LUPDATE_def] THEN
  xlet_auto THENL [xsimpl; ALL_TAC] THEN RFS[ARITH_LIN_ss; get_out_def] THEN
  xlet "POSTv uv. set_sep_cond (UNIT_TYPE one uv) STAR cf_W8ARRAY iobuff_loc (CONS (if validFileFD fdw (IO_fs_infds fs) then word 0 else word 1) t) STAR cf_IOx fs_ffi_part (if validFileFD fdw (IO_fs_infds fs) then IO_fs_infds_fupd (ADELKEY fdw) fs else fs)" THENL
   [xffi THEN SIMP[ARITH_LIN_ss; IOFS_def; fs_ffi_part_def; cf_IOx_def; cf_IO_def] THEN
    BAS6SAUX_MATCH_GOALSUB_ABBREV_TAC "cf_FFI_part st f ns" THEN xsimpl THEN
    BAS6SAUX_MATCH_GOALSUB_ABBREV_TAC "cf_FFI_part (_ fs') f ns" THEN
    CONV_TAC (BAS6SAUX_RESORT_EXISTS_CONV rev) THEN
    MAP_EVERY QEXISTS_TAC ["events"; "ns"; "f"; "st"] THEN xsimpl THEN
    QEXISTS_TAC "n2w8 fdw" THEN RFS[ARITH_LIN_ss; TextIOProof_FD_def] THEN
    (* HOL4 unabbrev_all_tac *)
    BAS6SAUX_UNABBREV_TAC ["fs'"; "st"; "f"; "ns"] THEN
    SIMP[ARITH_LIN_ss; validFileFD_def] THEN
    (* HOL4 Cases_on `ALOOKUP fs.infds fdw` names the SOME case's value x *)
    BAS6SAUX_CLEAN_ASM_TAC THEN
    NAMED_CASES_ON "ALOOKUP (IO_fs_infds fs) fdw" [""; "x"] THEN RFS[ARITH_LIN_ss] THEN
    TRY (PAIR_CASES_ON `x:inode#mode#num`) THEN
    RFS[ARITH_LIN_ss; mk_ffi_next_def; ffi_close_def; getNullTermStr_insert_atI; ORD_BOUND;
        ORD_eq_0; option_eq_some; dimword_8; MAP_MAP_o; o_DEF; CHR_ORD; ORD_CHR; w82n_n2w8;
        LENGTH_n2w8; implode_explode; LENGTH_explode; fsFFI_closeFD_def; LUPDATE_def;
        injectivity "char"] THEN
    QCASES_ON "fs" THEN RFS[ARITH_LIN_ss] THEN
    IMP_RES_TAC ALOOKUP_NONE THEN RW[ARITH_LIN_ss] THEN
    RFS[ARITH_LIN_ss; liveFS_def; STRING_TYPE_def] THEN xsimpl THEN
    BAS6SAUX_QPAT_ABBREV_TAC "new_events = APPEND events _" THEN
    QEXISTS_TAC "new_events" THEN xsimpl;
    ALL_TAC] THEN
  REPLICATE_TAC 3 (xlet_auto THENL [xsimpl; ALL_TAC]) THEN
  xif THENL [xcon THEN RFS[ARITH_LIN_ss; COND_CASE_EQ] THEN xsimpl; ALL_TAC] THEN
  xlet_auto THENL [xcon THEN xsimpl; ALL_TAC] THEN
  xraise THEN RFS[ARITH_LIN_ss; InvalidFD_exn_def; IOFS_def; COND_CASE_EQ] THEN xsimpl);;
let _ = cf_save_spec "TextIOProof" "closeOut_spec" closeOut_spec;;

(* HOL4's script step by step *)
let raw_closeIn_STDIO_spec = prove
 (`!fd fs fdv.
     TextIOProof_INSTREAM fd fdv /\ fd >= 3 /\ fd <= IO_fs_maxFD fs ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       TextIO_raw_closeIn_v [fdv]
       (STDIO fs)
       (POSTve
          (\u. set_sep_cond (UNIT_TYPE one u /\ validFileFD fd (IO_fs_infds fs)) STAR
               STDIO (IO_fs_infds_fupd (ADELKEY fd) fs))
          (\e. set_sep_cond (InvalidFD_exn e /\ ~validFileFD fd (IO_fs_infds fs)) STAR
               STDIO fs))`,
  RW[ARITH_LIN_ss; STDIO_def] THEN xpull THEN xapp_spec raw_closeIn_spec THEN
  MAP_EVERY QEXISTS_TAC ["set_sep_emp"; "IO_fs_numchars_fupd (combin_K ll) fs"; "fd"] THEN
  xsimpl THEN RW[ARITH_LIN_ss] THEN QEXISTS_TAC "ll" THEN RFS[ARITH_LIN_ss; validFileFD_def] THEN xsimpl THEN
  RFS[ARITH_LIN_ss; STD_streams_def; ALOOKUP_ADELKEY] THEN
  QCASES_ON "fd = 0" THEN RFS[ARITH_LIN_ss] THEN
  QCASES_ON "fd = 1" THEN RFS[ARITH_LIN_ss] THEN
  QCASES_ON "fd = 2" THEN RFS[ARITH_LIN_ss] THEN
  (* HOL4's metis_tac[] finds the witness inp; ASM_MESON_TAC[] takes 37 s   *)
  (* without it and 0.2 s with it                                           *)
  QEXISTS_TAC "inp" THEN ASM_MESON_TAC[]);;
let _ = cf_save_spec "TextIOProof" "raw_closeIn_STDIO_spec" raw_closeIn_STDIO_spec;;

(* HOL4's script step by step *)
let closeOut_STDIO_spec = prove
 (`!fd fs fdv.
     TextIOProof_OUTSTREAM fd fdv /\ fd >= 3 /\ fd <= IO_fs_maxFD fs ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       TextIO_closeOut_v [fdv]
       (STDIO fs)
       (POSTve
          (\u. set_sep_cond (UNIT_TYPE one u /\ validFileFD fd (IO_fs_infds fs)) STAR
               STDIO (IO_fs_infds_fupd (ADELKEY fd) fs))
          (\e. set_sep_cond (InvalidFD_exn e /\ ~validFileFD fd (IO_fs_infds fs)) STAR
               STDIO fs))`,
  RW[ARITH_LIN_ss; STDIO_def] THEN xpull THEN xapp_spec closeOut_spec THEN
  MAP_EVERY QEXISTS_TAC ["set_sep_emp"; "IO_fs_numchars_fupd (combin_K ll) fs"; "fd"] THEN
  xsimpl THEN RW[ARITH_LIN_ss] THEN QEXISTS_TAC "ll" THEN RFS[ARITH_LIN_ss; validFileFD_def] THEN xsimpl THEN
  RFS[ARITH_LIN_ss; STD_streams_def; ALOOKUP_ADELKEY] THEN
  QCASES_ON "fd = 0" THEN RFS[ARITH_LIN_ss] THEN
  QCASES_ON "fd = 1" THEN RFS[ARITH_LIN_ss] THEN
  QCASES_ON "fd = 2" THEN RFS[ARITH_LIN_ss] THEN
  (* HOL4's metis_tac[] finds the witness inp; ASM_MESON_TAC[] takes 37 s   *)
  (* without it and 0.2 s with it                                           *)
  QEXISTS_TAC "inp" THEN ASM_MESON_TAC[]);;
let _ = cf_save_spec "TextIOProof" "closeOut_STDIO_spec" closeOut_STDIO_spec;;

(* HOL4's script step by step.  Local workarounds (kit                       *)
(* differences from HOL4): Cases_on an llist by llist_CASES;                 *)
(* HOL4's rw >> TRY (metis_tac ..) applies MESON to the goal it proves (it   *)
(* fails slowly on the other); HOL4's pairarg_tac on a triple is PAIRARG_TAC *)
(* twice; HOL4's EVAL_TAC by the definitions it evaluates; in the first case *)
(* m1 and m0 are unabbreviated before fs [GSYM n2w2_def] and the bound is    *)
(* stated for MIN n k (HOL4: (if n < k then n else k)), since the kit's      *)
(* simpset neither expands MIN nor decides that bound as HOL4's arithmetic   *)
(* does; the Once of HOL4's fs [Lnext_pos_def, Once Lnext_def] (see there);  *)
(* in the second case the final fs keeps the abbreviation fs', so that the   *)
(* subgoal fs' = fs with numchars := t rewrites it (HOL4: fs [Abbr fs', ..]). *)
let writei_spec = prove
 (`wfFS fs ==> 0 < n ==>
   MAX (i + n) 2048 <= LENGTH rest ==> i + n < 256 EXP 2 ==>
   fsFFI_get_file_content fs fd = SOME (content,pos) ==>
   get_mode fs fd = SOME WriteMode ==>
   TextIOProof_FD fd fdv ==> ml_NUM n nv ==> ml_NUM i iv ==>
   bc = CONS h1 (CONS h2 (CONS h3 (CONS h4 rest))) ==>
   cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
     TextIO_writei_v [fdv; nv; iv]
     (cf_IOx fs_ffi_part fs STAR cf_W8ARRAY iobuff_loc bc)
     (POSTve
       (\nwv. SEP_EXISTS nw. set_sep_cond (ml_NUM nw nwv) STAR set_sep_cond (nw > 0) STAR
                             set_sep_cond (nw <= n) STAR
              cf_W8ARRAY iobuff_loc
                (APPEND (CONS (word 0) (n2w2 nw)) (CONS (word i) rest)) STAR
              cf_IOx fs_ffi_part
                (fsFFI_fsupdate fs fd (1 + Lnext_pos (IO_fs_numchars fs)) (pos + nw)
                   (insert_atI (TAKE nw (MAP (CHR o val) (DROP i rest))) pos content)))
       (\e. set_sep_cond (InvalidFD_exn e) STAR
            cf_W8ARRAY iobuff_loc (APPEND (CONS (word 1) (CONS (word n) (n2w2 i))) rest) STAR
            set_sep_cond F STAR
            IOFS (IO_fs_numchars_fupd
                    (combin_K (THE (LDROP (1 + Lnext_pos (IO_fs_numchars fs))
                                          (IO_fs_numchars fs)))) fs)))`,
  STRIP_TAC THEN
  QBY "?ll. IO_fs_numchars fs = ll" (SIMP[ARITH_LIN_ss]) THEN RFS[ARITH_LIN_ss] THEN
  (* HOL4 cases_on `ll` (an llist: no cases theorem registered)             *)
  QBY "~(ll = LNIL)" (MP_TAC(ISPEC `ll:num llist` llist_CASES) THEN STRIP_TAC THEN
                      RFS[ARITH_LIN_ss; wfFS_def; liveFS_def; live_numchars_def]) THEN
  QBY "always (llist_eventually (\\ll. ?k. LHD ll = SOME k /\\ ~(k = 0))) ll"
      (RFS[ARITH_LIN_ss; wfFS_def; liveFS_def; live_numchars_def]) THEN
  (* HOL4: reverse (Cases_on `validFD fd fs`) >- metis_tac [..] *)
  QCASES_ON "fsFFI_validFD fd fs" THENL [ALL_TAC; ASM_MESON_TAC[get_file_content_validFD]] THEN
  POP_ASSUM MP_TAC THEN
  UNDISCH_TAC `IO_fs_numchars fs = ll` THEN LAST_X_ASSUM MP_TAC THEN
  LAST_ASSUM MP_TAC THEN
  MAP_EVERY (fun v -> SPEC_TAC(v,v))
    [`bc:((8)word)list`; `h4:(8)word`; `h3:(8)word`; `h2:(8)word`; `h1:(8)word`; `fs:IO_fs`] THEN
  REPLICATE_TAC 2 (FIRST_X_ASSUM MP_TAC) THEN SPEC_TAC(`ll:num llist`,`ll:num llist`) THEN
  MATCH_MP_TAC always_eventually_ind THEN BETA_TAC THEN
  REPEAT STRIP_TAC THEN
  xcf_with_def (ml_prog_fetch "TextIO_writei_v_def") THEN RFS[ARITH_LIN_ss; TextIOProof_FD_def] THENL
  [(* HOL4: the next element is not 0 *)
     QSUBGOAL "Lnext_pos ll = 0" THENL
      [RFS[ARITH_LIN_ss; misc_Lnext_pos_def; ONCE misc_Lnext_def; liveFS_def;
           live_numchars_def; always_thm] THEN
       (MP_TAC(ISPEC `ll:num llist` llist_CASES) THEN STRIP_TAC THEN RFS[ARITH_LIN_ss]);
       ALL_TAC] THEN
     REPLICATE_TAC 2 ((xlet_auto THEN RFS[ARITH_LIN_ss; n2w2_def; insert_atI_def]) THENL
                      [xsimpl; ALL_TAC]) THEN
     xlet "POSTv uv. set_sep_cond (UNIT_TYPE one uv) STAR cf_W8ARRAY iobuff_loc (CONS (word 0) (CONS (word (MIN n k DIV 256)) (CONS (word (MIN n k)) (CONS (word i) rest)))) STAR cf_IOx fs_ffi_part (fsFFI_fsupdate fs fd 1 (MIN n k + pos) (APPEND (APPEND (TAKE pos content) (TAKE (MIN n k) (MAP (CHR o val) (DROP i rest)))) (DROP (MIN n k + pos) content)))" THENL
      [BAS6SAUX_MATCH_GOALSUB_ABBREV_TAC "_ STAR _ STAR cf_IOx _ fs'" THEN
       CONV_TAC (RATOR_CONV (RAND_CONV (CAKE_SIMP_CONV [ARITH_LIN_ss; fs_ffi_part_def; cf_IOx_def; cf_IO_def]))) THEN
       xpull THEN
       xffi THEN xsimpl THEN
       RFS[ARITH_LIN_ss; IOFS_def; cf_IOx_def; fs_ffi_part_def; mk_ffi_next_def; cf_IO_def] THEN
       BAS6SAUX_MATCH_GOALSUB_ABBREV_TAC "cf_FFI_part st f ns" THEN
       CONV_TAC (BAS6SAUX_RESORT_EXISTS_CONV rev) THEN
       MAP_EVERY QEXISTS_TAC ["events"; "ns"; "f"; "st"] THEN xsimpl THEN
       QEXISTS_TAC "n2w8 fd" THEN BAS6SAUX_UNABBREV_TAC ["f"; "st"; "ns"] THEN
       RFS[ARITH_LIN_ss; mk_ffi_next_def; w82n_n2w8; LENGTH_n2w8; ffi_write_def; MEM_MAP; ORD_BOUND;
           ORD_eq_0; wfFS_LDROP; dimword_8; MAP_MAP_o; o_DEF; CHR_ORD; ORD_CHR; implode_explode;
           LENGTH_explode; HD_LUPDATE; LUPDATE_def; option_eq_some; fsFFI_validFD_def;
           fsFFI_write_def; fsFFI_get_file_content_def; injectivity "char"] THEN
       PAIRARG_TAC THEN PAIRARG_TAC THEN RFS[ARITH_LIN_ss] THEN xsimpl THEN
       QBY "MEM fd (MAP FST (IO_fs_infds fs))" (ASM_MESON_TAC[MEM_MAP; IN_SET_OF_LIST]) THEN
       (* HOL4: rw [] >> TRY (metis_tac [..]): MESON on the first goal only *)
       RW[ARITH_LIN_ss] THENL [ASM_MESON_TAC[STRING_TYPE_def; wfFS_fsupdate; liveFS_fsupdate]; ALL_TAC] THEN
       (* HOL4 cases_on `fs.numchars` *)
       MP_TAC(ISPEC `IO_fs_numchars fs` llist_CASES) THEN STRIP_TAC THEN
       BAS6SAUX_UNABBREV_TAC ["fs'"] THEN RFS[ARITH_LIN_ss; fsFFI_fsupdate_def] THEN
       RFS[ARITH_LIN_ss; GSYM n2w2_def] THEN
       QBY "i < 2 EXP (2 * 8)" (RFS[ARITH_LIN_ss]) THEN IMP_RES_TAC w22n_n2w2 THEN
       QBY "n < 2 EXP (2 * 8)" (RFS[ARITH_LIN_ss]) THEN IMP_RES_TAC w22n_n2w2 THEN
       RW[ARITH_LIN_ss] THEN FS[ARITH_LIN_ss] THEN
       QCASES_ON "md" THEN RFS[ARITH_LIN_ss] THENL [FS[ARITH_LIN_ss; get_mode_def]; ALL_TAC] THEN
       xsimpl THEN SIMP[ARITH_LIN_ss; n2w2_def] THEN
       BAS6SAUX_QPAT_ABBREV_TAC "new_events = APPEND events _" THEN QEXISTS_TAC "new_events" THEN
       xsimpl;
       ALL_TAC] THEN
     BAS6SAUX_MATCH_GOALSUB_ABBREV_TAC "_ STAR cf_IOx _ fs'" THEN
     BAS6SAUX_MATCH_GOALSUB_ABBREV_TAC "cf_W8ARRAY _ (CONS _ (CONS m1 (CONS m0 (CONS (word i) rest))))" THEN
     RFS[ARITH_LIN_ss] THEN
     REPLICATE_TAC 3 (xlet_auto THENL [xsimpl; ALL_TAC]) THEN
     xif THEN RFS[ARITH_LIN_ss; FALSE_def] THEN cf_instantiate THEN
     REPLICATE_TAC 2 (xlet_auto THENL [xsimpl; ALL_TAC]) THEN
     (* HOL4: fs [GSYM n2w2_def] >> `(if n < k then n else k) < 2 EXP 16` by fs [] *)
     BAS6SAUX_UNABBREV_TAC ["m1"; "m0"] THEN RFS[ARITH_LIN_ss; GSYM n2w2_def] THEN
     QBY "MIN n k < 2 EXP (2 * 8)" (RFS[ARITH_LIN_ss; MIN_DEF] THEN RW[ARITH_LIN_ss]) THEN
     progress w22n_n2w2 THEN
     xif THEN RFS[ARITH_LIN_ss; FALSE_def] THEN xvar THEN xsimpl THEN
     RFS[ARITH_LIN_ss; IOFS_def; wfFS_fsupdate; liveFS_fsupdate] THEN cf_instantiate THEN
     BAS6SAUX_UNABBREV_TAC ["fs'"] THEN RFS[ARITH_LIN_ss; MIN_DEF; insert_atI_def] THEN xsimpl THEN
     RW[ARITH_LIN_ss];
   (* HOL4: the next element is 0 *)
  (* HOL4: cases_on `ll` >- fs [..] *)
  (MP_TAC(ISPEC `ll:num llist` llist_CASES) THEN STRIP_TAC THEN POP_ASSUM SUBST_ALL_TAC THENL
   [RFS[ARITH_LIN_ss; liveFS_def; live_numchars_def]; ALL_TAC]) THEN
  (* HOL4: NTAC 2 (xlet_auto >- (xsimpl >> EVAL_TAC >> fs[LUPDATE_def])); the EVAL_TAC   *)
  (* goal 4 <= LENGTH (insert_atI (n2w2 n) 0 ..) by the definitions it evaluates       *)
  REPLICATE_TAC 2 (xlet_auto THENL
    [xsimpl THEN SIMP[ARITH_LIN_ss; insert_atI_def; n2w2_def] THEN RFS[ARITH_LIN_ss; LUPDATE_def]; ALL_TAC]) THEN
  xlet "POSTv uv. set_sep_cond (UNIT_TYPE one uv) STAR cf_W8ARRAY iobuff_loc (CONS (word 0) (CONS (word 0) (CONS (word 0) (CONS (word i) rest)))) STAR cf_IOx fs_ffi_part (fsFFI_fsupdate fs fd 1 pos (APPEND (APPEND (TAKE pos content) (TAKE 0 (MAP (CHR o val) (DROP i rest)))) (DROP pos content)))" THENL
   [BAS6SAUX_MATCH_GOALSUB_ABBREV_TAC "_ STAR _ STAR cf_IOx _ fs'" THEN
    CONV_TAC (RATOR_CONV (RAND_CONV (CAKE_SIMP_CONV [ARITH_LIN_ss; fs_ffi_part_def; cf_IOx_def; cf_IO_def]))) THEN
    xpull THEN
    xffi THEN xsimpl THEN
    RFS[ARITH_LIN_ss; IOFS_def; cf_IOx_def; fs_ffi_part_def; mk_ffi_next_def; cf_IO_def] THEN
    BAS6SAUX_MATCH_GOALSUB_ABBREV_TAC "cf_FFI_part st f ns" THEN
    CONV_TAC (BAS6SAUX_RESORT_EXISTS_CONV rev) THEN
    MAP_EVERY QEXISTS_TAC ["events"; "ns"; "f"; "st"] THEN xsimpl THEN
    QEXISTS_TAC "n2w8 fd" THEN BAS6SAUX_UNABBREV_TAC ["f"; "st"; "ns"] THEN
    RFS[ARITH_LIN_ss; mk_ffi_next_def; ffi_write_def; MEM_MAP; ORD_BOUND;
        ORD_eq_0; wfFS_LDROP; dimword_8; MAP_MAP_o; o_DEF; CHR_ORD; ORD_CHR; implode_explode;
        LENGTH_explode; HD_LUPDATE; LUPDATE_def; option_eq_some; fsFFI_validFD_def;
        fsFFI_write_def; fsFFI_get_file_content_def; w82n_n2w8; LENGTH_n2w8; injectivity "char"] THEN
    PAIRARG_TAC THEN PAIRARG_TAC THEN xsimpl THEN
    QBY "MEM fd (MAP FST (IO_fs_infds fs))" (ASM_MESON_TAC[MEM_MAP; IN_SET_OF_LIST]) THEN
    (* HOL4: rw [] >> TRY (metis_tac [..]): MESON on the first goal only *)
    RW[ARITH_LIN_ss] THENL [ASM_MESON_TAC[STRING_TYPE_def; wfFS_fsupdate; liveFS_fsupdate]; ALL_TAC] THEN
    BAS6SAUX_UNABBREV_TAC ["fs'"] THEN RFS[ARITH_LIN_ss; fsFFI_fsupdate_def; insert_atI_def; n2w2_def] THEN
    RFS[ARITH_LIN_ss; GSYM n2w2_def] THEN
    QBY "i < 2 EXP (2 * 8)" (RFS[ARITH_LIN_ss]) THEN IMP_RES_TAC w22n_n2w2 THEN
    QBY "n < 2 EXP (2 * 8)" (RFS[ARITH_LIN_ss]) THEN IMP_RES_TAC w22n_n2w2 THEN
    RW[ARITH_LIN_ss] THEN FS[ARITH_LIN_ss] THEN
    QCASES_ON "md" THEN RFS[ARITH_LIN_ss] THENL [FS[ARITH_LIN_ss; get_mode_def]; ALL_TAC] THEN
    xsimpl THEN
    BAS6SAUX_QPAT_ABBREV_TAC "new_events = APPEND events _" THEN QEXISTS_TAC "new_events" THEN xsimpl;
    ALL_TAC] THEN
  REPLICATE_TAC 3 (xlet_auto THENL [xsimpl; ALL_TAC]) THEN
  xif THEN RFS[ARITH_LIN_ss; FALSE_def] THEN cf_instantiate THEN
  REPLICATE_TAC 2 (xlet_auto THENL [xsimpl; ALL_TAC]) THEN
  RFS[ARITH_LIN_ss; w22n_def] THEN xif THEN RFS[ARITH_LIN_ss; TRUE_def] THEN cf_instantiate THEN
  BAS6SAUX_MATCH_GOALSUB_ABBREV_TAC "_ STAR cf_IOx _ fs'" THEN
  xapp THEN xsimpl THEN
  CONV_TAC (BAS6SAUX_RESORT_EXISTS_CONV rev) THEN
  QEXISTS_TAC "fs'" THEN xsimpl THEN
  QSUBGOAL "t = IO_fs_numchars fs'" THENL
   [BAS6SAUX_UNABBREV_TAC ["fs'"] THEN RFS[ARITH_LIN_ss; fsFFI_fsupdate_def; fsFFI_get_file_content_def] THEN
    PAIRARG_TAC THEN RFS[ARITH_LIN_ss; LDROP_1];
    ALL_TAC] THEN
  QSUBGOAL "fs' = IO_fs_numchars_fupd (combin_K t) fs" THENL
   [IMP_RES_TAC validFD_ALOOKUP THEN BAS6SAUX_UNABBREV_TAC ["fs'"] THEN
    RFS[ARITH_LIN_ss; wfFS_def; fsFFI_fsupdate_def] THEN
    RFS[ARITH_LIN_ss; IO_fs_component_equality] THEN RFS[ARITH_LIN_ss; wfFS_def; fsFFI_get_file_content_def] THEN
    PAIRARG_TAC THEN PAIRARG_TAC THEN RFS[ARITH_LIN_ss; AFUPDKEY_unchanged; LDROP_1];
    ALL_TAC] THEN
  (* HOL4: fs [Abbr `fs'`, ..]: here fs' is rewritten by the subgoal above *)
  RFS[ARITH_LIN_ss; fsFFI_get_file_content_def; liveFS_def; live_numchars_def; fsFFI_fsupdate_def; LDROP_1;
      wfFS_fsupdate; fsFFI_validFD_def; liveFS_fsupdate; IOFS_def] THEN
  PAIRARG_TAC THEN RFS[ARITH_LIN_ss; AFUPDKEY_unchanged] THEN
  RFS[ARITH_LIN_ss; wfFS_def; liveFS_def; live_numchars_def] THEN
  IMP_RES_TAC always_thm THEN
  (* HOL4's fs uses Once th once per assumption and once on the goal, the kit's RFS *)
  (* once per call: in the second case an assumption takes it (then SIMP, goal only) *)
  QBY "Lnext_pos (LCONS 0 t) = SUC (Lnext_pos t)"
    ((RFS[ARITH_LIN_ss; misc_Lnext_pos_def; ONCE misc_Lnext_def] THEN NO_TAC) ORELSE
     SIMP[ARITH_LIN_ss; misc_Lnext_pos_def; ONCE misc_Lnext_def]) THEN
  SIMP[ARITH_LIN_ss; ADD] THEN xsimpl THEN
  (* HOL4 cases_on `t` *)
  MP_TAC(ISPEC `t:num llist` llist_CASES) THEN STRIP_TAC THEN POP_ASSUM SUBST_ALL_TAC THEN
  RFS[ARITH_LIN_ss; get_mode_def] THEN RW[ARITH_LIN_ss] THEN cf_instantiate THEN xsimpl]);;
let _ = cf_save_spec "TextIOProof" "writei_spec" writei_spec;;

(* HOL4's script step by step; local workarounds commented in               *)
(* place.                                                                    *)
let write_spec = prove
 (`!n fs fd i pos h1 h2 h3 h4 rest bc fdv nv iv content.
     wfFS fs ==> MAX (i + n) 2048 <= LENGTH rest ==> i + n < 256 EXP 2 ==>
     fsFFI_get_file_content fs fd = SOME (content,pos) ==>
     get_mode fs fd = SOME WriteMode ==>
     TextIOProof_FD fd fdv ==> ml_NUM n nv ==> ml_NUM i iv ==>
     bc = CONS h1 (CONS h2 (CONS h3 (CONS h4 rest))) ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       TextIO_write_v [fdv; nv; iv]
       (cf_IOx fs_ffi_part fs STAR cf_W8ARRAY iobuff_loc bc)
       (POSTv nwv. SEP_EXISTS k.
          IOFS (fsFFI_fsupdate fs fd k (pos + n)
                  (insert_atI (TAKE n (MAP (CHR o val) (DROP i rest))) pos content)))`,
  STRIP_TAC THEN QBY "?N. n <= N" (QEXISTS_TAC "n" THEN RFS[ARITH_LIN_ss]) THEN
  FIRST_X_ASSUM MP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  HOL4_INDUCT_ON "N" THEN REPEAT STRIP_TAC THEN
  xcf_with_def (ml_prog_fetch "TextIO_write_v_def") THEN
  (* HOL4: >>(xlet_auto >- xsimpl >> xif >- (..)) on both cases; xif leaves one *)
  (* goal in the base case and two in the step: HOL4's >- is THEN1 here         *)
  (xlet_auto THENL [xsimpl; ALL_TAC]) THEN
  cfTacticsLib_THEN1 (xif)
    (TRY cf_instantiate THEN xcon THEN SIMP[ARITH_LIN_ss; IOFS_iobuff_def; IOFS_def] THEN xsimpl THEN
     QEXISTS_TAC "0" THEN
     (* HOL4's arith_ss rewrites n <= 0 to n = 0 (LESS_EQ_0): CONJUNCT1 LE *)
     RFS[ARITH_LIN_ss; CONJUNCT1 LE; fsupdate_unchanged; insert_atI_def] THEN xsimpl) THEN
  (xlet_auto THEN xsimpl) THENL
   [SIMP[ARITH_LIN_ss] THEN xsimpl THEN RW[ARITH_LIN_ss] THEN cf_instantiate THEN xsimpl; ALL_TAC] THEN
  (xlet_auto THENL [xsimpl; ALL_TAC]) THEN
  (* HOL4: reverse xif >- (..) *)
  xif THENL
   [ALL_TAC;
    xcon THEN xsimpl THEN RFS[ARITH_LIN_ss; IOFS_def; IOFS_iobuff_def] THEN xsimpl THEN
    QEXISTS_TAC "Lnext_pos (IO_fs_numchars fs) + 1" THEN QBY "nw = n" (RFS[ARITH_LIN_ss]) THEN xsimpl THEN
    IMP_RES_TAC get_file_content_validFD THEN
    (* HOL4's validFD fd fs is MEM fd .. there (MEM and IN set_of_list)     *)
    RFS[ARITH_LIN_ss; wfFS_fsupdate; fsFFI_validFD_def; IN_SET_OF_LIST; always_DROP; AFUPDKEY_ALOOKUP;
        liveFS_fsupdate; fsFFI_get_file_content_def; LENGTH_n2w2]] THEN
  REPLICATE_TAC 2 (xlet_auto THENL [xsimpl; ALL_TAC]) THEN
  BAS6SAUX_MATCH_GOALSUB_ABBREV_TAC "cf_IOx _ fs'" THEN
  QBY "n - nw <= N" (RFS[ARITH_LIN_ss]) THEN
  FIRST_X_ASSUM (QSPECL_THEN ["n - nw"] ASSUME_TAC) THEN FS[ARITH_LIN_ss] THEN
  FIRST_X_ASSUM (QSPECL_THEN ["fs'"; "fd"; "nw + i"; "pos + nw"] ASSUME_TAC) THEN
  (* HOL4's FIRST_X_ASSUM passes ASSUME t, so the variables of the hypothesis *)
  (* specialised above stay fixed in xapp_spec; here its theorem has the      *)
  (* induction hypothesis as hypothesis, so they are made plain ASSUMEs first *)
  BAS6SAUX_CLEAN_ASM_TAC THEN FIRST_X_ASSUM xapp_spec THEN xsimpl THEN RFS[ARITH_LIN_ss; n2w2_def] THEN
  QEXISTS_TAC "insert_atI (TAKE nw (MAP (CHR o val) (DROP i rest))) pos content" THEN
  (* HOL4: NTAC 3 (strip_tac >- (..)); its pairarg_tac on a triple is PAIRARG_TAC twice *)
  REPLICATE_TAC 3 (STRIP_TAC THENL
   [IMP_RES_TAC get_file_content_validFD THEN BAS6SAUX_UNABBREV_TAC ["fs'"] THEN
    RFS[ARITH_LIN_ss; liveFS_def; live_numchars_def; LDROP_1; wfFS_fsupdate; fsFFI_validFD_def;
        IN_SET_OF_LIST; always_DROP; AFUPDKEY_ALOOKUP; fsFFI_get_file_content_def; get_mode_def] THEN
    PAIRARG_TAC THEN PAIRARG_TAC THEN RFS[ARITH_LIN_ss; fsFFI_fsupdate_def; always_DROP; AFUPDKEY_ALOOKUP] THEN
    IMP_RES_TAC NOT_LFINITE_DROP THEN
    FIRST_X_ASSUM (QSPEC_THEN "Lnext_pos (IO_fs_numchars fs) + 1" ASSUME_TAC) THEN
    RFS[ARITH_LIN_ss] THEN IMP_RES_TAC NOT_LFINITE_DROP_LFINITE;
    ALL_TAC]) THEN
  RW[ARITH_LIN_ss] THEN QEXISTS_TAC "Lnext_pos (IO_fs_numchars fs) + 1 + x" THEN
  BAS6SAUX_UNABBREV_TAC ["fs'"] THEN RFS[ARITH_LIN_ss; wfFS_def; fsupdate_o; insert_atI_insert_atI] THEN
  (* HOL4: qmatch_abbrev_tac (the whole goal) *)
  BAS6SAUX_MATCH_GOALSUB_ABBREV_TAC "_ (_ _ _ _ _ (_ c1 _ _)) ==>> _ (_ _ _ _ _ (_ c2 _ _)) STAR _" THEN
  QSUFFICES_BY "c1 = c2" xsimpl THEN BAS6SAUX_UNABBREV_TAC ["c1"; "c2"] THEN RFS[ARITH_LIN_ss] THEN
  PURE_ONCE_REWRITE_TAC[ISPECL [`i:num`; `nw:num`] ADD_SYM] THEN
  (* HOL4's take_drop_partition (rich_list) is mergesort.ml's LSORTAUX_take_drop_partition; *)
  (* ARITH_ss here: the linear normalisation would undo the commutation above              *)
  RFS[ARITH_ss; ONCE ADD_SYM; GSYM DROP_DROP_T; LSORTAUX_take_drop_partition; MAP_DROP]);;
let _ = cf_save_spec "TextIOProof" "write_spec" write_spec;;

(* output1_spec: HOL4's script, step by step.                               *)
(* HOL4's Cases_on                                                          *)
(* `bdef` / `t` are case splits with HOL4's names h and t (NAMED_CASES_ON),  *)
(* HOL4's fs, rw, simp are RFS, RW, SIMP with ARITH_LIN_ss; before each     *)
(* rename the assumptions are made plain ASSUMEs (BAS6SAUX_CLEAN_ASM_TAC: a *)
(* case split leaves t = CONS h' t' in their hidden hypotheses, which the    *)
(* RENAME patterns treat as fixed).                                          *)
let output1_spec = prove
 (`!fd fdv c cv (bc:A) content pos.
     fsFFI_get_file_content fs fd = SOME (content,pos) ==>
     get_mode fs fd = SOME WriteMode ==>
     ml_CHAR c cv ==> TextIOProof_OUTSTREAM fd fdv ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       TextIO_output1_v [fdv; cv]
       (IOFS fs)
       (POSTv uv.
          set_sep_cond (UNIT_TYPE one uv) STAR SEP_EXISTS k.
          IOFS (fsFFI_fsupdate fs fd k (pos + 1) (insert_atI [c] pos content)))`,
  (* rpt strip_tac >> xcf_with_def TextIO_output1_v_def >> fs[IOFS_def,IOFS_iobuff_def] >> *)
  (* xpull >> rename [`W8ARRAY _ bdef`] >>                                                 *)
  REPEAT STRIP_TAC THEN xcf_with_def (ml_prog_fetch "TextIO_output1_v_def") THEN
  RFS[ARITH_LIN_ss; IOFS_def; IOFS_iobuff_def] THEN
  xpull THEN RENAME_TAC ["cf_W8ARRAY _ bdef"] THEN
  (* ntac 3 (xlet_auto >- xsimpl) >> fs [OUTSTREAM_def] >>                                *)
  REPLICATE_TAC 3 (xlet_auto THENL [xsimpl; ALL_TAC]) THEN
  RFS[ARITH_LIN_ss; TextIOProof_OUTSTREAM_def] THEN
  (* xlet_auto >- xsimpl >> fs [get_out_def] >>                                            *)
  xlet_auto THENL [xsimpl; ALL_TAC] THEN RFS[ARITH_LIN_ss; get_out_def] THEN
  (* Cases_on `bdef` >> fs[] >> qmatch_goalsub_rename_tac`h1 :: t` >>                      *)
  NAMED_CASES_ON "bdef" [""; "h t"] THEN RFS[ARITH_LIN_ss] THEN
  BAS6SAUX_CLEAN_ASM_TAC THEN MATCH_GOALSUB_RENAME_TAC "CONS h1 t" THEN
  (* Cases_on `t` >> fs[] >> qmatch_goalsub_rename_tac`h1 :: h2 :: t` >>                    *)
  NAMED_CASES_ON "t" [""; "h t"] THEN RFS[ARITH_LIN_ss] THEN
  BAS6SAUX_CLEAN_ASM_TAC THEN MATCH_GOALSUB_RENAME_TAC "CONS h1 (CONS h2 t)" THEN
  (* Cases_on `t` >> fs[] >> qmatch_goalsub_rename_tac`h1 :: h2 :: h3 :: t` >>              *)
  NAMED_CASES_ON "t" [""; "h t"] THEN RFS[ARITH_LIN_ss] THEN
  BAS6SAUX_CLEAN_ASM_TAC THEN MATCH_GOALSUB_RENAME_TAC "CONS h1 (CONS h2 (CONS h3 t))" THEN
  (* Cases_on `t` >> fs[] >> qmatch_goalsub_rename_tac`h1 :: h2 :: h3 :: h4 :: t` >>        *)
  NAMED_CASES_ON "t" [""; "h t"] THEN RFS[ARITH_LIN_ss] THEN
  BAS6SAUX_CLEAN_ASM_TAC THEN MATCH_GOALSUB_RENAME_TAC "CONS h1 (CONS h2 (CONS h3 (CONS h4 t)))" THEN
  (* Cases_on `t` >> fs[] >> qmatch_goalsub_rename_tac`h1 :: h2 :: h3 :: h4 :: h5 :: t` >>  *)
  NAMED_CASES_ON "t" [""; "h t"] THEN RFS[ARITH_LIN_ss] THEN
  BAS6SAUX_CLEAN_ASM_TAC THEN
  MATCH_GOALSUB_RENAME_TAC "CONS h1 (CONS h2 (CONS h3 (CONS h4 (CONS h5 t))))" THEN
  (* simp[LUPDATE_compute] >> xlet_auto >-(xsimpl >> fs [FD_def]) >>                        *)
  SIMP[ARITH_LIN_ss; LUPDATE_compute] THEN
  xlet_auto THENL [xsimpl THEN RFS[ARITH_LIN_ss; TextIOProof_FD_def]; ALL_TAC] THEN
  (* xcon >> fs[IOFS_def,IOFS_iobuff_def] >> xsimpl >> rw[] >>                              *)
  (* fs[CHR_ORD,LESS_MOD,ORD_BOUND] >> qexists_tac`k` >> xsimpl                             *)
  xcon THEN RFS[ARITH_LIN_ss; IOFS_def; IOFS_iobuff_def] THEN xsimpl THEN RW[ARITH_LIN_ss] THEN
  RFS[ARITH_LIN_ss; CHR_ORD; LESS_MOD; ORD_BOUND] THEN QEXISTS_TAC "k" THEN xsimpl);;
let _ = cf_save_spec "TextIOProof" "output1_spec" output1_spec;;

(* HOL4's script step by step *)
let output1_STDIO_spec = prove
 (`!fd. fsFFI_get_file_content fs fd = SOME (content,pos) /\
        get_mode fs fd = SOME WriteMode /\
        ml_CHAR c cv /\ TextIOProof_OUTSTREAM fd fdv ==>
        cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
          TextIO_output1_v [fdv; cv]
          (STDIO fs)
          (POSTv uv.
             set_sep_cond (UNIT_TYPE one uv) STAR
             STDIO (fsFFI_fsupdate fs fd 0 (pos + 1) (insert_atI [c] pos content)))`,
  RW[ARITH_LIN_ss; STDIO_def] THEN xpull THEN xapp_spec output1_spec THEN
  MP_TAC (SYM (SPEC_ALL get_file_content_numchars)) THEN RW[ARITH_LIN_ss] THEN
  MP_TAC get_mode_with_numchars THEN RW[ARITH_LIN_ss] THEN
  cf_instantiate THEN SIMP[ARITH_LIN_ss; GSYM validFD_numchars] THEN xsimpl THEN RW[ARITH_LIN_ss] THEN
  QEXISTS_TAC "THE (LDROP x ll)" THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC STD_streams_fsupdate THEN RFS[ARITH_LIN_ss] THEN
    RFS[ARITH_LIN_ss; STD_streams_def; fsFFI_get_file_content_def] THEN
    (* HOL4's pairarg_tac on a triple *)
    PAIRARG_TAC THEN PAIRARG_TAC THEN RFS[ARITH_LIN_ss] THEN
    FIRST_X_ASSUM (QSPECL_THEN ["2"; "WriteMode"; "LENGTH err"] MP_TAC) THEN
    FIRST_X_ASSUM (QSPECL_THEN ["1"; "WriteMode"; "LENGTH out"] MP_TAC) THEN
    RW[ARITH_LIN_ss] THEN FS[ARITH_LIN_ss] THEN RW[ARITH_LIN_ss] THEN RFS[ARITH_LIN_ss] THEN
    SIMP[ARITH_LIN_ss; insert_atI_def; LENGTH_TAKE_EQ];
    ALL_TAC] THEN
  (* HOL4 qmatch_abbrev_tac (the whole goal) *)
  BAS6SAUX_MATCH_GOALSUB_ABBREV_TAC "IOFS fs1 ==>> IOFS fs2 STAR _" THEN
  QSUFFICES_BY "fs1 = fs2" xsimpl THEN RFS[ARITH_LIN_ss; fsFFI_get_file_content_def] THEN
  PAIRARG_TAC THEN PAIRARG_TAC THEN RFS[ARITH_LIN_ss] THEN
  BAS6SAUX_UNABBREV_TAC ["fs1"; "fs2"] THEN RW[ARITH_LIN_ss; IO_fs_component_equality; fsFFI_fsupdate_def]);;
let _ = cf_save_spec "TextIOProof" "output1_STDIO_spec" output1_STDIO_spec;;

(* HOL4's script step by step *)
let output1_stdOut_spec = prove
 (`ml_CHAR c cv ==>
   cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
     TextIO_output1_v [stdout_v; cv]
     (STDIO fs)
     (POSTv uv. set_sep_cond (UNIT_TYPE one uv) STAR
                STDIO (TextIOProof_add_stdo 1 "stdout" fs (chr_to_str c)))`,
  STRIP_TAC THEN
  (* HOL4: rewrite_tac [Once STDIO_STD_streams]: its first occurrence, the precondition *)
  CONV_TAC (RATOR_CONV (RAND_CONV (ONCE_REWRITE_CONV [STDIO_STD_streams]))) THEN xpull THEN
  DRULE get_file_content_stdout THEN REPEAT STRIP_TAC THEN
  xapp_spec output1_STDIO_spec THEN cf_instantiate THEN
  (* HOL4's Req0 th: the kit's SIMP takes the conditional rewrite as it is *)
  SIMP[ARITH_LIN_ss; OUTSTREAM_stdout; STD_streams_get_mode] THEN xsimpl THEN
  SIMP[ARITH_LIN_ss; fsupdate_add_stdout_str] THEN xsimpl);;
let _ = cf_save_spec "TextIOProof" "output1_stdOut_spec" output1_stdOut_spec;;

(* HOL4's val tac, the common end of output1_stdout_spec, output1_stderr_spec,  *)
(* print_spec and output_stderr_spec (after xapp_spec of the STDIO spec), step   *)
(* by step.  Local workarounds: HOL4's imp_res_tac stdo_UNICITY_R takes the     *)
(* RES_CANON form (BAS6SAUX_IFF_RES_CANON), of which the first half: HOL4    *)
(* discards the resolvents of the second, which are assumptions already (the *)
(* kit's IMP_RES_TAC adds them again, as the newest, and instantiate then     *)
(* picks the other stream); HOL4's EVAL_TAC >> simp [EVAL_RULE               *)
(* stdout_v_thm, EVAL_RULE stderr_v_thm] proves OUTSTREAM 1 stdout_v (or 2     *)
(* stderr_v): no project EVAL, p1's OUTSTREAM_stdout and OUTSTREAM_stderr are   *)
(* those facts; HOL4's Q.GEN `l2` insert_atI_end is GEN `l2:A list` (the       *)
(* lemma's type variable), and as there the instance is for the variable x     *)
(* named by SELECT_ELIM_TAC.                                                    *)
let tac : tactic =
  SIMP[ARITH_LIN_ss; w82n_n2w8; TextIOProof_FD_def; LENGTH_n2w8; STRING_TYPE_def] THEN xsimpl THEN
  IMP_RES_TAC STD_streams_stdout THEN IMP_RES_TAC STD_streams_stderr THEN
  SIMP[ARITH_LIN_ss; TextIOProof_add_stdo_def; TextIOProof_up_stdo_def] THEN
  HOL4_SELECT_ELIM_TAC THEN CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  RW[ARITH_LIN_ss] THEN IMP_RES_TAC (CONJUNCT1 (BAS6SAUX_IFF_RES_CANON stdo_UNICITY_R)) THEN RVEQ_TAC THEN
  RFS[ARITH_LIN_ss; TextIOProof_stdo_def; fsFFI_get_file_content_def; get_mode_def; STRING_TYPE_def;
      PULL_EXISTS] THEN
  cf_instantiate THEN xsimpl THEN
  CONJ_TAC THENL [SIMP[OUTSTREAM_stdout; OUTSTREAM_stderr]; ALL_TAC] THEN
  SIMP[CAKE_SIMP_RULE [] (ISPEC `explode (x:mlstring)` (GEN `l2:A list` insert_atI_end))] THEN
  xsimpl;;
(* HOL4's script step by step *)
let output1_stdout_spec = prove
 (`ml_CHAR c cv /\ fdv = stdout_v ==>
   cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
     TextIO_output1_v [fdv; cv] (STDIO fs)
     (POSTv uv. set_sep_cond (UNIT_TYPE one uv) STAR
                STDIO (TextIOProof_add_stdo 1 "stdout" fs (chr_to_str c)))`,
  (* HOL4: reverse (Cases_on `STD_streams fs`) >- (fs [STDIO_def] \\ strip_tac \\ xpull) *)
  QCASES_ON "STD_streams fs" THENL [ALL_TAC; RFS[ARITH_LIN_ss; STDIO_def] THEN STRIP_TAC THEN xpull] THEN
  STRIP_TAC THEN xapp_spec output1_STDIO_spec THEN tac);;
let _ = cf_save_spec "TextIOProof" "output1_stdout_spec" output1_stdout_spec;;

(* HOL4's script step by step *)
let output1_stderr_spec = prove
 (`ml_CHAR c cv /\ fdv = stderr_v ==>
   cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
     TextIO_output1_v [fdv; cv] (STDIO fs)
     (POSTv uv. set_sep_cond (UNIT_TYPE one uv) STAR
                STDIO (TextIOProof_add_stdo 2 "stderr" fs (chr_to_str c)))`,
  (* HOL4: reverse (Cases_on `STD_streams fs`) >- (fs [STDIO_def] \\ strip_tac \\ xpull) *)
  QCASES_ON "STD_streams fs" THENL [ALL_TAC; RFS[ARITH_LIN_ss; STDIO_def] THEN STRIP_TAC THEN xpull] THEN
  STRIP_TAC THEN xapp_spec output1_STDIO_spec THEN tac);;
let _ = cf_save_spec "TextIOProof" "output1_stderr_spec" output1_stderr_spec;;

(* HOL4 [local] (TODO Move?).  HOL4: four nested inductions with SEG's     *)
(* clauses; here SEG as TAKE of DROP (SEG_DEF)                               *)
let SEG_APPEND3 = prove
 (`!len off z (l:A list).
     len + off <= z /\ z <= LENGTH l ==>
     APPEND (SEG len off l) (SEG (z - (off + len)) (off + len) l) = SEG (z - off) off l`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SEG_DEF] THEN
  SUBGOAL_THEN `z - off = len + (z - (off + len))` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[TAKE_SUM; DROP_DROP_T; ADD_SYM]);;

(* HOL4's script step by step; HOL4's completeInduct_on is                  *)
(* BAS6SAUX_COMPLETE_INDUCT_ON; local workarounds commented in place.         *)
let output_aux_spec = prove
 (`!fd fdv s sv i iv z zv fs content pos.
     TextIOProof_OUTSTREAM fd fdv /\ STRING_TYPE s sv /\ ml_NUM i iv /\ ml_NUM z zv /\
     i <= z /\ z <= strlen s /\
     fsFFI_get_file_content fs fd = SOME (content,pos) /\
     get_mode fs fd = SOME WriteMode ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       TextIO_output_aux_v [fdv; sv; iv; zv]
       (IOFS fs)
       (POSTv uv.
          set_sep_cond (UNIT_TYPE one uv) STAR
          SEP_EXISTS k.
            IOFS (fsFFI_fsupdate fs fd k (pos + (z - i))
                    (insert_atI (explode (substring s i (z - i))) pos content)))`,
  BAS6SAUX_COMPLETE_INDUCT_ON "z - i" THEN RW[ARITH_LIN_ss] THEN
  xcf_with_def (ml_prog_fetch "TextIO_output_aux_v_def") THEN
  (xlet_auto THENL [xsimpl; ALL_TAC]) THEN
  xif THENL
   [xcon THEN xsimpl THEN QSUBGOAL "z = i" THENL [RFS[ARITH_LIN_ss]; ALL_TAC] THEN
    SIMP[ARITH_LIN_ss] THEN QEXISTS_TAC "0" THEN
    SIMP[ARITH_LIN_ss; fsupdate_unchanged; insert_atI_NIL] THEN xsimpl;
    ALL_TAC] THEN
  REPLICATE_TAC 2 (xlet_auto THENL [xsimpl; ALL_TAC]) THEN
  xlet "POSTv nv. set_sep_cond (ml_NUM (MIN (z - i) 2048) nv) STAR IOFS fs" THENL
   [xif THENL
     [xvar THEN xsimpl THEN RFS[ARITH_LIN_ss; MIN_DEF; ml_NUM_def; ml_INT_def];
      xlit THEN xsimpl THEN RFS[ARITH_LIN_ss; MIN_DEF]];
    ALL_TAC] THEN
  (* HOL4: rewrite_tac [Once IOFS_def, IOFS_iobuff_def]: the precondition only *)
  CONV_TAC (RATOR_CONV (RAND_CONV (REWRITE_CONV [IOFS_def; IOFS_iobuff_def]))) THEN xpull THEN
  RENAME1 "cf_W8ARRAY _ buff" THEN
  (xlet_auto THENL [xsimpl; ALL_TAC]) THEN
  (* HOL4: drule $ iffLR OUTSTREAM_def *)
  DRULE (GEN_ALL (fst (EQ_IMP_RULE (SPEC_ALL TextIOProof_OUTSTREAM_def)))) THEN STRIP_TAC THEN
  (xlet_auto THENL [xsimpl; ALL_TAC]) THEN
  (* HOL4: sg .. >- ntac 4 (Cases_on `buff` >> fs [] >> rename1 `buff = _::_`) *)
  QSUBGOAL "?h1 h2 h3 h4 t. buff = CONS h1 (CONS h2 (CONS h3 (CONS h4 t)))" THENL
   [BAS6SAUX_CLEAN_ASM_TAC THEN
    NAMED_CASES_ON "buff" [""; "h1 t1"] THEN RFS[ARITH_LIN_ss] THEN
    NAMED_CASES_ON "t1" [""; "h2 t2"] THEN RFS[ARITH_LIN_ss] THEN
    NAMED_CASES_ON "t2" [""; "h3 t3"] THEN RFS[ARITH_LIN_ss] THEN
    NAMED_CASES_ON "t3" [""; "h4 t4"] THEN RFS[ARITH_LIN_ss];
    ALL_TAC] THEN
  xlet_auto THENL [xsimpl THEN RFS[ARITH_LIN_ss; strlen_substring; TextIOProof_FD_def; get_out_def]; ALL_TAC] THEN
  (xlet_auto THENL [xsimpl; ALL_TAC]) THEN
  xapp THEN
  (* HOL4's qpat_assum: FIRST_ASSUM over the matching assumptions *)
  BAS6SAUX_QPAT_ASSUM "ml_NUM _ _" (IRULE_AT Any) THEN
  BAS6SAUX_QPAT_ASSUM "ml_NUM _ _" (IRULE_AT Any) THEN
  BAS6SAUX_QPAT_ASSUM "z <= strlen s" (IRULE_AT Any) THEN SIMP[ARITH_LIN_ss] THEN
  BAS6SAUX_MATCH_GOALSUB_ABBREV_TAC "IOFS fs'" THEN
  QSUBGOAL "get_mode fs' fd = SOME WriteMode" THENL
   [BAS6SAUX_UNABBREV_TAC ["fs'"] THEN SIMP[ARITH_LIN_ss]; ALL_TAC] THEN
  BAS6SAUX_QPAT_ASSUM "get_mode fs' fd = _" (IRULE_AT Any) THEN
  BAS6SAUX_UNABBREV_TAC ["fs'"] THEN SIMP[ARITH_LIN_ss] THEN
  IRULE_AT Any get_file_content_fsupdate THEN SIMP[ARITH_LIN_ss] THEN xsimpl THEN
  REPEAT STRIP_TAC THEN
  BAS6SAUX_MATCH_GOALSUB_ABBREV_TAC "fsFFI_fsupdate (fsFFI_fsupdate _ _ _ (pos + off) _) _" THEN
  QSUBGOAL "liveFS fs" THENL [RFS[ARITH_LIN_ss; wfFS_def]; ALL_TAC] THEN
  DRULE_THEN ASSUME_TAC fsupdate_o THEN SIMP[ARITH_LIN_ss] THEN
  BAS6SAUX_MATCH_GOALSUB_ABBREV_TAC "insert_atI sfx _ (insert_atI pfx _ _)" THEN
  QSUBGOAL "off + pos = pos + LENGTH pfx" THENL
   [BAS6SAUX_UNABBREV_TAC ["off"; "pfx"] THEN SIMP[ARITH_LIN_ss; LENGTH_TAKE_EQ; strlen_substring];
    ALL_TAC] THEN
  (* HOL4's Req0 th: the kit's SIMP takes the conditional rewrite as it is *)
  SIMP[ARITH_LIN_ss; insert_atI_insert_atI] THEN
  QSUBGOAL "APPEND pfx sfx = explode (substring s i (z - i))" THENL
   [BAS6SAUX_UNABBREV_TAC ["pfx"; "sfx"] THEN SIMP[ARITH_LIN_ss] THEN
    SIMP[ARITH_LIN_ss; MAP_MAP_o; CHR_w2n_n2w_ORD; TAKE_APPEND] THEN
    NAMED_CASES_ON "s" ["l"] THEN SIMP[ARITH_LIN_ss; substring_def] THEN
    (* HOL4: IF_CASES_TAC >> gvs [] (gvs keeps the abbreviation off: IGNASM) *)
    COND_CASES_TAC THEN GVS[ARITH_LIN_ss; IGNASM "_ = off"] THENL
     [QSUBGOAL "LENGTH (SEG off i l) = off" THENL [SIMP[ARITH_LIN_ss; LENGTH_SEG]; ALL_TAC] THEN
      (* HOL4: simp [TAKE_SEG, SEG_SEG, SEG] (rich_list's SEG_SEG is not ported) *)
      SIMP[ARITH_LIN_ss; TAKE_LENGTH_ID_rwt; SEG] THEN IRULE SEG_APPEND3 THEN
      BAS6SAUX_UNABBREV_TAC ["off"] THEN SIMP[ARITH_LIN_ss];
      BAS6SAUX_UNABBREV_TAC ["off"] THEN RFS[ARITH_LIN_ss]];
    ALL_TAC] THEN
  SIMP[ARITH_LIN_ss] THEN
  BAS6SAUX_MATCH_GOALSUB_ABBREV_TAC "IOFS (fsFFI_fsupdate fs fd k' _ _)" THEN
  QEXISTS_TAC "k'" THEN xsimpl);;
let _ = cf_save_spec "TextIOProof" "output_aux_spec" output_aux_spec;;

(* HOL4's script step by step *)
let output_spec = prove
 (`!s fd fdv sv fs content pos.
     TextIOProof_OUTSTREAM fd fdv ==> STRING_TYPE s sv ==>
     fsFFI_get_file_content fs fd = SOME (content,pos) ==>
     get_mode fs fd = SOME WriteMode ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       TextIO_output_v [fdv; sv]
       (IOFS fs)
       (POSTv uv. set_sep_cond (UNIT_TYPE one uv) STAR
          SEP_EXISTS k. IOFS (fsFFI_fsupdate fs fd k (pos + strlen s)
                                (insert_atI (explode s) pos content)))`,
  RW[ARITH_LIN_ss] THEN xcf_with_def (ml_prog_fetch "TextIO_output_v_def") THEN
  (xlet_auto THENL [xsimpl; ALL_TAC]) THEN xapp THEN
  (* HOL4's qpat_assum: FIRST_ASSUM over the matching assumptions *)
  BAS6SAUX_QPAT_ASSUM "fsFFI_get_file_content _ _ = _" (IRULE_AT Any) THEN
  BAS6SAUX_QPAT_ASSUM "ml_NUM _ nv" (IRULE_AT Any) THEN
  (* HOL4: qexistsl [`s`, `0`], for the existentials s' and i, which HOL4's   *)
  (* irule_at (goal_assum, resolve_then) leaves first; the kit's IRULE_AT     *)
  (* keeps ?H2 s' i: the two by name                                          *)
  EXISTS_INST_TAC [`s:mlstring`,`s':mlstring`; `0`,`i:num`] THEN SIMP[ARITH_LIN_ss] THEN
  xsimpl);;
let _ = cf_save_spec "TextIOProof" "output_spec" output_spec;;

(* HOL4's script step by step *)
let output_STDIO_spec = prove
 (`!fd fdv fs content pos s.
     TextIOProof_OUTSTREAM fd fdv /\ fsFFI_get_file_content fs fd = SOME (content,pos) /\
     get_mode fs fd = SOME WriteMode /\ STRING_TYPE s sv ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       TextIO_output_v [fdv; sv]
       (STDIO fs)
       (POSTv uv. set_sep_cond (UNIT_TYPE one uv) STAR
          STDIO (fsFFI_fsupdate fs fd 0 (pos + strlen s) (insert_atI (explode s) pos content)))`,
  REPEAT STRIP_TAC THEN RFS[ARITH_LIN_ss; STDIO_def] THEN xpull THEN xapp_spec output_spec THEN
  FIRST_X_ASSUM (ASSUME_TAC o CONV_RULE (LAND_CONV (REWR_CONV get_file_content_numchars))) THEN
  FIRST_X_ASSUM (ASSUME_TAC o CONV_RULE (LAND_CONV (REWR_CONV (SYM get_mode_with_numchars)))) THEN
  cf_instantiate THEN xsimpl THEN RFS[ARITH_LIN_ss; fsFFI_get_file_content_def] THEN
  (* HOL4 simp[Once fsupdate_0_numchars, SimpR conj]: the kit has no SimpR;  *)
  (* the instance of fsupdate_0_numchars at the fs with numchars ll, its      *)
  (* condition proved first                                                   *)
  QBY "IS_SOME (ALOOKUP (IO_fs_infds (IO_fs_numchars_fupd (combin_K ll) fs)) fd)"
    (SIMP[ARITH_LIN_ss]) THEN
  SIMP[ARITH_LIN_ss; UNDISCH (INST [`IO_fs_numchars_fupd (combin_K ll) fs`,`fs:IO_fs`]
                                fsupdate_0_numchars)] THEN
  SIMP[ARITH_LIN_ss; fsupdate_numchars] THEN RW[ARITH_LIN_ss] THEN
  BAS6SAUX_MATCH_GOALSUB_ABBREV_TAC "IO_fs_numchars_fupd (combin_K ns) _" THEN
  QEXISTS_TAC "ns" THEN xsimpl THEN
  DEP_REWRITE_TAC[STD_streams_fsupdate] THEN RFS[ARITH_LIN_ss] THEN
  (* HOL4's pairarg_tac on a triple *)
  PAIRARG_TAC THEN PAIRARG_TAC THEN RFS[ARITH_LIN_ss] THEN RVEQ_TAC THEN
  (* HOL4's off is pos here (RVEQ_TAC keeps pos). HOL4's                     *)
  (* metis_tac[SOME_11,PAIR,FST,SND] does not finish here (ASM_MESON_TAC,     *)
  (* ASM_METIS_TAC: over 2 minutes): the two instances of HOL4's proof of     *)
  (* output1_STDIO_spec instead                                               *)
  QBY "fd = 1 \\/ fd = 2 ==> pos = LENGTH content"
   (RFS[ARITH_LIN_ss; STD_streams_def] THEN
    FIRST_X_ASSUM (QSPECL_THEN ["2"; "WriteMode"; "LENGTH err"] MP_TAC) THEN
    FIRST_X_ASSUM (QSPECL_THEN ["1"; "WriteMode"; "LENGTH out"] MP_TAC) THEN
    RW[ARITH_LIN_ss] THEN RFS[ARITH_LIN_ss]) THEN
  RW[ARITH_LIN_ss] THEN RFS[ARITH_LIN_ss] THEN
  SIMP[ARITH_LIN_ss; insert_atI_end; LENGTH_explode]);;

let _ = cf_save_spec "TextIOProof" "output_STDIO_spec" output_STDIO_spec;;

(* HOL4's script step by step *)
let print_spec = prove
 (`!fs sv s.
     STRING_TYPE s sv ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       TextIO_print_v [sv]
       (STDIO fs)
       (POSTv uv. set_sep_cond (UNIT_TYPE one uv) STAR
                  STDIO (TextIOProof_add_stdo 1 "stdout" fs s))`,
  REPEAT STRIP_TAC THEN xcf_with_def (ml_prog_fetch "TextIO_print_v_def") THEN
  (* HOL4: reverse (Cases_on `STD_streams fs`) >- (fs [STDIO_def] \\ xpull) *)
  QCASES_ON "STD_streams fs" THENL [ALL_TAC; RFS[ARITH_LIN_ss; STDIO_def] THEN xpull] THEN
  xapp_spec output_STDIO_spec THEN tac);;
let _ = cf_save_spec "TextIOProof" "print_spec" print_spec;;

(* HOL4: print s = (\fs. (M_success (), add_stdout fs s)) *)
let TextIOProof_print_def = cake_def
  `TextIOProof_print s =
     (\fs. (M_success one:(1,B)exc, TextIOProof_add_stdo 1 "stdout" fs s))`;;

(* HOL4's script step by step; HOL4's ho_match_mp_tac is MATCH_MP_TAC               *)
let EvalM_print = prove
 (`ml_Eval env exp (STRING_TYPE x) /\
   nsLookup (sem_env_v env) (Short (implode "print")) = SOME TextIO_print_v ==>
   EvalM F env st (App Opapp [Var (Short (implode "print")); exp])
     (MONAD UNIT_TYPE (exc_ty:B->v->bool) (TextIOProof_print x))
     (MONAD_IO, (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)))`,
  MATCH_MP_TAC EvalM_from_app THEN RW[ARITH_LIN_ss; TextIOProof_print_def] THEN
  RFS[ARITH_LIN_ss; MONAD_IO_def] THEN xpull THEN RFS[ARITH_LIN_ss; SEP_CLAUSES] THEN
  xapp_spec print_spec THEN RFS[ARITH_LIN_ss]);;

(* HOL4's script step by step *)
let output_stderr_spec = prove
 (`!fs sv s fdv.
     STRING_TYPE s sv /\ fdv = stderr_v ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       TextIO_output_v [fdv; sv]
       (STDIO fs)
       (POSTv uv. set_sep_cond (UNIT_TYPE one uv) STAR
                  STDIO (TextIOProof_add_stdo 2 "stderr" fs s))`,
  REPEAT STRIP_TAC THEN
  (* HOL4: rewrite_tac [Once STDIO_STD_streams]: its first occurrence, the precondition *)
  CONV_TAC (RATOR_CONV (RAND_CONV (ONCE_REWRITE_CONV [STDIO_STD_streams]))) THEN xpull THEN
  xapp_spec output_STDIO_spec THEN tac);;
let _ = cf_save_spec "TextIOProof" "output_stderr_spec" output_stderr_spec;;

(* HOL4's script step by step *)
let print_err_spec = prove
 (`!fs sv s.
     STRING_TYPE s sv ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       TextIO_print_err_v [sv]
       (STDIO fs)
       (POSTv uv. set_sep_cond (UNIT_TYPE one uv) STAR
                  STDIO (TextIOProof_add_stdo 2 "stderr" fs s))`,
  REPEAT STRIP_TAC THEN xcf_with_def (ml_prog_fetch "TextIO_print_err_v_def") THEN
  (* HOL4: reverse (Cases_on `STD_streams fs`) >- (fs [STDIO_def] \\ xpull) *)
  QCASES_ON "STD_streams fs" THENL [ALL_TAC; RFS[ARITH_LIN_ss; STDIO_def] THEN xpull] THEN
  xapp_spec output_stderr_spec THEN RFS[ARITH_LIN_ss]);;
let _ = cf_save_spec "TextIOProof" "print_err_spec" print_err_spec;;
