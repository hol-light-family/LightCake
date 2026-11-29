(* ========================================================================= *)
(* fsFFIProps: port of HOL4 basis/fsFFIPropsScript.sml (CakeML v3479).       *)
(* Lemmas about the file system model used by the proof about TextIO.       *)
(*                                                                           *)
(* Notes on the rendering:                                                   *)
(* - Names (doc/names.tsv): eof, lineFD, linesFD, lines_of,                  *)
(*   lineForwardFD, pipe and HOL4's local theorem lemma are fsFFIProps_eof,  *)
(*   fsFFIProps_lineFD, ..., fsFFIProps_lemma; the model operations of fsFFI *)
(*   have the prefix fsFFI_ (fsFFI_nextFD, fsFFI_bumpFD, ...).               *)
(* - The notation is that of fsFFI.ml: record fields IO_fs_infds fs, ...,   *)
(*   updates IO_fs_infds_fupd, K is combin_K, ## is PAIR_MAP, the option    *)
(*   monad syntax written out, [||] is LNIL, word8 is byte, n2w is word and *)
(*   w2n is val; HOL4's eventually is llist_eventually; HOL4's the is        *)
(*   misc_the; LEAST is minimal.  A HOL4 character literal #"c" is CHR of    *)
(*   its code and the HOL4 string "\n" is [CHR 10]; s1 ^ s2 is strcat s1 s2, *)
(*   toString is chr_to_str and concat is mlstring_concat.                   *)
(* - HOL4's MEM x l is x IN set l by definition (an overload); here MEM and *)
(*   x IN set_of_list l are different terms, and the proofs pass between    *)
(*   them with IN_SET_OF_LIST.                                               *)
(* - HOL4's Overloads hasFreeFD and all_lines_inode are written out         *)
(*   (beta-reduced, as HOL4's parser does) where they are used; hard_link   *)
(*   is not used in this theory.  As in HOL4, validFileFD is polymorphic in  *)
(*   the descriptor, mode and offset types.                                  *)
(* - HOL4 [simp] theorems are registered with cake_add_simps after them.    *)
(* - The commented-out HOL4 theorems (an older eof_read, neof_read) are not *)
(*   ported.                                                                 *)
(* - Proofs that do not follow HOL4's steps: the nextFD lemmas (HOL4 uses   *)
(*   MAX_SET_ELIM or a SUM bound; here BAS4AUX_nextFD_LEAST from MINIMAL),  *)
(*   wfFS_fsupdate (the case of the descriptor decided first),               *)
(*   wfFS_openFileFS (from wfFS_openFile), concat_lines_of (from the char    *)
(*   list fact BAS4AUX_FLAT_splitlines), the lineForwardFD block (through    *)
(*   BAS4AUX_lineForwardFD_eq, HOL4's get_file_content_lineForwardFD_        *)
(*   forwardFD, proved first), STD_streams_fsupdate and STD_streams_         *)
(*   openFileFS (explicit case analyses for HOL4's metis searches), and the *)
(*   STD_streams lemmas of forwardFD and fastForwardFD (both from            *)
(*   BAS4AUX_STD_streams_AFUPDKEY).                                          *)
(* - Helpers that are not HOL4 theorems have the prefix BAS4AUX_.           *)
(* ========================================================================= *)

needs "misc/misc.ml";;
needs "basis/pure/mlstring.ml";;
needs "characteristic/cfHeapsBase.ml";;
needs "basis/fsFFI.ml";;
needs "basis/Marshalling.ml";;

type_invention_error := true;;

(* HOL4: temp_delsimps ["NORMEQ_CONV"] (no counterpart here) *)

let numchars_self = prove
 (`!fs. fs = IO_fs_numchars_fupd (combin_K (IO_fs_numchars fs)) fs`,
  GEN_TAC THEN QCASES_ON "fs" THEN FS[]);;

(* we can actually open a file if the OS limit has not been reached and we  *)
(* can still encode the file descriptor on 8 bits.  HOL4: Overload          *)
(* hasFreeFD = (\fs. CARD (set (MAP FST fs.infds)) < MIN fs.maxFD (256 EXP  *)
(* 8)), written out where it is used (nextFD_maxFD)                          *)

(* nextFD lemmas *)

(* the two properties of the least unused descriptor, for the nextFD         *)
(* lemmas: HOL4's proofs use numLib.LEAST_ELIM_TAC with DEEP_INTRO_TAC       *)
(* MAX_SET_ELIM (or a SUM bound) for the existence in each lemma; the kit    *)
(* has neither tactic, so the two facts are proved once here (from MINIMAL)  *)
let BAS4AUX_nextFD_LEAST = prove
 (`!fs. ~MEM (fsFFI_nextFD fs) (MAP FST (IO_fs_infds fs)) /\
        (!m. m < fsFFI_nextFD fs ==> MEM m (MAP FST (IO_fs_infds fs)))`,
  GEN_TAC THEN REWRITE_TAC[fsFFI_nextFD_def] THEN
  MP_TAC(ISPEC `\n. ~MEM n (MAP FST (IO_fs_infds fs))` MINIMAL) THEN
  REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPEC `set_of_list (MAP FST (IO_fs_infds fs))` num_FINITE_AVOID) THEN
  REWRITE_TAC[FINITE_SET_OF_LIST; IN_SET_OF_LIST]);;

let nextFD_ltX = prove
 (`CARD (set_of_list (MAP FST (IO_fs_infds fs))) < x ==> fsFFI_nextFD fs < x`,
  DISCH_TAC THEN REWRITE_TAC[GSYM NOT_LE] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `fs:IO_fs` BAS4AUX_nextFD_LEAST) THEN STRIP_TAC THEN
  SUBGOAL_THEN `{m | m < x} SUBSET set_of_list (MAP FST (IO_fs_infds fs))`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_SET_OF_LIST] THEN
    ASM_MESON_TAC[LTE_TRANS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`{m | m < x}`; `set_of_list (MAP FST (IO_fs_infds fs))`]
    CARD_SUBSET) THEN
  ASM_REWRITE_TAC[FINITE_SET_OF_LIST; CARD_NUMSEG_LT] THEN ASM_ARITH_TAC);;

let nextFD_maxFD = prove
 (`CARD (set_of_list (MAP FST (IO_fs_infds fs))) < MIN (IO_fs_maxFD fs) (256 EXP 8)
   ==> fsFFI_nextFD fs <= IO_fs_maxFD fs`,
  DISCH_THEN(MP_TAC o MATCH_MP nextFD_ltX) THEN
  REWRITE_TAC[MIN] THEN COND_CASES_TAC THEN ASM_ARITH_TAC);;

let nextFD_leX = prove
 (`CARD (set_of_list (MAP FST (IO_fs_infds fs))) <= x ==> fsFFI_nextFD fs <= x`,
  DISCH_TAC THEN REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `fs:IO_fs` BAS4AUX_nextFD_LEAST) THEN STRIP_TAC THEN
  SUBGOAL_THEN `{m | m < x + 1} SUBSET set_of_list (MAP FST (IO_fs_infds fs))`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_SET_OF_LIST] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`{m | m < x + 1}`; `set_of_list (MAP FST (IO_fs_infds fs))`]
    CARD_SUBSET) THEN
  ASM_REWRITE_TAC[FINITE_SET_OF_LIST; CARD_NUMSEG_LT] THEN ASM_ARITH_TAC);;

let nextFD_NOT_MEM = prove
 (`!f m n fs. ~MEM (fsFFI_nextFD fs,f,m,n) (IO_fs_infds fs)`,
  REPEAT GEN_TAC THEN MP_TAC(ISPEC `fs:IO_fs` BAS4AUX_nextFD_LEAST) THEN
  REWRITE_TAC[MEM_MAP; EXISTS_PAIR_THM] THEN MESON_TAC[FST]);;

let nextFD_numchars = prove
 (`!fs ll. fsFFI_nextFD (IO_fs_numchars_fupd (combin_K ll) fs) = fsFFI_nextFD fs`,
  RW[fsFFI_nextFD_def]);;

(* bumpFD lemmas *)

let bumpFD_numchars = prove
 (`!fs fd n ll.
     fsFFI_bumpFD fd (IO_fs_numchars_fupd (combin_K ll) fs) n =
     IO_fs_numchars_fupd (combin_K (THE (LTL ll))) (fsFFI_bumpFD fd fs n)`,
  FS[fsFFI_bumpFD_def]);;

let bumpFD_inode_tbl = prove
 (`IO_fs_inode_tbl (fsFFI_bumpFD fd fs n) = IO_fs_inode_tbl fs`,
  RW[fsFFI_bumpFD_def]);;
let _ = cake_add_simps [bumpFD_inode_tbl];;

let bumpFD_files = prove
 (`IO_fs_files (fsFFI_bumpFD fd fs n) = IO_fs_files fs`,
  RW[fsFFI_bumpFD_def]);;
let _ = cake_add_simps [bumpFD_files];;

let bumpFD_o = prove
 (`!fs fd n1 n2.
     fsFFI_bumpFD fd (fsFFI_bumpFD fd fs n1) n2 =
     IO_fs_numchars_fupd (combin_K (THE (LTL (THE (LTL (IO_fs_numchars fs))))))
       (fsFFI_bumpFD fd fs (n1 + n2))`,
  RW[fsFFI_bumpFD_def] THEN QCASES_ON "fs" THEN FS[IO_fs_component_equality] THEN
  FS[AFUPDKEY_o] THEN IRULE AFUPDKEY_eq THEN RW[] THEN
  PAIR_CASES_ON `v:inode#mode#num` THEN FS[ARITH_LIN_ss]);;

let bumpFD_0 = prove
 (`fsFFI_bumpFD fd fs 0 =
   IO_fs_numchars_fupd (combin_K (THE (LTL (IO_fs_numchars fs)))) fs`,
  RW[fsFFI_bumpFD_def; IO_fs_component_equality] THEN
  MATCH_MP_TAC AFUPDKEY_unchanged THEN SIMP[FORALL_PAIR_THM]);;

(* validFD lemmas *)

let validFD_numchars = prove
 (`!fd fs ll. fsFFI_validFD fd fs <=>
              fsFFI_validFD fd (IO_fs_numchars_fupd (combin_K ll) fs)`,
  RW[fsFFI_validFD_def]);;

let validFD_bumpFD = prove
 (`fsFFI_validFD fd' fs ==> fsFFI_validFD fd' (fsFFI_bumpFD fd fs n)`,
  RW[fsFFI_bumpFD_def; fsFFI_validFD_def]);;

let validFD_ALOOKUP = prove
 (`fsFFI_validFD fd fs ==> ?v. ALOOKUP (IO_fs_infds fs) fd = SOME v`,
  RW[fsFFI_validFD_def] THEN QCASES_ON "ALOOKUP (IO_fs_infds fs) fd" THEN
  FS[ALOOKUP_NONE; IN_SET_OF_LIST]);;

let ALOOKUP_validFD = prove
 (`ALOOKUP (IO_fs_infds fs) fd = SOME (fname,md,pos) ==> fsFFI_validFD fd fs`,
  RW[fsFFI_validFD_def] THEN IMP_RES_TAC ALOOKUP_MEM THEN
  FS[IN_SET_OF_LIST; MEM_MAP; EXISTS_PAIR_THM] THEN ASM_METIS_TAC[]);;

let validFileFD_def = cake_def
  `validFileFD (fd:A) (infds:(A#(inode#B#C))list) <=>
     ?fnm md off. ALOOKUP infds fd = SOME (File fnm,md,off)`;;

let validFD_nextFD = prove
 (`~fsFFI_validFD (fsFFI_nextFD fs) fs`,
  REWRITE_TAC[fsFFI_validFD_def; FDOM_alist_to_fmap; IN_SET_OF_LIST] THEN
  REWRITE_TAC[BAS4AUX_nextFD_LEAST]);;

(* getNullTermStr lemmas *)

let getNullTermStr_add_null = prove
 (`!cs. ~MEM (word 0:byte) cs ==>
        fsFFI_getNullTermStr (APPEND cs (CONS (word 0) ls)) =
        SOME (MAP (CHR o val) cs)`,
  SIMP[fsFFI_getNullTermStr_def; findi_APPEND; NOT_MEM_findi; findi_def;
       TAKE_APPEND; ARITH_ss]);;

let getNullTermStr_insert_atI = prove
 (`!cs l. LENGTH cs < LENGTH l /\ ~MEM (word 0:byte) cs ==>
          fsFFI_getNullTermStr (insert_atI (APPEND cs [word 0]) 0 l) =
          SOME (MAP (CHR o val) cs)`,
  SIMP[fsFFI_getNullTermStr_def; insert_atI_def; findi_APPEND; NOT_MEM_findi;
       findi_def; TAKE_APPEND; ARITH_ss; ARITH_RULE `!n. n - (n + 1) = 0`]);;

(* the filesystem will always eventually allow to write something *)

let live_numchars_def = cake_def
  `live_numchars ns <=>
     ~LFINITE ns /\
     always (llist_eventually (\ll. ?k. LHD ll = SOME k /\ ~(k = 0))) ns`;;

let liveFS_def = cake_def
  `liveFS fs <=> live_numchars (IO_fs_numchars fs)`;;

(* each inode refered to by a filename has a content *)
let consistentFS_def = cake_def
  `consistentFS fs <=>
     (!fname ino. ALOOKUP (IO_fs_files fs) fname = SOME ino ==>
                  File ino IN FDOM (alist_to_fmap (IO_fs_inode_tbl fs)))`;;

(* well formed file descriptor: all descriptors are <= maxFD and correspond *)
(* to file names in files                                                    *)
let wfFS_def = cake_def
  `wfFS fs <=>
     ((!fd. fd IN FDOM (alist_to_fmap (IO_fs_infds fs)) ==>
            fd <= IO_fs_maxFD fs /\
            ?ino off. ALOOKUP (IO_fs_infds fs) fd = SOME (ino,off) /\
                      ino IN FDOM (alist_to_fmap (IO_fs_inode_tbl fs))) /\
      consistentFS fs /\ liveFS fs)`;;

let consistentFS_with_numchars = prove
 (`!fs ll. consistentFS fs ==> consistentFS (IO_fs_numchars_fupd (combin_K ll) fs)`,
  FS[consistentFS_def]);;
let _ = cake_add_simps [consistentFS_with_numchars];;

let wfFS_numchars = prove
 (`!fs ll. wfFS fs ==> ~LFINITE ll ==>
           always (llist_eventually (\ll. ?k. LHD ll = SOME k /\ ~(k = 0))) ll ==>
           wfFS (IO_fs_numchars_fupd (combin_K ll) fs)`,
  RW[wfFS_def; liveFS_def; live_numchars_def]);;

let wfFS_LTL = prove
 (`!fs ll. wfFS (IO_fs_numchars_fupd (combin_K ll) fs) ==>
           wfFS (IO_fs_numchars_fupd (combin_K (THE (LTL ll))) fs)`,
  RW[wfFS_def; liveFS_def; live_numchars_def; consistentFS_def] THEN
  MP_TAC(ISPEC `ll:num llist` llist_CASES) THEN STRIP_TAC THEN
  GVS[LTL_THM; THE_DEF; LFINITE_THM; always_thm] THEN ASM_MESON_TAC[]);;

let wfFS_openFile = prove
 (`wfFS fs ==> wfFS (fsFFI_openFileFS fnm fs md off)`,
  SIMP[fsFFI_openFileFS_def; fsFFI_openFile_def] THEN
  QCASES_ON "fsFFI_nextFD fs <= IO_fs_maxFD fs" THEN SIMP[] THEN
  QCASES_ON "ALOOKUP (IO_fs_files fs) fnm" THEN SIMP[] THEN
  QCASES_ON "ALOOKUP (IO_fs_inode_tbl fs) (File a)" THEN SIMP[] THEN
  SIMP[wfFS_def; consistentFS_def; MEM_MAP; EXISTS_PAIR_THM; FORALL_PAIR_THM] THEN
  RW[] THEN FS[liveFS_def] THEN IMP_RES_TAC ALOOKUP_EXISTS_IFF THEN
  ASM_METIS_TAC[]);;

let wfFS_ADELKEY = prove
 (`wfFS fs ==> wfFS (IO_fs_infds_fupd (ADELKEY k) fs)`,
  SIMP[wfFS_def; MEM_MAP; PULL_EXISTS; FORALL_PAIR_THM; EXISTS_PAIR_THM;
       ALOOKUP_ADELKEY; liveFS_def; consistentFS_def; IN_SET_OF_LIST] THEN
  METIS_TAC[]);;
let _ = cake_add_simps [wfFS_ADELKEY];;

let wfFS_LDROP = prove
 (`wfFS fs ==>
   wfFS (IO_fs_numchars_fupd (combin_K (THE (LDROP k (IO_fs_numchars fs)))) fs)`,
  RW[wfFS_def; liveFS_def; live_numchars_def; always_DROP; consistentFS_def] THEN
  IMP_RES_TAC NOT_LFINITE_DROP THEN
  FIRST_X_ASSUM (ASSUME_TAC o SPEC `k:num`) THEN RFS[] THEN RFS[] THEN
  ASM_METIS_TAC[NOT_LFINITE_DROP_LFINITE]);;

let wfFS_bumpFD = prove
 (`wfFS fs ==> wfFS (fsFFI_bumpFD fd fs n)`,
  SIMP[fsFFI_bumpFD_def] THEN
  SIMP[wfFS_def; AFUPDKEY_ALOOKUP; option_case_eq; COND_CASE_EQ;
       EXISTS_PAIR_THM; consistentFS_def] THEN
  RW[] THENL
   [RES_TAC THEN ASM_CASES_TAC `fd':num = fd` THEN ASM_MESON_TAC[];
    ASM_MESON_TAC[];
    FS[liveFS_def; live_numchars_def] THEN
    MP_TAC(ISPEC `IO_fs_numchars fs` llist_CASES) THEN STRIP_TAC THEN
    RFS[LTL_THM; THE_DEF; LFINITE_THM; always_thm]]);;
let _ = cake_add_simps [wfFS_bumpFD];;

(* end of file is reached when the position index is the length of the     *)
(* file                                                                      *)

let fsFFIProps_eof_def = cake_def
  `fsFFIProps_eof fd fsys =
     OPTION_BIND (ALOOKUP (IO_fs_infds fsys) fd) (\p.
       match p with
         (ino,md,pos) ->
           OPTION_BIND (ALOOKUP (IO_fs_inode_tbl fsys) ino) (\contents.
             SOME (LENGTH contents <= pos)))`;;

let eof_numchars = prove
 (`fsFFIProps_eof fd (IO_fs_numchars_fupd (combin_K ll) fs) = fsFFIProps_eof fd fs`,
  RW[fsFFIProps_eof_def]);;
let _ = cake_add_simps [eof_numchars];;

let wfFS_eof_EQ_SOME = prove
 (`wfFS fs /\ fsFFI_validFD fd fs ==> ?b. fsFFIProps_eof fd fs = SOME b`,
  SIMP[fsFFIProps_eof_def; EXISTS_PAIR_THM; PULL_EXISTS; MEM_MAP; wfFS_def;
       fsFFI_validFD_def; IN_SET_OF_LIST] THEN
  REPEAT STRIP_TAC THEN RES_TAC THEN ASM_METIS_TAC[ALOOKUP_EXISTS_IFF]);;

(* HOL4 has a commented-out eof_read with another statement here *)

let eof_read = prove
 (`!fd fs n fs'. 0 < n ==> fsFFI_read fd fs n = SOME ([],fs') ==>
                 fsFFIProps_eof fd fs = SOME T`,
  RW[fsFFIProps_eof_def; fsFFI_read_def] THEN
  PAIR_CASES_ON `x:inode#mode#num` THEN RFS[DROP_NIL] THEN DECIDE_TAC);;

(* HOL4 has a commented-out neof_read here *)

let get_file_content_eof = prove
 (`fsFFI_get_file_content fs fd = SOME (content,pos) ==>
   fsFFIProps_eof fd fs = SOME (~(pos < LENGTH content))`,
  RW[fsFFI_get_file_content_def; fsFFIProps_eof_def] THEN
  PAIR_CASES_ON `x:inode#mode#num` THEN RFS[NOT_LT]);;

(* inFS_fname *)

let inFS_fname_def = cake_def
  `inFS_fname fs s <=> (?ino. ALOOKUP (IO_fs_files fs) s = SOME ino)`;;

let not_inFS_fname_openFile = prove
 (`~inFS_fname fs iname ==> fsFFI_openFile iname fs md off = NONE`,
  RW[inFS_fname_def; fsFFI_openFile_def] THEN
  QCASES_ON "ALOOKUP (IO_fs_files fs) iname" THEN FS[]);;

let inFS_fname_ALOOKUP_EXISTS = prove
 (`!fs fname. consistentFS fs /\ inFS_fname fs fname ==>
    ?ino content.
      ALOOKUP (IO_fs_files fs) fname = SOME ino /\
      ALOOKUP (IO_fs_inode_tbl fs) (File ino) = SOME content`,
  FS[inFS_fname_def] THEN REPEAT STRIP_TAC THEN FS[] THEN
  QCASES_ON "ALOOKUP (IO_fs_inode_tbl fs) (File ino)" THEN
  FS[ALOOKUP_NONE; consistentFS_def] THEN RES_TAC THEN
  FS[IN_SET_OF_LIST]);;

let ALOOKUP_SOME_inFS_fname = prove
 (`ALOOKUP (IO_fs_files fs) fnm = SOME ino ==> inFS_fname fs fnm`,
  RW[inFS_fname_def] THEN ASM_MESON_TAC[]);;

let ALOOKUP_inFS_fname_openFileFS_nextFD = prove
 (`!fs f ino off md. consistentFS fs /\ inFS_fname fs f /\
     fsFFI_nextFD fs <= IO_fs_maxFD fs /\ ALOOKUP (IO_fs_files fs) f = SOME ino
     ==> ALOOKUP (IO_fs_infds (fsFFI_openFileFS f fs md off)) (fsFFI_nextFD fs) =
         SOME (File ino,md,off)`,
  RW[fsFFI_openFileFS_def; fsFFI_openFile_def] THEN
  IMP_RES_TAC inFS_fname_ALOOKUP_EXISTS THEN FS[]);;

let inFS_fname_numchars = prove
 (`!s fs ll. inFS_fname (IO_fs_numchars_fupd (combin_K ll) fs) s = inFS_fname fs s`,
  RW[inFS_fname_def]);;

(* ffi lengths *)

(* HOL4's simp rewrites the unit value x of OPTION_GUARD b = SOME x to ()  *)
(* and then decides the equation, as the kit's simpset does; the port's      *)
(* steps name the rewrite:                                                   *)
let BAS4AUX_OPTION_GUARD_SOME = prove
 (`!b (x:1). OPTION_GUARD b = SOME x <=> b`,
  ONCE_REWRITE_TAC[one] THEN REWRITE_TAC[OPTION_GUARD_EQ_THM]);;

let ffi_open_in_length = prove
 (`ffi_open_in conf bytes fs = SOME (FFIreturn bytes' fs')
   ==> LENGTH bytes' = LENGTH bytes`,
  RW[ffi_open_in_def] THEN RFS[option_eq_some; BAS4AUX_OPTION_GUARD_SOME] THEN
  REPEAT PAIRARG_TAC THEN RW[] THEN RFS[] THEN RW[] THEN
  RFS[n2w8_def; LENGTH_LUPDATE; ARITH_ss]);;

let ffi_open_out_length = prove
 (`ffi_open_out conf bytes fs = SOME (FFIreturn bytes' fs')
   ==> LENGTH bytes' = LENGTH bytes`,
  RW[ffi_open_out_def] THEN RFS[option_eq_some; BAS4AUX_OPTION_GUARD_SOME] THEN
  REPEAT PAIRARG_TAC THEN RW[] THEN RFS[] THEN RW[] THEN
  RFS[n2w8_def; LENGTH_LUPDATE; ARITH_ss]);;

let read_length = prove
 (`fsFFI_read fd fs k = SOME (l,fs') ==> LENGTH l <= k`,
  RW[fsFFI_read_def] THEN REPEAT PAIRARG_TAC THEN
  RFS[option_eq_some; LENGTH_TAKE_EQ] THEN
  RVEQ_TAC THEN RFS[LENGTH_TAKE_EQ; MIN_DEF; LENGTH_DROP] THEN
  REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC);;

let ffi_read_length = prove
 (`ffi_read conf bytes fs = SOME (FFIreturn bytes' fs')
   ==> LENGTH bytes' = LENGTH bytes`,
  RW[ffi_read_def] THEN RFS[option_case_eq; list_case_eq] THEN
  RFS[option_eq_some; BAS4AUX_OPTION_GUARD_SOME] THEN
  REPEAT PAIRARG_TAC THEN RFS[] THEN RVEQ_TAC THEN RFS[n2w2_def; LENGTH_LUPDATE] THEN
  IMP_RES_TAC read_length THEN ASM_ARITH_TAC);;

let ffi_write_length = prove
 (`ffi_write conf bytes fs = SOME (FFIreturn bytes' fs')
   ==> LENGTH bytes' = LENGTH bytes`,
  RW[ffi_write_def] THEN RFS[option_case_eq; list_case_eq] THEN
  RFS[option_eq_some; BAS4AUX_OPTION_GUARD_SOME] THEN
  REPEAT PAIRARG_TAC THEN RFS[] THEN RVEQ_TAC THEN RFS[n2w2_def; LENGTH_LUPDATE] THEN
  ARITH_TAC);;

let ffi_close_length = prove
 (`ffi_close conf bytes fs = SOME (FFIreturn bytes' fs')
   ==> LENGTH bytes' = LENGTH bytes`,
  RW[ffi_close_def] THEN RFS[option_eq_some; BAS4AUX_OPTION_GUARD_SOME] THEN
  REPEAT PAIRARG_TAC THEN RFS[] THEN RVEQ_TAC THEN RW[LENGTH_LUPDATE]);;

(* fastForwardFD *)

let fastForwardFD_def = cake_def
  `fastForwardFD fs fd =
     misc_the fs
       (OPTION_BIND (ALOOKUP (IO_fs_infds fs) fd) (\p.
          match p with
            (ino,md,off) ->
              OPTION_BIND (ALOOKUP (IO_fs_inode_tbl fs) ino) (\content.
                SOME (IO_fs_infds_fupd
                        (AFUPDKEY fd (I ## I ## MAX (LENGTH content))) fs))))`;;

(* HOL4's case split of the descriptor and its inode (the steps            *)
(* Cases_on `ALOOKUP fs.infds fd` \\ fs[the_def] \\ pairarg_tac \\ fs[]   *)
(* \\ Cases_on `ALOOKUP fs.inode_tbl ino` \\ fs[the_def] of the proofs    *)
(* below)                                                                    *)
let BAS4AUX_FF_CASES_TAC (fsv:string) (fdv:string) =
  QCASES_ON ("ALOOKUP (IO_fs_infds "^fsv^") "^fdv) THEN RFS[misc_the_def] THEN
  REPEAT PAIRARG_TAC THEN RFS[] THEN
  QCASES_ON ("ALOOKUP (IO_fs_inode_tbl "^fsv^") ino") THEN RFS[misc_the_def];;

(* HOL4's Cases_on `ALOOKUP fs.inode_tbl ino` where the inode variable has  *)
(* another name here: the first such lookup in the goal is split            *)
let BAS4AUX_INODE_CASES_TAC : tactic = fun (asl,w as gl) ->
  let is_lookup t =
    try let f,args = strip_comb t in
        fst(dest_const f) = "ALOOKUP" && length args = 2 &&
        fst(dest_const(rator(hd args))) = "IO_fs_inode_tbl"
    with Failure _ -> false in
  CASES_ON (find_term is_lookup w) gl;;

let validFD_fastForwardFD = prove
 (`fsFFI_validFD fd (fastForwardFD fs fd) = fsFFI_validFD fd fs`,
  RW[fsFFI_validFD_def; fastForwardFD_def; fsFFI_bumpFD_def] THEN
  BAS4AUX_FF_CASES_TAC "fs" "fd" THEN
  RW[OPTION_GUARD_COND; misc_the_def]);;
let _ = cake_add_simps [validFD_fastForwardFD];;

let validFileFD_fastForwardFD = prove
 (`validFileFD fd (IO_fs_infds (fastForwardFD fs x)) <=>
   validFileFD fd (IO_fs_infds fs)`,
  RW[validFileFD_def; fastForwardFD_def] THEN
  BAS4AUX_FF_CASES_TAC "fs" "x" THEN
  SIMP[AFUPDKEY_ALOOKUP] THEN TOP_CASE_TAC THEN SIMP[] THEN
  RW[PAIR_MAP; FST_EQ_EQUIV; PULL_EXISTS; SND_EQ_EQUIV] THEN
  RW[EQ_IMP_THM]);;
let _ = cake_add_simps [validFileFD_fastForwardFD];;

let fastForwardFD_inode_tbl = prove
 (`IO_fs_inode_tbl (fastForwardFD fs fd) = IO_fs_inode_tbl fs`,
  RW[fastForwardFD_def] THEN BAS4AUX_FF_CASES_TAC "fs" "fd" THEN
  RW[OPTION_GUARD_COND; misc_the_def]);;
let _ = cake_add_simps [fastForwardFD_inode_tbl];;

let fastForwardFD_files = prove
 (`!fs fd. IO_fs_files (fastForwardFD fs fd) = IO_fs_files fs`,
  RW[fastForwardFD_def] THEN BAS4AUX_FF_CASES_TAC "fs" "fd");;
let _ = cake_add_simps [fastForwardFD_files];;

let ADELKEY_fastForwardFD_elim = prove
 (`ADELKEY fd (IO_fs_infds (fastForwardFD fs fd)) = ADELKEY fd (IO_fs_infds fs)`,
  RW[fastForwardFD_def; fsFFI_bumpFD_def] THEN BAS4AUX_FF_CASES_TAC "fs" "fd" THEN
  RW[OPTION_GUARD_COND; misc_the_def]);;
let _ = cake_add_simps [ADELKEY_fastForwardFD_elim];;

let fastForwardFD_ADELKEY_same = prove
 (`IO_fs_infds_fupd (ADELKEY fd) (fastForwardFD fs fd) =
   IO_fs_infds_fupd (ADELKEY fd) fs`,
  RW[fastForwardFD_def] THEN BAS4AUX_FF_CASES_TAC "fs" "fd" THEN
  RFS[IO_fs_component_equality; ADELKEY_unchanged]);;
let _ = cake_add_simps [fastForwardFD_ADELKEY_same];;

let fastForwardFD_0 = prove
 (`(!content pos. fsFFI_get_file_content fs fd = SOME (content,pos)
                  ==> LENGTH content <= pos)
   ==> fastForwardFD fs fd = fs`,
  RW[fastForwardFD_def; fsFFI_get_file_content_def] THEN
  BAS4AUX_FF_CASES_TAC "fs" "fd" THEN
  RFS[IO_fs_component_equality] THEN
  MATCH_MP_TAC AFUPDKEY_unchanged THEN
  RW[] THEN RW[PAIR_MAP_THM] THEN RW[MAX_DEF] THEN DECIDE_TAC);;

let fastForwardFD_with_numchars = prove
 (`fastForwardFD (IO_fs_numchars_fupd (combin_K ns) fs) fd =
   IO_fs_numchars_fupd (combin_K ns) (fastForwardFD fs fd)`,
  RW[fastForwardFD_def] THEN
  QCASES_ON "ALOOKUP (IO_fs_infds fs) fd" THEN SIMP[misc_the_def] THEN
  REPEAT PAIRARG_TAC THEN RFS[] THEN
  QCASES_ON "ALOOKUP (IO_fs_inode_tbl fs) ino" THEN SIMP[misc_the_def]);;

let fastForwardFD_numchars = prove
 (`IO_fs_numchars (fastForwardFD fs fd) = IO_fs_numchars fs`,
  RW[fastForwardFD_def] THEN
  QCASES_ON "ALOOKUP (IO_fs_infds fs) fd" THEN SIMP[misc_the_def] THEN
  REPEAT PAIRARG_TAC THEN RFS[] THEN
  QCASES_ON "ALOOKUP (IO_fs_inode_tbl fs) ino" THEN SIMP[misc_the_def]);;
let _ = cake_add_simps [fastForwardFD_numchars];;

let fastForwardFD_maxFD = prove
 (`IO_fs_maxFD (fastForwardFD fs fd) = IO_fs_maxFD fs`,
  RW[fastForwardFD_def] THEN
  QCASES_ON "ALOOKUP (IO_fs_infds fs) fd" THEN SIMP[misc_the_def] THEN
  REPEAT PAIRARG_TAC THEN RFS[] THEN
  QCASES_ON "ALOOKUP (IO_fs_inode_tbl fs) ino" THEN SIMP[misc_the_def]);;
let _ = cake_add_simps [fastForwardFD_maxFD];;

let wfFS_fastForwardFD = prove
 (`!fs fd. fsFFI_validFD fd fs /\ wfFS fs ==> wfFS (fastForwardFD fs fd)`,
  RW[wfFS_def; fastForwardFD_def; fsFFI_validFD_def] THEN
  BAS4AUX_FF_CASES_TAC "fs" "fd" THEN RW[] THENL
   [RES_TAC THEN SIMP[AFUPDKEY_ALOOKUP] THEN CASE_TAC THEN RFS[];
    RFS[consistentFS_def] THEN RW[] THEN RES_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    RFS[liveFS_def]]);;
let _ = cake_add_simps [wfFS_fastForwardFD];;

let fsupdate_fastForwardFD_comm = prove
 (`!fs fd1 fd2 k p c.
     ALOOKUP (IO_fs_infds fs) fd1 = SOME (ino1,r,pos1) /\
     ALOOKUP (IO_fs_infds fs) fd2 = SOME (ino2,r',pos2) /\
     ALOOKUP (IO_fs_inode_tbl fs) ino1 = SOME content1 /\
     ALOOKUP (IO_fs_inode_tbl fs) ino2 = SOME content2 /\
     ~(ino1 = ino2) ==>
     fsFFI_fsupdate (fastForwardFD fs fd1) fd2 k p c =
     fastForwardFD (fsFFI_fsupdate fs fd2 k p c) fd1`,
  RW[fsFFI_fsupdate_def; fastForwardFD_def; AFUPDKEY_ALOOKUP] THEN
  RFS[AFUPDKEY_ALOOKUP; IO_fs_component_equality; AFUPDKEY_comm; misc_the_def]);;

(* fsupdate *)

(* a key of an association list of pairs has a pair as its value *)
let BAS4AUX_MEM_ALOOKUP = prove
 (`!(l:(A#B#C)list) k. MEM k (MAP FST l) ==> ?a b. ALOOKUP l k = SOME (a,b)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `ALOOKUP (l:(A#B#C)list) k` option_nchotomy) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_SURJECTIVE] THEN
  ASM_MESON_TAC[ALOOKUP_NONE]);;

(* HOL4's proof splits the goals of rw[wfFS_def,fsupdate_def, ...] on the  *)
(* case of ALOOKUP fs.infds fd; here the case is decided first             *)
let wfFS_fsupdate = prove
 (`!fs fd content pos k. wfFS fs ==> MEM fd (MAP FST (IO_fs_infds fs)) ==>
                         wfFS (fsFFI_fsupdate fs fd k pos content)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP BAS4AUX_MEM_ALOOKUP) THEN
  ASM_REWRITE_TAC[fsFFI_fsupdate_def; option_CASE; pair_CASE] THEN
  RFS[wfFS_def; consistentFS_def] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `fd':num` THEN DISCH_TAC THEN RES_TAC THEN
    SIMP[AFUPDKEY_ALOOKUP; PAIR_MAP_THM; I_THM] THEN COND_CASES_TAC THEN
    ASM_MESON_TAC[];
    FIRST_ASSUM ACCEPT_TAC;
    RFS[liveFS_def; live_numchars_def; always_DROP] THEN
    SUBGOAL_THEN `?y. LDROP k (IO_fs_numchars fs) = SOME (y:num llist)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[NOT_LFINITE_DROP]; ALL_TAC] THEN
    ASM_REWRITE_TAC[THE_DEF] THEN ASM_MESON_TAC[NOT_LFINITE_DROP_LFINITE]]);;

let fsupdate_unchanged = prove
 (`fsFFI_get_file_content fs fd = SOME (content,pos) ==>
   fsFFI_fsupdate fs fd 0 pos content = fs`,
  RFS[fsFFI_fsupdate_def; fsFFI_get_file_content_def; fsFFI_validFD_def;
      IO_fs_component_equality] THEN
  RW[] THEN REPEAT PAIRARG_TAC THEN RFS[AFUPDKEY_unchanged] THEN RW[]);;

let fsupdate_o = prove
 (`liveFS fs ==>
   fsFFI_fsupdate (fsFFI_fsupdate fs fd k1 pos1 c1) fd k2 pos2 c2 =
   fsFFI_fsupdate fs fd (k1 + k2) pos2 c2`,
  RW[fsFFI_fsupdate_def] THEN
  CASE_TAC THEN RFS[] THEN CASE_TAC THEN RFS[] THEN
  RFS[IO_fs_component_equality] THEN
  RFS[AFUPDKEY_ALOOKUP; AFUPDKEY_o; AFUPDKEY_eq] THEN
  RFS[LDROP_ADD; liveFS_def; live_numchars_def] THEN IMP_RES_TAC NOT_LFINITE_DROP THEN
  FIRST_X_ASSUM(ASSUME_TAC o SPEC `k1:num`) THEN RFS[] THEN
  REPEAT (AP_TERM_TAC ORELSE AP_THM_TAC) THEN
  SIMP[FUN_EQ_THM; FORALL_PAIR_THM]);;

let fsupdate_o_0 = prove
 (`fsFFI_fsupdate (fsFFI_fsupdate fs fd 0 pos1 c1) fd 0 pos2 c2 =
   fsFFI_fsupdate fs fd 0 pos2 c2`,
  RW[fsFFI_fsupdate_def] THEN CASE_TAC THEN RFS[] THEN CASE_TAC THEN RFS[] THEN
  RW[IO_fs_component_equality; AFUPDKEY_ALOOKUP; AFUPDKEY_o] THEN
  REPEAT (AP_TERM_TAC ORELSE AP_THM_TAC) THEN
  SIMP[FUN_EQ_THM; FORALL_PAIR_THM]);;
let _ = cake_add_simps [fsupdate_o_0];;

let fsupdate_comm = prove
 (`!fs fd1 fd2 k1 p1 c1 fnm1 pos1 k2 p2 c2 fnm2 pos2.
     ALOOKUP (IO_fs_infds fs) fd1 = SOME (fnm1,pos1) /\
     ALOOKUP (IO_fs_infds fs) fd2 = SOME (fnm2,pos2) /\
     ~(fnm1 = fnm2) /\ ~(fd1 = fd2) /\ ~LFINITE (IO_fs_numchars fs) ==>
     fsFFI_fsupdate (fsFFI_fsupdate fs fd1 k1 p1 c1) fd2 k2 p2 c2 =
     fsFFI_fsupdate (fsFFI_fsupdate fs fd2 k2 p2 c2) fd1 k1 p1 c1`,
  RFS[fsFFI_fsupdate_def] THEN RW[] THEN RFS[AFUPDKEY_ALOOKUP] THEN
  REPEAT CASE_TAC THEN RFS[AFUPDKEY_comm; LDROP_LDROP]);;

let fsupdate_MAP_FST_infds = prove
 (`MAP FST (IO_fs_infds (fsFFI_fsupdate fs fd k pos c)) = MAP FST (IO_fs_infds fs)`,
  RW[fsFFI_fsupdate_def] THEN EVERY_CASE_TAC THEN RW[]);;
let _ = cake_add_simps [fsupdate_MAP_FST_infds];;

let fsupdate_MAP_FST_inode_tbl = prove
 (`MAP FST (IO_fs_inode_tbl (fsFFI_fsupdate fs fd k pos c)) =
   MAP FST (IO_fs_inode_tbl fs)`,
  RW[fsFFI_fsupdate_def] THEN EVERY_CASE_TAC THEN RW[]);;
let _ = cake_add_simps [fsupdate_MAP_FST_inode_tbl];;

let fsupdate_MAP_FST_files = prove
 (`MAP FST (IO_fs_files (fsFFI_fsupdate fs fd k pos c)) = MAP FST (IO_fs_files fs)`,
  RW[fsFFI_fsupdate_def] THEN EVERY_CASE_TAC THEN RW[]);;
let _ = cake_add_simps [fsupdate_MAP_FST_files];;

let validFD_fsupdate = prove
 (`fsFFI_validFD fd (fsFFI_fsupdate fs fd' x y z) <=> fsFFI_validFD fd fs`,
  RW[fsFFI_validFD_def]);;
let _ = cake_add_simps [validFD_fsupdate];;

let validFileFD_fsupdate = prove
 (`validFileFD fd (IO_fs_infds (fsFFI_fsupdate fs fd' x y z)) <=>
   validFileFD fd (IO_fs_infds fs)`,
  RW[fsFFI_fsupdate_def; validFileFD_def] THEN
  TOP_CASE_TAC THEN SIMP[] THEN TOP_CASE_TAC THEN SIMP[] THEN
  SIMP[AFUPDKEY_ALOOKUP] THEN TOP_CASE_TAC THEN SIMP[] THEN
  RW[] THEN GVS[] THEN RENAME1 "ALOOKUP _ _ = SOME (_,v)" THEN
  PAIR_CASES_ON `v:mode#num` THEN SIMP[PAIR_MAP_THM; PAIR_EQ] THEN MESON_TAC[]);;
let _ = cake_add_simps [validFileFD_fsupdate];;

let fsupdate_numchars = prove
 (`!fs fd k p c ll.
     IO_fs_numchars_fupd (combin_K ll) (fsFFI_fsupdate fs fd k p c) =
     fsFFI_fsupdate (IO_fs_numchars_fupd (combin_K ll) fs) fd 0 p c`,
  RW[fsFFI_fsupdate_def] THEN CASE_TAC THEN CASE_TAC THEN RW[]);;

let fsupdate_ADELKEY = prove
 (`~(fd = fd') ==>
   fsFFI_fsupdate (IO_fs_infds_fupd (ADELKEY fd') fs) fd k pos content =
   IO_fs_infds_fupd (ADELKEY fd') (fsFFI_fsupdate fs fd k pos content)`,
  RW[fsFFI_fsupdate_def; ALOOKUP_ADELKEY] THEN
  CASE_TAC THEN CASE_TAC THEN RW[ADELKEY_AFUPDKEY]);;

let fsupdate_0_numchars = prove
 (`IS_SOME (ALOOKUP (IO_fs_infds fs) fd) ==>
   fsFFI_fsupdate fs fd n pos content =
   fsFFI_fsupdate (IO_fs_numchars_fupd (combin_K (THE (LDROP n (IO_fs_numchars fs)))) fs)
     fd 0 pos content`,
  RW[fsFFI_fsupdate_def] THEN TOP_CASE_TAC THEN RFS[]);;

let fsupdate_maxFD = prove
 (`!fs fd k pos content.
     IO_fs_maxFD (fsFFI_fsupdate fs fd k pos content) = IO_fs_maxFD fs`,
  RW[fsFFI_fsupdate_def] THEN EVERY_CASE_TAC THEN SIMP[]);;
let _ = cake_add_simps [fsupdate_maxFD];;

(* get_file_content *)

let get_file_content_numchars = prove
 (`!fs fd. fsFFI_get_file_content fs fd =
           fsFFI_get_file_content (IO_fs_numchars_fupd (combin_K ll) fs) fd`,
  RFS[fsFFI_get_file_content_def]);;

let get_file_content_validFD = prove
 (`fsFFI_get_file_content fs fd = SOME (c,p) ==> fsFFI_validFD fd fs`,
  RFS[fsFFI_get_file_content_def; fsFFI_validFD_def] THEN RW[] THEN
  REPEAT PAIRARG_TAC THEN IMP_RES_TAC ALOOKUP_MEM THEN
  RFS[IN_SET_OF_LIST; MEM_MAP; EXISTS_PAIR_THM] THEN ASM_MESON_TAC[]);;

let get_file_content_fsupdate = prove
 (`!fs fd x i c u. fsFFI_get_file_content fs fd = SOME u ==>
     fsFFI_get_file_content (fsFFI_fsupdate fs fd x i c) fd = SOME (c,i)`,
  RW[fsFFI_get_file_content_def; fsFFI_fsupdate_def] THEN
  REPEAT PAIRARG_TAC THEN RFS[AFUPDKEY_ALOOKUP]);;

let get_file_content_fsupdate_unchanged = prove
 (`!fs fd u fnm pos fd' fnm' pos' x i c.
     fsFFI_get_file_content fs fd = SOME u ==>
     ALOOKUP (IO_fs_infds fs) fd = SOME (fnm,pos) ==>
     ALOOKUP (IO_fs_infds fs) fd' = SOME (fnm',pos') ==> ~(fnm = fnm') ==>
     fsFFI_get_file_content (fsFFI_fsupdate fs fd' x i c) fd = SOME u`,
  RW[fsFFI_get_file_content_def; fsFFI_fsupdate_def] THEN
  REPEAT PAIRARG_TAC THEN RFS[AFUPDKEY_ALOOKUP] THEN
  REPEAT (CASE_TAC THEN RFS[]));;

let get_file_content_bumpFD = prove
 (`!fs fd (c:A) (pos:B) n.
     fsFFI_get_file_content (fsFFI_bumpFD fd fs n) fd =
     OPTION_MAP (I ## (+) n) (fsFFI_get_file_content fs fd)`,
  RW[fsFFI_get_file_content_def; fsFFI_bumpFD_def; AFUPDKEY_ALOOKUP] THEN
  CASE_TAC THEN RFS[] THEN REPEAT PAIRARG_TAC THEN RFS[] THEN
  BAS4AUX_INODE_CASES_TAC THEN RFS[]);;
let _ = cake_add_simps [get_file_content_bumpFD];;

(* liveFS *)

let liveFS_openFileFS = prove
 (`liveFS fs ==> liveFS (fsFFI_openFileFS s fs md n)`,
  RW[liveFS_def; fsFFI_openFileFS_def; fsFFI_openFile_def] THEN
  REPEAT (CASE_TAC THEN RFS[option_eq_some; BAS4AUX_OPTION_GUARD_SOME]) THEN
  RVEQ_TAC THEN RFS[]);;

let liveFS_fsupdate = prove
 (`liveFS fs ==> liveFS (fsFFI_fsupdate fs fd n k c)`,
  RW[liveFS_def; live_numchars_def; fsFFI_fsupdate_def] THEN
  EVERY_CASE_TAC THEN RFS[always_DROP] THEN
  ASM_METIS_TAC[NOT_LFINITE_DROP; NOT_LFINITE_DROP_LFINITE; THE_DEF]);;

let liveFS_bumpFD = prove
 (`liveFS fs ==> liveFS (fsFFI_bumpFD fd fs k)`,
  RW[liveFS_def; live_numchars_def; fsFFI_bumpFD_def] THEN
  MP_TAC(ISPEC `IO_fs_numchars fs` llist_CASES) THEN STRIP_TAC THEN
  RFS[LTL_THM; THE_DEF; LFINITE_THM; always_thm]);;

(* openFile, openFileFS *)

let openFile_fupd_numchars = prove
 (CASE_TERM
  `!s fs k ll (fd:num) (fs':IO_fs).
     fsFFI_openFile s (IO_fs_numchars_fupd (combin_K ll) fs) md k =
     match fsFFI_openFile s fs md k with
       SOME (fd,fs') -> SOME (fd,IO_fs_numchars_fupd (combin_K ll) fs')
     | NONE -> NONE`,
  RW[fsFFI_openFile_def; fsFFI_nextFD_def] THEN REPEAT (CASE_TAC THEN RFS[]) THEN
  FS[IO_fs_component_equality]);;

let openFileFS_numchars = prove
 (`!s fs k. IO_fs_numchars (fsFFI_openFileFS s fs md k) = IO_fs_numchars fs`,
  RW[fsFFI_openFileFS_def] THEN CASE_TAC THEN CASE_TAC THEN
  RFS[fsFFI_openFile_def] THEN RW[]);;
let _ = cake_add_simps [openFileFS_numchars];;

let openFileFS_inode_tbl = prove
 (`!s fs k md. IO_fs_inode_tbl (fsFFI_openFileFS s fs md k) = IO_fs_inode_tbl fs`,
  RW[fsFFI_openFileFS_def] THEN CASE_TAC THEN CASE_TAC THEN
  RFS[fsFFI_openFile_def] THEN RW[]);;
let _ = cake_add_simps [openFileFS_inode_tbl];;

let openFileFS_files = prove
 (`!s fs k md. IO_fs_files (fsFFI_openFileFS s fs md k) = IO_fs_files fs`,
  RW[fsFFI_openFileFS_def] THEN CASE_TAC THEN CASE_TAC THEN
  RFS[fsFFI_openFile_def] THEN RW[]);;
let _ = cake_add_simps [openFileFS_files];;

(* HOL4 proves this from the definitions; it is wfFS_openFile with an      *)
(* extra hypothesis                                                          *)
let wfFS_openFileFS = prove
 (`!f fs k md. CARD (FDOM (alist_to_fmap (IO_fs_infds fs))) <= IO_fs_maxFD fs /\
               wfFS fs ==> wfFS (fsFFI_openFileFS f fs md k)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC wfFS_openFile THEN ASM_REWRITE_TAC[]);;

let openFileFS_maxFD = prove
 (`IO_fs_maxFD (fsFFI_openFileFS f fs md pos) = IO_fs_maxFD fs`,
  RW[fsFFI_openFileFS_def] THEN CASE_TAC THEN CASE_TAC THEN
  RFS[fsFFI_openFile_def] THEN RW[]);;
let _ = cake_add_simps [openFileFS_maxFD];;

let openFileFS_fupd_numchars = prove
 (`!s fs k ll.
     fsFFI_openFileFS s (IO_fs_numchars_fupd (combin_K ll) fs) md k =
     IO_fs_numchars_fupd (combin_K ll) (fsFFI_openFileFS s fs md k)`,
  RW[fsFFI_openFileFS_def; openFile_fupd_numchars] THEN REPEAT CASE_TAC);;

let IS_SOME_get_file_content_openFileFS_nextFD = prove
 (`!fs f off md. consistentFS fs /\ inFS_fname fs f /\
                 fsFFI_nextFD fs <= IO_fs_maxFD fs
   ==> IS_SOME (fsFFI_get_file_content (fsFFI_openFileFS f fs md off)
                                       (fsFFI_nextFD fs))`,
  RW[fsFFI_get_file_content_def] THEN
  IMP_RES_TAC inFS_fname_ALOOKUP_EXISTS THEN RFS[] THEN
  IMP_RES_TAC ALOOKUP_inFS_fname_openFileFS_nextFD THEN SIMP[]);;

let ADELKEY_nextFD_openFileFS = prove
 (`fsFFI_nextFD fs <= IO_fs_maxFD fs ==>
   ADELKEY (fsFFI_nextFD fs) (IO_fs_infds (fsFFI_openFileFS f fs md off)) =
   IO_fs_infds fs`,
  RW[fsFFI_openFileFS_def] THEN CASE_TAC THEN TRY CASE_TAC THEN
  SIMP[ADELKEY_unchanged; nextFD_NOT_MEM; MEM_MAP; EXISTS_PAIR_THM] THEN
  RFS[fsFFI_openFile_def; option_eq_some; BAS4AUX_OPTION_GUARD_SOME] THEN RW[] THEN
  RW[ADELKEY_def; FILTER_EQ_ID; EVERY_MEM; FORALL_PAIR_THM; nextFD_NOT_MEM] THEN
  ASM_MESON_TAC[nextFD_NOT_MEM]);;
let _ = cake_add_simps [ADELKEY_nextFD_openFileFS];;

let openFileFS_ADELKEY_nextFD = prove
 (`fsFFI_nextFD fs <= IO_fs_maxFD fs ==>
   IO_fs_infds_fupd (ADELKEY (fsFFI_nextFD fs)) (fsFFI_openFileFS f fs md off) = fs`,
  RW[IO_fs_component_equality; ADELKEY_nextFD_openFileFS]);;

(* forwardFD: like bumpFD but leave numchars *)

let forwardFD_def = cake_def
  `forwardFD fs fd n = IO_fs_infds_fupd (AFUPDKEY fd (I ## I ## (+) n)) fs`;;

let forwardFD_const = prove
 (`IO_fs_files (forwardFD fs fd n) = IO_fs_files fs /\
   IO_fs_inode_tbl (forwardFD fs fd n) = IO_fs_inode_tbl fs /\
   IO_fs_numchars (forwardFD fs fd n) = IO_fs_numchars fs /\
   IO_fs_maxFD (forwardFD fs fd n) = IO_fs_maxFD fs`,
  RW[forwardFD_def]);;
let _ = cake_add_simps [forwardFD_const];;

let forwardFD_o = prove
 (`forwardFD (forwardFD fs fd n) fd m = forwardFD fs fd (n + m)`,
  RW[forwardFD_def; IO_fs_component_equality; AFUPDKEY_o] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN SIMP[FUN_EQ_THM; FORALL_PAIR_THM; ARITH_LIN_ss]);;

let forwardFD_0 = prove
 (`forwardFD fs fd 0 = fs`,
  RW[forwardFD_def; IO_fs_component_equality] THEN
  MATCH_MP_TAC AFUPDKEY_unchanged THEN SIMP[FORALL_PAIR_THM]);;
let _ = cake_add_simps [forwardFD_0];;

let forwardFD_numchars = prove
 (`forwardFD (IO_fs_numchars_fupd (combin_K ll) fs) fd n =
   IO_fs_numchars_fupd (combin_K ll) (forwardFD fs fd n)`,
  RW[forwardFD_def]);;

let liveFS_forwardFD = prove
 (`liveFS (forwardFD fs fd n) = liveFS fs`,
  RW[liveFS_def]);;
let _ = cake_add_simps [liveFS_forwardFD];;

let MAP_FST_forwardFD_infds = prove
 (`MAP FST (IO_fs_infds (forwardFD fs fd n)) = MAP FST (IO_fs_infds fs)`,
  RW[forwardFD_def]);;
let _ = cake_add_simps [MAP_FST_forwardFD_infds];;

let validFD_forwardFD = prove
 (`fsFFI_validFD fd (forwardFD fs fd n) = fsFFI_validFD fd fs`,
  RW[fsFFI_validFD_def]);;
let _ = cake_add_simps [validFD_forwardFD];;

let wfFS_forwardFD = prove
 (`wfFS (forwardFD fs fd n) = wfFS fs`,
  RW[wfFS_def; consistentFS_def] THEN
  RW[forwardFD_def; AFUPDKEY_ALOOKUP] THEN
  RW[EQ_IMP_THM] THEN RES_TAC THEN RFS[] THEN
  FULL_CASE_TAC THEN RFS[] THEN FULL_CASE_TAC THEN RFS[] THEN
  QCASES_ON "x" THEN RFS[]);;
let _ = cake_add_simps [wfFS_forwardFD];;

let get_file_content_forwardFD = prove
 (`!fs fd (c:A) (pos:B) n.
     fsFFI_get_file_content (forwardFD fs fd n) fd =
     OPTION_MAP (I ## (+) n) (fsFFI_get_file_content fs fd)`,
  RW[fsFFI_get_file_content_def; forwardFD_def; AFUPDKEY_ALOOKUP] THEN
  CASE_TAC THEN RFS[] THEN REPEAT PAIRARG_TAC THEN RFS[] THEN
  BAS4AUX_INODE_CASES_TAC THEN RFS[]);;
let _ = cake_add_simps [get_file_content_forwardFD];;

let bumpFD_forwardFD = prove
 (`fsFFI_bumpFD fd fs n =
   IO_fs_numchars_fupd (combin_K (THE (LTL (IO_fs_numchars fs)))) (forwardFD fs fd n)`,
  RW[fsFFI_bumpFD_def; forwardFD_def]);;

let fastForwardFD_forwardFD = prove
 (`fsFFI_get_file_content fs fd = SOME (content,pos) /\ pos + n <= LENGTH content
   ==> fastForwardFD (forwardFD fs fd n) fd = fastForwardFD fs fd`,
  RW[fastForwardFD_def; fsFFI_get_file_content_def; forwardFD_def; AFUPDKEY_ALOOKUP] THEN
  RW[] THEN REPEAT PAIRARG_TAC THEN RFS[misc_the_def] THEN
  RFS[IO_fs_component_equality; AFUPDKEY_o] THEN
  MATCH_MP_TAC AFUPDKEY_eq THEN SIMP[MAX_DEF; ARITH_ss]);;

let forwardFD_ADELKEY_same = prove
 (`IO_fs_infds_fupd (ADELKEY fd) (forwardFD fs fd n) =
   IO_fs_infds_fupd (ADELKEY fd) fs`,
  RW[forwardFD_def; IO_fs_component_equality]);;

(* lineFD: the next line *)

let fsFFIProps_lineFD_def = cake_def
  `fsFFIProps_lineFD fs fd =
     OPTION_BIND (fsFFI_get_file_content fs fd) (\p.
       match p with
         (content,pos) ->
           OPTION_IGNORE_BIND (OPTION_GUARD (pos < LENGTH content))
             (let (l,r) = SPLITP ((=) (CHR 10)) (DROP pos content) in
                SOME (APPEND l [CHR 10])))`;;

(* linesFD: get all the lines *)

let fsFFIProps_linesFD_def = cake_def
  `fsFFIProps_linesFD fs fd =
     match fsFFI_get_file_content fs fd with
       NONE -> []
     | SOME (content,pos) ->
         MAP (\x. APPEND x [CHR 10]) (splitlines (DROP pos content))`;;

let linesFD_nil_lineFD_NONE = prove
 (`fsFFIProps_linesFD fs fd = [] <=> fsFFIProps_lineFD fs fd = NONE`,
  RW[fsFFIProps_lineFD_def; fsFFIProps_linesFD_def] THEN
  CASE_TAC THEN RFS[] THEN CASE_TAC THEN RFS[] THEN
  REPEAT PAIRARG_TAC THEN RFS[DROP_NIL; NOT_LT]);;

let fsFFIProps_lines_of_def = cake_def
  `fsFFIProps_lines_of str =
     MAP (\x. strcat (implode x) (implode [CHR 10])) (splitlines (explode str))`;;

(* all_lines_inode: get all the lines based on an inode.  HOL4: Overload   *)
(* all_lines_inode = (\fs ino. lines_of (implode (THE (ALOOKUP            *)
(* fs.inode_tbl ino)))), written out where it is used                       *)

(* all_lines_file: get all the lines based on filename *)

let all_lines_file_def = cake_def
  `all_lines_file fs fname =
     fsFFIProps_lines_of
       (implode (THE (ALOOKUP (IO_fs_inode_tbl fs)
                        (File (THE (ALOOKUP (IO_fs_files fs) fname))))))`;;

let all_lines_stdin_def = cake_def
  `all_lines_stdin fs =
     fsFFIProps_lines_of
       (implode (THE (ALOOKUP (IO_fs_inode_tbl fs) (UStream (implode "stdin")))))`;;

let all_lines_from_def = cake_def
  `(all_lines_from fs NONE = all_lines_stdin fs) /\
   (all_lines_from fs (SOME fname) = all_lines_file fs fname)`;;

(* the char list content of concat_lines_of, by induction on the length of *)
(* the string (HOL4: Induct_on `splitlines ls` with the same two cases)     *)
let BAS4AUX_FLAT_splitlines = prove
 (`!ls. FLAT (MAP (\x. APPEND x [CHR 10]) (splitlines ls)) = ls \/
        FLAT (MAP (\x. APPEND x [CHR 10]) (splitlines ls)) = APPEND ls [CHR 10]`,
  GEN_TAC THEN WF_INDUCT_TAC `LENGTH (ls:char list)` THEN
  MP_TAC(ISPEC `splitlines ls` list_CASES) THEN STRIP_TAC THENL
   [FIRST_ASSUM(MP_TAC o REWRITE_RULE[splitlines_eq_nil]) THEN
    DISCH_THEN SUBST_ALL_TAC THEN ASM_REWRITE_TAC[MAP; FLAT];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP splitlines_next) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[MAP; FLAT] THEN
  ASM_CASES_TAC `LENGTH (h:char list) < LENGTH (ls:char list)` THENL
   [UNDISCH_TAC `LENGTH (h:char list) < LENGTH (ls:char list) ==>
                 APPEND h [CHR 10] <<= ls` THEN
    ASM_REWRITE_TAC[IS_PREFIX_APPEND] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:char list` SUBST_ALL_TAC) THEN
    SUBGOAL_THEN
     `DROP (SUC (LENGTH (h:char list))) (APPEND (APPEND h [CHR 10]) r) = r`
    (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [MP_TAC(ISPECL [`APPEND (h:char list) [CHR 10]`; `r:char list`]
        DROP_LENGTH_APPEND) THEN
      REWRITE_TAC[LENGTH_APPEND; LENGTH; ADD1; ADD_CLAUSES];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `r:char list`) THEN
    ANTS_TAC THENL [REWRITE_TAC[LENGTH_APPEND; LENGTH] THEN ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[GSYM APPEND_ASSOC];
    UNDISCH_TAC `(h:char list) <<= ls` THEN REWRITE_TAC[IS_PREFIX_APPEND] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:char list` SUBST_ALL_TAC) THEN
    SUBGOAL_THEN `r:char list = []` SUBST_ALL_TAC THENL
     [REWRITE_TAC[GSYM LENGTH_EQ_NIL] THEN
      UNDISCH_TAC `~(LENGTH (h:char list) < LENGTH (APPEND h r))` THEN
      REWRITE_TAC[LENGTH_APPEND] THEN ARITH_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC
     `splitlines (DROP (SUC (LENGTH (h:char list))) (APPEND h [])) = t` THEN
    SIMP_TAC[APPEND_NIL; DROP_LENGTH_TOO_LONG; ARITH_RULE `n <= SUC n`;
             splitlines_nil] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[MAP; FLAT; APPEND_NIL]]);;

(* HOL4 proves this by induction on splitlines in mlstring terms; here     *)
(* from the char list form BAS4AUX_FLAT_splitlines                           *)
let concat_lines_of = prove
 (`!s. mlstring_concat (fsFFIProps_lines_of s) = s \/
       mlstring_concat (fsFFIProps_lines_of s) = strcat s (chr_to_str (CHR 10))`,
  GEN_TAC THEN
  REWRITE_TAC[fsFFIProps_lines_of_def; concat_thm; MAP_MAP_o; o_DEF] THEN
  REWRITE_TAC[GSYM explode_11; explode_implode; explode_strcat; explode_toString] THEN
  REWRITE_TAC[BAS4AUX_FLAT_splitlines]);;

let concat_all_lines_file = prove
 (`mlstring_concat (all_lines_file fs fname) =
     implode (THE (ALOOKUP (IO_fs_inode_tbl fs)
                    (File (THE (ALOOKUP (IO_fs_files fs) fname))))) \/
   mlstring_concat (all_lines_file fs fname) =
     strcat (implode (THE (ALOOKUP (IO_fs_inode_tbl fs)
                            (File (THE (ALOOKUP (IO_fs_files fs) fname))))))
            (chr_to_str (CHR 10))`,
  FS[all_lines_file_def; concat_lines_of]);;

let all_lines_file_with_numchars = prove
 (`all_lines_file (IO_fs_numchars_fupd (combin_K ns) fs) = all_lines_file fs`,
  RW[FUN_EQ_THM; all_lines_file_def]);;

let linesFD_openFileFS_nextFD = prove
 (`consistentFS fs /\ inFS_fname fs f /\ fsFFI_nextFD fs <= IO_fs_maxFD fs ==>
   fsFFIProps_linesFD (fsFFI_openFileFS f fs md 0) (fsFFI_nextFD fs) =
   MAP explode (all_lines_file fs f)`,
  RW[fsFFIProps_linesFD_def; fsFFI_get_file_content_def;
     ALOOKUP_inFS_fname_openFileFS_nextFD] THEN
  RW[all_lines_file_def; fsFFIProps_lines_of_def] THEN
  IMP_RES_TAC inFS_fname_ALOOKUP_EXISTS THEN
  IMP_RES_TAC ALOOKUP_inFS_fname_openFileFS_nextFD THEN
  RFS[MAP_MAP_o; o_DEF; GSYM implode_STRCAT]);;

(* lineForwardFD: seek past the next line *)

let fsFFIProps_lineForwardFD_def = cake_def
  `fsFFIProps_lineForwardFD fs fd =
     match fsFFI_get_file_content fs fd with
       NONE -> fs
     | SOME (content,pos) ->
         if pos < LENGTH content
         then let (l,r) = SPLITP ((=) (CHR 10)) (DROP pos content) in
                forwardFD fs fd (LENGTH l + (if NULL r then 0 else 1))
         else fs`;;

(* The proofs of this block go through the forwarded amount: HOL4's        *)
(* get_file_content_lineForwardFD_forwardFD (below) is proved first, as     *)
(* BAS4AUX_lineForwardFD_eq, with two facts about SPLITP's lengths           *)

let BAS4AUX_SPLITP_LENGTH = prove
 (`!P (ls:A list).
     LENGTH (FST (SPLITP P ls)) + LENGTH (SND (SPLITP P ls)) = LENGTH ls`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `SPLITP P (ls:A list)` PAIR_SURJECTIVE) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[FST; SND] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP SPLITP_JOIN) THEN REWRITE_TAC[LENGTH_APPEND]);;

let BAS4AUX_SPLITP_LE = prove
 (`!P (ls:A list).
     LENGTH (FST (SPLITP P ls)) + (if NULL (SND (SPLITP P ls)) then 0 else 1) <=
     LENGTH ls`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`P:A->bool`; `ls:A list`] BAS4AUX_SPLITP_LENGTH) THEN
  REWRITE_TAC[NULL_EQ; GSYM LENGTH_EQ_NIL] THEN ARITH_TAC);;

let BAS4AUX_lineForwardFD_eq = prove
 (`fsFFI_get_file_content fs fd = SOME (x,pos) ==>
   fsFFIProps_lineForwardFD fs fd =
   forwardFD fs fd (LENGTH (FST (SPLITP ((=) (CHR 10)) (DROP pos x))) +
                    (if NULL (SND (SPLITP ((=) (CHR 10)) (DROP pos x)))
                     then 0 else 1))`,
  DISCH_TAC THEN
  ASM_REWRITE_TAC[fsFFIProps_lineForwardFD_def; option_CASE; pair_CASE] THEN
  COND_CASES_TAC THENL
   [MP_TAC(ISPEC `SPLITP ((=) (CHR 10)) (DROP pos (x:char list))` PAIR_SURJECTIVE) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[pair_CASE; FST; SND];
    SUBGOAL_THEN `DROP pos (x:char list) = []` SUBST1_TAC THENL
     [MATCH_MP_TAC DROP_LENGTH_TOO_LONG THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[SPLITP; FST; SND; NULL; LENGTH; ADD_CLAUSES; forwardFD_0]]);;

let fastForwardFD_lineForwardFD = prove
 (`fastForwardFD (fsFFIProps_lineForwardFD fs fd) fd = fastForwardFD fs fd`,
  MP_TAC(ISPEC `fsFFI_get_file_content fs fd` option_nchotomy) THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[fsFFIProps_lineForwardFD_def; option_CASE]; ALL_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP BAS4AUX_lineForwardFD_eq) THEN
  ASM_CASES_TAC `p2 < LENGTH (p1:char list)` THENL
   [MATCH_MP_TAC (INST [`p1:char list`,`content:char list`; `p2:num`,`pos:num`]
                    fastForwardFD_forwardFD) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`(=) (CHR 10)`; `DROP p2 (p1:char list)`] BAS4AUX_SPLITP_LE) THEN
    REWRITE_TAC[LENGTH_DROP] THEN ASM_ARITH_TAC;
    SUBGOAL_THEN `DROP p2 (p1:char list) = []` SUBST1_TAC THENL
     [MATCH_MP_TAC DROP_LENGTH_TOO_LONG THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[SPLITP; FST; SND; NULL; LENGTH; ADD_CLAUSES; forwardFD_0]]);;
let _ = cake_add_simps [fastForwardFD_lineForwardFD];;

let IS_SOME_get_file_content_lineForwardFD = prove
 (`IS_SOME (fsFFI_get_file_content (fsFFIProps_lineForwardFD fs fd) fd) =
   IS_SOME (fsFFI_get_file_content fs fd)`,
  MP_TAC(ISPEC `fsFFI_get_file_content fs fd` option_nchotomy) THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[fsFFIProps_lineForwardFD_def; option_CASE]; ALL_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP BAS4AUX_lineForwardFD_eq) THEN
  ASM_REWRITE_TAC[get_file_content_forwardFD; OPTION_MAP_DEF; IS_SOME_DEF]);;
let _ = cake_add_simps [IS_SOME_get_file_content_lineForwardFD];;

let lineFD_NONE_lineForwardFD_fastForwardFD = prove
 (`fsFFIProps_lineFD fs fd = NONE ==>
   fsFFIProps_lineForwardFD fs fd = fastForwardFD fs fd`,
  MP_TAC(ISPEC `fsFFI_get_file_content fs fd` option_nchotomy) THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[fsFFIProps_lineFD_def; fsFFIProps_lineForwardFD_def; option_CASE;
                  pair_CASE; OPTION_BIND_DEF] THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC fastForwardFD_0 THEN
    ASM_REWRITE_TAC[option_DISTINCT];
    COND_CASES_TAC THENL
     [MP_TAC(ISPEC `SPLITP ((=) (CHR 10)) (DROP p2 (p1:char list))` PAIR_SURJECTIVE) THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[pair_CASE; OPTION_GUARD_def; OPTION_IGNORE_BIND_thm;
                                     option_DISTINCT];
      DISCH_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC fastForwardFD_0 THEN
      ASM_REWRITE_TAC[option_INJ; PAIR_EQ] THEN REPEAT STRIP_TAC THEN RVEQ_TAC THEN
      ASM_ARITH_TAC]]);;

let linesFD_cons_imp = prove
 (`fsFFIProps_linesFD fs fd = CONS ln ls ==>
   fsFFIProps_lineFD fs fd = SOME ln /\
   fsFFIProps_linesFD (fsFFIProps_lineForwardFD fs fd) fd = ls`,
  MP_TAC(ISPEC `fsFFI_get_file_content fs fd` option_nchotomy) THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[fsFFIProps_linesFD_def; option_CASE; pair_CASE; NOT_NIL_CONS] THEN
  REWRITE_TAC[MAP_EQ_CONS] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:char list` (X_CHOOSE_THEN `t:(char list)list`
    STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP splitlines_next) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP splitlines_CONS_FST_SPLITP) THEN
  SUBGOAL_THEN `p2 < LENGTH (p1:char list)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NOT_LE; GSYM DROP_NIL] THEN
    DISCH_THEN(fun th -> UNDISCH_TAC `splitlines (DROP p2 (p1:char list)) = CONS h t` THEN
                         REWRITE_TAC[th; splitlines_nil; NOT_NIL_CONS]);
    ALL_TAC] THEN
  CONJ_TAC THENL
   [RFS[fsFFIProps_lineFD_def; OPTION_GUARD_def; OPTION_IGNORE_BIND_thm] THEN
    MP_TAC(ISPEC `SPLITP ((=) (CHR 10)) (DROP p2 (p1:char list))` PAIR_SURJECTIVE) THEN
    STRIP_TAC THEN RFS[];
    ALL_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP BAS4AUX_lineForwardFD_eq) THEN
  ASM_REWRITE_TAC[get_file_content_forwardFD; OPTION_MAP_DEF; option_CASE; pair_CASE;
                  PAIR_MAP_THM; I_THM] THEN
  AP_TERM_TAC THEN
  MP_TAC(ISPEC `SPLITP ((=) (CHR 10)) (DROP p2 (p1:char list))` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `l:char list` (X_CHOOSE_THEN `r:char list` ASSUME_TAC)) THEN
  SUBGOAL_THEN `l:char list = h` SUBST_ALL_TAC THENL
   [UNDISCH_TAC `FST (SPLITP ((=) (CHR 10)) (DROP p2 (p1:char list))) = h` THEN
    ASM_REWRITE_TAC[FST]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SPLITP_JOIN) THEN
  ASM_REWRITE_TAC[SND] THEN
  UNDISCH_TAC `splitlines (DROP (SUC (LENGTH (h:char list))) (DROP p2 (p1:char list))) = t` THEN
  REWRITE_TAC[DROP_DROP_T] THEN
  ASM_CASES_TAC `NULL (r:char list)` THEN ASM_REWRITE_TAC[ADD_CLAUSES; ADD1] THENL
   [UNDISCH_TAC `NULL (r:char list)` THEN REWRITE_TAC[NULL_EQ] THEN
    DISCH_THEN SUBST_ALL_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[APPEND_NIL]) THEN
    REWRITE_TAC[ARITH_RULE `(a + b) + 1 = (a + 1) + b`] THEN
    ONCE_REWRITE_TAC[GSYM DROP_DROP_T] THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[DROP_LENGTH_TOO_LONG; LE_REFL; ARITH_RULE `n <= n + 1`];
    REWRITE_TAC[ARITH_RULE `(a + b) + 1 = (a + 1) + b`]]);;

(* for linesFD_lineForwardFD: the other descriptors are not moved, and      *)
(* lineForwardFD either leaves the state or forwards the descriptor         *)
let BAS4AUX_get_file_content_forwardFD_other = prove
 (`~(fd = fd') ==>
   fsFFI_get_file_content (forwardFD fs fd n) fd' = fsFFI_get_file_content fs fd'`,
  RW[fsFFI_get_file_content_def; forwardFD_def; AFUPDKEY_ALOOKUP] THEN
  CASE_TAC THEN RFS[]);;

let BAS4AUX_lineForwardFD_cases = prove
 (`fsFFIProps_lineForwardFD fs fd = fs \/
   ?k. fsFFIProps_lineForwardFD fs fd = forwardFD fs fd k`,
  MP_TAC(ISPEC `fsFFI_get_file_content fs fd` option_nchotomy) THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[fsFFIProps_lineForwardFD_def; option_CASE];
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP BAS4AUX_lineForwardFD_eq) THEN MESON_TAC[]]);;

let linesFD_lineForwardFD = prove
 (`fsFFIProps_linesFD (fsFFIProps_lineForwardFD fs fd) fd' =
   if fd = fd' then DROP 1 (fsFFIProps_linesFD fs fd) else fsFFIProps_linesFD fs fd'`,
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    MP_TAC(ISPEC `fsFFIProps_linesFD fs fd` list_CASES) THEN STRIP_TAC THENL
     [ASM_REWRITE_TAC[DROP_DEF] THEN
      SUBGOAL_THEN `fsFFIProps_lineForwardFD fs fd = fs` (fun th -> ASM_REWRITE_TAC[th]) THEN
      MP_TAC(ISPEC `fsFFI_get_file_content fs fd` option_nchotomy) THEN
      REWRITE_TAC[EXISTS_PAIR_THM] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[fsFFIProps_lineForwardFD_def; option_CASE; pair_CASE] THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN
      UNDISCH_TAC `fsFFIProps_linesFD fs fd = []` THEN
      ASM_REWRITE_TAC[fsFFIProps_linesFD_def; option_CASE; pair_CASE; MAP_EQ_NIL;
                      splitlines_eq_nil; DROP_NIL] THEN
      ASM_ARITH_TAC;
      FIRST_ASSUM(MP_TAC o MATCH_MP linesFD_cons_imp) THEN
      ASM_REWRITE_TAC[DROP; ONE] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]];
    MP_TAC BAS4AUX_lineForwardFD_cases THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[fsFFIProps_linesFD_def] THEN
    ASM_SIMP_TAC[BAS4AUX_get_file_content_forwardFD_other]]);;

let lineForwardFD_forwardFD = prove
 (`!fs fd. ?n. fsFFIProps_lineForwardFD fs fd = forwardFD fs fd n`,
  REPEAT GEN_TAC THEN MP_TAC BAS4AUX_lineForwardFD_cases THEN STRIP_TAC THENL
   [EXISTS_TAC `0` THEN ASM_REWRITE_TAC[forwardFD_0]; ASM_MESON_TAC[]]);;

let get_file_content_lineForwardFD_forwardFD = prove
 (`!fs fd. fsFFI_get_file_content fs fd = SOME (x,pos) ==>
     fsFFIProps_lineForwardFD fs fd =
     forwardFD fs fd (LENGTH (FST (SPLITP ((=) (CHR 10)) (DROP pos x))) +
                      (if NULL (SND (SPLITP ((=) (CHR 10)) (DROP pos x)))
                       then 0 else 1))`,
  REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC BAS4AUX_lineForwardFD_eq);;

(* Property ensuring that standard streams are correctly opened *)

let STD_streams_def = cake_def
  `STD_streams fs <=>
     ?inp out err.
       ALOOKUP (IO_fs_inode_tbl fs) (UStream (implode "stdout")) = SOME out /\
       ALOOKUP (IO_fs_inode_tbl fs) (UStream (implode "stderr")) = SOME err /\
       (!fd md off.
          ALOOKUP (IO_fs_infds fs) fd = SOME (UStream (implode "stdin"),md,off) <=>
          fd = 0 /\ md = ReadMode /\ off = inp) /\
       (!fd md off.
          ALOOKUP (IO_fs_infds fs) fd = SOME (UStream (implode "stdout"),md,off) <=>
          fd = 1 /\ md = WriteMode /\ off = LENGTH out) /\
       (!fd md off.
          ALOOKUP (IO_fs_infds fs) fd = SOME (UStream (implode "stderr"),md,off) <=>
          fd = 2 /\ md = WriteMode /\ off = LENGTH err)`;;

(* HOL4's statement has a commented-out hypothesis about the descriptors   *)
(* >= 3; HOL4's proof is a metis search after witnesses, here the case      *)
(* analysis on the updated descriptor is made explicit                      *)
let STD_streams_fsupdate = prove
 (`!fs fd k pos c.
     ((fd = 1 \/ fd = 2) ==> LENGTH c = pos) /\ STD_streams fs ==>
     STD_streams (fsFFI_fsupdate fs fd k pos c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `ALOOKUP (IO_fs_infds fs) fd = NONE` THENL
   [ASM_REWRITE_TAC[fsFFI_fsupdate_def; option_CASE]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP (MESON[option_nchotomy; PAIR_SURJECTIVE]
    `~(x = NONE) ==> ?a b c. x = SOME (a:inode,(b:mode),(c:num))`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `fnm:inode` (X_CHOOSE_THEN `md0:mode`
    (X_CHOOSE_THEN `off0:num` ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[fsFFI_fsupdate_def; option_CASE; pair_CASE] THEN
  UNDISCH_TAC `STD_streams fs` THEN REWRITE_TAC[STD_streams_def] THEN
  STRIP_TAC THEN SIMP[] THEN
  SUBGOAL_THEN `~(UStream (implode "stdin") = UStream (implode "stdout")) /\
                ~(UStream (implode "stdin") = UStream (implode "stderr")) /\
                ~(UStream (implode "stdout") = UStream (implode "stderr"))`
  STRIP_ASSUME_TAC THENL [RW[injectivity "char"]; ALL_TAC] THEN
  SUBGOAL_THEN `(fnm = UStream (implode "stdin") <=> fd = 0) /\
                (fnm = UStream (implode "stdout") <=> fd = 1) /\
                (fnm = UStream (implode "stderr") <=> fd = 2)` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN EQ_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_MESON_TAC[option_INJ; PAIR_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `(fd = 0 ==> md0 = ReadMode /\ off0 = inp) /\
                (fd = 1 ==> md0 = WriteMode /\ off0 = LENGTH (out:char list)) /\
                (fd = 2 ==> md0 = WriteMode /\ off0 = LENGTH (err:char list))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ARITH_EQ]) THEN ASM_MESON_TAC[option_INJ; PAIR_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!fd'. ALOOKUP (AFUPDKEY fd (I ## I ## combin_K pos) (IO_fs_infds fs)) fd' =
          if fd' = fd then SOME (fnm,md0,pos) else ALOOKUP (IO_fs_infds fs) fd'`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN REWRITE_TAC[AFUPDKEY_ALOOKUP] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[option_CASE; PAIR_MAP_THM; I_THM; K_THM] THEN
    MP_TAC(ISPEC `ALOOKUP (IO_fs_infds fs) fd'` option_nchotomy) THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[option_CASE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(UStream (implode "stdout") = fnm <=> fd = 1) /\
                (UStream (implode "stderr") = fnm <=> fd = 2)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`if fd = 0 then (pos:num) else inp`;
                        `if fd = 1 then (c:char list) else out`;
                        `if fd = 2 then (c:char list) else err`] THEN
  REWRITE_TAC[AFUPDKEY_ALOOKUP] THEN ASM_REWRITE_TAC[option_CASE; K_THM] THEN
  REPEAT CONJ_TAC THENL
   [COND_CASES_TAC THEN REWRITE_TAC[];
    COND_CASES_TAC THEN REWRITE_TAC[];
    REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[option_INJ; PAIR_EQ] THEN
    ASM_CASES_TAC `fd = 0` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[option_INJ; PAIR_EQ] THEN
    ASM_CASES_TAC `fd = 1` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[option_INJ; PAIR_EQ] THEN
    ASM_CASES_TAC `fd = 2` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;

(* the standard descriptors 0, 1, 2 are open *)
let BAS4AUX_ALOOKUP_SOME_MEM = prove
 (`!(l:(A#B)list) k v. ALOOKUP l k = SOME v ==> MEM k (MAP FST l)`,
  MESON_TAC[ALOOKUP_NONE; option_DISTINCT]);;

let BAS4AUX_STD_streams_MEM = prove
 (`STD_streams fs ==>
   MEM 0 (MAP FST (IO_fs_infds fs)) /\ MEM 1 (MAP FST (IO_fs_infds fs)) /\
   MEM 2 (MAP FST (IO_fs_infds fs))`,
  REWRITE_TAC[STD_streams_def] THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN
  MATCH_MP_TAC BAS4AUX_ALOOKUP_SOME_MEM THEN ASM_MESON_TAC[]);;

let STD_streams_openFileFS = prove
 (`!fs s k. STD_streams fs ==> STD_streams (fsFFI_openFileFS s fs md k)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BAS4AUX_STD_streams_MEM) THEN
  MP_TAC(ISPEC `fs:IO_fs` BAS4AUX_nextFD_LEAST) THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(fsFFI_nextFD fs = 0) /\ ~(fsFFI_nextFD fs = 1) /\ ~(fsFFI_nextFD fs = 2)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[fsFFI_openFileFS_def; fsFFI_openFile_def] THEN
  REPEAT (CASE_TAC THEN RFS[option_eq_some; BAS4AUX_OPTION_GUARD_SOME]) THEN
  RVEQ_TAC THEN
  UNDISCH_TAC `STD_streams fs` THEN REWRITE_TAC[STD_streams_def] THEN
  DISCH_THEN(X_CHOOSE_THEN `inp:num` (X_CHOOSE_THEN `out:char list`
    (X_CHOOSE_THEN `err:char list` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC [`inp:num`; `out:char list`; `err:char list`] THEN
  SIMP[ALOOKUP_def] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN COND_CASES_TAC THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN SIMP[];
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN SIMP[];
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN SIMP[];
    ASM_REWRITE_TAC[]]);;

let STD_streams_numchars = prove
 (`!fs ll. STD_streams fs = STD_streams (IO_fs_numchars_fupd (combin_K ll) fs)`,
  FS[STD_streams_def]);;

(* HOL4: lemma (local) *)
let fsFFIProps_lemma = prove
 (`~(UStream (implode "stdin") = UStream (implode "stdout")) /\
   ~(UStream (implode "stdin") = UStream (implode "stderr")) /\
   ~(UStream (implode "stdout") = UStream (implode "stderr"))`,
  RW[injectivity "char"]);;

(* The STD_streams lemmas for a moved descriptor below (forwardFD,          *)
(* fastForwardFD) are proved from one fact: an update of descriptor fd,     *)
(* fd not 1 or 2, that keeps the inode and the mode of its entry keeps     *)
(* STD_streams (HOL4 proves each case by metis); first, one stream at a    *)
(* time, the entries differing only at fd                                    *)
let BAS4AUX_STD_entry = prove
 (`!(L:num->(inode#mode#num)option) N fd fd0 ino m o1 o2 nm (m0:mode) (o0:num).
     L fd = SOME (ino,m,o1) /\ N fd = SOME (ino,m,o2) /\
     (!x. ~(x = fd) ==> N x = L x) /\ ~(fd = fd0)
     ==> ((!x md off. N x = SOME (UStream nm,md,off) <=>
                      x = fd0 /\ md = m0 /\ off = o0) <=>
          (!x md off. L x = SOME (UStream nm,md,off) <=>
                      x = fd0 /\ md = m0 /\ off = o0))`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`x:num`; `md:mode`; `off:num`] THEN
  (ASM_CASES_TAC `x:num = fd` THENL
    [FIRST_X_ASSUM(MP_TAC o SPECL [`fd:num`; `m:mode`]) THEN
     ASM_REWRITE_TAC[option_INJ; PAIR_EQ] THEN MESON_TAC[];
     ASM_MESON_TAC[]]));;

let BAS4AUX_STD_entry0 = prove
 (`!(L:num->(inode#mode#num)option) N fd0 ino m o1 o2 nm (m0:mode).
     L fd0 = SOME (ino,m,o1) /\ N fd0 = SOME (ino,m,o2) /\
     (!x. ~(x = fd0) ==> N x = L x)
     ==> ((?o0. !x md off. N x = SOME (UStream nm,md,off) <=>
                           x = fd0 /\ md = m0 /\ off = o0) <=>
          (?o0. !x md off. L x = SOME (UStream nm,md,off) <=>
                           x = fd0 /\ md = m0 /\ off = o0))`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_THEN(X_CHOOSE_TAC `o0:num`) THENL
   [SUBGOAL_THEN `ino = UStream nm /\ m:mode = m0` STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPECL [`fd0:num`; `m0:mode`; `o0:num`]) THEN
      REWRITE_TAC[ASSUME `(N:num->(inode#mode#num)option) fd0 = SOME (ino,m,o2)`] THEN
      REWRITE_TAC[option_INJ; PAIR_EQ] THEN MESON_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `o1:num`;
    SUBGOAL_THEN `ino = UStream nm /\ m:mode = m0` STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPECL [`fd0:num`; `m0:mode`; `o0:num`]) THEN
      REWRITE_TAC[ASSUME `(L:num->(inode#mode#num)option) fd0 = SOME (ino,m,o1)`] THEN
      REWRITE_TAC[option_INJ; PAIR_EQ] THEN MESON_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `o2:num`] THEN
  MAP_EVERY X_GEN_TAC [`x:num`; `md:mode`; `off:num`] THEN
  (ASM_CASES_TAC `x:num = fd0` THENL
    [ASM_REWRITE_TAC[option_INJ; PAIR_EQ] THEN MESON_TAC[];
     ASM_MESON_TAC[]]));;

let BAS4AUX_STD_streams_AFUPDKEY = prove
 (`!fs fd (f:inode#mode#num->inode#mode#num).
     ~(fd = 1) /\ ~(fd = 2) /\ (!x. FST (f x) = FST x /\ FST (SND (f x)) = FST (SND x))
     ==> (STD_streams (IO_fs_infds_fupd (AFUPDKEY fd f) fs) <=> STD_streams fs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `ALOOKUP (IO_fs_infds fs) fd = NONE` THENL
   [SUBGOAL_THEN `IO_fs_infds_fupd (AFUPDKEY fd f) fs = fs` (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[IO_fs_component_equality] THEN SIMP[] THEN
    MATCH_MP_TAC AFUPDKEY_unchanged THEN ASM_REWRITE_TAC[option_DISTINCT];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP (MESON[option_nchotomy; PAIR_SURJECTIVE]
    `~(x = NONE) ==> ?a b c. x = SOME (a:inode,(b:mode),(c:num))`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `ino:inode` (X_CHOOSE_THEN `m:mode`
    (X_CHOOSE_THEN `o1:num` ASSUME_TAC))) THEN
  ABBREV_TAC `L = ALOOKUP (IO_fs_infds fs)` THEN
  ABBREV_TAC `N = ALOOKUP (AFUPDKEY fd f (IO_fs_infds fs))` THEN
  SUBGOAL_THEN `(N:num->(inode#mode#num)option) fd =
                  SOME (ino,m,SND (SND ((f:inode#mode#num->inode#mode#num) (ino,m,o1)))) /\
                (!x. ~(x = fd) ==> N x = L x)` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["N"; "L"] THEN REWRITE_TAC[AFUPDKEY_ALOOKUP] THEN
    ASM_REWRITE_TAC[option_CASE] THEN CONJ_TAC THENL
     [AP_TERM_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `(ino:inode,m:mode,o1:num)`) THEN
      REWRITE_TAC[FST; SND] THEN MESON_TAC[PAIR];
      X_GEN_TAC `x:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPEC `(L:num->(inode#mode#num)option) x` option_nchotomy) THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[option_CASE]];
    ALL_TAC] THEN
  ABBREV_TAC `o2 = SND (SND ((f:inode#mode#num->inode#mode#num) (ino,m,o1)))` THEN
  REWRITE_TAC[STD_streams_def] THEN SIMP[] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`L:num->(inode#mode#num)option`; `N:num->(inode#mode#num)option`;
                 `fd:num`; `1`; `ino:inode`; `m:mode`; `o1:num`; `o2:num`;
                 `implode "stdout"`; `WriteMode`] BAS4AUX_STD_entry) THEN
  MP_TAC(ISPECL [`L:num->(inode#mode#num)option`; `N:num->(inode#mode#num)option`;
                 `fd:num`; `2`; `ino:inode`; `m:mode`; `o1:num`; `o2:num`;
                 `implode "stderr"`; `WriteMode`] BAS4AUX_STD_entry) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_CASES_TAC `fd = 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`L:num->(inode#mode#num)option`; `N:num->(inode#mode#num)option`;
                   `0`; `ino:inode`; `m:mode`; `o1:num`; `o2:num`;
                   `implode "stdin"`; `ReadMode`] BAS4AUX_STD_entry0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "e0") THEN EQ_TAC THEN STRIP_TAC THENL
     [SUBGOAL_THEN `?o0. !x md off. (L:num->(inode#mode#num)option) x =
                      SOME (UStream (implode "stdin"),md,off) <=>
                      x = 0 /\ md = ReadMode /\ off = o0` STRIP_ASSUME_TAC THENL
       [USE_THEN "e0" (fun th -> REWRITE_TAC[GSYM th]) THEN EXISTS_TAC `inp:num` THEN
        FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC [`o0:num`; `out:char list`; `err:char list`] THEN
      ASM_REWRITE_TAC[];
      SUBGOAL_THEN `?o0. !x md off. (N:num->(inode#mode#num)option) x =
                      SOME (UStream (implode "stdin"),md,off) <=>
                      x = 0 /\ md = ReadMode /\ off = o0` STRIP_ASSUME_TAC THENL
       [USE_THEN "e0" (fun th -> REWRITE_TAC[th]) THEN EXISTS_TAC `inp:num` THEN
        FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC [`o0:num`; `out:char list`; `err:char list`] THEN
      ASM_REWRITE_TAC[]];
    MP_TAC(ISPECL [`L:num->(inode#mode#num)option`; `N:num->(inode#mode#num)option`;
                   `fd:num`; `0`; `ino:inode`; `m:mode`; `o1:num`; `o2:num`;
                   `implode "stdin"`; `ReadMode`] BAS4AUX_STD_entry) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th])]);;

let STD_streams_forwardFD = prove
 (`~(fd = 1) /\ ~(fd = 2) ==>
   (STD_streams (forwardFD fs fd n) = STD_streams fs)`,
  STRIP_TAC THEN REWRITE_TAC[forwardFD_def] THEN
  MATCH_MP_TAC BAS4AUX_STD_streams_AFUPDKEY THEN
  ASM_REWRITE_TAC[FORALL_PAIR_THM; PAIR_MAP_THM; FST; SND; I_THM]);;

let STD_streams_bumpFD = prove
 (`~(fd = 1) /\ ~(fd = 2) ==>
   (STD_streams (fsFFI_bumpFD fd fs n) = STD_streams fs)`,
  RW[bumpFD_forwardFD; GSYM STD_streams_numchars; STD_streams_forwardFD]);;

let STD_streams_nextFD = prove
 (`STD_streams fs ==> 3 <= fsFFI_nextFD fs`,
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP BAS4AUX_STD_streams_MEM) THEN
  MP_TAC(ISPEC `fs:IO_fs` BAS4AUX_nextFD_LEAST) THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
  SUBGOAL_THEN `fsFFI_nextFD fs = 0 \/ fsFFI_nextFD fs = 1 \/ fsFFI_nextFD fs = 2`
  MP_TAC THENL [ASM_ARITH_TAC; ASM_MESON_TAC[]]);;

let STD_streams_lineForwardFD = prove
 (`~(fd = 1) /\ ~(fd = 2) ==>
   (STD_streams (fsFFIProps_lineForwardFD fs fd) <=> STD_streams fs)`,
  STRIP_TAC THEN MP_TAC BAS4AUX_lineForwardFD_cases THEN STRIP_TAC THEN
  ASM_SIMP_TAC[STD_streams_forwardFD]);;

let STD_streams_fastForwardFD = prove
 (`~(fd = 1) /\ ~(fd = 2) ==>
   (STD_streams (fastForwardFD fs fd) <=> STD_streams fs)`,
  STRIP_TAC THEN REWRITE_TAC[fastForwardFD_def] THEN
  BAS4AUX_FF_CASES_TAC "fs" "fd" THEN
  MATCH_MP_TAC BAS4AUX_STD_streams_AFUPDKEY THEN
  ASM_REWRITE_TAC[FORALL_PAIR_THM; PAIR_MAP_THM; FST; SND; I_THM]);;

let get_file_content_stdout = prove
 (`STD_streams fs ==> ?content pos. fsFFI_get_file_content fs 1 = SOME (content,pos)`,
  REWRITE_TAC[STD_streams_def; fsFFI_get_file_content_def] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALOOKUP (IO_fs_infds fs) 1 =
                SOME (UStream (implode "stdout"),WriteMode,LENGTH (out:char list))`
  (fun th -> REWRITE_TAC[th]) THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[OPTION_BIND_DEF; pair_CASE] THEN MESON_TAC[]);;

let get_file_content_stderr = prove
 (`STD_streams fs ==> ?content pos. fsFFI_get_file_content fs 2 = SOME (content,pos)`,
  REWRITE_TAC[STD_streams_def; fsFFI_get_file_content_def] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALOOKUP (IO_fs_infds fs) 2 =
                SOME (UStream (implode "stderr"),WriteMode,LENGTH (err:char list))`
  (fun th -> REWRITE_TAC[th]) THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[OPTION_BIND_DEF; pair_CASE] THEN MESON_TAC[]);;

let get_mode_def = cake_def
  `get_mode fs fd = OPTION_MAP (FST o SND) (ALOOKUP (IO_fs_infds fs) fd)`;;

let get_mode_with_numchars = prove
 (`get_mode (IO_fs_numchars_fupd (combin_K ll) fs) fd = get_mode fs fd`,
  RW[get_mode_def]);;

let get_mode_with_files = prove
 (`get_mode (IO_fs_files_fupd (combin_K n) fs) fd = get_mode fs fd`,
  RW[get_mode_def]);;

let get_mode_fsupdate = prove
 (`get_mode (fsFFI_fsupdate fs fd' k pos content) fd = get_mode fs fd`,
  SIMP[get_mode_def; fsFFI_fsupdate_def] THEN
  CASE_TAC THEN CASE_TAC THEN
  SIMP[IO_fs_component_equality; AFUPDKEY_ALOOKUP] THEN
  CASE_TAC THEN GVS[] THEN CASE_TAC THEN GVS[]);;
let _ = cake_add_simps [get_mode_fsupdate];;

let get_mode_forwardFD = prove
 (`get_mode (forwardFD fs fd n) fd' = get_mode fs fd'`,
  RW[get_mode_def; forwardFD_def; AFUPDKEY_ALOOKUP] THEN TOP_CASE_TAC THEN RW[]);;
let _ = cake_add_simps [get_mode_forwardFD];;

let get_mode_lineForwardFD = prove
 (`get_mode (fsFFIProps_lineForwardFD fs fd) fd' = get_mode fs fd'`,
  QSPECL_THEN ["fs"; "fd"] STRIP_ASSUME_TAC lineForwardFD_forwardFD THEN RW[]);;
let _ = cake_add_simps [get_mode_lineForwardFD];;

let STD_streams_get_mode = prove
 (`STD_streams fs ==>
   get_mode fs 0 = SOME ReadMode /\
   get_mode fs 1 = SOME WriteMode /\
   get_mode fs 2 = SOME WriteMode`,
  RW[STD_streams_def; get_mode_def; EXISTS_PAIR_THM] THEN ASM_METIS_TAC[]);;

(* HOL4: Overload hard_link = (\fs fn1 fn2. ?ino. ALOOKUP fs.files fn1 =    *)
(* SOME ino /\ ALOOKUP fs.files fn2 = SOME ino); unused in this theory      *)

let fsFFIProps_pipe_def = cake_def
  `fsFFIProps_pipe fs (fdin,fdout) c <=>
     (?ino ipos.
        ALOOKUP (IO_fs_infds fs) fdin = SOME (UStream ino,ReadMode,ipos) /\
        ALOOKUP (IO_fs_infds fs) fdout = SOME (UStream ino,WriteMode,LENGTH c) /\
        ALOOKUP (IO_fs_inode_tbl fs) (UStream ino) = SOME c)`;;

let validFileFD_forwardFD = prove
 (`validFileFD fd (IO_fs_infds (forwardFD fs x y)) <=> validFileFD fd (IO_fs_infds fs)`,
  RW[forwardFD_def; validFileFD_def; AFUPDKEY_ALOOKUP] THEN
  TOP_CASE_TAC THEN RFS[] THEN RENAME1 "_ = SOME xx" THEN
  PAIR_CASES_ON `xx:inode#mode#num` THEN RW[]);;

let validFileFD_nextFD = prove
 (`inFS_fname fs f /\ consistentFS fs /\ fsFFI_nextFD fs <= IO_fs_maxFD fs ==>
   validFileFD (fsFFI_nextFD fs) (IO_fs_infds (fsFFI_openFileFS f fs ReadMode 0))`,
  RW[] THEN IMP_RES_TAC inFS_fname_ALOOKUP_EXISTS THEN RFS[] THEN
  RFS[fsFFI_openFileFS_def; inFS_fname_def; fsFFI_openFile_def] THEN
  RW[] THEN RFS[validFileFD_def]);;
