(* ========================================================================= *)
(* basis_ffi: port of HOL4 basis/basis_ffiScript.sml (CakeML v3479).        *)
(* Instantiate the CakeML FFI oracle for the oracle of the basis library.   *)
(*                                                                           *)
(* Every definition and theorem of the script (the two xsimpl              *)
(* calls of whole_prog_spec_semantics_prog with cfTacticsLib).  The          *)
(* statements are HOL4's.                                                    *)
(*                                                                           *)
(* Notation (as in cfHeapsBase.ml, cfStore.ml, fsFFI.ml and                  *)
(* TextIOProof_p1.ml): HOL4's star on heap predicates is STAR, its          *)
(* ampersand and cond are set_sep_cond, emp is set_sep_emp, one is           *)
(* set_sep_one; IO, IOx, W8ARRAY, cell are cf_IO, cf_IOx, cf_W8ARRAY,        *)
(* cf_cell; the heap parts Mem, FFI_part, FFI_split are cf_Mem, cf_FFI_part, *)
(* cf_FFI_split; app is cfApp_app; HOL4's ffi_proj type is written out,      *)
(* (FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list); the record    *)
(* fields st.oracle, st.ffi_state, st.io_events of ffi_state and st.refs,   *)
(* st.ffi, st.eval_state of state are ffi_state_oracle st, ..., state_refs  *)
(* st, ...; fs.infds etc. are IO_fs_infds fs, ..., and fs with numchars :=  *)
(* ll is IO_fs_numchars_fupd (combin_K ll) fs; the record literal of        *)
(* ffi_state is ffi_state_REC oracle ffi_state io_events; f ' x is FAPPLY f *)
(* x and f |++ l is FUPDATE_LIST; ++ is APPEND (left associative in HOL4);  *)
(* HOL4's closure call_FFI_rel^ (star) is RTC call_FFI_rel; init_state,     *)
(* init_env and lookup_var are ml_init_state, ml_init_env and ml_lookup_var; *)
(* the encode functions                                                      *)
(* of clFFI, fsFFI and runtimeFFI are clFFI_encode, fsFFI_encode and         *)
(* runtimeFFI_encode; the model operations of fsFFI have the prefix fsFFI_;  *)
(* the mlstring literal of HOL4 (French quotes) is implode of the string;   *)
(* HOL4's () is one, K is combin_K, word8 is byte, n2w word, w2n val.        *)
(* - HOL4's temp_delsimps of lift_disj_eq and lift_imp_disj: the kit has no  *)
(*   such rewrites in its simpset.                                           *)
(* - The commented-out HOL4 material (extract_stdo, extract_writes,          *)
(*   extract_stdout, fs_ffi_NONE_irrel) is not ported.                       *)
(* - HOL4's [local] theorems are global here.                                *)
(* - Proofs that do not follow HOL4's steps (each has a comment; helpers     *)
(*   BASP2AUX_): extract_fs_with_numchars_keeps_iostreams and _closes_       *)
(*   (one invariant BASP2AUX_keeps, preserved by each file-system FFI call), *)
(*   the one-call step of RTC_call_FFI_rel_IMP_basis_events, oracle_parts    *)
(*   and _div (basis_proj1 by its FLOOKUP at each FFI name), parts_ok_basis_ *)
(*   st and IMP_STDIO_general/_RUNTIME (BASP2AUX_parts_ok_basis_ffi, the     *)
(*   precond theorems and append_hprop), the end of                         *)
(*   whole_prog_spec2_semantics_prog and whole_prog_spec_semantics_prog_     *)
(*   ffidiv (the FFI part of STDIO in st2heap), the five IMP theorems        *)
(*   (the semantics theorem instantiated instead of irule_at steps).         *)
(* ========================================================================= *)

needs "misc/misc.ml";;
needs "translator/ml_translator.ml";;
needs "hol4/set_sep.ml";;
needs "basis/clFFI.ml";;
needs "basis/fsFFI.ml";;
needs "basis/fsFFIProps.ml";;
needs "basis/CommandLineProof.ml";;
needs "basis/TextIOProg.ml";;
needs "basis/TextIOProof_p1.ml";;
needs "basis/runtimeFFI.ml";;
needs "basis/RuntimeProof.ml";;
needs "translator/ml_translatorLib.ml";;
needs "translator/ml_progLib.ml";;
needs "basis/basisFunctionsLib.ml";;
needs "characteristic/cfApp.ml";;
needs "characteristic/cfHeapsBaseLib.ml";;
needs "characteristic/cfMain.ml";;
needs "characteristic/cfTacticsLib.ml";;
(* HOL4's ancestor TextIOProof is all of TextIOProofScript.sml; basis_ffi uses
   only its first part (STDIO, IOFS, IOFS_FFI_part_hprop), so only
   TextIOProof_p1.ml is loaded *)

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* GENERALISED FFI                                                           *)
(* ------------------------------------------------------------------------- *)

(* The oracle handles the FFI names of the basis library itself and passes  *)
(* every other name on to its parameter ext, so that a program may be given *)
(* a meaning in an environment providing further FFIs.                      *)
let basis_ffi_oracle_def = cake_def
  `basis_ffi_oracle
     (ext:ffiname->(mlstring)list#IO_fs->byte list->byte list->
          ((mlstring)list#IO_fs)oracle_result) =
   \name (cls,fs) conf bytes.
     if name = ExtCall (implode "write") then
       (match ffi_write conf bytes fs with
          SOME (FFIreturn bytes fs) -> Oracle_return (cls,fs) bytes
        | _ -> Oracle_final FFI_failed) else
     if name = ExtCall (implode "read") then
       (match ffi_read conf bytes fs with
          SOME (FFIreturn bytes fs) -> Oracle_return (cls,fs) bytes
        | _ -> Oracle_final FFI_failed) else
     if name = ExtCall (implode "get_arg_count") then
       (match ffi_get_arg_count conf bytes cls with
          SOME (FFIreturn bytes cls) -> Oracle_return (cls,fs) bytes
        | _ -> Oracle_final FFI_failed) else
     if name = ExtCall (implode "get_arg_length") then
       (match ffi_get_arg_length conf bytes cls with
          SOME (FFIreturn bytes cls) -> Oracle_return (cls,fs) bytes
        | _ -> Oracle_final FFI_failed) else
     if name = ExtCall (implode "get_arg") then
       (match ffi_get_arg conf bytes cls with
          SOME (FFIreturn bytes cls) -> Oracle_return (cls,fs) bytes
        | _ -> Oracle_final FFI_failed) else
     if name = ExtCall (implode "open_in") then
       (match ffi_open_in conf bytes fs with
          SOME (FFIreturn bytes fs) -> Oracle_return (cls,fs) bytes
        | _ -> Oracle_final FFI_failed) else
     if name = ExtCall (implode "open_out") then
       (match ffi_open_out conf bytes fs with
          SOME (FFIreturn bytes fs) -> Oracle_return (cls,fs) bytes
        | _ -> Oracle_final FFI_failed) else
     if name = ExtCall (implode "close") then
       (match ffi_close conf bytes fs with
          SOME (FFIreturn bytes fs) -> Oracle_return (cls,fs) bytes
        | _ -> Oracle_final FFI_failed) else
     if name = ExtCall (implode "exit") then
       (match ffi_exit conf bytes one with
          SOME (FFIreturn bytes one) -> Oracle_return (cls,fs) bytes
        | SOME FFIdiverge -> Oracle_final FFI_diverged
        | NONE -> Oracle_final FFI_failed) else
     ext name (cls,fs) conf bytes`;;

(* the FFI names that basis_ffi_oracle answers itself *)
let is_basis_ffi_name_def = cake_def
  `is_basis_ffi_name name <=>
     name IN {implode "write", implode "read", implode "get_arg_count",
              implode "get_arg_length", implode "get_arg", implode "open_in",
              implode "open_out", implode "close", implode "exit"}`;;

let basis_ffi_oracle_ext = prove
 (`~is_basis_ffi_name nm ==>
   basis_ffi_oracle ext (ExtCall nm) st conf bs = ext (ExtCall nm) st conf bs`,
  PAIR_CASES_ON `st:(mlstring)list#IO_fs` THEN
  RW[basis_ffi_oracle_def; is_basis_ffi_name_def] THEN GVS[]);;

let basis_ffi_oracle_SharedMem = prove
 (`basis_ffi_oracle ext (SharedMem sop) st conf bs = ext (SharedMem sop) st conf bs`,
  PAIR_CASES_ON `st:(mlstring)list#IO_fs` THEN RW[basis_ffi_oracle_def]);;

(* on a basis FFI name the oracle does not consult ext at all *)
let basis_ffi_oracle_is_basis_ffi_name = prove
 (`is_basis_ffi_name nm ==>
   basis_ffi_oracle ext (ExtCall nm) st conf bs =
   basis_ffi_oracle ext' (ExtCall nm) st conf bs`,
  PAIR_CASES_ON `st:(mlstring)list#IO_fs` THEN
  RW[basis_ffi_oracle_def; is_basis_ffi_name_def] THEN GVS[]);;

(* standard streams are initialized *)
let basis_ffi_def = cake_def
  `basis_ffi ext (cl:(mlstring)list) (fs:IO_fs) =
     ffi_state_REC (basis_ffi_oracle ext) (cl,fs) []`;;

(* the fall-through oracle answering no call at all: the basis FFIs and     *)
(* nothing else                                                              *)
let no_ext_def = cake_def
  `no_ext =
     \(name:ffiname) (st:(mlstring)list#IO_fs) (conf:byte list) (bytes:byte list).
       (Oracle_final FFI_failed:((mlstring)list#IO_fs)oracle_result)`;;

let basis_proj1_def = cake_def
  `basis_proj1 =
     (\(cls,fs). FEMPTY |++ (APPEND (APPEND (mk_proj1 cl_ffi_part cls)
                                            (mk_proj1 fs_ffi_part fs))
                                    (mk_proj1 runtime_ffi_part one)))`;;

let basis_proj2_def = cake_def
  `basis_proj2 =
     [mk_proj2 cl_ffi_part;
      mk_proj2 fs_ffi_part;
      mk_proj2 runtime_ffi_part]`;;

let basis_proj1_write = prove
 (`FAPPLY (basis_proj1 ffi) (implode "write") = fsFFI_encode (SND ffi)`,
  (* HOL4: PairCases_on ffi, then EVAL_TAC *)
  PAIR_CASES_ON `ffi:(mlstring)list#IO_fs` THEN
  REWRITE_TAC[basis_proj1_def; mk_proj1_def; cl_ffi_part_def; fs_ffi_part_def;
              runtime_ffi_part_def; MAP; APPEND; FUPDATE_LIST_THM; SND] THEN
  CONV_TAC (DEPTH_CONV GEN_BETA_CONV) THEN
  REWRITE_TAC[FAPPLY_FUPDATE_THM; injectivity "mlstring"] THEN
  CONV_TAC (DEPTH_CONV STRING_EQ_CONV) THEN REWRITE_TAC[]);;

(* builds the file system from a list of events *)

(* The state replayed is the whole oracle state (cls,fs): an event handled  *)
(* by ext is replayed by ext, which may change either component.            *)
let extract_fs_with_numchars_def = cake_def_wf
  `MEASURE ((LENGTH:(io_event)list->num) o SND o SND):
     (ffiname->(mlstring)list#IO_fs->byte list->byte list->
      ((mlstring)list#IO_fs)oracle_result)#((mlstring)list#IO_fs)#(io_event)list->
     (ffiname->(mlstring)list#IO_fs->byte list->byte list->
      ((mlstring)list#IO_fs)oracle_result)#((mlstring)list#IO_fs)#(io_event)list->bool`
  (* HOL4: WF_REL_TAC with measure (LENGTH o SND o SND), then simp[] *)
  (REPEAT STRIP_TAC THEN REWRITE_TAC[MEASURE; o_THM; SND; LENGTH] THEN ARITH_TAC)
  `(extract_fs_with_numchars ext (st:(mlstring)list#IO_fs) [] = SOME st) /\
   (extract_fs_with_numchars ext st (CONS (IO_event (ExtCall name) conf bytes) xs) =
      match ALOOKUP (SND (SND fs_ffi_part)) name with
        SOME ffi_fun ->
          (match ffi_fun conf (MAP FST bytes) (SND st) with
             SOME (FFIreturn bytes' fs') ->
               if bytes' = MAP SND bytes then
                 extract_fs_with_numchars ext (FST st,fs') xs
               else NONE
           | _ -> NONE)
      | NONE ->
          if is_basis_ffi_name name then
            extract_fs_with_numchars ext st xs
          else
            (match ext (ExtCall name) st conf (MAP FST bytes) with
               Oracle_return st' bytes' ->
                 if bytes' = MAP SND bytes then
                   extract_fs_with_numchars ext st' xs
                 else NONE
             | Oracle_final _ -> NONE)) /\
   (extract_fs_with_numchars ext st (CONS (IO_event (SharedMem op) conf bytes) xs) =
      match ext (SharedMem op) st conf (MAP FST bytes) with
        Oracle_return st' bytes' ->
          if bytes' = MAP SND bytes then
            extract_fs_with_numchars ext st' xs
          else NONE
      | Oracle_final _ -> NONE)`;;

let extract_fs_with_numchars_ind = cake_ind "extract_fs_with_numchars";;

let extract_fs_with_numchars_APPEND = prove
 (CASE_TERM
  `!xs ys ext (st:(mlstring)list#IO_fs).
     extract_fs_with_numchars ext st (APPEND xs ys) =
     match extract_fs_with_numchars ext st xs with
       NONE -> NONE
     | SOME st' -> extract_fs_with_numchars ext st' ys`,
  HOL4_INDUCT_ON "xs" THEN SIMP[extract_fs_with_numchars_def; APPEND] THEN
  QCASES_ON "h" THEN RENAME1 "IO_event nm" THEN QCASES_ON "nm" THEN
  SIMP[extract_fs_with_numchars_def] THEN
  REPEAT GEN_TAC THEN
  REPEAT CASE_TAC);;

let extract_fs_def = cake_def
  `extract_fs ext (st:(mlstring)list#IO_fs) events =
     OPTION_MAP (IO_fs_numchars_fupd (combin_K (IO_fs_numchars (SND st))) o SND)
       (extract_fs_with_numchars ext st events)`;;

(* The two theorems below track how the file system grows along an event    *)
(* trace.  They are stated for no_ext, the fall-through oracle that answers *)
(* nothing, so the ext branches of the extraction are impossible and drop   *)
(* out.  (HOL4: they can be generalised to admit a wider class of ext should *)
(* a caller need it; what the proofs actually require is that ext leaves the*)
(* UStream part of infds and inode_tbl alone.)                               *)
(*                                                                           *)
(* Proof (not HOL4's case bash over the five FFI functions): the property   *)
(* BASP2AUX_keeps fs fs1 (every UStream descriptor of fs1 is one of fs at an *)
(* offset not larger, and the content of a stream read to its end by its    *)
(* only descriptor grows by what was written) is reflexive, transitive,      *)
(* holds for each step of the five file-system FFI functions, and so for    *)
(* the whole extraction; HOL4's two theorems are its instances.              *)

let BASP2AUX_keeps_def = cake_def
  `BASP2AUX_keeps (fs:IO_fs) (fs1:IO_fs) <=>
     !fd nm md off.
       ALOOKUP (IO_fs_infds fs1) fd = SOME (UStream nm,md,off) ==>
       ?off'.
         ALOOKUP (IO_fs_infds fs) fd = SOME (UStream nm,md,off') /\ off' <= off /\
         (!content.
            ALOOKUP (IO_fs_inode_tbl fs) (UStream nm) = SOME content /\
            off' = LENGTH content /\
            (!fd' md' off'.
               ALOOKUP (IO_fs_infds fs) fd' = SOME (UStream nm,md',off') ==> fd = fd')
            ==>
            ?written.
              ALOOKUP (IO_fs_inode_tbl fs1) (UStream nm) = SOME (APPEND content written) /\
              off = off' + LENGTH written)`;;

let BASP2AUX_keeps_refl = prove
 (`!fs. BASP2AUX_keeps fs fs`,
  REWRITE_TAC[BASP2AUX_keeps_def] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `off:num` THEN ASM_REWRITE_TAC[LE_REFL] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `[]:char list` THEN ASM_REWRITE_TAC[APPEND_NIL; LENGTH; ADD_CLAUSES]);;

let BASP2AUX_keeps_trans = prove
 (`!fs fs1 fs2. BASP2AUX_keeps fs fs1 /\ BASP2AUX_keeps fs1 fs2 ==> BASP2AUX_keeps fs fs2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BASP2AUX_keeps_def] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "k01") (LABEL_TAC "k12")) THEN
  MAP_EVERY X_GEN_TAC [`fd:num`; `nm:mlstring`; `md:mode`; `off:num`] THEN DISCH_TAC THEN
  REMOVE_THEN "k12" (MP_TAC o SPECL [`fd:num`; `nm:mlstring`; `md:mode`; `off:num`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `off1:num` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "inner1")))) THEN
  USE_THEN "k01" (MP_TAC o SPECL [`fd:num`; `nm:mlstring`; `md:mode`; `off1:num`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `off0:num` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "inner0")))) THEN
  EXISTS_TAC `off0:num` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `content:char list` THEN STRIP_TAC THEN
  REMOVE_THEN "inner0" (MP_TAC o SPEC `content:char list`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w0:char list` STRIP_ASSUME_TAC) THEN
  REMOVE_THEN "inner1" (MP_TAC o SPEC `APPEND content (w0:char list)`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_APPEND] THEN
    MAP_EVERY X_GEN_TAC [`fd':num`; `md':mode`; `off'':num`] THEN DISCH_TAC THEN
    USE_THEN "k01" (MP_TAC o SPECL [`fd':num`; `nm:mlstring`; `md':mode`; `off'':num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w1:char list` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `APPEND (w0:char list) w1` THEN
  ASM_REWRITE_TAC[APPEND_ASSOC; LENGTH_APPEND] THEN ARITH_TAC);;

let BASP2AUX_keeps_frame = prove
 (`!fs fs1.
     (!fd nm md off.
        ALOOKUP (IO_fs_infds fs1) fd = SOME (UStream nm,md,off) ==>
        ALOOKUP (IO_fs_infds fs) fd = SOME (UStream nm,md,off)) /\
     (!nm. ALOOKUP (IO_fs_inode_tbl fs1) (UStream nm) =
           ALOOKUP (IO_fs_inode_tbl fs) (UStream nm))
     ==> BASP2AUX_keeps fs fs1`,
  REWRITE_TAC[BASP2AUX_keeps_def] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `off:num` THEN ASM_SIMP_TAC[LE_REFL] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `[]:char list` THEN ASM_REWRITE_TAC[APPEND_NIL; LENGTH; ADD_CLAUSES]);;

let BASP2AUX_keeps_read = prove
 (`fsFFI_read fd0 fs n = SOME (l,fs1) ==> BASP2AUX_keeps fs fs1`,
  RW[fsFFI_read_def] THEN RFS[option_eq_some; BAS4AUX_OPTION_GUARD_SOME] THEN
  REPEAT PAIRARG_TAC THEN RFS[] THEN RVEQ_TAC THEN
  RENAME1 "ALOOKUP (IO_fs_inode_tbl fs) ino = SOME content" THEN
  RENAME1 "LHD (IO_fs_numchars fs) = SOME strm" THEN
  RULE_ASSUM_TAC(REWRITE_RULE[BAS4AUX_OPTION_GUARD_SOME]) THEN
  REWRITE_TAC[BASP2AUX_keeps_def; fsFFI_bumpFD_def] THEN SIMP[AFUPDKEY_ALOOKUP] THEN
  MAP_EVERY X_GEN_TAC [`fd:num`; `nm:mlstring`; `md':mode`; `off':num`] THEN
  ASM_CASES_TAC `fd:num = fd0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    ASM_REWRITE_TAC[option_CASE; PAIR_MAP_THM; I_THM; option_INJ; PAIR_EQ] THEN
    STRIP_TAC THEN EXISTS_TAC `off:num` THEN
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (is_var o rhs o concl))) THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `content':char list` THEN STRIP_TAC THEN
    SUBGOAL_THEN `content':char list = content` SUBST_ALL_TAC THENL
     [ASM_MESON_TAC[option_INJ]; ALL_TAC] THEN
    EXISTS_TAC `[]:char list` THEN
    ASM_REWRITE_TAC[APPEND_NIL; LENGTH] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  QCASES_ON "ALOOKUP (IO_fs_infds fs) fd" THEN
  ASM_REWRITE_TAC[option_CASE; option_INJ; option_DISTINCT] THEN
  DISCH_THEN SUBST1_TAC THEN EXISTS_TAC `off':num` THEN REWRITE_TAC[LE_REFL] THEN
  REPEAT STRIP_TAC THEN EXISTS_TAC `[]:char list` THEN
  ASM_REWRITE_TAC[APPEND_NIL; LENGTH; ADD_CLAUSES]);;

let BASP2AUX_keeps_write = prove
 (`fsFFI_write fd0 n chars fs = SOME (nw,fs1) ==> BASP2AUX_keeps fs fs1`,
  RW[fsFFI_write_def] THEN RFS[option_eq_some; BAS4AUX_OPTION_GUARD_SOME] THEN
  REPEAT PAIRARG_TAC THEN RFS[] THEN RVEQ_TAC THEN
  RENAME1 "ALOOKUP (IO_fs_inode_tbl fs) ino = SOME content" THEN
  RENAME1 "LHD (IO_fs_numchars fs) = SOME strm" THEN
  RULE_ASSUM_TAC(REWRITE_RULE[BAS4AUX_OPTION_GUARD_SOME]) THEN
  ASM_REWRITE_TAC[BASP2AUX_keeps_def; fsFFI_fsupdate_def; pair_CASE_def] THEN
  CAKE_REWRITE_TAC[] THEN SIMP[AFUPDKEY_ALOOKUP] THEN
  MAP_EVERY X_GEN_TAC [`fd:num`; `nm:mlstring`; `md':mode`; `off':num`] THEN
  ASM_CASES_TAC `fd:num = fd0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    ASM_REWRITE_TAC[option_CASE; PAIR_MAP_THM; I_THM; K_THM; option_INJ; PAIR_EQ] THEN
    STRIP_TAC THEN EXISTS_TAC `off:num` THEN
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (is_var o rhs o concl))) THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `content':char list` THEN STRIP_TAC THEN
    SUBGOAL_THEN `content':char list = content` SUBST_ALL_TAC THENL
     [ASM_MESON_TAC[option_INJ]; ALL_TAC] THEN
    EXISTS_TAC `TAKE (MIN n strm) (chars:char list)` THEN
    ASM_REWRITE_TAC[option_INJ; TAKE_LENGTH_ID] THEN
    SUBGOAL_THEN `MIN n strm <= LENGTH (chars:char list)` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[DROP_LENGTH_TOO_LONG; LE_ADD; APPEND_NIL; LENGTH_TAKE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  QCASES_ON "ALOOKUP (IO_fs_infds fs) fd" THEN
  ASM_REWRITE_TAC[option_CASE; option_INJ; option_DISTINCT] THEN
  DISCH_THEN SUBST1_TAC THEN EXISTS_TAC `off':num` THEN REWRITE_TAC[LE_REFL] THEN
  X_GEN_TAC `content':char list` THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(UStream nm = ino)` ASSUME_TAC THENL
   [DISCH_THEN(SUBST_ALL_TAC o SYM) THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `[]:char list` THEN ASM_REWRITE_TAC[APPEND_NIL; LENGTH; ADD_CLAUSES]);;

let BASP2AUX_keeps_openFile = prove
 (`fsFFI_openFile fnm fs md0 pos = SOME (fd1,fs1) ==> BASP2AUX_keeps fs fs1`,
  RW[fsFFI_openFile_def] THEN RFS[option_eq_some; BAS4AUX_OPTION_GUARD_SOME] THEN RVEQ_TAC THEN
  MATCH_MP_TAC BASP2AUX_keeps_frame THEN SIMP[ALOOKUP_THM] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN SIMP[]);;

let BASP2AUX_keeps_openFile_truncate = prove
 (`fsFFI_openFile_truncate fnm fs md0 = SOME (fd1,fs1) ==> BASP2AUX_keeps fs fs1`,
  RW[fsFFI_openFile_truncate_def] THEN RFS[option_eq_some; BAS4AUX_OPTION_GUARD_SOME] THEN
  RVEQ_TAC THEN MATCH_MP_TAC BASP2AUX_keeps_frame THEN SIMP[ALOOKUP_THM; AFUPDKEY_ALOOKUP] THEN
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN COND_CASES_TAC THEN SIMP[];
    GEN_TAC THEN QCASES_ON "ALOOKUP (IO_fs_inode_tbl fs) (UStream nm)" THEN SIMP[]]);;

let BASP2AUX_keeps_closeFD = prove
 (`fsFFI_closeFD fd0 fs = SOME (u,fs1) ==> BASP2AUX_keeps fs fs1`,
  RW[fsFFI_closeFD_def] THEN RFS[option_eq_some; BAS4AUX_OPTION_GUARD_SOME] THEN
  REPEAT PAIRARG_TAC THEN RFS[] THEN RVEQ_TAC THEN
  MATCH_MP_TAC BASP2AUX_keeps_frame THEN SIMP[ALOOKUP_ADELKEY]);;

let BASP2AUX_keeps_ffi_open_in = prove
 (`ffi_open_in conf bytes fs = SOME (FFIreturn bytes' fs1) ==> BASP2AUX_keeps fs fs1`,
  RW[ffi_open_in_def] THEN RFS[option_eq_some; BAS4AUX_OPTION_GUARD_SOME] THEN
  REPEAT PAIRARG_TAC THEN RFS[] THEN RVEQ_TAC THEN REWRITE_TAC[BASP2AUX_keeps_refl] THEN
  ASM_MESON_TAC[BASP2AUX_keeps_openFile]);;

let BASP2AUX_keeps_ffi_open_out = prove
 (`ffi_open_out conf bytes fs = SOME (FFIreturn bytes' fs1) ==> BASP2AUX_keeps fs fs1`,
  RW[ffi_open_out_def] THEN RFS[option_eq_some; BAS4AUX_OPTION_GUARD_SOME] THEN
  REPEAT PAIRARG_TAC THEN RFS[] THEN RVEQ_TAC THEN REWRITE_TAC[BASP2AUX_keeps_refl] THEN
  ASM_MESON_TAC[BASP2AUX_keeps_openFile_truncate]);;

let BASP2AUX_keeps_ffi_read = prove
 (`ffi_read conf bytes fs = SOME (FFIreturn bytes' fs1) ==> BASP2AUX_keeps fs fs1`,
  RW[ffi_read_def] THEN RFS[option_case_eq; list_case_eq] THEN
  RFS[option_eq_some; BAS4AUX_OPTION_GUARD_SOME] THEN
  REPEAT PAIRARG_TAC THEN RFS[] THEN RVEQ_TAC THEN REWRITE_TAC[BASP2AUX_keeps_refl] THEN
  ASM_MESON_TAC[BASP2AUX_keeps_read]);;

let BASP2AUX_keeps_ffi_write = prove
 (`ffi_write conf bytes fs = SOME (FFIreturn bytes' fs1) ==> BASP2AUX_keeps fs fs1`,
  RW[ffi_write_def] THEN RFS[option_case_eq; list_case_eq] THEN
  RFS[option_eq_some; BAS4AUX_OPTION_GUARD_SOME] THEN
  REPEAT PAIRARG_TAC THEN RFS[] THEN RVEQ_TAC THEN REWRITE_TAC[BASP2AUX_keeps_refl] THEN
  ASM_MESON_TAC[BASP2AUX_keeps_write]);;

let BASP2AUX_keeps_ffi_close = prove
 (`ffi_close conf bytes fs = SOME (FFIreturn bytes' fs1) ==> BASP2AUX_keeps fs fs1`,
  RW[ffi_close_def] THEN RFS[option_eq_some; BAS4AUX_OPTION_GUARD_SOME] THEN
  REPEAT PAIRARG_TAC THEN RFS[] THEN RVEQ_TAC THEN REWRITE_TAC[BASP2AUX_keeps_refl] THEN
  ASM_MESON_TAC[BASP2AUX_keeps_closeFD]);;

let BASP2AUX_keeps_fs_ffi = prove
 (`ALOOKUP (SND (SND fs_ffi_part)) name = SOME ffi_fun /\
   ffi_fun conf bytes fs = SOME (FFIreturn bytes' fs1) ==> BASP2AUX_keeps fs fs1`,
  REWRITE_TAC[fs_ffi_part_def; SND; ALOOKUP_THM] THEN
  REPEAT COND_CASES_TAC THEN REWRITE_TAC[option_INJ; option_DISTINCT] THEN
  REWRITE_TAC[IMP_CONJ] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST (map MATCH_ACCEPT_TAC
    [BASP2AUX_keeps_ffi_open_in; BASP2AUX_keeps_ffi_open_out;
     BASP2AUX_keeps_ffi_read; BASP2AUX_keeps_ffi_write; BASP2AUX_keeps_ffi_close]));;

let BASP2AUX_no_ext = prove
 (`!name st conf bytes. no_ext name st conf bytes = Oracle_final FFI_failed`,
  REWRITE_TAC[no_ext_def]);;

let BASP2AUX_keeps_extract = prove
 (`!ls cls fs cls' fs'.
     extract_fs_with_numchars no_ext (cls,fs) ls = SOME (cls',fs') ==> BASP2AUX_keeps fs fs'`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[extract_fs_with_numchars_def; option_INJ; PAIR_EQ] THEN
    MESON_TAC[BASP2AUX_keeps_refl];
    ALL_TAC] THEN
  QCASES_ON "h" THEN RENAME1 "IO_event nm" THEN QCASES_ON "nm" THEN
  REWRITE_TAC[extract_fs_with_numchars_def; BASP2AUX_no_ext] THEN
  CAKE_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN
  TOP_CASE_TAC THEN REWRITE_TAC[option_DISTINCT] THENL
   [COND_CASES_TAC THEN REWRITE_TAC[option_DISTINCT] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  TOP_CASE_TAC THEN REWRITE_TAC[option_DISTINCT] THEN
  TOP_CASE_TAC THEN REWRITE_TAC[option_DISTINCT] THEN
  COND_CASES_TAC THEN REWRITE_TAC[option_DISTINCT] THEN DISCH_TAC THEN
  DRULE_ALL BASP2AUX_keeps_fs_ffi THEN DISCH_TAC THEN
  MATCH_MP_TAC BASP2AUX_keeps_trans THEN EXISTS_TAC `a1':IO_fs` THEN
  ASM_MESON_TAC[]);;

let extract_fs_with_numchars_keeps_iostreams = prove
 (`!ls cls fs cls' fs' off.
     extract_fs_with_numchars no_ext (cls,fs) ls = SOME (cls',fs') /\
     ALOOKUP (IO_fs_infds fs') fd = SOME (UStream nm,md,off) ==>
     ?off'.
       ALOOKUP (IO_fs_infds fs) fd = SOME (UStream nm,md,off') /\ off' <= off /\
       (!content.
          ALOOKUP (IO_fs_inode_tbl fs) (UStream nm) = SOME content /\
          off' = LENGTH content /\
          (!fd' md' off'.
             ALOOKUP (IO_fs_infds fs) fd' = SOME (UStream nm,md',off') ==> fd = fd')
          ==>
          ?written.
            ALOOKUP (IO_fs_inode_tbl fs') (UStream nm) = SOME (APPEND content written) /\
            off = off' + LENGTH written)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP BASP2AUX_keeps_extract) THEN
  REWRITE_TAC[BASP2AUX_keeps_def] THEN
  DISCH_THEN(MATCH_MP_TAC o SPECL [`fd:num`; `nm:mlstring`; `md:mode`; `off:num`]) THEN
  ASM_REWRITE_TAC[]);;

(* HOL4 proves it by an induction of its own; here it is a corollary of the *)
(* first conjunct of extract_fs_with_numchars_keeps_iostreams               *)
let extract_fs_with_numchars_closes_iostreams = prove
 (`!ls cls fs cls' fs' fd nm off.
     extract_fs_with_numchars no_ext (cls,fs) ls = SOME (cls',fs') /\
     (!fd off. ~(ALOOKUP (IO_fs_infds fs) fd = SOME (UStream nm,md,off)))
     ==> ~(ALOOKUP (IO_fs_infds fs') fd = SOME (UStream nm,md,off))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`ls:(io_event)list`; `cls:(mlstring)list`; `fs:IO_fs`;
                `cls':(mlstring)list`; `fs':IO_fs`; `off:num`]
               extract_fs_with_numchars_keeps_iostreams) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* HOL4: the commented-out extract_stdo, extract_writes, extract_stdout and  *)
(* fs_ffi_NONE_irrel are not ported                                          *)
(* ------------------------------------------------------------------------- *)

(* RTC_call_FFI_rel_IMP_basis_events shows that extracting output from two  *)
(* ffi_states will use the same function if the two states are related by  *)
(* a series of FFI_calls.  If this is the case for your oracle (and projs), *)
(* then this proof should be relatively similar.  Note that to make the     *)
(* subsequent proofs similar one should show an equivalence between         *)
(* extract_output and proj1.                                                 *)
(* Proof: HOL4's steps, with the one-call case (one event replayed from the *)
(* state before the call gives the state after it) as the helper           *)
(* BASP2AUX_oracle_extract                                                   *)
let BASP2AUX_oracle_extract = prove
 (`basis_ffi_oracle ext n (st:(mlstring)list#IO_fs) conf bytes = Oracle_return st' bytes' /\
   LENGTH bytes' = LENGTH bytes ==>
   extract_fs_with_numchars ext st [IO_event n conf (ZIP bytes bytes')] = SOME st'`,
  STRIP_TAC THEN QCASES_ON "n" THENL
   [ALL_TAC;
    QPAT_X_ASSUM "basis_ffi_oracle _ _ _ _ _ = _"
      (MP_TAC o REWRITE_RULE[basis_ffi_oracle_SharedMem]) THEN
    FS[extract_fs_with_numchars_def; MAP_ZIP]] THEN
  ASM_CASES_TAC `is_basis_ffi_name a` THENL
   [ALL_TAC;
    RFS[extract_fs_with_numchars_def; basis_ffi_oracle_ext; MAP_ZIP] THEN
    SUBGOAL_THEN `ALOOKUP (SND (SND fs_ffi_part)) a = NONE` SUBST1_TAC THENL
     [POP_ASSUM MP_TAC THEN
      REWRITE_TAC[is_basis_ffi_name_def; fs_ffi_part_def; SND; ALOOKUP_THM; IN_INSERT;
                  NOT_IN_EMPTY] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    RFS[]] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[is_basis_ffi_name_def; IN_INSERT; NOT_IN_EMPTY]) THEN
  FIRST_X_ASSUM(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  PAIR_CASES_ON `st:(mlstring)list#IO_fs` THEN
  RULE_ASSUM_TAC(CONV_RULE(REWRITE_CONV[basis_ffi_oracle_def] THENC DEPTH_CONV GEN_BETA_CONV THENC
    REWRITE_CONV[injectivity "ffiname"; injectivity "mlstring"] THENC
    DEPTH_CONV STRING_EQ_CONV THENC REWRITE_CONV[])) THEN
  REWRITE_TAC[extract_fs_with_numchars_def; fs_ffi_part_def; SND; FST; ALOOKUP_THM;
              injectivity "mlstring"; is_basis_ffi_name_def; IN_INSERT] THEN
  CONV_TAC(DEPTH_CONV STRING_EQ_CONV) THEN REWRITE_TAC[] THEN
  RFS[MAP_ZIP] THEN GVS(all_case_eqs()) THEN
  GVS([ffi_get_arg_count_def; ffi_get_arg_length_def; ffi_get_arg_def] @ all_case_eqs()));;

let RTC_call_FFI_rel_IMP_basis_events = prove
 (`!st0 ext (st:((mlstring)list#IO_fs)ffi_state) st'.
     RTC call_FFI_rel st st' ==> ffi_state_oracle st = basis_ffi_oracle ext ==>
     (extract_fs_with_numchars ext st0 (ffi_state_io_events st) =
        SOME (ffi_state_ffi_state st) ==>
      extract_fs_with_numchars ext st0 (ffi_state_io_events st') =
        SOME (ffi_state_ffi_state st'))`,
  (* HOL4: ntac 2 strip_tac \\ HO_MATCH_MP_TAC RTC_INDUCT (RTC_INDUCT_R) *)
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC RTC_INDUCT_R THEN
  CONJ_TAC THENL [REWRITE_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:((mlstring)list#IO_fs)ffi_state`;
                       `y:((mlstring)list#IO_fs)ffi_state`;
                       `z:((mlstring)list#IO_fs)ffi_state`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ih")) THEN
  REPEAT DISCH_TAC THEN
  REMOVE_THEN "ih" (MATCH_MP_TAC o REWRITE_RULE[IMP_IMP]) THEN
  CONJ_TAC THENL [ASM_MESON_TAC[call_FFI_rel_consts]; ALL_TAC] THEN
  POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN
  REWRITE_TAC[call_FFI_rel_def; call_FFI_def] THEN STRIP_TAC THEN
  POP_ASSUM MP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[injectivity "ffi_result"] THENL
   [ALL_TAC; DISCH_THEN(SUBST1_TAC o CONJUNCT1 o GSYM) THEN REWRITE_TAC[]] THEN
  TOP_CASE_TAC THEN REWRITE_TAC[distinctness "ffi_result"] THEN
  COND_CASES_TAC THEN REWRITE_TAC[distinctness "ffi_result"; injectivity "ffi_result"] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN REPEAT DISCH_TAC THEN
  SIMP[extract_fs_with_numchars_APPEND] THEN
  MATCH_MP_TAC BASP2AUX_oracle_extract THEN ASM_MESON_TAC[]);;

(* the first condition for the previous theorem holds for the init_state ffi *)
let extract_fs_basis_ffi = prove
 (`extract_fs_with_numchars ext (ffi_state_ffi_state (basis_ffi ext cls fs))
     (ffi_state_io_events (basis_ffi ext cls fs)) =
   SOME (ffi_state_ffi_state (basis_ffi ext cls fs))`,
  RW[extract_fs_with_numchars_def; basis_ffi_def]);;

let append_hprop = prove
 (`(A:(A->bool)->bool) s1 /\ (B:(A->bool)->bool) s2 ==>
   DISJOINT s1 s2 ==> (A STAR B) (s1 UNION s2)`,
  RW[STAR_def] THEN MAP_EVERY EXISTS_TAC [`s1:A->bool`; `s2:A->bool`] THEN
  ASM_REWRITE_TAC[] THEN SPLIT_TAC);;

(* HOL4: val iobuff_loc_num, the location number of TextIOProg's iobuff_loc *)
let iobuff_loc_num = rand (rhs (concl (ml_prog_fetch "iobuff_loc_def")));;

(* HOL4: Theorem IOFS_precond = Q.prove(..) |> UNDISCH_ALL; the location is *)
(* iobuff_loc_num, as in HOL4                                                *)
let IOFS_precond = UNDISCH_ALL (prove
 (vsubst [iobuff_loc_num, `iobuff_n:num`]
  `wfFS fs ==> LENGTH (v:byte list) >= 2052 ==>
   IOFS fs
     ({cf_FFI_part (fsFFI_encode fs) (mk_ffi_next fs_ffi_part)
                   (MAP FST (SND (SND fs_ffi_part))) events} UNION
      {cf_Mem iobuff_n (W8array v)})`,
  REPEAT DISCH_TAC THEN REWRITE_TAC[IOFS_def; cond_STAR] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] append_hprop) THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[cf_IOx_def; fs_ffi_part_def; cf_IO_def; SEP_EXISTS_THM; cond_STAR;
                set_sep_one_def] THEN
    EXISTS_TAC `events:(io_event)list` THEN SIMP[MAP; MEM];
    REWRITE_TAC[IOFS_iobuff_def; SEP_EXISTS_THM; cond_STAR; cf_W8ARRAY_def; cf_cell_def;
                set_sep_one_def] THEN
    EXISTS_TAC `v:byte list` THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC iobuff_loc_num THEN REWRITE_TAC[ml_prog_fetch "iobuff_loc_def"];
    REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_SING; NOT_IN_EMPTY] THEN
    MESON_TAC[distinctness "heap_part"]]));;

let STDIO_precond = UNDISCH_ALL (prove
 (vsubst [iobuff_loc_num, `iobuff_n:num`]
  `wfFS fs ==> STD_streams fs ==> LENGTH (v:byte list) >= 2052 ==>
   STDIO fs
     ({cf_FFI_part (fsFFI_encode fs) (mk_ffi_next fs_ffi_part)
                   (MAP FST (SND (SND fs_ffi_part))) events} UNION
      {cf_Mem iobuff_n (W8array v)})`,
  REPEAT DISCH_TAC THEN REWRITE_TAC[STDIO_def; cond_STAR; SEP_EXISTS_THM] THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `IO_fs_numchars fs` THEN
  REWRITE_TAC[with_same_numchars] THEN
  MP_TAC (DISCH_ALL IOFS_precond) THEN ASM_REWRITE_TAC[]));;

let RUNTIME_precond = prove
 (`RUNTIME {cf_FFI_part (runtimeFFI_encode one) (mk_ffi_next runtime_ffi_part)
                        (MAP FST (SND (SND runtime_ffi_part))) events}`,
  REWRITE_TAC[RUNTIME_def; runtime_ffi_part_def; cf_IOx_def; cf_IO_def; SEP_EXISTS_THM;
              cond_STAR; set_sep_one_def] THEN
  EXISTS_TAC `events:(io_event)list` THEN SIMP[MAP; MEM]);;

(* call_main_thm_basis uses call_main_thm2 to get semantics_dec_list, and   *)
(* then uses the previous two theorems to prove the outcome of              *)
(* extract_output.  If RTC_call_FFI_rel_IMP_basis_events uses proj1, after  *)
(* showing that post-condition which gives effects your programs output is *)
(* an FFI_part                                                               *)
(* and assuming that parts_ok is satisfied, an assumption about proj1 and   *)
(* the ffi_state should be derived which should fit the function on some    *)
(* st.ffi_state which returns extract_output on st.io_events                *)

(* HOL4: fun mk_main_call s, val fname, val main_call (cfMain has its own   *)
(* copy in HOL4; the specifications below use them)                          *)
let mk_main_call s =
  vsubst [s, `s:mlstring`]
    `Dlet unknown_loc (Pcon NONE []) (App Opapp [Var (Short s); Con NONE []])`;;

let fname = mk_var("fname", `:mlstring`);;

let main_call = mk_main_call fname;;

let whole_prog_spec_def = cake_def
  `whole_prog_spec fv cl fs sprop post <=>
     ?fs'.
       cfApp_app (basis_proj1,basis_proj2) fv [Conv NONE []]
         (COMMANDLINE cl STAR STDIO fs STAR
          (match sprop with NONE -> set_sep_cond T | SOME p -> p))
         (POSTv uv. set_sep_cond (UNIT_TYPE one uv) STAR STDIO fs') /\
       post (IO_fs_numchars_fupd (combin_K (IO_fs_numchars fs)) fs')`;;

let whole_prog_ffidiv_spec_def = cake_def
  `whole_prog_ffidiv_spec fv cl fs post <=>
     ?fs' n' c' b'.
       cfApp_app (basis_proj1,basis_proj2) fv [Conv NONE []]
         (COMMANDLINE cl STAR STDIO fs STAR RUNTIME)
         (POSTf n. \c b. STDIO fs' STAR RUNTIME STAR
                         set_sep_cond (n = n' /\ c = c' /\ b = b')) /\
       post n' c' b' (IO_fs_numchars_fupd (combin_K (IO_fs_numchars fs)) fs')`;;

let whole_prog_spec2_def = cake_def
  `whole_prog_spec2 fv cl fs sprop post <=>
     cfApp_app (basis_proj1,basis_proj2) fv [Conv NONE []]
       (COMMANDLINE cl STAR STDIO fs STAR
        (match sprop with NONE -> set_sep_cond T | SOME p -> p))
       (POSTv uv. set_sep_cond (UNIT_TYPE one uv) STAR
                  (SEP_EXISTS fs'.
                     STDIO fs' STAR
                     set_sep_cond
                       (post (IO_fs_numchars_fupd (combin_K (IO_fs_numchars fs)) fs'))))`;;

(* Helpers for the whole-program theorems: the left part of a star is a     *)
(* subheap; a heap of STDIO fs contains the file-system FFI part of fs with  *)
(* some numchars (BASP2AUX_STDIO_fs_part)                                     *)
let BASP2AUX_STAR_SUBSET = prove
 (`!(P:(A->bool)->bool) Q h. (P STAR Q) h ==> ?h1. h1 SUBSET h /\ P h1`,
  REWRITE_TAC[STAR_def; SPLIT_def] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `u:A->bool` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[SUBSET_UNION]);;

let BASP2AUX_STDIO_fs_part = prove
 (`!fs' (h:heap). STDIO fs' h ==>
     ?ll u ns ts. cf_FFI_part (fsFFI_encode (IO_fs_numchars_fupd (combin_K ll) fs')) u ns ts IN h /\
                  MEM (implode "write") ns`,
  REPEAT GEN_TAC THEN REWRITE_TAC[STDIO_def] THEN
  DISCH_THEN(X_CHOOSE_THEN `h1:heap` STRIP_ASSUME_TAC o MATCH_MP BASP2AUX_STAR_SUBSET) THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `ll:(num)llist` o REWRITE_RULE[SEP_EXISTS_THM]) THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[IOFS_def]) THEN
  DISCH_THEN(X_CHOOSE_THEN `h2:heap` STRIP_ASSUME_TAC o MATCH_MP BASP2AUX_STAR_SUBSET) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `h3:heap` STRIP_ASSUME_TAC o MATCH_MP BASP2AUX_STAR_SUBSET) THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[cf_IOx_def; fs_ffi_part_def; cf_IO_def; SEP_EXISTS_THM;
                                      cond_STAR; set_sep_one_def]) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(h3:heap) SUBSET h` MP_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `h2:heap` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `h1:heap` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (is_var o lhs o concl)) THEN
  REWRITE_TAC[SING_SUBSET] THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`ll:(num)llist`;
    `mk_ffi_next (fsFFI_encode,fsFFI_decode,
       [implode "open_in",ffi_open_in; implode "open_out",ffi_open_out;
        implode "read",ffi_read; implode "write",ffi_write; implode "close",ffi_close])`;
    `MAP FST [implode "open_in",ffi_open_in; implode "open_out",ffi_open_out;
              implode "read",ffi_read; implode "write",ffi_write; implode "close",ffi_close]`;
    `events:(io_event)list`] THEN
  ASM_REWRITE_TAC[MAP; FST; MEM]);;

(* the file-system FFI part of a heap of st2heap carries the file system of *)
(* the state (through basis_proj1 at the name write, basis_proj1_write)      *)
let BASP2AUX_st2heap_fs_part = prove
 (`!(st:((mlstring)list#IO_fs)state) fs1 u ns ts.
     cf_FFI_part (fsFFI_encode fs1) u ns ts IN st2heap (basis_proj1,basis_proj2) st /\
     MEM (implode "write") ns ==>
     SND (ffi_state_ffi_state (state_ffi st)) = fs1`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[st2heap_def; IN_UNION; cf_FFI_part_NOT_IN_store2heap; ffi2heap_def] THEN
  COND_CASES_TAC THEN
  REWRITE_TAC[IN_INSERT; IN_SING; IN_ELIM_THM; distinctness "heap_part";
              injectivity "heap_part"] THEN
  STRIP_TAC THEN RVEQ_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `implode "write"`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[FLOOKUP_DEF] THEN COND_CASES_TAC THEN REWRITE_TAC[option_INJ; option_DISTINCT] THEN
  REWRITE_TAC[basis_proj1_write; fsFFI_encode_11]);;

(* Proof: HOL4's steps (call_main_thm2 by drule, FFI_part_hprop of the     *)
(* postcondition, RTC_call_FFI_rel_IMP_basis_events for the extraction); the *)
(* last part (the file system of the final state is the one of the          *)
(* postcondition) through BASP2AUX_STDIO_fs_part and                         *)
(* BASP2AUX_st2heap_fs_part instead of HOL4's unfolding of the heaps          *)
let whole_prog_spec2_semantics_prog = prove
 (CASE_TERM
  `!fname fv.
     Decls env1 (state_eval_state_fupd (combin_K es) (ml_init_state (basis_ffi ext cl fs)))
       prog env2 st2 ==>
     ml_lookup_var fname env2 = SOME fv ==>
     whole_prog_spec2 fv cl fs sprop Q ==>
     (?h1 h2. SPLIT (st2heap (basis_proj1,basis_proj2) st2) (h1,h2) /\
              (COMMANDLINE cl STAR STDIO fs STAR
               (match sprop with NONE -> set_sep_cond T | SOME q -> q)) h1)
     ==>
     ?io_events fs'.
       semantics_dec_list
         (state_eval_state_fupd (combin_K es) (ml_init_state (basis_ffi ext cl fs))) env1
         (SNOC (Dlet unknown_loc (Pcon NONE []) (App Opapp [Var (Short fname); Con NONE []]))
               prog)
         (Terminate Success io_events) /\
       extract_fs ext (cl,fs) io_events = SOME fs' /\ Q fs'`,
  RW[whole_prog_spec2_def] THEN
  DRULE (GEN_ALL call_main_thm2) THEN
  REPEAT (DISCH_THEN DRULE) THEN
  DISCH_THEN(QSPECL_THEN ["h1"; "h2"] MP_TAC) THEN ANTS_TAC THENL
   [RW[STDIO_def] THEN
    MATCH_MP_TAC FFI_part_hprop_SEP_EXISTS THEN GEN_TAC THEN
    MATCH_MP_TAC FFI_part_hprop_STAR THEN DISJ1_TAC THEN
    MATCH_MP_TAC FFI_part_hprop_STAR THEN DISJ1_TAC THEN
    MATCH_MP_TAC FFI_part_hprop_SEP_EXISTS THEN
    MESON_TAC[IOFS_FFI_part_hprop];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC `ffi_state_io_events (state_ffi (st3:((mlstring)list#IO_fs)state))` THEN
  EXISTS_TAC `IO_fs_numchars_fupd (combin_K (IO_fs_numchars fs))
                (SND (ffi_state_ffi_state (state_ffi (st3:((mlstring)list#IO_fs)state))))` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[extract_fs_def] THEN
    MP_TAC (ISPECL [`(cl,fs):(mlstring)list#IO_fs`;
                    `ext:ffiname->(mlstring)list#IO_fs->byte list->byte list->
                         ((mlstring)list#IO_fs)oracle_result`;
                    `state_ffi (state_eval_state_fupd (combin_K es)
                       (ml_init_state (basis_ffi ext cl fs))):((mlstring)list#IO_fs)ffi_state`;
                    `state_ffi (st3:((mlstring)list#IO_fs)state)`]
             RTC_call_FFI_rel_IMP_basis_events) THEN
    ASM_REWRITE_TAC[] THEN
    SIMP[ml_init_state_def; basis_ffi_def; extract_fs_with_numchars_def] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[OPTION_MAP_DEF; o_THM];
    ALL_TAC] THEN
  QPAT_X_ASSUM "(SEP_EXISTS fs'. _) h3" (MP_TAC o REWRITE_RULE[SEP_EXISTS_THM; cond_STAR]) THEN
  DISCH_THEN(X_CHOOSE_THEN `fs1:IO_fs` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP BASP2AUX_STDIO_fs_part) THEN STRIP_TAC THEN
  SUBGOAL_THEN `SND (ffi_state_ffi_state (state_ffi (st3:((mlstring)list#IO_fs)state))) =
                IO_fs_numchars_fupd (combin_K ll) fs1` SUBST1_TAC THENL
   [MATCH_MP_TAC BASP2AUX_st2heap_fs_part THEN
    MAP_EVERY EXISTS_TAC [`u:ffi_next`; `ns:(mlstring)list`; `ts:(io_event)list`] THEN
    ASM_REWRITE_TAC[] THEN
    QPAT_X_ASSUM "SPLIT3 _ _" MP_TAC THEN REWRITE_TAC[SPLIT3_def] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SIMP[]);;

let whole_prog_spec_semantics_prog = prove
 (CASE_TERM
  `!fname fv.
     Decls env1 (state_eval_state_fupd (combin_K es) (ml_init_state (basis_ffi ext cl fs)))
       prog env2 st2 ==>
     ml_lookup_var fname env2 = SOME fv ==>
     whole_prog_spec fv cl fs sprop Q ==>
     (?h1 h2. SPLIT (st2heap (basis_proj1,basis_proj2) st2) (h1,h2) /\
              (COMMANDLINE cl STAR STDIO fs STAR
               (match sprop with NONE -> set_sep_cond T | SOME q -> q)) h1)
     ==>
     ?io_events fs'.
       semantics_dec_list
         (state_eval_state_fupd (combin_K es) (ml_init_state (basis_ffi ext cl fs))) env1
         (SNOC (Dlet unknown_loc (Pcon NONE []) (App Opapp [Var (Short fname); Con NONE []]))
               prog)
         (Terminate Success io_events) /\
       extract_fs ext (cl,fs) io_events = SOME fs' /\ Q fs'`,
  RW[] THEN
  (* HOL4: whole_prog_spec2_semantics_prog with AND_IMP_INTRO (here IMP_IMP) *)
  MATCH_MP_TAC (GEN_ALL (REWRITE_RULE[IMP_IMP] whole_prog_spec2_semantics_prog)) THEN
  ASM_EXISTS_TAC THEN
  SIMP[] THEN
  QEXISTS_TAC "sprop" THEN RW[] THENL
   [RFS[whole_prog_spec_def; whole_prog_spec2_def] THEN
    DRULE app_weaken THEN
    DISCH_THEN MATCH_MP_TAC THEN
    xsimpl THEN RW[] THEN
    QEXISTS_TAC "fs'" THEN xsimpl;
    ASM_MESON_TAC[]]);;

(* Proof: as whole_prog_spec2_semantics_prog, with call_main_thm2_ffidiv  *)
let whole_prog_spec_semantics_prog_ffidiv = prove
 (`!fname fv.
     Decls env1 (state_eval_state_fupd (combin_K es) (ml_init_state (basis_ffi ext cl fs)))
       prog env2 st2 ==>
     ml_lookup_var fname env2 = SOME fv ==>
     whole_prog_ffidiv_spec fv cl fs Q ==>
     (?h1 h2. SPLIT (st2heap (basis_proj1,basis_proj2) st2) (h1,h2) /\
              (COMMANDLINE cl STAR STDIO fs STAR RUNTIME) h1)
     ==>
     ?io_events fs' n c b.
       semantics_dec_list
         (state_eval_state_fupd (combin_K es) (ml_init_state (basis_ffi ext cl fs))) env1
         (SNOC (Dlet unknown_loc (Pcon NONE []) (App Opapp [Var (Short fname); Con NONE []]))
               prog)
         (Terminate (FFI_outcome (Final_event (ExtCall n) c b FFI_diverged)) io_events) /\
       extract_fs ext (cl,fs) io_events = SOME fs' /\ Q n c b fs'`,
  RW[whole_prog_ffidiv_spec_def] THEN
  DRULE (GEN_ALL call_main_thm2_ffidiv) THEN
  REPEAT (DISCH_THEN DRULE) THEN
  (* HOL4 gives the variables left by its drules with qspecl_then: here in   *)
  (* the kit's order (P h1 proj1 proj2 h2 Q; HOL4: proj2 proj1 h2 h1 Q P)    *)
  DISCH_THEN (QSPECL_THEN ["COMMANDLINE cl STAR STDIO fs STAR RUNTIME"; "h1";
    "basis_proj1"; "basis_proj2"; "h2";
    "\\n c b. STDIO fs' STAR RUNTIME STAR set_sep_cond (n = n' /\\ c = c' /\\ b = b')"]
    (MP_TAC o BETA_RULE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `n:mlstring = n' /\ c:byte list = c' /\ b:byte list = b'` STRIP_ASSUME_TAC THENL
   [QPAT_X_ASSUM "(_ STAR set_sep_cond _) h3" MP_TAC THEN REWRITE_TAC[cond_STAR] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_var (lhs (concl th)) &&
           mem (fst (dest_var (lhs (concl th)))) ["n"; "c"; "b"]))) THEN
  MAP_EVERY EXISTS_TAC
   [`ffi_state_io_events (state_ffi (st3:((mlstring)list#IO_fs)state))`;
    `IO_fs_numchars_fupd (combin_K (IO_fs_numchars fs))
       (SND (ffi_state_ffi_state (state_ffi (st3:((mlstring)list#IO_fs)state))))`;
    `n':mlstring`; `c':byte list`; `b':byte list`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[extract_fs_def] THEN
    MP_TAC (ISPECL [`(cl,fs):(mlstring)list#IO_fs`;
                    `ext:ffiname->(mlstring)list#IO_fs->byte list->byte list->
                         ((mlstring)list#IO_fs)oracle_result`;
                    `state_ffi (state_eval_state_fupd (combin_K es)
                       (ml_init_state (basis_ffi ext cl fs))):((mlstring)list#IO_fs)ffi_state`;
                    `state_ffi (st3:((mlstring)list#IO_fs)state)`]
             RTC_call_FFI_rel_IMP_basis_events) THEN
    ASM_REWRITE_TAC[] THEN
    SIMP[ml_init_state_def; basis_ffi_def; extract_fs_with_numchars_def] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[OPTION_MAP_DEF; o_THM];
    ALL_TAC] THEN
  QPAT_X_ASSUM "(_ STAR set_sep_cond _) h3"
    (X_CHOOSE_THEN `h3a:heap` STRIP_ASSUME_TAC o MATCH_MP BASP2AUX_STAR_SUBSET) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `h3b:heap` STRIP_ASSUME_TAC o MATCH_MP BASP2AUX_STAR_SUBSET) THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP BASP2AUX_STDIO_fs_part) THEN STRIP_TAC THEN
  SUBGOAL_THEN `SND (ffi_state_ffi_state (state_ffi (st3:((mlstring)list#IO_fs)state))) =
                IO_fs_numchars_fupd (combin_K ll) fs'` SUBST1_TAC THENL
   [MATCH_MP_TAC BASP2AUX_st2heap_fs_part THEN
    MAP_EVERY EXISTS_TAC [`u:ffi_next`; `ns:(mlstring)list`; `ts:(io_event)list`] THEN
    ASM_REWRITE_TAC[] THEN
    QPAT_X_ASSUM "SPLIT3 _ _" MP_TAC THEN REWRITE_TAC[SPLIT3_def] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  FS[]);;

let basis_ffi_length_thms = end_itlist CONJ
  [ffi_write_length; ffi_read_length; ffi_open_in_length; ffi_open_out_length;
   ffi_close_length; ffi_get_arg_count_length; ffi_get_arg_length_length;
   ffi_get_arg_length; ffi_exit_length];;

let basis_ffi_part_defs = end_itlist CONJ
  [fs_ffi_part_def; cl_ffi_part_def; runtime_ffi_part_def];;

(* The projection basis_proj1 at each FFI name and after an update of a     *)
(* part (helpers for oracle_parts and the parts_ok theorems)                 *)

let BASP2AUX_FLOOKUP_basis_proj1 = prove
 (`!cls fs k.
     FLOOKUP (basis_proj1 (cls,fs)) k =
     if MEM k [implode "get_arg_count"; implode "get_arg_length"; implode "get_arg"]
     then SOME (clFFI_encode cls)
     else if MEM k [implode "open_in"; implode "open_out"; implode "read";
                    implode "write"; implode "close"]
     then SOME (fsFFI_encode fs)
     else if k = implode "exit" then SOME (runtimeFFI_encode one)
     else NONE`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[basis_proj1_def; mk_proj1_def; cl_ffi_part_def; fs_ffi_part_def;
              runtime_ffi_part_def; MAP; APPEND; FST] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  REWRITE_TAC[flookup_fupdate_list; REVERSE; APPEND; ALOOKUP_THM; FLOOKUP_EMPTY; MEM] THEN
  RW[injectivity "char"]);;

let BASP2AUX_FAPPLY_basis_proj1 = prove
 (`!cls fs k.
     (MEM k [implode "get_arg_count"; implode "get_arg_length"; implode "get_arg"] ==>
      FAPPLY (basis_proj1 (cls,fs)) k = clFFI_encode cls) /\
     (MEM k [implode "open_in"; implode "open_out"; implode "read";
             implode "write"; implode "close"] ==>
      FAPPLY (basis_proj1 (cls,fs)) k = fsFFI_encode fs) /\
     (k = implode "exit" ==> FAPPLY (basis_proj1 (cls,fs)) k = runtimeFFI_encode one)`,
  REPEAT GEN_TAC THEN MP_TAC(SPEC_ALL BASP2AUX_FLOOKUP_basis_proj1) THEN
  REWRITE_TAC[FLOOKUP_DEF] THEN RW[injectivity "char"] THEN
  POP_ASSUM MP_TAC THEN RW[injectivity "char"]);;

let BASP2AUX_basis_proj1_cl = prove
 (`!cls fs cls'.
     basis_proj1 (cls,fs) |++
       [implode "get_arg_count",clFFI_encode cls'; implode "get_arg_length",clFFI_encode cls';
        implode "get_arg",clFFI_encode cls'] =
     basis_proj1 (cls',fs)`,
  REWRITE_TAC[fmap_eq_flookup; flookup_fupdate_list; BASP2AUX_FLOOKUP_basis_proj1;
              REVERSE; APPEND; ALOOKUP_THM] THEN
  (* RW leaves goals with ~T assumed (two conditionals on one condition) *)
  RW[injectivity "char"] THEN FS[]);;

let BASP2AUX_basis_proj1_fs = prove
 (`!cls fs fs'.
     basis_proj1 (cls,fs) |++
       [implode "open_in",fsFFI_encode fs'; implode "open_out",fsFFI_encode fs';
        implode "read",fsFFI_encode fs'; implode "write",fsFFI_encode fs';
        implode "close",fsFFI_encode fs'] =
     basis_proj1 (cls,fs')`,
  REWRITE_TAC[fmap_eq_flookup; flookup_fupdate_list; BASP2AUX_FLOOKUP_basis_proj1;
              REVERSE; APPEND; ALOOKUP_THM] THEN
  RW[injectivity "char"] THEN FS[]);;

(* This is used to show one of the parts of parts_ok for the state after a  *)
(* spec.  Proof: as HOL4's (unfold the parts, a case per FFI name), with    *)
(* the projection computed by BASP2AUX_FAPPLY_basis_proj1 and updated by     *)
(* BASP2AUX_basis_proj1_cl and _fs                                           *)
let oracle_parts = prove
 (`!st:((mlstring)list#IO_fs)state.
     ffi_state_oracle (state_ffi st) = basis_ffi_oracle ext /\
     MEM (ns,u) basis_proj2 /\ MEM m ns /\
     u m conf bytes (FAPPLY (basis_proj1 x) m) = SOME (FFIreturn new_bytes w) ==>
     ?y. ffi_state_oracle (state_ffi st) (ExtCall m) x conf bytes = Oracle_return y new_bytes /\
         basis_proj1 x |++ MAP (\n. (n,w)) ns = basis_proj1 y`,
  GEN_TAC THEN PAIR_CASES_ON `x:(mlstring)list#IO_fs` THEN
  REWRITE_TAC[basis_proj2_def; mk_proj2_def; cl_ffi_part_def; fs_ffi_part_def;
              runtime_ffi_part_def; MEM; PAIR_EQ; MAP; FST] THEN
  STRIP_TAC THEN REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  ASM_REWRITE_TAC[] THEN
  QPAT_X_ASSUM "MEM _ _" (REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC o REWRITE_RULE[MEM]) THEN
  RULE_ASSUM_TAC(SIMP_RULE[BASP2AUX_FAPPLY_basis_proj1; MEM]) THEN
  RFS[mk_ffi_next_def; injectivity "char"; option_eq_some; runtimeFFI_decode_encode;
      ffi_exit_def] THEN
  QCASES_ON "x" THEN GVS[] THEN SIMP[basis_ffi_oracle_def; injectivity "char"] THEN
  REWRITE_TAC[BASP2AUX_basis_proj1_cl; BASP2AUX_basis_proj1_fs]);;

(* HOL4: TODO: move to fsFFI? *)
let fs_ffi_no_ffi_div = prove
 (`(ffi_open_in conf bytes fs = SOME FFIdiverge ==> F) /\
   (ffi_open_out conf bytes fs = SOME FFIdiverge ==> F) /\
   (ffi_read conf bytes fs = SOME FFIdiverge ==> F) /\
   (ffi_close conf bytes fs = SOME FFIdiverge ==> F) /\
   (ffi_write conf bytes fs = SOME FFIdiverge ==> F)`,
  REPEAT CONJ_TAC THEN
  RW[ffi_open_in_def; ffi_open_out_def; ffi_read_def; ffi_close_def; ffi_write_def] THEN
  RFS[option_case_eq; list_case_eq] THEN
  RFS[option_eq_some; BAS4AUX_OPTION_GUARD_SOME] THEN
  REPEAT PAIRARG_TAC THEN RFS[]);;

(* HOL4: TODO: move to clFFI? *)
let cl_ffi_no_ffi_div = prove
 (`(ffi_get_arg_count conf bytes cls = SOME FFIdiverge ==> F) /\
   (ffi_get_arg_length conf bytes cls = SOME FFIdiverge ==> F) /\
   (ffi_get_arg conf bytes cls = SOME FFIdiverge ==> F)`,
  RW[ffi_get_arg_count_def; ffi_get_arg_length_def; ffi_get_arg_def]);;

let oracle_parts_div = prove
 (`!st:((mlstring)list#IO_fs)state.
     ffi_state_oracle (state_ffi st) = basis_ffi_oracle ext /\
     MEM (ns,u) basis_proj2 /\ MEM m ns /\
     u m conf bytes (FAPPLY (basis_proj1 x) m) = SOME FFIdiverge ==>
     ffi_state_oracle (state_ffi st) (ExtCall m) x conf bytes = Oracle_final FFI_diverged`,
  GEN_TAC THEN PAIR_CASES_ON `x:(mlstring)list#IO_fs` THEN
  REWRITE_TAC[basis_proj2_def; mk_proj2_def; cl_ffi_part_def; fs_ffi_part_def;
              runtime_ffi_part_def; MEM; PAIR_EQ; MAP; FST] THEN
  STRIP_TAC THEN REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  ASM_REWRITE_TAC[] THEN
  QPAT_X_ASSUM "MEM _ _" (REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC o REWRITE_RULE[MEM]) THEN
  RULE_ASSUM_TAC(SIMP_RULE[BASP2AUX_FAPPLY_basis_proj1; MEM]) THEN
  RFS[mk_ffi_next_def; injectivity "char"; option_eq_some; runtimeFFI_decode_encode;
      ffi_exit_def] THEN
  TRY (QCASES_ON "x" THEN GVS[] THEN
       ASM_MESON_TAC[cl_ffi_no_ffi_div; fs_ffi_no_ffi_div] THEN NO_TAC) THEN
  (* the exit case *)
  SIMP[basis_ffi_oracle_def; injectivity "char"; ffi_exit_def]);;

let BASP2AUX_mk_ffi_next_SOME = prove
 (`!(encode:A->E) (decode:S->(B)option) (ls:(K#(C->D->B->((A)cf_ffi_result)option))list)
    name conf bytes s new_bytes w.
     mk_ffi_next (encode,decode,ls) name conf bytes s = SOME (FFIreturn new_bytes w) <=>
     ?f s0 s1. ALOOKUP ls name = SOME f /\ decode s = SOME s0 /\
               f conf bytes s0 = SOME (FFIreturn new_bytes s1) /\ w = encode s1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[mk_ffi_next_def; option_eq_some] THEN
  REWRITE_TAC[case_eq "cf_ffi_result"] THEN
  REWRITE_TAC[option_INJ; injectivity "cf_ffi_result"; distinctness "cf_ffi_result"] THEN
  MESON_TAC[]);;

let BASP2AUX_parts_length = prove
 (`!ns u m conf bytes s new_bytes w.
     MEM (ns,u) basis_proj2 /\ MEM m ns /\
     u m conf bytes s = SOME (FFIreturn new_bytes w) ==>
     LENGTH new_bytes = LENGTH bytes`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[basis_proj2_def; mk_proj2_def; cl_ffi_part_def; fs_ffi_part_def;
              runtime_ffi_part_def; MEM; PAIR_EQ; MAP; FST] THEN
  STRIP_TAC THEN REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  QPAT_X_ASSUM "MEM _ _" (REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC o REWRITE_RULE[MEM]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[BASP2AUX_mk_ffi_next_SOME]) THEN
  RFS[ALOOKUP_THM; injectivity "char"] THEN RVEQ_TAC THEN
  IMP_RES_TAC basis_ffi_length_thms THEN ASM_REWRITE_TAC[]);;

let BASP2AUX_parts_ok_basis_ffi = prove
 (`!st:((mlstring)list#IO_fs)state ext cls fs.
     state_ffi st = basis_ffi ext cls fs ==>
     parts_ok (state_ffi st) (basis_proj1,basis_proj2)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[parts_ok_def] THEN
  REPEAT CONJ_TAC THENL
   [SIMP[basis_proj2_def; mk_proj2_def; cl_ffi_part_def; fs_ffi_part_def;
         runtime_ffi_part_def; FLAT; ALL_DISTINCT; injectivity "char"];
    ASM_REWRITE_TAC[basis_ffi_def] THEN SIMP[ALL];
    REWRITE_TAC[basis_proj2_def; mk_proj2_def; cl_ffi_part_def; fs_ffi_part_def;
                runtime_ffi_part_def; MEM; PAIR_EQ; MAP; FST] THEN REPEAT GEN_TAC THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN (CONJUNCTS_THEN SUBST1_TAC)) THEN
    ASM_REWRITE_TAC[] THEN SIMP[basis_ffi_def] THENL
     [EXISTS_TAC `clFFI_encode cls`; EXISTS_TAC `fsFFI_encode fs`;
      EXISTS_TAC `runtimeFFI_encode one`] THEN
    REWRITE_TAC[MEM] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[BASP2AUX_FLOOKUP_basis_proj1; MEM] THEN SIMP[injectivity "char"];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC oracle_parts_div THEN
    ASM_REWRITE_TAC[] THEN SIMP[basis_ffi_def];
    REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [ASM_MESON_TAC[BASP2AUX_parts_length];
      MATCH_MP_TAC oracle_parts THEN ASM_REWRITE_TAC[] THEN SIMP[basis_ffi_def]]]);;

(* HOL4: val _ = translation_extends "TextIOProg"; val st_f, the state      *)
(* constant of TextIOProg's program state; val st = st_f (basis_ffi ext cls *)
(* fs); val _ = reset_translation ().  Here st_f and st are local to the    *)
(* theorem (HOL4's script-level vals; no OCaml binding st at the top level). *)
let parts_ok_basis_st =
  let () = translation_extends "TextIOProg" in
  let st_f = fst (strip_comb (ml_prog_get_state (get_ml_prog_state ()))) in
  let st = mk_icomb (st_f, `basis_ffi ext cls fs`) in
  let () = reset_translation () in
  let ffi_eq = ML_PROG_EVAL_CONV (mk_icomb (`state_ffi:((mlstring)list#IO_fs)state->
                                              ((mlstring)list#IO_fs)ffi_state`, st)) in
  MATCH_MP (ISPECL [st; `ext:ffiname->(mlstring)list#IO_fs->byte list->byte list->
                             ((mlstring)list#IO_fs)oracle_result`;
                    `cls:(mlstring)list`; `fs:IO_fs`] BASP2AUX_parts_ok_basis_ffi) ffi_eq;;

(* HOL4: TODO: move somewhere else? *)
let SPLIT_exists = prove
 (`(A STAR B) (s:A->bool) /\ s SUBSET C ==> ?h1 h2. SPLIT C (h1,h2) /\ (A STAR B) h1`,
  STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`s:A->bool`; `C DIFF s:A->bool`] THEN
  ASM_REWRITE_TAC[] THEN SPLIT_TAC);;

let same_eval_state = prove
 (`state_eval_state_fupd (combin_K (state_eval_state s)) (s:(FFI)state) = s`,
  RW[state_component_equality]);;

(* the refs_def theorems (NAME_refs = [], made by the translator for values *)
(* that allocate no references) of the references of TextIOProg's program   *)
(* state, sorted by name: HOL4's find "refs_def" over basis_ffi's ancestry   *)
(* (the translations up to TextIOProg), made independent of what else the   *)
(* session holds                                                             *)
let BASP2AUX_basis_refs_defs () =
  let () = translation_extends "TextIOProg" in
  let st_f = fst (strip_comb (ml_prog_get_state (get_ml_prog_state ()))) in
  let () = reset_translation () in
  let refs = rhs (concl (ML_PROG_EVAL_CONV
    (mk_icomb (`state_refs:((mlstring)list#IO_fs)state->(v store_v)list`,
               mk_icomb (st_f, `ffi:((mlstring)list#IO_fs)ffi_state`))))) in
  let is_refs_name s =
    let n = String.length s in n > 5 && String.sub s (n - 5) 5 = "_refs" in
  let names = sort (<) (setify (filter is_refs_name
                (map (fst o dest_const) (find_terms is_const refs)))) in
  mapfilter (fun n -> tr_fetch (n ^ "_def")) names;;

let iobuff_loc_eq = prove
 (`iobuff_loc = Loc T 1`,
  (* HOL4: simp [iobuff_loc_def] \\ simp (find "refs_def" ...) *)
  REWRITE_TAC[ml_prog_fetch "iobuff_loc_def"] THEN
  REWRITE_TAC(BASP2AUX_basis_refs_defs ()) THEN
  REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV);;

let is_refs_basis_def = cake_def
  `is_refs_basis (refs:(v store_v)list) <=>
     ?bs1 bs2 rest.
       refs = CONS (W8array bs1) (CONS (W8array bs2) rest) /\
       2052 <= LENGTH bs2`;;

let SPLIT_eq_SUBSET = prove
 (`(?h_i:A->bool. h_i SUBSET s /\ P h_i) ==>
   ?h_i h_k. SPLIT s (h_i,h_k) /\ P h_i`,
  STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`h_i:A->bool`; `s DIFF h_i:A->bool`] THEN
  ASM_REWRITE_TAC[] THEN SPLIT_TAC);;

(* the location number of iobuff_loc is 1 *)
let BASP2AUX_iobuff_loc_num = prove
 (mk_eq(iobuff_loc_num, `1`),
  MP_TAC iobuff_loc_eq THEN REWRITE_TAC[ml_prog_fetch "iobuff_loc_def"; injectivity "v"]);;

(* Proof: the heap part of the command line, of the file system (its FFI    *)
(* part and iobuff, the second reference) and of the other references; the *)
(* inclusion in st2heap (parts_ok as in parts_ok_basis_st, from             *)
(* BASP2AUX_parts_ok_basis_ffi) and the heap predicate from                 *)
(* COMMANDLINE_precond, STDIO_precond and append_hprop, instead of HOL4's   *)
(* unfolding of every heap predicate                                        *)
let IMP_STDIO_general = prove
 (`state_ffi res_st = basis_ffi ext cl fs /\ wfcl cl /\ wfFS fs /\ STD_streams fs /\
   is_refs_basis (state_refs res_st) /\
   (?other. p other /\ other SUBSET store2heap_aux 2 (TL (TL (state_refs res_st))))
   ==>
   ?h_i h_k.
     SPLIT (st2heap (basis_proj1,basis_proj2) (res_st:((mlstring)list#IO_fs)state))
       (h_i,h_k) /\
     (COMMANDLINE cl STAR STDIO fs STAR p) h_i`,
  REWRITE_TAC[is_refs_basis_def] THEN STRIP_TAC THEN
  QPAT_X_ASSUM "other SUBSET _" MP_TAC THEN ASM_REWRITE_TAC[TL] THEN DISCH_TAC THEN
  MATCH_MP_TAC SPLIT_eq_SUBSET THEN
  EXISTS_TAC `({cf_FFI_part (clFFI_encode cl) (mk_ffi_next cl_ffi_part)
                            (MAP FST (SND (SND cl_ffi_part))) []} UNION
               ({cf_FFI_part (fsFFI_encode fs) (mk_ffi_next fs_ffi_part)
                             (MAP FST (SND (SND fs_ffi_part))) []} UNION
                {cf_Mem 1 (W8array bs2)})) UNION other` THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `parts_ok (state_ffi (res_st:((mlstring)list#IO_fs)state))
                           (basis_proj1,basis_proj2)` ASSUME_TAC THENL
     [MATCH_MP_TAC BASP2AUX_parts_ok_basis_ffi THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[st2heap_def; ffi2heap_def] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[store2heap_def; store2heap_aux_def] THEN
    REWRITE_TAC[UNION_SUBSET; SING_SUBSET; IN_UNION; IN_INSERT; IN_ELIM_THM] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `store2heap_aux 2 rest` THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET; IN_INSERT; IN_UNION] THEN MESON_TAC[]] THEN
    CONJ_TAC THEN REPEAT DISJ2_TAC THENL
     [MAP_EVERY EXISTS_TAC [`clFFI_encode cl`; `mk_ffi_next cl_ffi_part`;
                            `MAP FST (SND (SND cl_ffi_part))`; `[]:(io_event)list`];
      MAP_EVERY EXISTS_TAC [`fsFFI_encode fs`; `mk_ffi_next fs_ffi_part`;
                            `MAP FST (SND (SND fs_ffi_part))`; `[]:(io_event)list`]] THEN
    REWRITE_TAC[] THEN
    SIMP[basis_proj2_def; mk_proj2_def; cl_ffi_part_def; fs_ffi_part_def;
         runtime_ffi_part_def; basis_ffi_def; BASP2AUX_FLOOKUP_basis_proj1;
         injectivity "char"] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN SIMP[injectivity "char"];
    ALL_TAC] THEN
  MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] append_hprop) THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] append_hprop) THEN REPEAT CONJ_TAC THENL
     [MP_TAC (INST [`[]:(io_event)list`,`events:(io_event)list`]
                (DISCH_ALL COMMANDLINE_precond)) THEN
      ASM_REWRITE_TAC[cl_ffi_part_def; MAP; FST; SND];
      MP_TAC (REWRITE_RULE[BASP2AUX_iobuff_loc_num]
                (INST [`[]:(io_event)list`,`events:(io_event)list`;
                       `bs2:byte list`,`v:byte list`] (DISCH_ALL STDIO_precond))) THEN
      ASM_REWRITE_TAC[GE];
      REWRITE_TAC[IN_DISJOINT; IN_UNION; IN_SING] THEN
      SIMP[cl_ffi_part_def; fs_ffi_part_def; injectivity "char"]];
    ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_DISJOINT; IN_UNION; IN_SING] THEN STRIP_TAC THEN
    ASM_MESON_TAC[SUBSET; FFI_part_NOT_IN_store2heap_aux; store2heap_aux_IN_bound;
                  ARITH_RULE `~(1 >= 2)`]]);;

let IMP_STDIO = prove
 (`state_ffi res_st = basis_ffi ext cl fs /\ wfcl cl /\ wfFS fs /\ STD_streams fs /\
   is_refs_basis (state_refs res_st)
   ==>
   ?h_i h_k.
     SPLIT (st2heap (basis_proj1,basis_proj2) (res_st:((mlstring)list#IO_fs)state))
       (h_i,h_k) /\
     (COMMANDLINE cl STAR STDIO fs STAR set_sep_cond T) h_i`,
  STRIP_TAC THEN MATCH_MP_TAC IMP_STDIO_general THEN
  ASM_REWRITE_TAC[set_sep_cond_def] THEN
  EXISTS_TAC `{}:heap` THEN REWRITE_TAC[EMPTY_SUBSET]);;

(* Proof: as IMP_STDIO_general, with the runtime's FFI part for RUNTIME     *)
(* (RUNTIME_precond) instead of the other references                         *)
let IMP_STDIO_RUNTIME = prove
 (`state_ffi res_st = basis_ffi ext cl fs /\ wfcl cl /\ wfFS fs /\ STD_streams fs /\
   is_refs_basis (state_refs res_st)
   ==>
   ?h_i h_k.
     SPLIT (st2heap (basis_proj1,basis_proj2) (res_st:((mlstring)list#IO_fs)state))
       (h_i,h_k) /\
     (COMMANDLINE cl STAR STDIO fs STAR RUNTIME) h_i`,
  REWRITE_TAC[is_refs_basis_def] THEN STRIP_TAC THEN
  MATCH_MP_TAC SPLIT_eq_SUBSET THEN
  EXISTS_TAC `({cf_FFI_part (clFFI_encode cl) (mk_ffi_next cl_ffi_part)
                            (MAP FST (SND (SND cl_ffi_part))) []} UNION
               ({cf_FFI_part (fsFFI_encode fs) (mk_ffi_next fs_ffi_part)
                             (MAP FST (SND (SND fs_ffi_part))) []} UNION
                {cf_Mem 1 (W8array bs2)})) UNION
              {cf_FFI_part (runtimeFFI_encode one) (mk_ffi_next runtime_ffi_part)
                           (MAP FST (SND (SND runtime_ffi_part))) []}` THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `parts_ok (state_ffi (res_st:((mlstring)list#IO_fs)state))
                           (basis_proj1,basis_proj2)` ASSUME_TAC THENL
     [MATCH_MP_TAC BASP2AUX_parts_ok_basis_ffi THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[st2heap_def; ffi2heap_def] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[store2heap_def; store2heap_aux_def] THEN
    REWRITE_TAC[UNION_SUBSET; SING_SUBSET; IN_UNION; IN_INSERT; IN_ELIM_THM] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN REPEAT DISJ2_TAC THENL
     [MAP_EVERY EXISTS_TAC [`clFFI_encode cl`; `mk_ffi_next cl_ffi_part`;
                            `MAP FST (SND (SND cl_ffi_part))`; `[]:(io_event)list`];
      MAP_EVERY EXISTS_TAC [`fsFFI_encode fs`; `mk_ffi_next fs_ffi_part`;
                            `MAP FST (SND (SND fs_ffi_part))`; `[]:(io_event)list`];
      MAP_EVERY EXISTS_TAC [`runtimeFFI_encode one`; `mk_ffi_next runtime_ffi_part`;
                            `MAP FST (SND (SND runtime_ffi_part))`; `[]:(io_event)list`]] THEN
    REWRITE_TAC[] THEN
    SIMP[basis_proj2_def; mk_proj2_def; cl_ffi_part_def; fs_ffi_part_def;
         runtime_ffi_part_def; basis_ffi_def; BASP2AUX_FLOOKUP_basis_proj1;
         injectivity "char"] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN SIMP[injectivity "char"];
    ALL_TAC] THEN
  MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] append_hprop) THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] append_hprop) THEN REPEAT CONJ_TAC THENL
     [MP_TAC (INST [`[]:(io_event)list`,`events:(io_event)list`]
                (DISCH_ALL COMMANDLINE_precond)) THEN
      ASM_REWRITE_TAC[cl_ffi_part_def; MAP; FST; SND];
      MP_TAC (REWRITE_RULE[BASP2AUX_iobuff_loc_num]
                (INST [`[]:(io_event)list`,`events:(io_event)list`;
                       `bs2:byte list`,`v:byte list`] (DISCH_ALL STDIO_precond))) THEN
      ASM_REWRITE_TAC[GE];
      REWRITE_TAC[IN_DISJOINT; IN_UNION; IN_SING] THEN
      SIMP[cl_ffi_part_def; fs_ffi_part_def; injectivity "char"]];
    REWRITE_TAC[INST [`[]:(io_event)list`,`events:(io_event)list`] RUNTIME_precond];
    REWRITE_TAC[IN_DISJOINT; IN_UNION; IN_SING] THEN
    SIMP[cl_ffi_part_def; fs_ffi_part_def; runtime_ffi_part_def; injectivity "char"]]);;

let whole_prog_spec_IMP' = prove
 (`whole_prog_spec main_v cl fs NONE post /\
   Decls ml_init_env
     (state_eval_state_fupd (combin_K es) (ml_init_state (basis_ffi ext cl fs)))
     decs res_env res_st
   ==>
   !main_name.
     let all_decs = SNOC (Dlet unknown_loc (Pcon NONE [])
                      (App Opapp [Var (Short main_name); Con NONE []])) decs in
     nsLookup (sem_env_v res_env) (Short main_name) = SOME main_v
     ==>
     state_ffi res_st = basis_ffi ext cl fs
     ==>
     is_refs_basis (state_refs res_st)
     ==>
     wfcl cl /\ wfFS fs /\ STD_streams fs ==>
     ?io_events result.
       semantics_dec_list
         (state_eval_state_fupd (combin_K es) (ml_init_state (basis_ffi ext cl fs)))
         ml_init_env
         all_decs
         (Terminate Success io_events) /\
       extract_fs ext (cl,fs) io_events = SOME result /\
       post result`,
  (* HOL4: irule whole_prog_spec_semantics_prog, the antecedents from the   *)
  (* assumptions (irule_at) and IMP_STDIO; here the theorem is instantiated *)
  SIMP[] THEN REPEAT STRIP_TAC THEN
  MP_TAC (SPECL [`main_name:mlstring`; `main_v:v`]
    (INST [`ml_init_env`,`env1:v sem_env`;
           `decs:(dec)list`,`prog:(dec)list`; `res_env:v sem_env`,`env2:v sem_env`;
           `res_st:((mlstring)list#IO_fs)state`,`st2:((mlstring)list#IO_fs)state`;
           `NONE:(hprop)option`,`sprop:(hprop)option`; `post:IO_fs->bool`,`Q:IO_fs->bool`]
       whole_prog_spec_semantics_prog)) THEN
  ASM_REWRITE_TAC[ml_lookup_var_def] THEN CAKE_REWRITE_TAC[] THEN
  ANTS_TAC THENL [MATCH_MP_TAC IMP_STDIO THEN ASM_MESON_TAC[]; REWRITE_TAC[]]);;

let whole_prog_spec_IMP = prove
 (`whole_prog_spec main_v cl fs NONE post /\
   Decls ml_init_env (ml_init_state (basis_ffi ext cl fs)) decs res_env res_st
   ==>
   !main_name.
     let all_decs = SNOC (Dlet unknown_loc (Pcon NONE [])
                      (App Opapp [Var (Short main_name); Con NONE []])) decs in
     nsLookup (sem_env_v res_env) (Short main_name) = SOME main_v
     ==>
     state_ffi res_st = basis_ffi ext cl fs
     ==>
     is_refs_basis (state_refs res_st)
     ==>
     wfcl cl /\ wfFS fs /\ STD_streams fs ==>
     ?io_events result.
       semantics_dec_list
         (ml_init_state (basis_ffi ext cl fs)) ml_init_env
         all_decs
         (Terminate Success io_events) /\
       extract_fs ext (cl,fs) io_events = SOME result /\
       post result`,
  (* HOL4: init_state = init_state with eval_state := its eval_state, then   *)
  (* as whole_prog_spec_IMP'; here same_eval_state removes the update        *)
  SIMP[] THEN REPEAT STRIP_TAC THEN
  MP_TAC (SPECL [`main_name:mlstring`; `main_v:v`]
    (INST [`ml_init_env`,`env1:v sem_env`;
           `state_eval_state (ml_init_state (basis_ffi ext cl fs):((mlstring)list#IO_fs)state)`,
             `es:(eval_state)option`;
           `decs:(dec)list`,`prog:(dec)list`; `res_env:v sem_env`,`env2:v sem_env`;
           `res_st:((mlstring)list#IO_fs)state`,`st2:((mlstring)list#IO_fs)state`;
           `NONE:(hprop)option`,`sprop:(hprop)option`; `post:IO_fs->bool`,`Q:IO_fs->bool`]
       whole_prog_spec_semantics_prog)) THEN
  REWRITE_TAC[same_eval_state] THEN ASM_REWRITE_TAC[ml_lookup_var_def] THEN
  CAKE_REWRITE_TAC[] THEN
  ANTS_TAC THENL [MATCH_MP_TAC IMP_STDIO THEN ASM_MESON_TAC[]; REWRITE_TAC[]]);;

let whole_prog_spec_SOME_IMP = prove
 (`whole_prog_spec main_v cl fs (SOME p) post /\
   Decls ml_init_env (ml_init_state (basis_ffi ext cl fs)) decs res_env res_st
   ==>
   !main_name.
     let all_decs = SNOC (Dlet unknown_loc (Pcon NONE [])
                      (App Opapp [Var (Short main_name); Con NONE []])) decs in
     nsLookup (sem_env_v res_env) (Short main_name) = SOME main_v
     ==>
     state_ffi res_st = basis_ffi ext cl fs
     ==>
     is_refs_basis (state_refs res_st)
     ==>
     wfcl cl /\ wfFS fs /\ STD_streams fs /\
     (?other. p other /\ other SUBSET store2heap_aux 2 (TL (TL (state_refs res_st)))) ==>
     ?io_events result.
       semantics_dec_list
         (ml_init_state (basis_ffi ext cl fs)) ml_init_env
         all_decs
         (Terminate Success io_events) /\
       extract_fs ext (cl,fs) io_events = SOME result /\
       post result`,
  (* as whole_prog_spec_IMP, with IMP_STDIO_general for the frame p *)
  SIMP[] THEN REPEAT STRIP_TAC THEN
  MP_TAC (SPECL [`main_name:mlstring`; `main_v:v`]
    (INST [`ml_init_env`,`env1:v sem_env`;
           `state_eval_state (ml_init_state (basis_ffi ext cl fs):((mlstring)list#IO_fs)state)`,
             `es:(eval_state)option`;
           `decs:(dec)list`,`prog:(dec)list`; `res_env:v sem_env`,`env2:v sem_env`;
           `res_st:((mlstring)list#IO_fs)state`,`st2:((mlstring)list#IO_fs)state`;
           `SOME (p:hprop)`,`sprop:(hprop)option`; `post:IO_fs->bool`,`Q:IO_fs->bool`]
       whole_prog_spec_semantics_prog)) THEN
  REWRITE_TAC[same_eval_state] THEN ASM_REWRITE_TAC[ml_lookup_var_def] THEN
  CAKE_REWRITE_TAC[] THEN
  ANTS_TAC THENL [MATCH_MP_TAC IMP_STDIO_general THEN ASM_MESON_TAC[]; REWRITE_TAC[]]);;

let whole_prog_spec2_IMP = prove
 (`whole_prog_spec2 main_v cl fs NONE post /\
   Decls ml_init_env (ml_init_state (basis_ffi ext cl fs)) decs res_env res_st
   ==>
   !main_name.
     let all_decs = SNOC (Dlet unknown_loc (Pcon NONE [])
                      (App Opapp [Var (Short main_name); Con NONE []])) decs in
     nsLookup (sem_env_v res_env) (Short main_name) = SOME main_v
     ==>
     state_ffi res_st = basis_ffi ext cl fs
     ==>
     is_refs_basis (state_refs res_st)
     ==>
     wfcl cl /\ wfFS fs /\ STD_streams fs ==>
     ?io_events result.
       semantics_dec_list
         (ml_init_state (basis_ffi ext cl fs)) ml_init_env
         all_decs
         (Terminate Success io_events) /\
       extract_fs ext (cl,fs) io_events = SOME result /\
       post result`,
  (* HOL4: init_state = init_state with eval_state := its eval_state, then   *)
  (* irule whole_prog_spec2_semantics_prog and IMP_STDIO; here the theorem   *)
  (* is instantiated and same_eval_state removes the update                  *)
  SIMP[] THEN REPEAT STRIP_TAC THEN
  MP_TAC (SPECL [`main_name:mlstring`; `main_v:v`]
    (INST [`ml_init_env`,`env1:v sem_env`;
           `state_eval_state (ml_init_state (basis_ffi ext cl fs):((mlstring)list#IO_fs)state)`,
             `es:(eval_state)option`;
           `decs:(dec)list`,`prog:(dec)list`; `res_env:v sem_env`,`env2:v sem_env`;
           `res_st:((mlstring)list#IO_fs)state`,`st2:((mlstring)list#IO_fs)state`;
           `NONE:(hprop)option`,`sprop:(hprop)option`; `post:IO_fs->bool`,`Q:IO_fs->bool`]
       whole_prog_spec2_semantics_prog)) THEN
  REWRITE_TAC[same_eval_state] THEN ASM_REWRITE_TAC[ml_lookup_var_def] THEN
  CAKE_REWRITE_TAC[] THEN
  ANTS_TAC THENL [MATCH_MP_TAC IMP_STDIO THEN ASM_MESON_TAC[]; REWRITE_TAC[]]);;

let whole_prog_spec_ffidiv_IMP = prove
 (`whole_prog_ffidiv_spec main_v cl fs Q /\
   Decls ml_init_env (ml_init_state (basis_ffi ext cl fs)) decs res_env res_st
   ==>
   !main_name.
     let all_decs = SNOC (Dlet unknown_loc (Pcon NONE [])
                      (App Opapp [Var (Short main_name); Con NONE []])) decs in
     nsLookup (sem_env_v res_env) (Short main_name) = SOME main_v
     ==>
     state_ffi res_st = basis_ffi ext cl fs
     ==>
     is_refs_basis (state_refs res_st)
     ==>
     wfcl cl /\ wfFS fs /\ STD_streams fs ==>
     ?io_events fs' n c b.
       semantics_dec_list
         (ml_init_state (basis_ffi ext cl fs)) ml_init_env
         all_decs
         (Terminate (FFI_outcome (Final_event (ExtCall n) c b FFI_diverged)) io_events) /\
       extract_fs ext (cl,fs) io_events = SOME fs' /\ Q n c b fs'`,
  (* as whole_prog_spec2_IMP, with IMP_STDIO_RUNTIME *)
  SIMP[] THEN REPEAT STRIP_TAC THEN
  MP_TAC (SPECL [`main_name:mlstring`; `main_v:v`]
    (INST [`ml_init_env`,`env1:v sem_env`;
           `state_eval_state (ml_init_state (basis_ffi ext cl fs):((mlstring)list#IO_fs)state)`,
             `es:(eval_state)option`;
           `decs:(dec)list`,`prog:(dec)list`; `res_env:v sem_env`,`env2:v sem_env`;
           `res_st:((mlstring)list#IO_fs)state`,`st2:((mlstring)list#IO_fs)state`]
       whole_prog_spec_semantics_prog_ffidiv)) THEN
  REWRITE_TAC[same_eval_state] THEN ASM_REWRITE_TAC[ml_lookup_var_def] THEN
  ANTS_TAC THENL [MATCH_MP_TAC IMP_STDIO_RUNTIME THEN ASM_MESON_TAC[]; REWRITE_TAC[]]);;

(* HOL4: val ref_eq_nil_pat (local here) and the conjunction of the        *)
(* NAME_refs = [] theorems (HOL4 find "refs_def"): BASP2AUX_basis_refs_defs *)
let basis_refs_eqs =
  let ref_eq_nil_pat = `(x:(v store_v)list) = []` in
  end_itlist CONJ
    (filter (can (term_match [] ref_eq_nil_pat) o concl) (BASP2AUX_basis_refs_defs ()));;
