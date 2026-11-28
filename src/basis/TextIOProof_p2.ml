(* ========================================================================= *)
(* TextIOProof_p2: port of HOL4 basis/TextIOProofScript.sml (CakeML v3479),  *)
(* part 2 of 6 (HOL4 lines 1777-3048): print_err and                        *)
(* EvalM_print_err; the specifications read, read_into, raw_input, openIn,  *)
(* openStdIn, closeIn, refillBuffer_with_read, input1 and peekChar, with     *)
(* take_fromI, explode_fromI and the TAKE/DROP lemmas they use.              *)
(*                                                                           *)
(* Plain layer, as in TextIOProof_p1.ml (notation and names); the CF         *)
(* theorems are proved with the CF tactics, with HOL4's statements and      *)
(* HOL4's steps.                                                           *)
(* Helpers that are not HOL4 theorems have the                              *)
(* prefix BAS6PAUX_.  Proofs that do not follow HOL4's steps:               *)
(* take_drop_append (rich_list's take_drop_partition is not ported:         *)
(* TAKE_SUM), TAKE_DROP_EQ_CONS_IMP (the resolvent is moved to the goal     *)
(* before the simplification).                                               *)
(* ========================================================================= *)

needs "basis/TextIOProof_p1.ml";;
needs "characteristic/cfTacticsLib.ml";;
needs "characteristic/cfLetAutoLib.ml";;
needs "basis/Word8ArrayProof.ml";;
needs "basis/MarshallingProg_part2.ml";;
needs "basis/mlbasicsProg_part2.ml";;
needs "translator/monadic/cfMonad.ml";;

type_invention_error := true;;

(* the CF tactics read the program state of TextIOProg (HOL4: the theory's  *)
(* translation_extends); restored for each part                             *)
translation_extends "TextIOProg";;

(* HOL4: print_err s = (\fs. (M_success (), add_stderr fs s)) *)
let TextIOProof_print_err_def = cake_def
  `TextIOProof_print_err s =
     (\fs. (M_success one:(1,B)exc, TextIOProof_add_stdo 2 "stderr" fs s))`;;

(* EvalM_print_err (HOL4 lines 1782-1796) *)
let EvalM_print_err = prove
 (`ml_Eval env exp (STRING_TYPE x) /\
   nsLookup (sem_env_v env) (Long (implode "TextIO") (Short (implode "print_err"))) =
     SOME TextIO_print_err_v ==>
   EvalM F env st
     (App Opapp [Var (Long (implode "TextIO") (Short (implode "print_err"))); exp])
     (MONAD UNIT_TYPE (exc_ty:B->v->bool) (TextIOProof_print_err x))
     (MONAD_IO, (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)))`,
  (* ho_match_mp_tac EvalM_from_app \\ rw [print_err_def] \\ fs [MONAD_IO_def] \\ xpull \\  *)
  (* fs [SEP_CLAUSES] \\ xapp_spec print_err_spec \\ fs[]                                     *)
  (* (HOL4's ho_match_mp_tac is HOL Light's MATCH_MP_TAC, which matches higher order)        *)
  MATCH_MP_TAC EvalM_from_app THEN RW[ARITH_LIN_ss; TextIOProof_print_err_def] THEN
  RFS[ARITH_LIN_ss; MONAD_IO_def] THEN xpull THEN RFS[ARITH_LIN_ss; SEP_CLAUSES] THEN
  xapp_spec print_err_spec THEN RFS[ARITH_LIN_ss]);;

(* read_spec (HOL4 lines 1798-1908) *)
(* HOL4 arithmetic's MIN_LE (not in HOL Light or hol4/basic.ml) *)
let CFT3AUX_MIN_LE = prove
 (`!n m p. (MIN m n <= p <=> m <= p \/ n <= p) /\ (p <= MIN m n <=> p <= m /\ p <= n)`,
  REWRITE_TAC[MIN] THEN ARITH_TAC);;

(* the FFI let of read_spec / read_into_spec (HOL4's three copies of the same steps):    *)
(* qpat_abbrev_tac `Q = $POSTv _` >> simp [fs_ffi_part_def, IOx_def, IO_def] >> xpull >> *)
(* qunabbrev_tac `Q` (the precondition only is unfolded) >> xffi >> xsimpl >>             *)
(* fs[IOFS_def,IOx_def,fs_ffi_part_def, mk_ffi_next_def,IO_def] >>                        *)
(* qmatch_goalsub_abbrev_tac `FFI_part st f ns` >> CONV_TAC(RESORT_EXISTS_CONV List.rev) >> *)
(* map_every qexists_tac[`events`,`ns`,`f`,`st`] >> xsimpl >> qexists_tac`n2w8 fd`        *)
let CFT3AUX_READ_FFI_TAC : tactic =
  CONV_TAC (RATOR_CONV (RAND_CONV (CAKE_SIMP_CONV [ARITH_LIN_ss; fs_ffi_part_def; cf_IOx_def; cf_IO_def]))) THEN
  xpull THEN xffi THEN xsimpl THEN
  RFS[ARITH_LIN_ss; IOFS_def; cf_IOx_def; fs_ffi_part_def; mk_ffi_next_def; cf_IO_def] THEN
  BAS6SAUX_MATCH_GOALSUB_ABBREV_TAC "cf_FFI_part st f ns" THEN
  CONV_TAC (BAS6SAUX_RESORT_EXISTS_CONV rev) THEN
  MAP_EVERY QEXISTS_TAC ["events"; "ns"; "f"; "st"] THEN xsimpl THEN
  QEXISTS_TAC "n2w8 fd";;

let read_spec = prove
 (`!fs fd fdv n nv.
     wfFS fs ==> TextIOProof_FD fd fdv ==> ml_NUM n nv ==>
     n < 256 EXP 2 ==> MAX n 2048 <= LENGTH rest ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       TextIO_read_v [fdv; nv]
       (cf_W8ARRAY iobuff_loc (CONS h1 (CONS h2 (CONS h3 (CONS h4 rest)))) STAR
        cf_IOx fs_ffi_part fs)
       (POSTve
         (\nrv. SEP_EXISTS (nr:num).
            set_sep_cond (ml_NUM nr nrv) STAR
            SEP_EXISTS content pos.
              set_sep_cond (fsFFI_get_file_content fs fd = SOME (content,pos) /\
                            get_mode fs fd = SOME ReadMode /\
                            nr <= MIN n (LENGTH content - pos) /\
                            (nr = 0 <=> fsFFIProps_eof fd fs = SOME T \/ n = 0)) STAR
              cf_IOx fs_ffi_part (fsFFI_bumpFD fd fs nr) STAR
              cf_W8ARRAY iobuff_loc
                (APPEND (CONS (word 0) (CONS (word (nr DIV 256)) (CONS (word nr) (CONS h4
                           (MAP (word o ORD) (TAKE nr (DROP pos content)))))))
                        (DROP nr rest)))
         (\e. set_sep_cond (InvalidFD_exn e) STAR
              set_sep_cond (fsFFI_get_file_content fs fd = NONE \/
                            ~(get_mode fs fd = SOME ReadMode)) STAR
              IOFS fs))`,
  (* rpt strip_tac >> xcf_with_def TextIO_read_v_def >> fs[IOFS_def,IOFS_iobuff_def] >>  *)
  (* xlet_auto >- xsimpl >> simp[insert_atI_def,n2w2_def] >>                             *)
  REPEAT STRIP_TAC THEN xcf_with_def (ml_prog_fetch "TextIO_read_v_def") THEN
  RFS[ARITH_LIN_ss; IOFS_def; IOFS_iobuff_def] THEN
  xlet_auto THENL [xsimpl; ALL_TAC] THEN SIMP[ARITH_LIN_ss; insert_atI_def; n2w2_def] THEN
  (* cases_on`get_file_content fs fd` >- (...): HOL4's name x of the SOME case          *)
  NAMED_CASES_ON "fsFFI_get_file_content fs fd" [""; "x"] THENL
   [(* xlet`POSTv v. W8ARRAY iobuff_loc (1w::n2w n::h3::h4::rest) STAR IOx fs_ffi_part fs` *)
    xlet "POSTv v. cf_W8ARRAY iobuff_loc (CONS (word 1) (CONS (word n) (CONS h3 (CONS h4 rest)))) STAR cf_IOx fs_ffi_part fs" THENL
     [CFT3AUX_READ_FFI_TAC THEN
      (* fs[Abbr`f`,Abbr`st`,Abbr`ns`,mk_ffi_next_def, ffi_read_def, ..] >> rfs[] >>     *)
      (* `n < 2 EXP 16` by fs[] >> imp_res_tac w22n_n2w2 >> fs[n2w2_def] >> xsimpl >>        *)
      (* TRY (pairarg_tac >> fs[] >> TRY(Cases_on`md`) >> fs[] >> xsimpl) >>                *)
      (* qpat_abbrev_tac `new_events = events ++ _` >> qexists_tac `new_events` >> xsimpl  *)
      (* (HOL4's char_BIJ is CHR_ORD and ORD_CHR; its rfs is the kit's FS; its pairarg_tac   *)
      (* on the triple (ino,md,off) is the kit's PAIRARG_TAC twice)                          *)
      BAS6SAUX_UNABBREV_TAC ["f"; "st"; "ns"] THEN
      RFS[ARITH_LIN_ss; mk_ffi_next_def; ffi_read_def; w82n_n2w8; LENGTH_n2w8; MEM_MAP; ORD_BOUND;
          ORD_eq_0; wfFS_LDROP; dimword_8; MAP_MAP_o; o_DEF; CHR_ORD; ORD_CHR; implode_explode;
          LENGTH_explode; HD_LUPDATE; LUPDATE_def; option_eq_some; fsFFI_validFD_def;
          fsFFI_read_def; fsFFI_get_file_content_def; n2w_w2n; w2n_n2w; TextIOProof_FD_def;
          STRING_TYPE_def] THEN FS[ARITH_LIN_ss] THEN
      QBY "n < 2 EXP (2 * 8)" (RFS[ARITH_LIN_ss]) THEN IMP_RES_TAC w22n_n2w2 THEN
      RFS[ARITH_LIN_ss; n2w2_def] THEN xsimpl THEN
      TRY (PAIRARG_TAC THEN PAIRARG_TAC THEN RFS[ARITH_LIN_ss] THEN TRY (QCASES_ON "md") THEN
           RFS[ARITH_LIN_ss] THEN xsimpl) THEN
      BAS6SAUX_QPAT_ABBREV_TAC "new_events = APPEND events _" THEN QEXISTS_TAC "new_events" THEN
      xsimpl;
      ALL_TAC] THEN
    (* rpt(xlet_auto >- xsimpl) >> xif >> instantiate >>                                  *)
    (* xlet_auto >-(xcon >> xsimpl >> instantiate >> xsimpl) >>                           *)
    (* xraise >> xsimpl >> fs[InvalidFD_exn_def] >> xsimpl                                *)
    REPEAT (xlet_auto THENL [xsimpl; ALL_TAC]) THEN xif THEN cf_instantiate THEN
    xlet_auto THENL [xcon THEN xsimpl THEN cf_instantiate THEN xsimpl; ALL_TAC] THEN
    xraise THEN xsimpl THEN RFS[ARITH_LIN_ss; InvalidFD_exn_def] THEN xsimpl;
    ALL_TAC] THEN
  (* cases_on`x` >> fs[] >> cases_on`get_mode fs fd` >- fs[get_mode_def, get_file_content_def] *)
  (* >> reverse(cases_on`x` >> fs[]) >- (the WriteMode case, as the NONE case above, with     *)
  (* rfs[get_mode_def] after imp_res_tac w22n_n2w2 and pairarg_tac >> fs[] >> xsimpl)          *)
  (* (in the kit, the hidden hypotheses of the split assumptions keep                        *)
  (* the old x, so the case split would name the mode x'; BAS6SAUX_CLEAN_ASM_TAC first)      *)
  NAMED_CASES_ON "x" ["q r"] THEN RFS[ARITH_LIN_ss] THEN BAS6SAUX_CLEAN_ASM_TAC THEN
  NAMED_CASES_ON "get_mode fs fd" [""; "x"] THENL
   [RFS[ARITH_LIN_ss; get_mode_def; fsFFI_get_file_content_def]; ALL_TAC] THEN
  QCASES_ON "x" THEN RFS[ARITH_LIN_ss] THENL
   [ALL_TAC;
    xlet "POSTv v. cf_W8ARRAY iobuff_loc (CONS (word 1) (CONS (word n) (CONS h3 (CONS h4 rest)))) STAR cf_IOx fs_ffi_part fs" THENL
     [CFT3AUX_READ_FFI_TAC THEN
      BAS6SAUX_UNABBREV_TAC ["f"; "st"; "ns"] THEN
      RFS[ARITH_LIN_ss; mk_ffi_next_def; ffi_read_def; w82n_n2w8; LENGTH_n2w8; MEM_MAP; ORD_BOUND;
          ORD_eq_0; wfFS_LDROP; dimword_8; MAP_MAP_o; o_DEF; CHR_ORD; ORD_CHR; implode_explode;
          LENGTH_explode; HD_LUPDATE; LUPDATE_def; option_eq_some; fsFFI_validFD_def;
          fsFFI_read_def; fsFFI_get_file_content_def; n2w_w2n; w2n_n2w; TextIOProof_FD_def;
          STRING_TYPE_def] THEN FS[ARITH_LIN_ss] THEN
      QBY "n < 2 EXP (2 * 8)" (RFS[ARITH_LIN_ss]) THEN IMP_RES_TAC w22n_n2w2 THEN
      FS[ARITH_LIN_ss; get_mode_def] THEN
      RFS[ARITH_LIN_ss; n2w2_def] THEN xsimpl THEN
      PAIRARG_TAC THEN PAIRARG_TAC THEN RFS[ARITH_LIN_ss] THEN xsimpl THEN
      BAS6SAUX_QPAT_ABBREV_TAC "new_events = APPEND events _" THEN QEXISTS_TAC "new_events" THEN
      xsimpl;
      ALL_TAC] THEN
    REPEAT (xlet_auto THENL [xsimpl; ALL_TAC]) THEN xif THEN cf_instantiate THEN
    xlet_auto THENL [xcon THEN xsimpl THEN cf_instantiate THEN xsimpl; ALL_TAC] THEN
    xraise THEN xsimpl THEN RFS[ARITH_LIN_ss; InvalidFD_exn_def] THEN xsimpl] THEN
  (* xlet `POSTve (\uv. SEP_EXISTS nr nrv . &(NUM nr nrv) STAR SEP_EXISTS content pos.      *)
  (* &(get_file_content fs fd = SOME(content, pos) /\ get_mode fs fd = SOME ReadMode /\     *)
  (* (nr <= MIN n (LENGTH content - pos)) /\ (nr = 0 <=> eof fd fs = SOME T \/ n = 0)) STAR  *)
  (* IOx fs_ffi_part (bumpFD fd fs nr) STAR W8ARRAY iobuff_loc (0w :: n2w (nr DIV 256) ::    *)
  (* n2w nr :: h4 :: (MAP (n2w o ORD) (TAKE nr (DROP pos content))++DROP nr rest)))         *)
  (* (\e. &(get_file_content fs fd = NONE))` >> xsimpl >- (..)                               *)
  xlet "POSTve (\\uv. SEP_EXISTS nr nrv. set_sep_cond (ml_NUM nr nrv) STAR (SEP_EXISTS content pos. set_sep_cond (fsFFI_get_file_content fs fd = SOME (content,pos) /\\ get_mode fs fd = SOME ReadMode /\\ nr <= MIN n (LENGTH content - pos) /\\ (nr = 0 <=> fsFFIProps_eof fd fs = SOME T \\/ n = 0)) STAR cf_IOx fs_ffi_part (fsFFI_bumpFD fd fs nr) STAR cf_W8ARRAY iobuff_loc (CONS (word 0) (CONS (word (nr DIV 256)) (CONS (word nr) (CONS h4 (APPEND (MAP (word o ORD) (TAKE nr (DROP pos content))) (DROP nr rest)))))))) (\\e. set_sep_cond (fsFFI_get_file_content fs fd = NONE))" THEN
  xsimpl THENL
   [(* qpat_abbrev_tac `Q = POSTve _ _` >> .. (the FFI let, as above) >>                    *)
    (* fs[Abbr`f`,Abbr`st`,Abbr`ns`,mk_ffi_next_def, ffi_read_def, ..] >> rfs[get_mode_def] *)
    (* >> simp[GSYM n2w2_def,w22n_n2w2] >> pairarg_tac >> xsimpl >> fs[] >> rw[] >>        *)
    (* cases_on`fs.numchars` >> fs[wfFS_def,liveFS_def,live_numchars_def] >>                *)
    (* fs[n2w2_def,DIV_MOD_MOD_DIV,DIV_DIV_DIV_MULT] >> xsimpl >>                            *)
    (* qmatch_goalsub_abbrev_tac`(k DIV 256) MOD 256 = _ MOD 256` >> qexists_tac`k` >>       *)
    (* xsimpl >> fs[MIN_LE,eof_def,Abbr`k`,NUM_def,INT_def] >>                               *)
    (* qpat_abbrev_tac `new_events = events ++ _` >> qexists_tac `new_events` >> xsimpl       *)
    (* (Cases_on an llist: llist_CASES; HOL4's arithmetic MIN_LE: CFT3AUX_MIN_LE)            *)
    CFT3AUX_READ_FFI_TAC THEN
    BAS6SAUX_UNABBREV_TAC ["f"; "st"; "ns"] THEN
    RFS[ARITH_LIN_ss; mk_ffi_next_def; ffi_read_def; w82n_n2w8; LENGTH_n2w8; MEM_MAP; ORD_BOUND;
        ORD_eq_0; wfFS_LDROP; dimword_8; MAP_MAP_o; o_DEF; CHR_ORD; ORD_CHR; implode_explode;
        LENGTH_explode; HD_LUPDATE; LUPDATE_def; option_eq_some; fsFFI_validFD_def;
        fsFFI_read_def; fsFFI_get_file_content_def; TextIOProof_FD_def; STRING_TYPE_def] THEN
    FS[ARITH_LIN_ss; get_mode_def] THEN
    SIMP[ARITH_LIN_ss; GSYM n2w2_def; w22n_n2w2] THEN
    PAIRARG_TAC THEN PAIRARG_TAC THEN xsimpl THEN RFS[ARITH_LIN_ss] THEN RW[ARITH_LIN_ss] THEN
    MP_TAC (ISPEC `IO_fs_numchars fs` llist_CASES) THEN STRIP_TAC THEN
    RFS[ARITH_LIN_ss; wfFS_def; liveFS_def; live_numchars_def] THEN
    RFS[ARITH_LIN_ss; n2w2_def; DIV_MOD_MOD_DIV; DIV_DIV_DIV_MULT] THEN xsimpl THEN
    BAS6SAUX_MATCH_GOALSUB_ABBREV_TAC "(k DIV 256) MOD 256 = _ MOD 256" THEN QEXISTS_TAC "k" THEN
    xsimpl THEN
    (* (HOL4's ARITH_ss decides the linear formula (n = 0 \/ LENGTH q - r = 0 <=> ..) that is  *)
    (* left; the kit's decides atoms: SUB_EQ_0 and DISJ_ACI for it)                           *)
    BAS6SAUX_UNABBREV_TAC ["k"] THEN
    RFS[ARITH_LIN_ss; CFT3AUX_MIN_LE; fsFFIProps_eof_def; ml_NUM_def; ml_INT_def; SUB_EQ_0;
        DISJ_ACI] THEN
    BAS6SAUX_QPAT_ABBREV_TAC "new_events = APPEND events _" THEN QEXISTS_TAC "new_events" THEN
    xsimpl;
    ALL_TAC] THEN
  (* rpt(xlet_auto >- xsimpl) >> xif >> instantiate >> xapp >> xsimpl >> rw[] >>          *)
  (* instantiate >> simp[GSYM n2w2_def,w22n_n2w2] >> xsimpl >> gvs []                        *)
  REPEAT (xlet_auto THENL [xsimpl; ALL_TAC]) THEN xif THEN cf_instantiate THEN
  xapp THEN xsimpl THEN RW[ARITH_LIN_ss] THEN cf_instantiate THEN
  (* (HOL4's simp proves w22n_n2w2's condition nr < 2 EXP 16 by arithmetic through the     *)
  (* MIN of nr <= MIN n ..; the kit's does not see through MIN: proved first, MIN_LE)       *)
  QBY "nr < 2 EXP (2 * 8)" (RFS[ARITH_LIN_ss; CFT3AUX_MIN_LE]) THEN
  SIMP[ARITH_LIN_ss; GSYM n2w2_def; w22n_n2w2] THEN xsimpl THEN GVS[ARITH_LIN_ss]);;
let _ = cf_save_spec "TextIOProof" "read_spec" read_spec;;

(* read_into_spec (HOL4 lines 1910-2022) *)
let read_into_spec = prove
 (`!fs fd fdv n nv buf.
     wfFS fs ==> TextIOProof_FD fd fdv ==> ml_NUM n nv ==>
     n < 256 EXP 2 ==> MAX n 1024 <= LENGTH rest ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       TextIO_read_into_v [fdv; buf; nv]
       (cf_W8ARRAY buf (CONS h1 (CONS h2 (CONS h3 (CONS h4 rest)))) STAR
        cf_IOx fs_ffi_part fs)
       (POSTve
         (\nrv. SEP_EXISTS (nr:num).
            set_sep_cond (ml_NUM nr nrv) STAR
            SEP_EXISTS content pos.
              set_sep_cond (fsFFI_get_file_content fs fd = SOME (content,pos) /\
                            get_mode fs fd = SOME ReadMode /\
                            (nr <= MIN n (LENGTH content - pos) /\
                             nr <= LENGTH content - pos) /\
                            (nr = 0 <=> fsFFIProps_eof fd fs = SOME T \/ n = 0)) STAR
              cf_IOx fs_ffi_part (fsFFI_bumpFD fd fs nr) STAR
              cf_W8ARRAY buf
                (APPEND (CONS (word 0) (CONS (word (nr DIV 256)) (CONS (word nr) (CONS h4
                           (MAP (word o ORD) (TAKE nr (DROP pos content)))))))
                        (DROP nr rest)))
         (\e. set_sep_cond (InvalidFD_exn e) STAR
              set_sep_cond (fsFFI_get_file_content fs fd = NONE \/
                            ~(get_mode fs fd = SOME ReadMode)) STAR
              IOFS_WO_iobuff fs))`,
  (* rpt strip_tac >> xcf_with_def TextIO_read_into_v_def >> fs[IOFS_WO_iobuff_def] >>   *)
  (* xlet_auto >- xsimpl >> simp[insert_atI_def,n2w2_def] >>                             *)
  REPEAT STRIP_TAC THEN xcf_with_def (ml_prog_fetch "TextIO_read_into_v_def") THEN
  RFS[ARITH_LIN_ss; IOFS_WO_iobuff_def] THEN
  xlet_auto THENL [xsimpl; ALL_TAC] THEN SIMP[ARITH_LIN_ss; insert_atI_def; n2w2_def] THEN
  (* cases_on`get_file_content fs fd` >- (...): HOL4's name x of the SOME case          *)
  NAMED_CASES_ON "fsFFI_get_file_content fs fd" [""; "x"] THENL
   [(* xlet`POSTv v. W8ARRAY buf (1w::n2w n::h3::h4::rest) STAR IOx fs_ffi_part fs`       *)
    xlet "POSTv v. cf_W8ARRAY buf (CONS (word 1) (CONS (word n) (CONS h3 (CONS h4 rest)))) STAR cf_IOx fs_ffi_part fs" THENL
     [CFT3AUX_READ_FFI_TAC THEN
      (* fs[Abbr`f`,Abbr`st`,Abbr`ns`,mk_ffi_next_def, ffi_read_def, ..] >> rfs[] >>     *)
      (* `n < 2 EXP 16` by fs[] >> imp_res_tac w22n_n2w2 >> fs[n2w2_def] >> xsimpl >>        *)
      (* TRY (pairarg_tac >> fs[] >> TRY(Cases_on`md`) >> fs[] >> xsimpl) >>                *)
      (* qpat_abbrev_tac `new_events = events ++ _` >> qexists_tac `new_events` >> xsimpl  *)
      (* (HOL4's char_BIJ is CHR_ORD and ORD_CHR; its rfs is the kit's FS; its pairarg_tac   *)
      (* on the triple (ino,md,off) is the kit's PAIRARG_TAC twice)                          *)
      BAS6SAUX_UNABBREV_TAC ["f"; "st"; "ns"] THEN
      RFS[ARITH_LIN_ss; mk_ffi_next_def; ffi_read_def; w82n_n2w8; LENGTH_n2w8; MEM_MAP; ORD_BOUND;
          ORD_eq_0; wfFS_LDROP; dimword_8; MAP_MAP_o; o_DEF; CHR_ORD; ORD_CHR; implode_explode;
          LENGTH_explode; HD_LUPDATE; LUPDATE_def; option_eq_some; fsFFI_validFD_def;
          fsFFI_read_def; fsFFI_get_file_content_def; n2w_w2n; w2n_n2w; TextIOProof_FD_def;
          STRING_TYPE_def] THEN FS[ARITH_LIN_ss] THEN
      QBY "n < 2 EXP (2 * 8)" (RFS[ARITH_LIN_ss]) THEN IMP_RES_TAC w22n_n2w2 THEN
      RFS[ARITH_LIN_ss; n2w2_def] THEN xsimpl THEN
      TRY (PAIRARG_TAC THEN PAIRARG_TAC THEN RFS[ARITH_LIN_ss] THEN TRY (QCASES_ON "md") THEN
           RFS[ARITH_LIN_ss] THEN xsimpl) THEN
      BAS6SAUX_QPAT_ABBREV_TAC "new_events = APPEND events _" THEN QEXISTS_TAC "new_events" THEN
      xsimpl;
      ALL_TAC] THEN
    (* rpt(xlet_auto >- xsimpl) >> xif >> instantiate >>                                  *)
    (* xlet_auto >-(xcon >> xsimpl >> instantiate >> xsimpl) >>                           *)
    (* xraise >> xsimpl >> fs[InvalidFD_exn_def] >> xsimpl                                *)
    REPEAT (xlet_auto THENL [xsimpl; ALL_TAC]) THEN xif THEN cf_instantiate THEN
    xlet_auto THENL [xcon THEN xsimpl THEN cf_instantiate THEN xsimpl; ALL_TAC] THEN
    xraise THEN xsimpl THEN RFS[ARITH_LIN_ss; InvalidFD_exn_def] THEN xsimpl;
    ALL_TAC] THEN
  (* cases_on`x` >> fs[] >> cases_on`get_mode fs fd` >- fs[get_mode_def, get_file_content_def] *)
  (* >> reverse(cases_on`x` >> fs[]) >- (the WriteMode case, as the NONE case above, with     *)
  (* rfs[get_mode_def] after imp_res_tac w22n_n2w2 and pairarg_tac >> fs[] >> xsimpl)          *)
  (* (in the kit, the hidden hypotheses of the split assumptions keep                        *)
  (* the old x, so the case split would name the mode x'; BAS6SAUX_CLEAN_ASM_TAC first)      *)
  NAMED_CASES_ON "x" ["q r"] THEN RFS[ARITH_LIN_ss] THEN BAS6SAUX_CLEAN_ASM_TAC THEN
  NAMED_CASES_ON "get_mode fs fd" [""; "x"] THENL
   [RFS[ARITH_LIN_ss; get_mode_def; fsFFI_get_file_content_def]; ALL_TAC] THEN
  QCASES_ON "x" THEN RFS[ARITH_LIN_ss] THENL
   [ALL_TAC;
    xlet "POSTv v. cf_W8ARRAY buf (CONS (word 1) (CONS (word n) (CONS h3 (CONS h4 rest)))) STAR cf_IOx fs_ffi_part fs" THENL
     [CFT3AUX_READ_FFI_TAC THEN
      BAS6SAUX_UNABBREV_TAC ["f"; "st"; "ns"] THEN
      RFS[ARITH_LIN_ss; mk_ffi_next_def; ffi_read_def; w82n_n2w8; LENGTH_n2w8; MEM_MAP; ORD_BOUND;
          ORD_eq_0; wfFS_LDROP; dimword_8; MAP_MAP_o; o_DEF; CHR_ORD; ORD_CHR; implode_explode;
          LENGTH_explode; HD_LUPDATE; LUPDATE_def; option_eq_some; fsFFI_validFD_def;
          fsFFI_read_def; fsFFI_get_file_content_def; n2w_w2n; w2n_n2w; TextIOProof_FD_def;
          STRING_TYPE_def] THEN FS[ARITH_LIN_ss] THEN
      QBY "n < 2 EXP (2 * 8)" (RFS[ARITH_LIN_ss]) THEN IMP_RES_TAC w22n_n2w2 THEN
      FS[ARITH_LIN_ss; get_mode_def] THEN
      RFS[ARITH_LIN_ss; n2w2_def] THEN xsimpl THEN
      PAIRARG_TAC THEN PAIRARG_TAC THEN RFS[ARITH_LIN_ss] THEN xsimpl THEN
      BAS6SAUX_QPAT_ABBREV_TAC "new_events = APPEND events _" THEN QEXISTS_TAC "new_events" THEN
      xsimpl;
      ALL_TAC] THEN
    REPEAT (xlet_auto THENL [xsimpl; ALL_TAC]) THEN xif THEN cf_instantiate THEN
    xlet_auto THENL [xcon THEN xsimpl THEN cf_instantiate THEN xsimpl; ALL_TAC] THEN
    xraise THEN xsimpl THEN RFS[ARITH_LIN_ss; InvalidFD_exn_def] THEN xsimpl] THEN
  (* xlet `POSTve (\uv. SEP_EXISTS nr nrv . &(NUM nr nrv) STAR SEP_EXISTS content pos.      *)
  (* &(get_file_content fs fd = SOME(content, pos) /\ get_mode fs fd = SOME ReadMode /\     *)
  (* (nr <= MIN n (LENGTH content - pos)) /\ (nr <= LENGTH content - pos) /\ (nr = 0 <=>  *)
  (* eof fd fs = SOME T \/ n = 0)) STAR                                                      *)
  (* IOx fs_ffi_part (bumpFD fd fs nr) STAR W8ARRAY buf (0w :: n2w (nr DIV 256) ::           *)
  (* n2w nr :: h4 :: (MAP (n2w o ORD) (TAKE nr (DROP pos content))++DROP nr rest)))         *)
  (* (\e. &(get_file_content fs fd = NONE))` >> xsimpl >- (..)                               *)
  xlet "POSTve (\\uv. SEP_EXISTS nr nrv. set_sep_cond (ml_NUM nr nrv) STAR (SEP_EXISTS content pos. set_sep_cond (fsFFI_get_file_content fs fd = SOME (content,pos) /\\ get_mode fs fd = SOME ReadMode /\\ nr <= MIN n (LENGTH content - pos) /\\ nr <= LENGTH content - pos /\\ (nr = 0 <=> fsFFIProps_eof fd fs = SOME T \\/ n = 0)) STAR cf_IOx fs_ffi_part (fsFFI_bumpFD fd fs nr) STAR cf_W8ARRAY buf (CONS (word 0) (CONS (word (nr DIV 256)) (CONS (word nr) (CONS h4 (APPEND (MAP (word o ORD) (TAKE nr (DROP pos content))) (DROP nr rest)))))))) (\\e. set_sep_cond (fsFFI_get_file_content fs fd = NONE))" THEN
  xsimpl THENL
   [(* qpat_abbrev_tac `Q = POSTve _ _` >> .. (the FFI let, as above) >>                    *)
    (* fs[Abbr`f`,Abbr`st`,Abbr`ns`,mk_ffi_next_def, ffi_read_def, ..] >> rfs[get_mode_def] *)
    (* >> simp[GSYM n2w2_def,w22n_n2w2] >> pairarg_tac >> xsimpl >> fs[] >> rw[] >>        *)
    (* cases_on`fs.numchars` >> fs[wfFS_def,liveFS_def,live_numchars_def] >>                *)
    (* fs[n2w2_def,DIV_MOD_MOD_DIV,DIV_DIV_DIV_MULT] >> xsimpl >>                            *)
    (* qmatch_goalsub_abbrev_tac`(k DIV 256) MOD 256 = _ MOD 256` >> qexists_tac`k` >>       *)
    (* xsimpl >> fs[MIN_LE,eof_def,Abbr`k`,NUM_def,INT_def] >>                               *)
    (* qpat_abbrev_tac `new_events = events ++ _` >> qexists_tac `new_events` >> xsimpl       *)
    (* (Cases_on an llist: llist_CASES; HOL4's arithmetic MIN_LE: CFT3AUX_MIN_LE)            *)
    CFT3AUX_READ_FFI_TAC THEN
    BAS6SAUX_UNABBREV_TAC ["f"; "st"; "ns"] THEN
    RFS[ARITH_LIN_ss; mk_ffi_next_def; ffi_read_def; w82n_n2w8; LENGTH_n2w8; MEM_MAP; ORD_BOUND;
        ORD_eq_0; wfFS_LDROP; dimword_8; MAP_MAP_o; o_DEF; CHR_ORD; ORD_CHR; implode_explode;
        LENGTH_explode; HD_LUPDATE; LUPDATE_def; option_eq_some; fsFFI_validFD_def;
        fsFFI_read_def; fsFFI_get_file_content_def; TextIOProof_FD_def; STRING_TYPE_def] THEN
    FS[ARITH_LIN_ss; get_mode_def] THEN
    SIMP[ARITH_LIN_ss; GSYM n2w2_def; w22n_n2w2] THEN
    PAIRARG_TAC THEN PAIRARG_TAC THEN xsimpl THEN RFS[ARITH_LIN_ss] THEN RW[ARITH_LIN_ss] THEN
    MP_TAC (ISPEC `IO_fs_numchars fs` llist_CASES) THEN STRIP_TAC THEN
    RFS[ARITH_LIN_ss; wfFS_def; liveFS_def; live_numchars_def] THEN
    RFS[ARITH_LIN_ss; n2w2_def; DIV_MOD_MOD_DIV; DIV_DIV_DIV_MULT] THEN xsimpl THEN
    BAS6SAUX_MATCH_GOALSUB_ABBREV_TAC "(k DIV 256) MOD 256 = _ MOD 256" THEN QEXISTS_TAC "k" THEN
    xsimpl THEN
    (* (HOL4's ARITH_ss decides the linear formula (n = 0 \/ LENGTH q - r = 0 <=> ..) that is  *)
    (* left; the kit's decides atoms: SUB_EQ_0 and DISJ_ACI for it)                           *)
    BAS6SAUX_UNABBREV_TAC ["k"] THEN
    RFS[ARITH_LIN_ss; CFT3AUX_MIN_LE; fsFFIProps_eof_def; ml_NUM_def; ml_INT_def; SUB_EQ_0;
        DISJ_ACI] THEN
    BAS6SAUX_QPAT_ABBREV_TAC "new_events = APPEND events _" THEN QEXISTS_TAC "new_events" THEN
    xsimpl;
    ALL_TAC] THEN
  (* rpt(xlet_auto >- xsimpl) >> xif >> instantiate >> xapp >> xsimpl >> rw[] >>          *)
  (* instantiate >> simp[GSYM n2w2_def,w22n_n2w2] >> xsimpl >> gvs []                        *)
  REPEAT (xlet_auto THENL [xsimpl; ALL_TAC]) THEN xif THEN cf_instantiate THEN
  xapp THEN xsimpl THEN RW[ARITH_LIN_ss] THEN cf_instantiate THEN
  (* (HOL4's simp proves w22n_n2w2's condition nr < 2 EXP 16 by arithmetic through the     *)
  (* MIN of nr <= MIN n ..; the kit's does not see through MIN: proved first, MIN_LE)       *)
  QBY "nr < 2 EXP (2 * 8)" (RFS[ARITH_LIN_ss; CFT3AUX_MIN_LE]) THEN
  SIMP[ARITH_LIN_ss; GSYM n2w2_def; w22n_n2w2] THEN xsimpl THEN GVS[ARITH_LIN_ss]);;
let _ = cf_save_spec "TextIOProof" "read_into_spec" read_into_spec;;

(* TODO: call the low-level IOFS specs with the non-standard name, not vice *)
(* versa (HOL4 comment)                                                      *)
(* raw_input_IOFS_spec (HOL4 lines 2026-2225) *)
(* HOL4 list's TAKE_TAKE_MIN and rich_list's take_drop_partition (neither in hol4/list.ml nor  *)
(* hol4/rich_list.ml; take_drop_partition by TAKE_SUM, as the plain layer's take_drop_append) *)
let CFT3AUX_TAKE_TAKE_MIN = prove
 (`!m n (l:A list). TAKE n (TAKE m l) = TAKE (MIN n m) l`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  SPEC_TAC (`n:num`,`n:num`) THEN SPEC_TAC (`m:num`,`m:num`) THEN
  SPEC_TAC (`l:A list`,`l:A list`) THEN LIST_INDUCT_TAC THEN REWRITE_TAC[TAKE_DEF] THEN
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `m = 0` THEN ASM_CASES_TAC `n = 0` THEN
  ASM_REWRITE_TAC[TAKE_DEF; ARITH_RULE `MIN 0 m = 0 /\ MIN n 0 = 0`] THEN
  SUBGOAL_THEN `~(MIN n m = 0) /\ MIN n m - 1 = MIN (n - 1) (m - 1)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MIN] THEN ASM_ARITH_TAC; ASM_REWRITE_TAC[]]);;

let CFT3AUX_take_drop_partition = prove
 (`!n m (l:A list). m <= n ==> APPEND (TAKE m l) (TAKE (n - m) (DROP m l)) = TAKE n l`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM TAKE_SUM] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_ARITH_TAC);;

(* the steps HOL4's raw_input_IOFS_spec repeats for an empty read (in its N = 0 and len' = 0    *)
(* cases): xlet_auto >- xsimpl >> rename [`W8ARRAY iobuff_loc bdef`] >> Cases_on `bdef` .. (four *)
(* times) >> fs [INSTREAM_def] >> xlet_auto >- xsimpl >> fs [get_in_def] >> `FD fd sv` by       *)
(* fs [FD_def] >> xlet_auto >-(fs[] >> xsimpl) >- xsimpl >> xlet_auto >-xsimpl >> xif >>        *)
(* instantiate >> xlit >> xsimpl >> qexists_tac `1` >> fs[get_file_content_def] >> pairarg_tac  *)
(* >> rw[] >> fs[wfFS_fsupdate, ..] >-(fs[consistentFS_def] >> metis_tac[]) >>                   *)
(* cases_on`fs'.numchars` >> fs[LDROP_1,NOT_LFINITE_DROP_LFINITE] >> cases_on`fs'.numchars` >>  *)
(* fs[LDROP_1] >> cases_on`fs` >-(qmatch_abbrev_tac`IOx _ fs1 ==>> IOx _ fs2 STAR GC` >>          *)
(* `fs1 = fs2` by (unabbrev_all_tac >> fs[IO_fs_component_equality,AFUPDKEY_unchanged]) >>       *)
(* xsimpl) >> (the same) (kit workarounds: CLEAN_ASM before the renames after case splits; RW   *)
(* after the read let's xsimpl, the one-point issue; PAIRARG_TAC twice for the triple; Cases_on   *)
(* an llist by llist_CASES; both goals after the case splits take the same final steps)          *)
let CFT3AUX_RAW_INPUT_EOF_TAC : tactic =
  xlet_auto THENL [xsimpl; ALL_TAC] THEN RENAME_TAC ["cf_W8ARRAY iobuff_loc bdef"] THEN
  NAMED_CASES_ON "bdef" [""; "h t"] THEN RFS[ARITH_LIN_ss] THEN BAS6SAUX_CLEAN_ASM_TAC THEN
  MATCH_GOALSUB_RENAME_TAC "CONS h1 t" THEN
  NAMED_CASES_ON "t" [""; "h t"] THEN RFS[ARITH_LIN_ss] THEN BAS6SAUX_CLEAN_ASM_TAC THEN
  MATCH_GOALSUB_RENAME_TAC "CONS h1 (CONS h2 t)" THEN
  NAMED_CASES_ON "t" [""; "h t"] THEN RFS[ARITH_LIN_ss] THEN BAS6SAUX_CLEAN_ASM_TAC THEN
  MATCH_GOALSUB_RENAME_TAC "CONS h1 (CONS h2 (CONS h3 t))" THEN
  NAMED_CASES_ON "t" [""; "h t"] THEN RFS[ARITH_LIN_ss] THEN BAS6SAUX_CLEAN_ASM_TAC THEN
  MATCH_GOALSUB_RENAME_TAC "CONS h1 (CONS h2 (CONS h3 (CONS h4 t)))" THEN
  RFS[ARITH_LIN_ss; TextIOProof_INSTREAM_def] THEN
  xlet_auto THENL [xsimpl; ALL_TAC] THEN RFS[ARITH_LIN_ss; get_in_def] THEN
  QBY "TextIOProof_FD fd sv" (RFS[ARITH_LIN_ss; TextIOProof_FD_def]) THEN
  xlet_auto THENL [RFS[ARITH_LIN_ss] THEN xsimpl THEN RW[ARITH_LIN_ss]; xsimpl; ALL_TAC] THEN
  xlet_auto THENL [xsimpl; ALL_TAC] THEN xif THEN cf_instantiate THEN xlit THEN xsimpl THEN
  QEXISTS_TAC "1" THEN RFS[ARITH_LIN_ss; fsFFI_get_file_content_def] THEN
  PAIRARG_TAC THEN PAIRARG_TAC THEN RW[ARITH_LIN_ss] THEN
  RFS[ARITH_LIN_ss; wfFS_fsupdate; liveFS_fsupdate; MIN_DEF; MEM_MAP; insert_atI_NIL;
      validFD_ALOOKUP; fsFFI_bumpFD_def; fsFFI_fsupdate_def; LDROP_1; AFUPDKEY_unchanged; wfFS_def;
      liveFS_def; live_numchars_def] THENL
   [RFS[ARITH_LIN_ss; consistentFS_def] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC (ISPEC `IO_fs_numchars fs'` llist_CASES) THEN STRIP_TAC THEN
  RFS[ARITH_LIN_ss; LDROP_1; NOT_LFINITE_DROP_LFINITE] THEN
  MP_TAC (ISPEC `IO_fs_numchars fs'` llist_CASES) THEN STRIP_TAC THEN RFS[ARITH_LIN_ss; LDROP_1] THEN
  QCASES_ON "fs" THEN
  BAS6SAUX_MATCH_GOALSUB_ABBREV_TAC "cf_IOx _ fs1 ==>> cf_IOx _ fs2 STAR cf_GC" THEN
  QBY "fs1 = fs2" (BAS6SAUX_UNABBREV_TAC ["fs1"; "fs2"] THEN
                   RFS[ARITH_LIN_ss; IO_fs_component_equality; AFUPDKEY_unchanged]) THEN
  xsimpl;;

let raw_input_IOFS_spec = prove
 (`!fd fdv fs content pos off offv.
     len + off <= LENGTH buf /\
     TextIOProof_INSTREAM fd fdv /\ ml_NUM off offv /\ ml_NUM len lenv /\
     fsFFI_get_file_content fs fd = SOME (content,pos) ==>
     get_mode fs fd = SOME ReadMode ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       TextIO_raw_input_v [fdv; bufv; offv; lenv]
       (IOFS fs STAR cf_W8ARRAY bufv buf)
       (POSTv nv. set_sep_cond (ml_NUM (MIN len (LENGTH content - pos)) nv) STAR
          cf_W8ARRAY bufv (insert_atI (TAKE len (DROP pos (MAP (word o ORD) content)))
                                      off buf) STAR
          SEP_EXISTS k. IOFS (fsFFI_fsupdate fs fd k
                                (MIN (len + pos) (MAX pos (LENGTH content))) content))`,
  REPEAT STRIP_TAC THEN xcf_with_def (ml_prog_fetch "TextIO_raw_input_v_def") THEN
  (* reverse(Cases_on`pos <= LENGTH content`) >- (imp_res_tac get_file_content_eof \\ rfs[] \\ *)
  (* reverse(Cases_on`wfFS fs`) >- (fs[IOFS_def] \\ xpull) \\ simp[MAX_DEF,MIN_DEF] \\        *)
  (* xfun_spec`input0` `..` >- (..) \\ ..) (reverse .. >- t is THENL [ALL_TAC; t])            *)
  QCASES_ON "pos <= LENGTH content" THENL
   [ALL_TAC;
    IMP_RES_TAC get_file_content_eof THEN FS[ARITH_LIN_ss] THEN
    QCASES_ON "wfFS fs" THENL [ALL_TAC; RFS[ARITH_LIN_ss; IOFS_def] THEN xpull] THEN
    SIMP[ARITH_LIN_ss; MAX_DEF; MIN_DEF] THEN
    xfun_spec "input0" "!offv lenv countv. ml_NUM len lenv /\\ ml_NUM 0 countv ==> cfApp_app p input0 [offv; lenv; countv] (IOFS fs STAR cf_W8ARRAY bufv buf) (POSTv nv. set_sep_cond (ml_NUM 0 nv) STAR cf_W8ARRAY bufv buf STAR IOFS (fsFFI_bumpFD fd fs 0))" THENL
     [(* rpt strip_tac \\ first_x_assum match_mp_tac \\ xlet_auto >- xsimpl \\                 *)
      (* fs[IOFS_def,IOFS_iobuff_def] \\ xpull \\ qmatch_assum_rename_tac`LENGTH buff >= _` \\ *)
      (* Cases_on `buff` >> fs[] >> qmatch_goalsub_rename_tac`h1::t` >> .. (four times) >>     *)
      (* fs [INSTREAM_def] >> xlet_auto >- xsimpl >> fs [get_in_def] >> `FD fd sv` by          *)
      (* fs [FD_def] >> xlet_auto \\ simp[] >- xsimpl >- xsimpl \\ xlet_auto >- xsimpl \\ xif  *)
      (* \\ instantiate \\ xvar \\ xsimpl (kit workarounds: CLEAN_ASM before the renames after *)
      (* the case splits; RW after the read let's xsimpl, the one-point issue)                 *)
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN xlet_auto THENL [xsimpl; ALL_TAC] THEN
      RFS[ARITH_LIN_ss; IOFS_def; IOFS_iobuff_def] THEN xpull THEN
      RENAME1 "LENGTH buff >= _" THEN
      NAMED_CASES_ON "buff" [""; "h t"] THEN RFS[ARITH_LIN_ss] THEN BAS6SAUX_CLEAN_ASM_TAC THEN
      MATCH_GOALSUB_RENAME_TAC "CONS h1 t" THEN
      NAMED_CASES_ON "t" [""; "h t"] THEN RFS[ARITH_LIN_ss] THEN BAS6SAUX_CLEAN_ASM_TAC THEN
      MATCH_GOALSUB_RENAME_TAC "CONS h1 (CONS h2 t)" THEN
      NAMED_CASES_ON "t" [""; "h t"] THEN RFS[ARITH_LIN_ss] THEN BAS6SAUX_CLEAN_ASM_TAC THEN
      MATCH_GOALSUB_RENAME_TAC "CONS h1 (CONS h2 (CONS h3 t))" THEN
      NAMED_CASES_ON "t" [""; "h t"] THEN RFS[ARITH_LIN_ss] THEN BAS6SAUX_CLEAN_ASM_TAC THEN
      MATCH_GOALSUB_RENAME_TAC "CONS h1 (CONS h2 (CONS h3 (CONS h4 t)))" THEN
      RFS[ARITH_LIN_ss; TextIOProof_INSTREAM_def] THEN
      xlet_auto THENL [xsimpl; ALL_TAC] THEN RFS[ARITH_LIN_ss; get_in_def] THEN
      QBY "TextIOProof_FD fd sv" (RFS[ARITH_LIN_ss; TextIOProof_FD_def]) THEN
      xlet_auto THEN SIMP[ARITH_LIN_ss] THENL [xsimpl THEN RW[ARITH_LIN_ss]; xsimpl; ALL_TAC] THEN
      xlet_auto THENL [xsimpl; ALL_TAC] THEN xif THEN cf_instantiate THEN xvar THEN xsimpl;
      (* `LENGTH content - pos = 0` by decide_tac \\ xapp \\ xsimpl \\                          *)
      (* simp[DROP_LENGTH_TOO_LONG,insert_atI_NIL] \\ simp[fsupdate_def,bumpFD_def] \\           *)
      (* fs[get_file_content_def] \\ pairarg_tac \\ fs[] \\ rw[] \\                              *)
      (* fs[wfFS_def,liveFS_def,live_numchars_def] \\ qexists_tac`1` \\                          *)
      (* Cases_on`fs.numchars` >- fs[] \\ simp[LDROP_1] \\                                       *)
      (* qmatch_abbrev_tac`IOFS f1 ==>> IOFS f2 STAR _` \\ `f1 = f2` by (simp[Abbr`f1`,Abbr`f2`, *)
      (* IO_fs_component_equality] \\ simp[AFUPDKEY_unchanged]) \\ xsimpl (pairarg_tac on the    *)
      (* triple: PAIRARG_TAC twice; Cases_on an llist: llist_CASES)                              *)
      QBY "LENGTH content - pos = 0" ASM_ARITH_TAC THEN xapp THEN xsimpl THEN
      SIMP[ARITH_LIN_ss; DROP_LENGTH_TOO_LONG; insert_atI_NIL] THEN
      SIMP[ARITH_LIN_ss; fsFFI_fsupdate_def; fsFFI_bumpFD_def] THEN
      RFS[ARITH_LIN_ss; fsFFI_get_file_content_def] THEN
      PAIRARG_TAC THEN PAIRARG_TAC THEN RFS[ARITH_LIN_ss] THEN RW[ARITH_LIN_ss] THEN
      RFS[ARITH_LIN_ss; wfFS_def; liveFS_def; live_numchars_def] THEN QEXISTS_TAC "1" THEN
      MP_TAC (ISPEC `IO_fs_numchars fs` llist_CASES) THEN STRIP_TAC THENL
       [RFS[ARITH_LIN_ss]; ALL_TAC] THEN
      SIMP[ARITH_LIN_ss; LDROP_1] THEN
      BAS6SAUX_MATCH_GOALSUB_ABBREV_TAC "IOFS f1 ==>> IOFS f2 STAR _" THEN
      QBY "f1 = f2" (BAS6SAUX_UNABBREV_TAC ["f1"; "f2"] THEN
                     SIMP[ARITH_LIN_ss; IO_fs_component_equality] THEN
                     SIMP[ARITH_LIN_ss; AFUPDKEY_unchanged]) THEN
      xsimpl]] THEN
  (* `MAX pos (LENGTH content) = LENGTH content` by rw[MAX_DEF] \\ pop_assum SUBST_ALL_TAC >> *)
  (* xfun_spec`input0` `..` >- (`?N. len <= N` by (qexists_tac`len` >> fs[]) >>              *)
  (* FIRST_X_ASSUM MP_TAC >> qid_spec_tac`len` >> Induct_on`N` >> rw[] >- (..) >> ..)       *)
  (* \\ xapp \\ instantiate \\ xsimpl (rw also turns len <= 0 into len = 0 in HOL4: LE)      *)
  QBY "MAX pos (LENGTH content) = LENGTH content" (RW[ARITH_LIN_ss; MAX_DEF]) THEN
  POP_ASSUM SUBST_ALL_TAC THEN
  xfun_spec "input0" "!count countv buf fs pos off offv lenv. len + off <= LENGTH buf ==> pos <= LENGTH content ==> ml_NUM count countv ==> TextIOProof_INSTREAM fd fdv ==> ml_NUM off offv ==> ml_NUM len lenv ==> fsFFI_get_file_content fs fd = SOME (content,pos) ==> get_mode fs fd = SOME ReadMode ==> cfApp_app p input0 [offv; lenv; countv] (IOFS fs STAR cf_W8ARRAY bufv buf) (POSTv nv. set_sep_cond (ml_NUM (count + MIN len (LENGTH content - pos)) nv) STAR cf_W8ARRAY bufv (insert_atI (TAKE len (DROP pos (MAP (word o ORD) content))) off buf) STAR (SEP_EXISTS k. IOFS (fsFFI_fsupdate fs fd k (MIN (len + pos) (LENGTH content)) content)))" THENL
   [QBY "?N. len <= N" (QEXISTS_TAC "len" THEN RFS[ARITH_LIN_ss]) THEN
    FIRST_X_ASSUM MP_TAC THEN SPEC_TAC (`len:num`,`len:num`) THEN
    HOL4_INDUCT_ON "N" THEN RW[ARITH_LIN_ss; CONJUNCT1 LE] THENL
     [(* xapp >> fs[IOFS_def,IOFS_iobuff_def] >> xpull >> (the empty read) *)
      xapp THEN RFS[ARITH_LIN_ss; IOFS_def; IOFS_iobuff_def] THEN xpull THEN
      CFT3AUX_RAW_INPUT_EOF_TAC;
      (* last_x_assum xapp_spec>> fs[IOFS_def,IOFS_iobuff_def] >> xpull >> rw[] >>           *)
      (* cases_on`len'` >-(rw[] >> (the empty read)) >> ..                                    *)
      LAST_X_ASSUM xapp_spec THEN RFS[ARITH_LIN_ss; IOFS_def; IOFS_iobuff_def] THEN xpull THEN
      RW[ARITH_LIN_ss] THEN NAMED_CASES_ON "len'" [""; "n"] THENL
       [RW[ARITH_LIN_ss] THEN CFT3AUX_RAW_INPUT_EOF_TAC;
        (* xlet_auto >- xsimpl >> rename [`W8ARRAY iobuff_loc bdef`] >> Cases_on `bdef` ..    *)
        (* (four times) >> fs [INSTREAM_def] >> xlet_auto >- xsimpl >> fs [get_in_def] >>     *)
        (* `FD fd sv` by fs [FD_def] >> xlet_auto >-(fs[] >> xsimpl >> rw[] >> TRY            *)
        (* instantiate >> xsimpl) >- xsimpl >> xlet_auto >- xsimpl >>                          *)
        (* `MEM fd (MAP FST fs'.infds)` by (fs[get_file_content_def] >> pairarg_tac >>         *)
        (* fs[ALOOKUP_MEM,MEM_MAP] >> qexists_tac`fd,(ino, md,pos'')` >> fs[ALOOKUP_MEM]) >>   *)
        (* xif (the kit's PAIRARG_TAC takes the lookup in fs first, not the one in fs': both   *)
        (* triples are split and MESON finds the witness)                                      *)
        xlet_auto THENL [xsimpl; ALL_TAC] THEN RENAME_TAC ["cf_W8ARRAY iobuff_loc bdef"] THEN
        NAMED_CASES_ON "bdef" [""; "h t"] THEN RFS[ARITH_LIN_ss] THEN BAS6SAUX_CLEAN_ASM_TAC THEN
        MATCH_GOALSUB_RENAME_TAC "CONS h1 t" THEN
        NAMED_CASES_ON "t" [""; "h t"] THEN RFS[ARITH_LIN_ss] THEN BAS6SAUX_CLEAN_ASM_TAC THEN
        MATCH_GOALSUB_RENAME_TAC "CONS h1 (CONS h2 t)" THEN
        NAMED_CASES_ON "t" [""; "h t"] THEN RFS[ARITH_LIN_ss] THEN BAS6SAUX_CLEAN_ASM_TAC THEN
        MATCH_GOALSUB_RENAME_TAC "CONS h1 (CONS h2 (CONS h3 t))" THEN
        NAMED_CASES_ON "t" [""; "h t"] THEN RFS[ARITH_LIN_ss] THEN BAS6SAUX_CLEAN_ASM_TAC THEN
        MATCH_GOALSUB_RENAME_TAC "CONS h1 (CONS h2 (CONS h3 (CONS h4 t)))" THEN
        RFS[ARITH_LIN_ss; TextIOProof_INSTREAM_def] THEN
        xlet_auto THENL [xsimpl; ALL_TAC] THEN RFS[ARITH_LIN_ss; get_in_def] THEN
        QBY "TextIOProof_FD fd sv" (RFS[ARITH_LIN_ss; TextIOProof_FD_def]) THEN
        xlet_auto THENL
         [RFS[ARITH_LIN_ss] THEN xsimpl THEN RW[ARITH_LIN_ss] THEN TRY cf_instantiate THEN xsimpl;
          xsimpl; ALL_TAC] THEN
        xlet_auto THENL [xsimpl; ALL_TAC] THEN
        QBY "MEM fd (MAP FST (IO_fs_infds fs'))"
          (RFS[ARITH_LIN_ss; fsFFI_get_file_content_def] THEN REPEAT PAIRARG_TAC THEN
           RFS[ARITH_LIN_ss] THEN ASM_MESON_TAC[ALOOKUP_MEM; MEM_MAP; FST]) THEN
        xif THENL
         [(* xvar >> xsimpl >> qexists_tac`1` >> fs[eof_def] >> pairarg_tac >>              *)
          (* fs[get_file_content_def] >> pairarg_tac \\ fs[] \\ rveq \\                      *)
          (* `LENGTH content = pos'` by (fs[] >> rfs[]) >> fs[MIN_DEF,liveFS_fsupdate,       *)
          (* insert_atI_NIL,bumpFD_def,AFUPDKEY_unchanged] >> rw[DROP_NIL]                   *)
          (* >- fs[validFD_def,wfFS_fsupdate] >- fs[GSYM MAP_DROP,DROP_LENGTH_NIL,           *)
          (* insert_atI_NIL] >> qmatch_abbrev_tac `IOx _ fs1 ==>> IOx _ fs2 STAR GC` >>      *)
          (* `fs1 = fs2` suffices_by xsimpl >> unabbrev_all_tac >> cases_on`fs'.numchars` >> *)
          (* fs[IO_fs_component_equality,AFUPDKEY_unchanged,fsupdate_def,LDROP_1,wfFS_def,   *)
          (* liveFS_def,live_numchars_def] (the kit's RVEQ_TAC keeps the newer names: HOL4's *)
          (* content and pos' are content' and pos'' here, from the read's postcondition)    *)
          xvar THEN xsimpl THEN QEXISTS_TAC "1" THEN RFS[ARITH_LIN_ss; fsFFIProps_eof_def] THEN
          PAIRARG_TAC THEN RFS[ARITH_LIN_ss; fsFFI_get_file_content_def] THEN
          PAIRARG_TAC THEN RFS[ARITH_LIN_ss] THEN RVEQ_TAC THEN
          QBY "LENGTH content' = pos''" (RFS[ARITH_LIN_ss] THEN FS[ARITH_LIN_ss]) THEN
          RFS[ARITH_LIN_ss; MIN_DEF; liveFS_fsupdate; insert_atI_NIL; fsFFI_bumpFD_def;
              AFUPDKEY_unchanged] THEN
          RW[ARITH_LIN_ss; DROP_NIL] THENL
           [RFS[ARITH_LIN_ss; fsFFI_validFD_def; wfFS_fsupdate];
            RFS[ARITH_LIN_ss; GSYM MAP_DROP; DROP_LENGTH_NIL; insert_atI_NIL];
            BAS6SAUX_MATCH_GOALSUB_ABBREV_TAC "cf_IOx _ fs1 ==>> cf_IOx _ fs2 STAR cf_GC" THEN
            QSUFFICES_BY "fs1 = fs2" xsimpl THEN BAS6SAUX_UNABBREV_TAC ["fs1"; "fs2"] THEN
            MP_TAC (ISPEC `IO_fs_numchars fs'` llist_CASES) THEN STRIP_TAC THEN
            RFS[ARITH_LIN_ss; IO_fs_component_equality; AFUPDKEY_unchanged; fsFFI_fsupdate_def;
                LDROP_1; wfFS_def; liveFS_def; live_numchars_def]];
          (* NTAC 4 (xlet_auto >- xsimpl) >> qmatch_goalsub_abbrev_tac`W8ARRAY bufv buf''    *)
          (* STAR W8ARRAY iobuff_loc _ STAR IOx fs_ffi_part fs''` >> xapp >> xsimpl >>        *)
          (* CONV_TAC(RESORT_EXISTS_CONV List.rev) >> map_every qexists_tac[`count' + nr`,   *)
          (* `fs''`, `SUC n - nr`, `off' + nr`, `pos' + nr`] >> unabbrev_all_tac >>          *)
          (* fs[get_file_content_def, validFD_bumpFD,liveFS_bumpFD,bumpFD_def,get_mode_def]  *)
          (* >> xsimpl >> fs[get_file_content_def, validFD_bumpFD,liveFS_bumpFD,bumpFD_def,  *)
          (* get_mode_def,AFUPDKEY_ALOOKUP,INT_OF_NUM_SUBS_2,NUM_def,INT_def] >> rw[] >>     *)
          (* qexists_tac`SUC x''` >> fs[NUM_def,INT_def,MIN_DEF,validFD_def,wfFS_fsupdate,   *)
          (* liveFS_fsupdate] >> strip_tac >-(..) >> .. (HOL4's count' is count here)        *)
          REPLICATE_TAC 4 (xlet_auto THENL [xsimpl; ALL_TAC]) THEN
          BAS6SAUX_MATCH_GOALSUB_ABBREV_TAC "cf_W8ARRAY bufv buf'' STAR cf_W8ARRAY iobuff_loc _ STAR cf_IOx fs_ffi_part fs''" THEN
          xapp THEN xsimpl THEN CONV_TAC (BAS6SAUX_RESORT_EXISTS_CONV rev) THEN
          MAP_EVERY QEXISTS_TAC ["count + nr"; "fs''"; "SUC n - nr"; "off' + nr"; "pos' + nr"] THEN
          BAS6SAUX_UNABBREV_TAC ["fs''"; "buf''"] THEN
          RFS[ARITH_LIN_ss; fsFFI_get_file_content_def; validFD_bumpFD; liveFS_bumpFD;
              fsFFI_bumpFD_def; get_mode_def] THEN
          xsimpl THEN
          RFS[ARITH_LIN_ss; fsFFI_get_file_content_def; validFD_bumpFD; liveFS_bumpFD;
              fsFFI_bumpFD_def; get_mode_def; AFUPDKEY_ALOOKUP; INT_OF_NUM_SUBS_2; ml_NUM_def;
              ml_INT_def] THEN RW[ARITH_LIN_ss] THEN
          QEXISTS_TAC "SUC x''" THEN
          RFS[ARITH_LIN_ss; ml_NUM_def; ml_INT_def; MIN_DEF; fsFFI_validFD_def; wfFS_fsupdate;
              liveFS_fsupdate] THEN
          STRIP_TAC THENL
           [(* fs[insert_atI_def,TAKE_APPEND,GSYM MAP_TAKE,TAKE_TAKE_MIN,MIN_DEF] >>          *)
            (* fs[MAP_TAKE,MAP_DROP,GSYM DROP_DROP] >> fs[take_drop_partition,LENGTH_TAKE,   *)
            (* LENGTH_DROP,LENGTH_MAP,DROP_APPEND] >> qmatch_goalsub_abbrev_tac `l1 ++ l2 ++ *)
            (* l3 = l4` >> `l1 = []` by (unabbrev_all_tac >> fs[DROP_NIL,LENGTH_TAKE]) >>    *)
            (* `l2 = []` by (..) >> fs[] >> unabbrev_all_tac >> fs[LENGTH_TAKE_EQ_MIN,       *)
            (* DROP_DROP_T,MIN_DEF] >> CASE_TAC >> fs[] (HOL4's l1 and l2 are the fourth and  *)
            (* fifth appended lists here, the kit's appends nesting to the left; the last      *)
            (* steps rely on HOL4's LIST_EQ_ss, which cancels the common prefixes of the two  *)
            (* sides, a known kit gap: the prefix TAKE off' buf' is cancelled by AP_TERM_TAC, *)
            (* take_drop_partition joins the two reads, then the lengths by arithmetic)       *)
            RFS[ARITH_LIN_ss; insert_atI_def; TAKE_APPEND; GSYM MAP_TAKE; CFT3AUX_TAKE_TAKE_MIN;
                MIN_DEF] THEN
            RFS[ARITH_LIN_ss; MAP_TAKE; MAP_DROP; GSYM DROP_DROP] THEN
            RFS[ARITH_LIN_ss; CFT3AUX_take_drop_partition; LENGTH_TAKE; LENGTH_DROP; LENGTH_MAP;
                DROP_APPEND] THEN
            BAS6SAUX_MATCH_GOALSUB_ABBREV_TAC "APPEND (APPEND (APPEND (APPEND (APPEND _ _) _) l1) l2) _ = l4" THEN
            QBY "l1 = []" (BAS6SAUX_UNABBREV_TAC ["l1"] THEN RFS[ARITH_LIN_ss; DROP_NIL; LENGTH_TAKE]) THEN
            QBY "l2 = []" (BAS6SAUX_UNABBREV_TAC ["l2"] THEN RFS[ARITH_LIN_ss; DROP_NIL; LENGTH_TAKE]) THEN
            RFS[ARITH_LIN_ss] THEN BAS6SAUX_UNABBREV_TAC ["l4"] THEN
            QBY "nr <= SUC n" (RFS[ARITH_LIN_ss; CFT3AUX_MIN_LE]) THEN
            REWRITE_TAC[GSYM APPEND_ASSOC] THEN AP_TERM_TAC THEN REWRITE_TAC[APPEND_ASSOC] THEN
            SIMP_TAC[CFT3AUX_take_drop_partition; ASSUME `nr <= SUC n`] THEN
            AP_TERM_TAC THEN REWRITE_TAC[DROP_DROP_T; LENGTH_TAKE_EQ_MIN; LENGTH_DROP; LENGTH_MAP] THEN
            AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[MIN_DEF] THEN ASM_ARITH_TAC;
            (* qmatch_abbrev_tac `IOx _ fs1 ==>> IOx _ fs2 STAR GC` >> `fs1 = fs2` suffices_by *)
            (* xsimpl >> unabbrev_all_tac >> cases_on`fs'.numchars` >> fs[wfFS_def,liveFS_def, *)
            (* live_numchars_def] >> pairarg_tac \\ fs[IO_fs_component_equality,              *)
            (* AFUPDKEY_unchanged,fsupdate_def,LDROP_1] >> fs[AFUPDKEY_ALOOKUP,AFUPDKEY_o,     *)
            (* AFUPDKEY_eq] >> simp[AFUPDKEY_unchanged] (the kit's simplification does not     *)
            (* close AFUPDKEY fd (f1 o f2) l = AFUPDKEY fd f1 l by AFUPDKEY_eq, whose right side *)
            (* has the variable f2 that its left side lacks; HOL4's simp uses such a rule as   *)
            (* the rewrite of the equation to T: the rule is applied by MATCH_MP_TAC)           *)
            BAS6SAUX_MATCH_GOALSUB_ABBREV_TAC "cf_IOx _ fs1 ==>> cf_IOx _ fs2 STAR cf_GC" THEN
            QSUFFICES_BY "fs1 = fs2" xsimpl THEN
            BAS6SAUX_UNABBREV_TAC ["fs1"; "fs2"] THEN
            MP_TAC (ISPEC `IO_fs_numchars fs'` llist_CASES) THEN STRIP_TAC THEN
            RFS[ARITH_LIN_ss; wfFS_def; liveFS_def; live_numchars_def] THEN
            PAIRARG_TAC THEN
            RFS[ARITH_LIN_ss; IO_fs_component_equality; AFUPDKEY_unchanged; fsFFI_fsupdate_def;
                LDROP_1] THEN
            RFS[ARITH_LIN_ss; AFUPDKEY_ALOOKUP; AFUPDKEY_o; AFUPDKEY_eq] THEN
            SIMP[ARITH_LIN_ss; AFUPDKEY_unchanged] THEN
            MATCH_MP_TAC AFUPDKEY_eq THEN
            REWRITE_TAC[FORALL_PAIR_THM; o_THM; PAIR_MAP_THM; I_THM; K_THM]]]]];
    xapp THEN cf_instantiate THEN xsimpl]);;
let _ = cf_save_spec "TextIOProof" "raw_input_IOFS_spec" raw_input_IOFS_spec;;

(* raw_input_spec (HOL4 lines 2227-2263) *)
let raw_input_spec = prove
 (`!fd fdv fs content pos off offv len lenv buf bufv.
     len + off <= LENGTH buf /\
     TextIOProof_INSTREAM fd fdv /\ ml_NUM off offv /\ ml_NUM len lenv /\
     fsFFI_get_file_content fs fd = SOME (content,pos) ==>
     get_mode fs fd = SOME ReadMode ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       TextIO_raw_input_v [fdv; bufv; offv; lenv]
       (STDIO fs STAR cf_W8ARRAY bufv buf)
       (POSTv nv. set_sep_cond (ml_NUM (MIN len (LENGTH content - pos)) nv /\
          LENGTH buf = LENGTH (insert_atI (TAKE len (DROP pos (MAP (word o ORD) content)))
                                          off buf)) STAR
          cf_W8ARRAY bufv (insert_atI (TAKE len (DROP pos (MAP (word o ORD) content)))
                                      off buf) STAR
          STDIO (fsFFI_fsupdate fs fd 0 (MIN (len + pos) (MAX pos (LENGTH content))) content))`,
  (* rw[STDIO_def] \\ xpull \\ `fd = 1 \/ fd = 2 ==> pos = LENGTH content` by (            *)
  (* fs[STD_streams_def] \\ fs[get_file_content_def] \\ pairarg_tac \\ fs[] \\              *)
  (* rpt(first_x_assum(qspec_then`fd`mp_tac)) \\ rw[] \\ fs[] \\ metis_tac[SOME_11]) \\    *)
  (* `pos = LENGTH content ==> MIN (len + pos) (MAX pos (LENGTH content)) = LENGTH content`   *)
  (* by simp[MAX_DEF,MIN_DEF] \\ simp[STD_streams_fsupdate] \\ xapp \\                       *)
  (* mp_tac(SYM (SPEC_ALL get_file_content_numchars)) \\ rw[] \\                             *)
  (* mp_tac(get_mode_with_numchars) \\ rw[] \\ instantiate \\ xsimpl \\                      *)
  (* simp[fsupdate_numchars] \\ rw[] \\ qexists_tac`THE (LDROP x ll)` \\ simp[fsupdate_def]  *)
  (* \\ fs[get_file_content_def, LENGTH_insert_atI, LENGTH_TAKE, LENGTH_TAKE_EQ] \\ xsimpl   *)
  (* (pairarg_tac on the triple: PAIRARG_TAC twice)                                          *)
  RW[ARITH_LIN_ss; STDIO_def] THEN xpull THEN
  QBY "fd = 1 \\/ fd = 2 ==> pos = LENGTH content"
    (RFS[ARITH_LIN_ss; STD_streams_def] THEN RFS[ARITH_LIN_ss; fsFFI_get_file_content_def] THEN
     PAIRARG_TAC THEN PAIRARG_TAC THEN RFS[ARITH_LIN_ss] THEN
     REPEAT (FIRST_X_ASSUM (QSPEC_THEN "fd" MP_TAC)) THEN RW[ARITH_LIN_ss] THEN
     RFS[ARITH_LIN_ss] THEN ASM_MESON_TAC[SOME_11]) THEN
  QBY "pos = LENGTH content ==> MIN (len + pos) (MAX pos (LENGTH content)) = LENGTH content"
    (SIMP[ARITH_LIN_ss; MAX_DEF; MIN_DEF]) THEN
  SIMP[ARITH_LIN_ss; STD_streams_fsupdate] THEN
  xapp THEN
  MP_TAC (SYM (SPEC_ALL get_file_content_numchars)) THEN RW[ARITH_LIN_ss] THEN
  MP_TAC get_mode_with_numchars THEN RW[ARITH_LIN_ss] THEN
  cf_instantiate THEN xsimpl THEN
  SIMP[ARITH_LIN_ss; fsupdate_numchars] THEN RW[ARITH_LIN_ss] THEN
  QEXISTS_TAC "THE (LDROP x ll)" THEN SIMP[ARITH_LIN_ss; fsFFI_fsupdate_def] THEN
  RFS[ARITH_LIN_ss; fsFFI_get_file_content_def; LENGTH_insert_atI; LENGTH_TAKE; LENGTH_TAKE_EQ] THEN
  xsimpl);;
let _ = cf_save_spec "TextIOProof" "raw_input_spec" raw_input_spec;;

(* HOL4: fs[take_drop_partition, GSYM DROP_DROP_T]; rich_list's             *)
(* take_drop_partition is not ported: TAKE_SUM                              *)
let take_drop_append = prove
 (`x < LENGTH (l:A list) /\ y < LENGTH l /\ z < LENGTH l /\ ~(y < x) ==>
   APPEND (TAKE x (DROP z l)) (TAKE (y - x) (DROP (x + z) l)) = TAKE y (DROP z l)`,
  STRIP_TAC THEN
  SUBGOAL_THEN `y = x + (y - x)` (fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [th]) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[TAKE_SUM; DROP_DROP_T]);;

(* openStdInSetBufferSize_spec (HOL4 lines 2273-2300) *)
let openStdInSetBufferSize_spec = prove
 (`!fs bsize bsizev (bactive:A).
     ml_NUM bsize bsizev ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       TextIO_openStdInSetBufferSize_v [bsizev]
       (IOFS fs)
       (POSTv is. TextIOProof_INSTREAM_BUFFERED_FD [] 0 is STAR IOFS fs)`,
  (* rpt strip_tac \\ xcf_with_def TextIO_openStdInSetBufferSize_v_def *)
  REPEAT STRIP_TAC THEN xcf_with_def (ml_prog_fetch "TextIO_openStdInSetBufferSize_v_def") THEN
  (* xlet_auto >- xsimpl (five times) *)
  REPLICATE_TAC 5 (xlet_auto THENL [xsimpl; ALL_TAC]) THEN
  (* xlet `POSTv wr1. REF_NUM wr1 4 STAR (W8ARRAY v' (REPLICATE (MIN 65535 (MAX (bsize+4)      *)
  (* 1028)) 48w)) STAR IOFS fs` >-(xref \\ fs[REF_NUM_def, MIN_DEF] \\ xsimpl)                *)
  xlet "POSTv wr1. REF_NUM wr1 4 STAR cf_W8ARRAY v' (REPLICATE (MIN 65535 (MAX (bsize + 4) 1028)) (word 48)) STAR IOFS fs" THENL
   [xref THEN RFS[ARITH_LIN_ss; REF_NUM_def; MIN_DEF] THEN xsimpl; ALL_TAC] THEN
  (* xlet `POSTv rr1. REF_NUM rr1 4 STAR REF_NUM wr1 4 STAR (W8ARRAY v' ..) STAR IOFS fs`      *)
  (* >-(xref \\ fs[REF_NUM_def,MIN_DEF] \\ xsimpl)                                            *)
  xlet "POSTv rr1. REF_NUM rr1 4 STAR REF_NUM wr1 4 STAR cf_W8ARRAY v' (REPLICATE (MIN 65535 (MAX (bsize + 4) 1028)) (word 48)) STAR IOFS fs" THENL
   [xref THEN RFS[ARITH_LIN_ss; REF_NUM_def; MIN_DEF] THEN xsimpl; ALL_TAC] THEN
  (* xcon \\ fs[INSTREAM_BUFFERED_FD_def] \\ xsimpl \\ map_every qexists_tac [`4`, `4`] \\ *)
  (* fs[instream_buffered_inv_def,MAX_DEF] \\ xsimpl \\                                     *)
  (* fs[INSTREAM_def,GSYM raw_stdIn_def,raw_stdin_v_thm]                                     *)
  xcon THEN RFS[ARITH_LIN_ss; TextIOProof_INSTREAM_BUFFERED_FD_def] THEN xsimpl THEN
  MAP_EVERY QEXISTS_TAC ["4"; "4"] THEN
  RFS[ARITH_LIN_ss; instream_buffered_inv_def; MAX_DEF] THEN xsimpl THEN
  RFS[ARITH_LIN_ss; TextIOProof_INSTREAM_def; GSYM raw_stdIn_def; tr_fetch "raw_stdin_v_thm"]);;
let _ = cf_save_spec "TextIOProof" "openStdInSetBufferSize_spec" openStdInSetBufferSize_spec;;

(* openStdIn_spec (HOL4 lines 2302-2314) *)
let openStdIn_spec = prove
 (`!fs uv.
     UNIT_TYPE one uv ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       TextIO_openStdIn_v [uv]
       (IOFS fs)
       (POSTv is. TextIOProof_INSTREAM_BUFFERED_FD [] 0 is STAR IOFS fs)`,
  (* rpt strip_tac \\ xcf_with_def TextIO_openStdIn_v_def \\ xmatch \\ fs[UNIT_TYPE_def] \\ *)
  (* conj_tac >- (xapp \\ fs[INT_NUM_EXISTS]) \\ EVAL_TAC \\ simp[]                         *)
  (* (HOL4's EVAL_TAC \\ simp[] on the side goal validate_pat ..: cfTacticsLib's              *)
  (* validate_pat_conv, the same evaluation, which HOL4's xmatch uses; INT_NUM_EXISTS is      *)
  (* HOL Light's INT_EXISTS_POS)                                                               *)
  REPEAT STRIP_TAC THEN xcf_with_def (ml_prog_fetch "TextIO_openStdIn_v_def") THEN
  xmatch THEN RFS[ARITH_LIN_ss; UNIT_TYPE_def] THEN CONJ_TAC THENL
   [xapp THEN RFS[ARITH_LIN_ss; INT_EXISTS_POS]; ALL_TAC] THEN
  CONV_TAC validate_pat_conv);;
let _ = cf_save_spec "TextIOProof" "openStdIn_spec" openStdIn_spec;;

(* STDIO version *)
(* openStdIn_STDIO_spec (HOL4 lines 2317-2327) *)
let openStdIn_STDIO_spec = prove
 (`!uv fs.
     UNIT_TYPE one uv ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       TextIO_openStdIn_v [uv]
       (STDIO fs)
       (POSTv is. TextIOProof_INSTREAM_BUFFERED_FD [] 0 is STAR STDIO fs)`,
  (* rw[STDIO_def] >> xpull >> xapp_spec openStdIn_spec >>                                  *)
  (* map_every qexists_tac [`emp`,`fs with numchars := ll`] >>                             *)
  (* xsimpl >> rw[] >> qexists_tac`ll` >> fs[openFileFS_fupd_numchars] >> xsimpl            *)
  RW[ARITH_LIN_ss; STDIO_def] THEN xpull THEN xapp_spec openStdIn_spec THEN
  MAP_EVERY QEXISTS_TAC ["set_sep_emp"; "IO_fs_numchars_fupd (combin_K ll) fs"] THEN
  xsimpl THEN RW[ARITH_LIN_ss] THEN QEXISTS_TAC "ll" THEN
  RFS[ARITH_LIN_ss; openFileFS_fupd_numchars] THEN xsimpl);;
let _ = cf_save_spec "TextIOProof" "openStdIn_STDIO_spec" openStdIn_STDIO_spec;;

(* openInSetBufferSize_spec (HOL4 lines 2329-2365) *)
let openInSetBufferSize_spec = prove
 (`!s sv fs bsize bsizev (bactive:A).
     FILENAME s sv /\
     ml_NUM bsize bsizev /\
     CARD (set_of_list (MAP FST (IO_fs_infds fs))) < MIN (IO_fs_maxFD fs) (256 EXP 8) ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       TextIO_openInSetBufferSize_v [sv; bsizev]
       (IOFS fs)
       (POSTve
          (\is. set_sep_cond (fsFFI_validFD (fsFFI_nextFD fs)
                                (fsFFI_openFileFS s fs ReadMode 0) /\
                              inFS_fname fs s) STAR
                TextIOProof_INSTREAM_BUFFERED_FD [] (fsFFI_nextFD fs) is STAR
                IOFS (fsFFI_openFileFS s fs ReadMode 0))
          (\e. set_sep_cond (BadFileName_exn e /\ ~inFS_fname fs s) STAR IOFS fs))`,
  (* rpt strip_tac \\ xcf_with_def TextIO_openInSetBufferSize_v_def *)
  REPEAT STRIP_TAC THEN xcf_with_def (ml_prog_fetch "TextIO_openInSetBufferSize_v_def") THEN
  (* xlet_auto >- xsimpl >- (xsimpl) (the let of a POSTve spec: three goals; HOL4's DB order *)
  (* takes raw_openIn_spec, the registry's case-sensitive order would take                 *)
  (* raw_openIn_STDIO_spec of p1 first: the spec is named)                                   *)
  xlet_auto_spec (Some raw_openIn_spec) THENL [xsimpl; xsimpl; ALL_TAC] THEN
  (* xlet_auto >- xsimpl (five times) *)
  REPLICATE_TAC 5 (xlet_auto THENL [xsimpl; ALL_TAC]) THEN
  (* xlet `POSTv wr1. REF_NUM wr1 4 STAR (W8ARRAY v'' (REPLICATE (MIN 65535 (MAX (bsize+4)     *)
  (* 1028)) 48w)) STAR IOFS (openFileFS s fs ReadMode 0)` >-(xref \\ fs[REF_NUM_def, MIN_DEF] *)
  (* \\ xsimpl)                                                                              *)
  xlet "POSTv wr1. REF_NUM wr1 4 STAR cf_W8ARRAY v'' (REPLICATE (MIN 65535 (MAX (bsize + 4) 1028)) (word 48)) STAR IOFS (fsFFI_openFileFS s fs ReadMode 0)" THENL
   [xref THEN RFS[ARITH_LIN_ss; REF_NUM_def; MIN_DEF] THEN xsimpl; ALL_TAC] THEN
  (* xlet `POSTv rr1. REF_NUM rr1 4 STAR REF_NUM wr1 4 STAR (W8ARRAY v'' ..) STAR IOFS ..`     *)
  (* >-(xref \\ fs[REF_NUM_def,MIN_DEF] \\ xsimpl)                                            *)
  xlet "POSTv rr1. REF_NUM rr1 4 STAR REF_NUM wr1 4 STAR cf_W8ARRAY v'' (REPLICATE (MIN 65535 (MAX (bsize + 4) 1028)) (word 48)) STAR IOFS (fsFFI_openFileFS s fs ReadMode 0)" THENL
   [xref THEN RFS[ARITH_LIN_ss; REF_NUM_def; MIN_DEF] THEN xsimpl; ALL_TAC] THEN
  (* xcon \\ fs[INSTREAM_BUFFERED_FD_def] \\ xsimpl \\ map_every qexists_tac [`4`, `4`] \\ *)
  (* fs[instream_buffered_inv_def,MAX_DEF] \\ xsimpl                                         *)
  xcon THEN RFS[ARITH_LIN_ss; TextIOProof_INSTREAM_BUFFERED_FD_def] THEN xsimpl THEN
  MAP_EVERY QEXISTS_TAC ["4"; "4"] THEN
  RFS[ARITH_LIN_ss; instream_buffered_inv_def; MAX_DEF] THEN xsimpl);;
let _ = cf_save_spec "TextIOProof" "openInSetBufferSize_spec" openInSetBufferSize_spec;;

(* openIn_spec (HOL4 lines 2367-2385) *)
let openIn_spec = prove
 (`!s sv fs.
     FILENAME s sv /\
     CARD (set_of_list (MAP FST (IO_fs_infds fs))) < MIN (IO_fs_maxFD fs) (256 EXP 8) ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       TextIO_openIn_v [sv]
       (IOFS fs)
       (POSTve
          (\is. set_sep_cond (fsFFI_validFD (fsFFI_nextFD fs)
                                (fsFFI_openFileFS s fs ReadMode 0) /\
                              inFS_fname fs s) STAR
                TextIOProof_INSTREAM_BUFFERED_FD [] (fsFFI_nextFD fs) is STAR
                IOFS (fsFFI_openFileFS s fs ReadMode 0))
          (\e. set_sep_cond (BadFileName_exn e /\ ~inFS_fname fs s) STAR IOFS fs))`,
  (* rpt strip_tac \\ xcf_with_def TextIO_openIn_v_def \\ xapp \\ fs[INT_NUM_EXISTS]   *)
  (* (HOL4's int_arith INT_NUM_EXISTS is HOL Light's INT_EXISTS_POS)                     *)
  REPEAT STRIP_TAC THEN xcf_with_def (ml_prog_fetch "TextIO_openIn_v_def") THEN
  xapp THEN RFS[ARITH_LIN_ss; INT_EXISTS_POS]);;
let _ = cf_save_spec "TextIOProof" "openIn_spec" openIn_spec;;

(* STDIO version *)
(* openIn_STDIO_spec (HOL4 lines 2388-2407) *)
let openIn_STDIO_spec = prove
 (`!s sv fs.
     FILENAME s sv /\
     CARD (set_of_list (MAP FST (IO_fs_infds fs))) < MIN (IO_fs_maxFD fs) (256 EXP 8) ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       TextIO_openIn_v [sv]
       (STDIO fs)
       (POSTve
          (\is. set_sep_cond (fsFFI_validFD (fsFFI_nextFD fs)
                                (fsFFI_openFileFS s fs ReadMode 0) /\
                              inFS_fname fs s) STAR
                TextIOProof_INSTREAM_BUFFERED_FD [] (fsFFI_nextFD fs) is STAR
                STDIO (fsFFI_openFileFS s fs ReadMode 0))
          (\e. set_sep_cond (BadFileName_exn e /\ ~inFS_fname fs s) STAR STDIO fs))`,
  (* rw[STDIO_def] >> xpull >> xapp_spec openIn_spec >>                                     *)
  (* map_every qexists_tac [`emp`,`s`,`fs with numchars := ll`] >>                         *)
  (* xsimpl >> rw[] >> qexists_tac`ll` >> fs[openFileFS_fupd_numchars] >> xsimpl >> rw[] >> *)
  (* fs[nextFD_numchars,nextFD_numchars,openFileFS_fupd_numchars,STD_streams_openFileFS] >> *)
  (* fs[GSYM validFD_numchars,GSYM openFileFS_fupd_numchars,inFS_fname_numchars] \\ xsimpl *)
  RW[ARITH_LIN_ss; STDIO_def] THEN xpull THEN xapp_spec openIn_spec THEN
  MAP_EVERY QEXISTS_TAC ["set_sep_emp"; "s"; "IO_fs_numchars_fupd (combin_K ll) fs"] THEN
  xsimpl THEN RW[ARITH_LIN_ss] THEN QEXISTS_TAC "ll" THEN
  RFS[ARITH_LIN_ss; openFileFS_fupd_numchars] THEN xsimpl THEN RW[ARITH_LIN_ss] THEN
  RFS[ARITH_LIN_ss; nextFD_numchars; nextFD_numchars; openFileFS_fupd_numchars;
      STD_streams_openFileFS] THEN
  RFS[ARITH_LIN_ss; GSYM validFD_numchars; GSYM openFileFS_fupd_numchars; inFS_fname_numchars] THEN
  xsimpl);;
let _ = cf_save_spec "TextIOProof" "openIn_STDIO_spec" openIn_STDIO_spec;;

(* closeIn_spec (HOL4 lines 2409-2423) *)
let closeIn_spec = prove
 (`!fd fs.
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       TextIO_closeIn_v [is]
       (IOFS fs STAR TextIOProof_INSTREAM_BUFFERED_FD bactive fd is)
       (POSTve
          (\u. set_sep_cond (UNIT_TYPE one u /\ validFileFD fd (IO_fs_infds fs)) STAR
               IOFS (IO_fs_infds_fupd (ADELKEY fd) fs))
          (\e. set_sep_cond (InvalidFD_exn e /\ ~validFileFD fd (IO_fs_infds fs)) STAR
               IOFS fs))`,
  (* rpt strip_tac \\ xcf_with_def TextIO_closeIn_v_def \\ simp[INSTREAM_BUFFERED_FD_def] \\  *)
  (* xpull \\ xmatch \\ xapp_spec raw_closeIn_spec \\ asm_exists_tac \\                     *)
  (* CONV_TAC (SWAP_EXISTS_CONV) \\ qexists_tac `fs` \\ xsimpl (HOL4 SWAP_EXISTS_CONV: the  *)
  (* top-level rewrite with SWAP_EXISTS_THM)                                              *)
  REPEAT STRIP_TAC THEN xcf_with_def (ml_prog_fetch "TextIO_closeIn_v_def") THEN
  SIMP[ARITH_LIN_ss; TextIOProof_INSTREAM_BUFFERED_FD_def] THEN xpull THEN xmatch THEN
  xapp_spec raw_closeIn_spec THEN ASM_EXISTS_TAC THEN
  CONV_TAC (GEN_REWRITE_CONV I [SWAP_EXISTS_THM]) THEN
  QEXISTS_TAC "fs" THEN xsimpl);;
let _ = cf_save_spec "TextIOProof" "closeIn_spec" closeIn_spec;;

(* closeIn_STDIO_spec (HOL4 lines 2425-2443) *)
let closeIn_STDIO_spec = prove
 (`!fd fs.
     fd >= 3 /\ fd <= IO_fs_maxFD fs ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       TextIO_closeIn_v [is]
       (STDIO fs STAR TextIOProof_INSTREAM_BUFFERED_FD bactive fd is)
       (POSTve
          (\u. set_sep_cond (UNIT_TYPE one u /\ validFileFD fd (IO_fs_infds fs)) STAR
               STDIO (IO_fs_infds_fupd (ADELKEY fd) fs))
          (\e. set_sep_cond (InvalidFD_exn e /\ ~validFileFD fd (IO_fs_infds fs)) STAR
               STDIO fs))`,
  (* rw[STDIO_def] >> xpull >> xapp_spec closeIn_spec >>                                    *)
  (* map_every qexists_tac [`emp`,`fs with numchars := ll`,`fd`, `bactive`] >>             *)
  (* xsimpl >> rw[] >> qexists_tac`ll` >> fs[validFileFD_def] >> xsimpl >>                  *)
  (* fs[STD_streams_def,ALOOKUP_ADELKEY] \\ Cases_on`fd = 0` \\ fs[] \\ Cases_on`fd = 1` \\ *)
  (* fs[] \\ Cases_on`fd = 2` \\ fs[] \\ metis_tac[]                                         *)
  RW[ARITH_LIN_ss; STDIO_def] THEN xpull THEN xapp_spec closeIn_spec THEN
  MAP_EVERY QEXISTS_TAC ["set_sep_emp"; "IO_fs_numchars_fupd (combin_K ll) fs"; "fd"; "bactive"] THEN
  xsimpl THEN RW[ARITH_LIN_ss] THEN QEXISTS_TAC "ll" THEN RFS[ARITH_LIN_ss; validFileFD_def] THEN
  xsimpl THEN RFS[ARITH_LIN_ss; STD_streams_def; ALOOKUP_ADELKEY] THEN
  QCASES_ON "fd = 0" THEN RFS[ARITH_LIN_ss] THEN QCASES_ON "fd = 1" THEN RFS[ARITH_LIN_ss] THEN
  QCASES_ON "fd = 2" THEN RFS[ARITH_LIN_ss] THEN ASM_MESON_TAC[]);;
let _ = cf_save_spec "TextIOProof" "closeIn_STDIO_spec" closeIn_STDIO_spec;;

let take_fromI_def = cake_def
  `take_fromI n (l:A list) i = TAKE n (DROP i l)`;;

let LENGTH_take_fromI = prove
 (`(n <= LENGTH (l:A list) - i ==> LENGTH (take_fromI n l i) = n) /\
   (LENGTH l - i <= n ==> LENGTH (take_fromI n l i) = LENGTH l - i)`,
  FS[take_fromI_def; TAKE_LENGTH_TOO_LONG]);;

let explode_fromI_def = cake_def
  `explode_fromI n (content:char list) pos =
     (take_fromI n (MAP (word o ORD) content) pos : byte list)`;;

let LENGTH_explode_fromI = prove
 (`(n <= LENGTH l - i ==> LENGTH (explode_fromI n l i) = n) /\
   (LENGTH l - i <= n ==> LENGTH (explode_fromI n l i) = LENGTH l - i)`,
  FS[explode_fromI_def; LENGTH_take_fromI]);;

(* refillBuffer_with_read_spec (HOL4 lines 2468-2539) *)
(* HOL4 integerTheory's INT_ADD_CALCULATE (HOL4's INT_SUB_CALCULATE is HOL Light's INT_SUB) *)
let CFT3AUX_INT_ADD_CALCULATE = prove
 (`!p:int n m.
     (&0 + p = p) /\ (p + &0 = p) /\
     ((&n:int) + &m = &(n + m)) /\
     ((&n:int) + -- &m = if m <= n then &(n - m) else -- &(m - n)) /\
     (-- (&n:int) + &m = if n <= m then &(m - n) else -- &(n - m)) /\
     (-- (&n:int) + -- &m = -- &(n + m))`,
  let tac = COND_CASES_TAC THEN
    TRY (FIRST_ASSUM (ASSUME_TAC o MATCH_MP (ARITH_RULE `~(m <= n) ==> n <= m:num`))) THEN
    ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB] THEN INT_ARITH_TAC in
  REPEAT GEN_TAC THEN REWRITE_TAC[INT_ADD_LID; INT_ADD_RID; INT_OF_NUM_ADD] THEN
  REPEAT CONJ_TAC THENL [tac; tac; REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC]);;

let refillBuffer_with_read_spec = prove
 (`!fd fdv fs content pos.
     is = Conv instreambuffered_con_stamp [fdv; rr; wr; isbuff] /\
     fsFFI_get_file_content fs fd = SOME (content,pos) ==>
     get_mode fs fd = SOME ReadMode ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       TextIO_refillBuffer_with_read_v [is]
       (IOFS fs STAR TextIOProof_INSTREAM_BUFFERED_BL_FD bcontent bactive fd is)
       (POSTv wv. SEP_EXISTS (nr:num) h4 rest.
          set_sep_cond (ml_NUM nr wv /\
                        LENGTH bcontent =
                          LENGTH (CONS (word 0) (CONS (word (nr DIV 256))
                                    (CONS (word nr) (CONS h4 rest)))) /\
                        (nr = 0 <=> fsFFIProps_eof fd fs = SOME T) /\
                        (nr = 0 <=> ~(pos < LENGTH content)) /\
                        nr = LENGTH (explode_fromI nr content pos) /\
                        nr <= LENGTH content - pos) STAR
          TextIOProof_INSTREAM_BUFFERED_BL_FD
            (CONS (word 0) (CONS (word (nr DIV 256)) (CONS (word nr) (CONS h4 rest))))
            (explode_fromI nr content pos) fd is STAR
          IOFS (fsFFI_bumpFD fd fs nr))`,
  (* rpt strip_tac \\ xcf_with_def TextIO_refillBuffer_with_read_v_def \\                  *)
  (* fs[explode_fromI_def, take_fromI_def] \\ reverse(Cases_on`pos <= LENGTH content`)     *)
  (* >-(..) >-(..): the second block of HOL4 (pos <= LENGTH content) first here             *)
  REPEAT STRIP_TAC THEN xcf_with_def (ml_prog_fetch "TextIO_refillBuffer_with_read_v_def") THEN
  RFS[ARITH_LIN_ss; explode_fromI_def; take_fromI_def] THEN
  QCASES_ON "pos <= LENGTH content" THENL
   [(* imp_res_tac get_file_content_eof \\ rfs[] \\ fs[IOFS_def, INSTREAM_BUFFERED_BL_FD_def,   *)
    (* instream_buffered_inv_def] \\ xpull \\ xmatch \\ (the first lets and the cases on       *)
    (* bcontent as in the other block)                                                        *)
    IMP_RES_TAC get_file_content_eof THEN FS[ARITH_LIN_ss] THEN
    RFS[ARITH_LIN_ss; IOFS_def; TextIOProof_INSTREAM_BUFFERED_BL_FD_def; instream_buffered_inv_def] THEN
    xpull THEN xmatch THEN
    xlet_auto THENL [xsimpl; ALL_TAC] THEN xlet_auto THENL [xsimpl; ALL_TAC] THEN
    RFS[ARITH_LIN_ss; TextIOProof_INSTREAM_def] THEN xlet_auto THENL [xsimpl; ALL_TAC] THEN
    RFS[ARITH_LIN_ss; get_in_def] THEN QBY "TextIOProof_FD fd sv" (RFS[ARITH_LIN_ss; TextIOProof_FD_def]) THEN
    NAMED_CASES_ON "bcontent" [""; "h t"] THEN RFS[ARITH_LIN_ss] THEN BAS6SAUX_CLEAN_ASM_TAC THEN
    MATCH_GOALSUB_RENAME_TAC "CONS h1 t" THEN
    NAMED_CASES_ON "t" [""; "h t"] THEN RFS[ARITH_LIN_ss] THEN BAS6SAUX_CLEAN_ASM_TAC THEN
    MATCH_GOALSUB_RENAME_TAC "CONS h1 (CONS h2 t)" THEN
    NAMED_CASES_ON "t" [""; "h t"] THEN RFS[ARITH_LIN_ss] THEN BAS6SAUX_CLEAN_ASM_TAC THEN
    MATCH_GOALSUB_RENAME_TAC "CONS h1 (CONS h2 (CONS h3 t))" THEN
    NAMED_CASES_ON "t" [""; "h t"] THEN RFS[ARITH_LIN_ss] THEN BAS6SAUX_CLEAN_ASM_TAC THEN
    MATCH_GOALSUB_RENAME_TAC "CONS h1 (CONS h2 (CONS h3 (CONS h4 t)))" THEN
    (* xlet_auto >-(xsimpl \\ rpt strip_tac \\ qexists_tac `x` \\ xsimpl) \\ xsimpl \\         *)
    (* xlet_auto >- xsimpl \\ fs[REF_NUM_def] \\ xpull \\ xlet_auto >- xsimpl (three times)    *)
    xlet_auto THENL [xsimpl THEN REPEAT STRIP_TAC THEN QEXISTS_TAC "x" THEN xsimpl; ALL_TAC; ALL_TAC] THEN
    xsimpl THEN
    xlet_auto THENL [xsimpl; ALL_TAC] THEN RFS[ARITH_LIN_ss; REF_NUM_def] THEN xpull THEN
    REPLICATE_TAC 3 (xlet_auto THENL [xsimpl; ALL_TAC]) THEN
    (* xapp \\ xsimpl \\ fs[NUM_def] \\ qexists_tac `&(nr + 4)` \\ fs[] \\ rpt strip_tac \\      *)
    (* qabbrev_tac `buff_size = SUC (SUC (SUC (SUC (LENGTH t))))` \\                            *)
    (* map_every qexists_tac [`nr`,`&(nr+4)`] \\ xsimpl \\ fs[INT_SUB_CALCULATE,               *)
    (* INT_ADD_CALCULATE] \\ fs[MAP_TAKE, TAKE_APPEND1, MAP_DROP, TAKE_TAKE]                   *)
    (* (the second existential is the num w of REF_NUM here, so HOL4's &(nr+4) is nr + 4;      *)
    (* INT_SUB_CALCULATE is HOL Light's INT_SUB, INT_ADD_CALCULATE is CFT3AUX_INT_ADD_CALCULATE) *)
    xapp THEN xsimpl THEN RFS[ARITH_LIN_ss; ml_NUM_def] THEN
    QEXISTS_TAC "&(nr + 4)" THEN RFS[ARITH_LIN_ss] THEN REPEAT STRIP_TAC THEN
    BAS6SAUX_QPAT_ABBREV_TAC "buff_size = SUC (SUC (SUC (SUC (LENGTH t))))" THEN
    MAP_EVERY QEXISTS_TAC ["nr"; "nr + 4"] THEN xsimpl THEN
    RFS[ARITH_LIN_ss; INT_SUB; CFT3AUX_INT_ADD_CALCULATE] THEN
    RFS[ARITH_LIN_ss; MAP_TAKE; TAKE_APPEND1; MAP_DROP; TAKE_TAKE];
    (* imp_res_tac get_file_content_eof \\ rfs[] \\ fs[MAX_DEF, MIN_DEF, IOFS_def,        *)
    (* INSTREAM_BUFFERED_BL_FD_def, instream_buffered_inv_def] \\ xpull \\ xmatch \\        *)
    (* xlet_auto >- xsimpl \\ xlet_auto >- xsimpl \\ fs[INSTREAM_def] \\ xlet_auto >- xsimpl *)
    (* \\ fs[get_in_def] \\ `FD fd sv` by fs[FD_def]                                       *)
    IMP_RES_TAC get_file_content_eof THEN FS[ARITH_LIN_ss] THEN
    RFS[ARITH_LIN_ss; MAX_DEF; MIN_DEF; IOFS_def; TextIOProof_INSTREAM_BUFFERED_BL_FD_def;
        instream_buffered_inv_def] THEN
    xpull THEN xmatch THEN
    xlet_auto THENL [xsimpl; ALL_TAC] THEN xlet_auto THENL [xsimpl; ALL_TAC] THEN
    RFS[ARITH_LIN_ss; TextIOProof_INSTREAM_def] THEN xlet_auto THENL [xsimpl; ALL_TAC] THEN
    RFS[ARITH_LIN_ss; get_in_def] THEN QBY "TextIOProof_FD fd sv" (RFS[ARITH_LIN_ss; TextIOProof_FD_def]) THEN
    (* Cases_on `bcontent` >> fs[] >> qmatch_goalsub_rename_tac`h1::t` (and three more)    *)
    (* (in the kit, the renames after a case split need BAS6SAUX_CLEAN_ASM_TAC)              *)
    NAMED_CASES_ON "bcontent" [""; "h t"] THEN RFS[ARITH_LIN_ss] THEN BAS6SAUX_CLEAN_ASM_TAC THEN
    MATCH_GOALSUB_RENAME_TAC "CONS h1 t" THEN
    NAMED_CASES_ON "t" [""; "h t"] THEN RFS[ARITH_LIN_ss] THEN BAS6SAUX_CLEAN_ASM_TAC THEN
    MATCH_GOALSUB_RENAME_TAC "CONS h1 (CONS h2 t)" THEN
    NAMED_CASES_ON "t" [""; "h t"] THEN RFS[ARITH_LIN_ss] THEN BAS6SAUX_CLEAN_ASM_TAC THEN
    MATCH_GOALSUB_RENAME_TAC "CONS h1 (CONS h2 (CONS h3 t))" THEN
    NAMED_CASES_ON "t" [""; "h t"] THEN RFS[ARITH_LIN_ss] THEN BAS6SAUX_CLEAN_ASM_TAC THEN
    MATCH_GOALSUB_RENAME_TAC "CONS h1 (CONS h2 (CONS h3 (CONS h4 t)))" THEN
    (* xlet_auto>- xsimpl \\ xsimpl \\ xsimpl (the POSTve let of read_into: three goals;    *)
    (* the kit's one-point rule does not reach x = 0 behind the                               *)
    (* antecedent ml_NUM x v, which HOL4's xsimpl unwinds: RW after xsimpl)                    *)
    xlet_auto THENL [xsimpl THEN RW[ARITH_LIN_ss]; ALL_TAC; ALL_TAC] THEN xsimpl THEN xsimpl THEN
    (* fs[REF_NUM_def] \\ xpull \\ xlet_auto >- xsimpl (four times)                            *)
    RFS[ARITH_LIN_ss; REF_NUM_def] THEN xpull THEN
    REPLICATE_TAC 4 (xlet_auto THENL [xsimpl; ALL_TAC]) THEN
    (* xapp \\ xsimpl \\ qexists_tac `4` \\ rpt strip_tac >- fs[NUM_def] \\ fs[NUM_def] \\  *)
    (* map_every qexists_tac [`4`] \\ fs[] (HOL4's int 4 is &4 in HOL Light; HOL4's srw_ss     *)
    (* has integerTheory's INT_SUB_REFL)                                                      *)
    xapp THEN xsimpl THEN
    QEXISTS_TAC "&4" THEN REPEAT STRIP_TAC THENL [RFS[ARITH_LIN_ss; ml_NUM_def]; ALL_TAC] THEN
    RFS[ARITH_LIN_ss; ml_NUM_def] THEN
    MAP_EVERY QEXISTS_TAC ["4"] THEN RFS[ARITH_LIN_ss; INT_SUB_REFL]]);;
let _ = cf_save_spec "TextIOProof" "refillBuffer_with_read_spec" refillBuffer_with_read_spec;;

(* HOL4: the vals eq_v_thm, eq_num_v_thm, neq_v_thm, neq_char_v_thm (the     *)
(* translator's certificates of = and <> of mlbasicsProg, instantiated for   *)
(* num and char), for the specifications below                              *)
let eq_v_thm = tr_fetch "eq_v_thm";;
let eq_num_v_thm = MATCH_MP (DISCH_ALL eq_v_thm) (CONJUNCT1 EqualityType_NUM_BOOL);;

let neq_v_thm = tr_fetch "neq_v_thm";;
let neq_char_v_thm = MATCH_MP (DISCH_ALL neq_v_thm)
  ((CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) EqualityType_NUM_BOOL);;

(* input1_aux_spec (HOL4 lines 2548-2616) *)
(* HOL4 rich_list's SEG_SEG (not in hol4/rich_list.ml) *)
let CFT3AUX_SEG_SEG = prove
 (`!n1 m1 n2 m2 (l:A list).
     n1 + m1 <= LENGTH l /\ n2 + m2 <= n1 ==>
     SEG n2 m2 (SEG n1 m1 l) = SEG n2 (m1 + m2) l`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SEG_DEF; DROP_TAKE; DROP_DROP_T] THEN
  REWRITE_TAC[ARITH_RULE `m2 + m1 = m1 + m2:num`] THEN
  MP_TAC (ISPECL [`n1 - m2:num`; `DROP (m1 + m2) (l:A list)`] TAKE_TAKE) THEN
  REWRITE_TAC[LENGTH_DROP] THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN (MP_TAC o SPEC `n2:num`) THEN ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]]);;

let input1_aux_spec = prove
 (CASE_TERM
  `cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
     TextIO_input1_aux_v [is]
     (TextIOProof_INSTREAM_BUFFERED_BL_FD_RW bcontent bactive fd r w is)
     (POSTv chv. SEP_EXISTS (cs:A).
        match bactive with
          [] -> set_sep_cond (OPTION_TYPE ml_CHAR NONE chv) STAR
                TextIOProof_INSTREAM_BUFFERED_BL_FD_RW bcontent bactive fd r w is
        | CONS c cs ->
                set_sep_cond (OPTION_TYPE ml_CHAR (SOME ((CHR o val) c)) chv) STAR
                TextIOProof_INSTREAM_BUFFERED_BL_FD_RW bcontent cs fd (r + 1) w is)`,
  (* rpt strip_tac \\ xcf_with_def TextIO_input1_aux_v_def \\                              *)
  (* fs[INSTREAM_BUFFERED_BL_FD_RW_def, REF_NUM_def] \\ xpull \\ xmatch \\                 *)
  (* xlet_auto >- xsimpl \\ xlet_auto >- xsimpl                                              *)
  REPEAT STRIP_TAC THEN xcf_with_def (ml_prog_fetch "TextIO_input1_aux_v_def") THEN
  RFS[ARITH_LIN_ss; TextIOProof_INSTREAM_BUFFERED_BL_FD_RW_def; REF_NUM_def] THEN xpull THEN
  xmatch THEN xlet_auto THENL [xsimpl; ALL_TAC] THEN xlet_auto THENL [xsimpl; ALL_TAC] THEN
  (* xlet `POSTv bv. & (BOOL (w = r) bv) STAR INSTREAM_BUFFERED_BL_FD_RW bcontent bactive fd  *)
  (* r w is` >-(xapp_spec eq_num_v_thm \\ fs[INT_NUM_EXISTS] \\ CONV_TAC (SWAP_EXISTS_CONV) *)
  (* \\ rpt (asm_exists_tac \\ xsimpl) \\ simp[INSTREAM_BUFFERED_BL_FD_RW_def, REF_NUM_def] *)
  (* \\ xsimpl \\ rpt strip_tac \\ asm_exists_tac \\ xsimpl)                                *)
  xlet "POSTv bv. set_sep_cond (ml_BOOL (w = r) bv) STAR TextIOProof_INSTREAM_BUFFERED_BL_FD_RW bcontent bactive fd r w is" THENL
   [xapp_spec eq_num_v_thm THEN RFS[ARITH_LIN_ss; INT_EXISTS_POS] THEN
    CONV_TAC (GEN_REWRITE_CONV I [SWAP_EXISTS_THM]) THEN REPEAT (ASM_EXISTS_TAC THEN xsimpl) THEN
    SIMP[ARITH_LIN_ss; TextIOProof_INSTREAM_BUFFERED_BL_FD_RW_def; REF_NUM_def] THEN
    xsimpl THEN REPEAT STRIP_TAC THEN ASM_EXISTS_TAC THEN xsimpl;
    ALL_TAC] THEN
  xif THENL
   [(* fs[INSTREAM_BUFFERED_BL_FD_RW_def, REF_NUM_def, instream_buffered_inv_def] \\ xpull \\  *)
    (* xcon \\ `r = w` by fs[] \\ `TAKE (w - r) (DROP r bcontent) = []` by fs[LENGTH_TAKE] \\ *)
    (* rw[] >-(xsimpl \\ fs[std_preludeTheory.OPTION_TYPE_def])                               *)
    RFS[ARITH_LIN_ss; TextIOProof_INSTREAM_BUFFERED_BL_FD_RW_def; REF_NUM_def; instream_buffered_inv_def] THEN
    xpull THEN xcon THEN QBY "r = w" (RFS[ARITH_LIN_ss]) THEN
    QBY "TAKE (w - r) (DROP r bcontent) = []" (RFS[ARITH_LIN_ss; LENGTH_TAKE]) THEN
    RW[ARITH_LIN_ss] THENL [xsimpl THEN RFS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"]];
    (* simp[INSTREAM_BUFFERED_BL_FD_RW_def, REF_NUM_def] \\ xpull \\ gvs[] \\                *)
    (* xlet_auto >- xsimpl \\ xlet_auto >- xsimpl \\                                            *)
    (* xlet_auto >- (xsimpl \\ fs[instream_buffered_inv_def]) \\ xlet_auto >- xsimpl \\ fs [] *)
    SIMP[ARITH_LIN_ss; TextIOProof_INSTREAM_BUFFERED_BL_FD_RW_def; REF_NUM_def] THEN xpull THEN
    GVS[ARITH_LIN_ss] THEN
    xlet_auto THENL [xsimpl; ALL_TAC] THEN xlet_auto THENL [xsimpl; ALL_TAC] THEN
    xlet_auto THENL [xsimpl THEN RFS[ARITH_LIN_ss; instream_buffered_inv_def]; ALL_TAC] THEN
    xlet_auto THENL [xsimpl; ALL_TAC] THEN RFS[ARITH_LIN_ss] THEN
    (* xapp \\ `bactive <> []` by (fs[instream_buffered_inv_def] \\ fs[DROP_NIL]) \\ xsimpl \\ *)
    (* asm_exists_tac \\ fs [CharProgTheory.some_char_thm] \\ CASE_TAC >-(fs[]) >-(..)           *)
    (* (HOL4's CASE_TAC on case bactive of: Cases_on bactive, HOL4's names h t)                  *)
    xapp THEN
    QBY "~(bactive = [])" (RFS[ARITH_LIN_ss; instream_buffered_inv_def] THEN RFS[ARITH_LIN_ss; DROP_NIL]) THEN
    xsimpl THEN ASM_EXISTS_TAC THEN RFS[ARITH_LIN_ss; some_char_thm] THEN
    NAMED_CASES_ON "bactive" [""; "h t"] THENL
     [RFS[ARITH_LIN_ss];
      (* xsimpl \\ fs[instream_buffered_inv_def, std_preludeTheory.OPTION_TYPE_def] \\ xsimpl \\ *)
      (* ntac 2 strip_tac \\ fs [] \\ reverse conj_tac >-(..) >-(..)                            *)
      xsimpl THEN RFS[ARITH_LIN_ss; instream_buffered_inv_def; tr_fetch "OPTION_TYPE_def"] THEN xsimpl THEN
      REPLICATE_TAC 2 STRIP_TAC THEN RFS[ARITH_LIN_ss] THEN
      CONJ_TAC THENL
       [(* `[h] = TAKE 1 (TAKE (w-r) (DROP r bcontent))` by (..) \\ `1 <= w-r` by (..) \\         *)
        (* `[h] = TAKE 1 (DROP r bcontent)` by fs[LENGTH_TAKE,TAKE_TAKE] \\ `r < LENGTH bcontent` *)
        (* by fs[] \\ `[EL r bcontent] = TAKE 1 (DROP r bcontent)` by fs[TAKE1_DROP] \\           *)
        (* Cases_on `TAKE 1 (DROP r bcontent)` >-fs[] >-(`h = h'` by fs[] \\                       *)
        (* `EL r bcontent = h` by fs[] \\ fs[]) (Cases_on these terms with HOL4's names h' t')       *)
        QBY "[h] = TAKE 1 (TAKE (w - r) (DROP r bcontent))"
          (QBY "CONS h t = TAKE (w - r) (DROP r bcontent)" (RFS[ARITH_LIN_ss]) THEN
           NAMED_CASES_ON "TAKE (w - r) (DROP r bcontent)" [""; "h' t'"] THENL
            [RFS[ARITH_LIN_ss; DROP_NIL];
             QBY "h' = h" (RFS[ARITH_LIN_ss]) THEN RFS[ARITH_LIN_ss; TAKE]]) THEN
        QBY "1 <= w - r"
          (NAMED_CASES_ON "TAKE (w - r) (DROP r bcontent)" [""; "h' t'"] THENL
            [RFS[ARITH_LIN_ss]; RFS[ARITH_LIN_ss; LENGTH_TAKE; NOT_NIL_EQ_LENGTH_NOT_0]]) THEN
        QBY "[h] = TAKE 1 (DROP r bcontent)" (RFS[ARITH_LIN_ss; LENGTH_TAKE; TAKE_TAKE]) THEN
        QBY "r < LENGTH bcontent" (RFS[ARITH_LIN_ss]) THEN
        QBY "[EL r bcontent] = TAKE 1 (DROP r bcontent)" (RFS[ARITH_LIN_ss; TAKE1_DROP]) THEN
        NAMED_CASES_ON "TAKE 1 (DROP r bcontent)" [""; "h' t'"] THENL
         [RFS[ARITH_LIN_ss];
          QBY "h = h'" (RFS[ARITH_LIN_ss]) THEN QBY "EL r bcontent = h" (RFS[ARITH_LIN_ss]) THEN
          RFS[ARITH_LIN_ss]];
        (* `h::t = (TAKE (w - r) (DROP r bcontent))` by fs[] \\ `t = DROP 1 (TAKE (w - r)       *)
        (* (DROP r bcontent))` by (Cases_on `(TAKE (w - r) (DROP r bcontent))` >-fs[] >-(`t' = t`  *)
        (* by fs[] \\ EVAL_TAC \\ fs[])) \\ fs[DROP_SEG, TAKE_SEG, SEG_SEG] (EVAL_TAC: DROP_DEF)  *)
        QBY "CONS h t = TAKE (w - r) (DROP r bcontent)" (RFS[ARITH_LIN_ss]) THEN
        QBY "t = DROP 1 (TAKE (w - r) (DROP r bcontent))"
          (NAMED_CASES_ON "TAKE (w - r) (DROP r bcontent)" [""; "h' t'"] THENL
            [RFS[ARITH_LIN_ss];
             QBY "t' = t" (RFS[ARITH_LIN_ss]) THEN RFS[ARITH_LIN_ss; DROP_DEF]]) THEN
        RFS[ARITH_LIN_ss; DROP_SEG; TAKE_SEG; CFT3AUX_SEG_SEG]]]]);;
let _ = cf_save_spec "TextIOProof" "input1_aux_spec" input1_aux_spec;;

(* peekChar_aux_spec (HOL4 lines 2618-2678) *)
let peekChar_aux_spec = prove
 (CASE_TERM
  `cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
     TextIO_peekChar_aux_v [is]
     (TextIOProof_INSTREAM_BUFFERED_BL_FD_RW bcontent bactive fd r w is)
     (POSTv chv. SEP_EXISTS (cs:A).
        match bactive with
          [] -> set_sep_cond (OPTION_TYPE ml_CHAR NONE chv) STAR
                TextIOProof_INSTREAM_BUFFERED_BL_FD_RW bcontent bactive fd r w is
        | CONS c cs ->
                set_sep_cond (OPTION_TYPE ml_CHAR (SOME ((CHR o val) c)) chv) STAR
                TextIOProof_INSTREAM_BUFFERED_BL_FD_RW bcontent bactive fd r w is)`,
  (* rpt strip_tac \\ xcf_with_def TextIO_peekChar_aux_v_def \\                              *)
  (* fs[INSTREAM_BUFFERED_BL_FD_RW_def, REF_NUM_def] \\ xpull \\ xmatch \\                 *)
  (* xlet_auto >- xsimpl \\ xlet_auto >- xsimpl                                              *)
  REPEAT STRIP_TAC THEN xcf_with_def (ml_prog_fetch "TextIO_peekChar_aux_v_def") THEN
  RFS[ARITH_LIN_ss; TextIOProof_INSTREAM_BUFFERED_BL_FD_RW_def; REF_NUM_def] THEN xpull THEN
  xmatch THEN xlet_auto THENL [xsimpl; ALL_TAC] THEN xlet_auto THENL [xsimpl; ALL_TAC] THEN
  (* xlet `POSTv bv. & (BOOL (w = r) bv) STAR INSTREAM_BUFFERED_BL_FD_RW bcontent bactive fd  *)
  (* r w is` >-(xapp_spec eq_num_v_thm \\ fs[INT_NUM_EXISTS] \\ CONV_TAC (SWAP_EXISTS_CONV) *)
  (* \\ rpt (asm_exists_tac \\ xsimpl) \\ simp[INSTREAM_BUFFERED_BL_FD_RW_def, REF_NUM_def] *)
  (* \\ xsimpl \\ rpt strip_tac \\ asm_exists_tac \\ xsimpl)                                *)
  xlet "POSTv bv. set_sep_cond (ml_BOOL (w = r) bv) STAR TextIOProof_INSTREAM_BUFFERED_BL_FD_RW bcontent bactive fd r w is" THENL
   [xapp_spec eq_num_v_thm THEN RFS[ARITH_LIN_ss; INT_EXISTS_POS] THEN
    CONV_TAC (GEN_REWRITE_CONV I [SWAP_EXISTS_THM]) THEN REPEAT (ASM_EXISTS_TAC THEN xsimpl) THEN
    SIMP[ARITH_LIN_ss; TextIOProof_INSTREAM_BUFFERED_BL_FD_RW_def; REF_NUM_def] THEN
    xsimpl THEN REPEAT STRIP_TAC THEN ASM_EXISTS_TAC THEN xsimpl;
    ALL_TAC] THEN
  xif THENL
   [(* fs[INSTREAM_BUFFERED_BL_FD_RW_def, REF_NUM_def, instream_buffered_inv_def] \\ xpull \\  *)
    (* xcon \\ `r = w` by fs[] \\ `TAKE (w - r) (DROP r bcontent) = []` by fs[LENGTH_TAKE] \\ *)
    (* rw[] >-(xsimpl \\ fs[std_preludeTheory.OPTION_TYPE_def])                               *)
    RFS[ARITH_LIN_ss; TextIOProof_INSTREAM_BUFFERED_BL_FD_RW_def; REF_NUM_def; instream_buffered_inv_def] THEN
    xpull THEN xcon THEN QBY "r = w" (RFS[ARITH_LIN_ss]) THEN
    QBY "TAKE (w - r) (DROP r bcontent) = []" (RFS[ARITH_LIN_ss; LENGTH_TAKE]) THEN
    RW[ARITH_LIN_ss] THENL [xsimpl THEN RFS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"]];
    (* simp[INSTREAM_BUFFERED_BL_FD_RW_def, REF_NUM_def] \\ xpull \\ xlet_auto >- xsimpl \\   *)
    (* rveq \\                                                                                  *)
    (* xlet_auto >- (xsimpl \\ fs[instream_buffered_inv_def]) \\ xlet_auto >- xsimpl \\ fs [] *)
    SIMP[ARITH_LIN_ss; TextIOProof_INSTREAM_BUFFERED_BL_FD_RW_def; REF_NUM_def] THEN xpull THEN
    xlet_auto THENL [xsimpl; ALL_TAC] THEN RVEQ_TAC THEN
    xlet_auto THENL [xsimpl THEN RFS[ARITH_LIN_ss; instream_buffered_inv_def]; ALL_TAC] THEN
    xlet_auto THENL [xsimpl; ALL_TAC] THEN RFS[ARITH_LIN_ss] THEN
    (* xapp \\ `bactive <> []` by (fs[instream_buffered_inv_def] \\ fs[DROP_NIL]) \\ xsimpl \\ *)
    (* asm_exists_tac \\ fs [CharProgTheory.some_char_thm] \\ CASE_TAC >-(fs[]) >-(..)           *)
    (* (HOL4's CASE_TAC on case bactive of: Cases_on bactive, HOL4's names h t)                  *)
    xapp THEN
    QBY "~(bactive = [])" (RFS[ARITH_LIN_ss; instream_buffered_inv_def] THEN RFS[ARITH_LIN_ss; DROP_NIL]) THEN
    xsimpl THEN ASM_EXISTS_TAC THEN RFS[ARITH_LIN_ss; some_char_thm] THEN
    NAMED_CASES_ON "bactive" [""; "h t"] THENL
     [RFS[ARITH_LIN_ss];
      (* xsimpl \\ fs[instream_buffered_inv_def, std_preludeTheory.OPTION_TYPE_def] \\ xsimpl \\ *)
      (* ntac 2 strip_tac \\ fs [] \\ (the [h] steps of input1_aux_spec)                        *)
      xsimpl THEN RFS[ARITH_LIN_ss; instream_buffered_inv_def; tr_fetch "OPTION_TYPE_def"] THEN xsimpl THEN
      REPLICATE_TAC 2 STRIP_TAC THEN RFS[ARITH_LIN_ss] THEN
      (* `[h] = TAKE 1 (TAKE (w-r) (DROP r bcontent))` by (..) \\ `1 <= w-r` by (..) \\         *)
      (* `[h] = TAKE 1 (DROP r bcontent)` by fs[LENGTH_TAKE,TAKE_TAKE] \\ `r < LENGTH bcontent` *)
      (* by fs[] \\ `[EL r bcontent] = TAKE 1 (DROP r bcontent)` by fs[TAKE1_DROP] \\           *)
      (* Cases_on `TAKE 1 (DROP r bcontent)` >-fs[] >-(`h = h'` by fs[] \\                       *)
      (* `EL r bcontent = h` by fs[] \\ fs[]) (Cases_on these terms with HOL4's names h' t')       *)
      QBY "[h] = TAKE 1 (TAKE (w - r) (DROP r bcontent))"
        (QBY "CONS h t = TAKE (w - r) (DROP r bcontent)" (RFS[ARITH_LIN_ss]) THEN
         NAMED_CASES_ON "TAKE (w - r) (DROP r bcontent)" [""; "h' t'"] THENL
          [RFS[ARITH_LIN_ss; DROP_NIL];
           QBY "h' = h" (RFS[ARITH_LIN_ss]) THEN RFS[ARITH_LIN_ss; TAKE]]) THEN
      QBY "1 <= w - r"
        (NAMED_CASES_ON "TAKE (w - r) (DROP r bcontent)" [""; "h' t'"] THENL
          [RFS[ARITH_LIN_ss]; RFS[ARITH_LIN_ss; LENGTH_TAKE; NOT_NIL_EQ_LENGTH_NOT_0]]) THEN
      QBY "[h] = TAKE 1 (DROP r bcontent)" (RFS[ARITH_LIN_ss; LENGTH_TAKE; TAKE_TAKE]) THEN
      QBY "r < LENGTH bcontent" (RFS[ARITH_LIN_ss]) THEN
      QBY "[EL r bcontent] = TAKE 1 (DROP r bcontent)" (RFS[ARITH_LIN_ss; TAKE1_DROP]) THEN
      NAMED_CASES_ON "TAKE 1 (DROP r bcontent)" [""; "h' t'"] THENL
       [RFS[ARITH_LIN_ss];
        QBY "h = h'" (RFS[ARITH_LIN_ss]) THEN QBY "EL r bcontent = h" (RFS[ARITH_LIN_ss]) THEN
        RFS[ARITH_LIN_ss]]]]);;
let _ = cf_save_spec "TextIOProof" "peekChar_aux_spec" peekChar_aux_spec;;

let TextIOProof_DROP_TAKE = prove
 (`!(xs:A list) k n. DROP k (TAKE n xs) = TAKE (n - k) (DROP k xs)`,
  (* HOL4's rw has TAKE_def, DROP_def (srw_ss) and ARITH_ss *)
  HOL4_INDUCT_TAC THEN FS[DROP_DEF; TAKE_DEF] THEN RW[DROP_DEF; TAKE_DEF; ARITH_LIN_ss]);;

let TAKE_DROP_EQ_CONS_IMP = prove
 (`!n pos (xs:A list) y ys.
     TAKE n (DROP pos xs) = CONS y ys ==>
     TAKE (n - 1) (DROP (pos + 1) xs) = ys`,
  HOL4_INDUCT_ON "xs" THEN FS[TAKE_DEF; DROP_DEF] THEN RW[] THENL
   [QCASES_ON "n" THEN FS[TAKE_DEF]; ALL_TAC] THEN
  (* HOL4: res_tac \\ fs [] \\ pop_assum mp_tac; FS[] would use the        *)
  (* resolvent (ys := ..) and drop it, so it is moved to the goal first;    *)
  (* HOL4's fs has ARITH_ss                                                 *)
  RES_TAC THEN
  POP_ASSUM MP_TAC THEN
  QBY "pos - 1 + 1 = pos" (FS[ARITH_ss]) THEN
  ASM_REWRITE_TAC[]);;

(* input1_IOFS_spec (HOL4 lines 2699-2820) *)
(* the kit's simplification uses an assumption n = t with n a numeral as the rewrite n -> t,  *)
(* every n of the goal (numeral orientation: 0 = w' - r' from                                 *)
(* instream_buffered_inv with bactive = [] gives word (w' - r') where HOL4 has 0w); HOL4's ARITH_ss *)
(* normalises such a fact (0 = a - b to a <= b).  Local workaround: such assumptions are turned  *)
(* round, and t - u = 0 is written t <= u, as HOL4's normal form                                 *)
let CFT3AUX_ORIENT_NUMERAL_TAC : tactic =
  RULE_ASSUM_TAC (fun th ->
    let c = concl th in
    if is_eq c && is_numeral (lhs c) && not (is_numeral (rhs c)) then
      let th' = SYM th in
      (try EQ_MP (SPECL [lhand (lhs (concl th')); rand (lhs (concl th'))] SUB_EQ_0) th'
       with Failure _ -> th')
    else th);;

let input1_IOFS_spec = prove
 (CASE_TERM
  `!fd (fdv:A) fs content pos bactive.
     fsFFI_get_file_content fs fd = SOME (content,pos) ==>
     get_mode fs fd = SOME ReadMode ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       TextIO_input1_v [is]
       (IOFS fs STAR TextIOProof_INSTREAM_BUFFERED_FD bactive fd is)
       (POSTv chv.
          match bactive with
            CONS c cs -> set_sep_cond (OPTION_TYPE ml_CHAR (SOME ((CHR o val) c)) chv) STAR
                         IOFS fs STAR TextIOProof_INSTREAM_BUFFERED_FD cs fd is
          | [] ->
              if LENGTH content <= pos then
                set_sep_cond (OPTION_TYPE ml_CHAR NONE chv) STAR
                IOFS (fsFFI_bumpFD fd fs 0) STAR TextIOProof_INSTREAM_BUFFERED_FD [] fd is
              else
                SEP_EXISTS leftover.
                  set_sep_cond (OPTION_TYPE ml_CHAR (SOME (EL pos content)) chv) STAR
                  IOFS (fsFFI_bumpFD fd fs (LENGTH leftover + 1)) STAR
                  TextIOProof_INSTREAM_BUFFERED_FD leftover fd is STAR
                  set_sep_cond (leftover = explode_fromI (LENGTH leftover) content (pos + 1) /\
                                pos + LENGTH leftover + 1 <= LENGTH content))`,
  (* rpt strip_tac \\ xcf_with_def TextIO_input1_v_def \\ simp[INSTREAM_BUFFERED_FD_def,       *)
  (* REF_NUM_def, instream_buffered_inv_def] \\ xpull \\ xmatch \\ xlet_auto >- xsimpl \\       *)
  (* xlet_auto >- xsimpl \\ xlet `POSTv bv. & (BOOL (w = r) bv) STAR IOFS fs STAR               *)
  (* INSTREAM_BUFFERED_BL_FD bcontent bactive fd is` >- ( xapp_spec eq_num_v_thm \\ xsimpl \\  *)
  (* qexists_tac `r` \\ qexists_tac `w` \\ `NUM w yv' /\ NUM r yv` by (rveq \\ fs[]) \\        *)
  (* simp[] \\ fs[INSTREAM_BUFFERED_BL_FD_def,NUM_def, INT_def, BOOL_def, REF_NUM_def,          *)
  (* instream_buffered_inv_def] \\ xsimpl) \\ xif                                                 *)
  REPEAT STRIP_TAC THEN xcf_with_def (ml_prog_fetch "TextIO_input1_v_def") THEN
  SIMP[ARITH_LIN_ss; TextIOProof_INSTREAM_BUFFERED_FD_def; REF_NUM_def; instream_buffered_inv_def] THEN
  xpull THEN xmatch THEN
  xlet_auto THENL [xsimpl; ALL_TAC] THEN xlet_auto THENL [xsimpl; ALL_TAC] THEN
  xlet "POSTv bv. set_sep_cond (ml_BOOL (w = r) bv) STAR IOFS fs STAR TextIOProof_INSTREAM_BUFFERED_BL_FD bcontent bactive fd is" THENL
   [xapp_spec eq_num_v_thm THEN xsimpl THEN QEXISTS_TAC "r" THEN QEXISTS_TAC "w" THEN
    QBY "ml_NUM w yv' /\\ ml_NUM r yv" (RVEQ_TAC THEN RFS[ARITH_LIN_ss]) THEN SIMP[ARITH_LIN_ss] THEN
    RFS[ARITH_LIN_ss; TextIOProof_INSTREAM_BUFFERED_BL_FD_def; ml_NUM_def; ml_INT_def; ml_BOOL_def;
        REF_NUM_def; instream_buffered_inv_def] THEN
    xsimpl;
    ALL_TAC] THEN
  xif THENL
   [(* xlet `POSTv dc. SEP_EXISTS (nr:num) h4 rest. &((nr = 0 <=> STRLEN content <= pos) /\     *)
    (* LENGTH bcontent = LENGTH (0w::n2w (nr DIV 256)::n2w nr::h4::rest) /\ nr = LENGTH         *)
    (* (explode_fromI nr content pos) /\ nr <= STRLEN content - pos) STAR IOFS (bumpFD fd fs nr) *)
    (* STAR INSTREAM_BUFFERED_BL_FD (0w::n2w (nr DIV 256)::n2w nr::h4::rest) (explode_fromI nr   *)
    (* content pos) fd is`                                                                       *)
    xlet "POSTv dc. SEP_EXISTS (nr:num) h4 rest. set_sep_cond ((nr = 0 <=> LENGTH content <= pos) /\\ LENGTH bcontent = LENGTH (CONS (word 0) (CONS (word (nr DIV 256)) (CONS (word nr) (CONS h4 rest)))) /\\ nr = LENGTH (explode_fromI nr content pos) /\\ nr <= LENGTH content - pos) STAR IOFS (fsFFI_bumpFD fd fs nr) STAR TextIOProof_INSTREAM_BUFFERED_BL_FD (CONS (word 0) (CONS (word (nr DIV 256)) (CONS (word nr) (CONS h4 rest)))) (explode_fromI nr content pos) fd is" THENL
     [(* simp[Once INSTREAM_BUFFERED_BL_FD_def, REF_NUM_def, instream_buffered_inv_def] \\ xpull *)
      (* \\ xapp \\ xsimpl \\ CONV_TAC(RESORT_EXISTS_CONV List.rev) \\ asm_exists_tac \\        *)
      (* map_every qexists_tac [`bactive`, `bcontent`, `content`,`pos`] \\ xsimpl \\            *)
      (* simp[Once INSTREAM_BUFFERED_BL_FD_def, REF_NUM_def, instream_buffered_inv_def] \\      *)
      (* xsimpl \\ fs[PULL_EXISTS] \\ CONV_TAC(RESORT_EXISTS_CONV List.rev) \\                   *)
      (* map_every qexists_tac [`w'`,`r'`] \\ xsimpl \\ rpt strip_tac \\                        *)
      (* map_every qexists_tac [`x`,`x'`,`x''`] \\ simp[GSYM take_fromI_def] \\                  *)
      (* simp[GSYM explode_fromI_def] \\ xsimpl (kit workarounds: the numeral orientation of     *)
      (* 0 = w' - r' before the xapp, CFT3AUX_ORIENT_NUMERAL_TAC; the kit's ASM_EXISTS_TAC also   *)
      (* instantiates content and pos, with HOL4's values, so two existentials are left; the     *)
      (* last iff: HOL4's simp rewrites nr = 0 with the newer of the two assumptions about it,    *)
      (* the kit's with the older one, so it is closed from both by MESON)                       *)
      SIMP[ARITH_LIN_ss; ONCE TextIOProof_INSTREAM_BUFFERED_BL_FD_def; REF_NUM_def;
           instream_buffered_inv_def] THEN
      xpull THEN CFT3AUX_ORIENT_NUMERAL_TAC THEN xapp THEN xsimpl THEN
      CONV_TAC (BAS6SAUX_RESORT_EXISTS_CONV rev) THEN ASM_EXISTS_TAC THEN
      MAP_EVERY QEXISTS_TAC ["bactive"; "bcontent"] THEN xsimpl THEN
      SIMP[ARITH_LIN_ss; ONCE TextIOProof_INSTREAM_BUFFERED_BL_FD_def; REF_NUM_def;
           instream_buffered_inv_def] THEN
      xsimpl THEN RFS[ARITH_LIN_ss; PULL_EXISTS] THEN CONV_TAC (BAS6SAUX_RESORT_EXISTS_CONV rev) THEN
      MAP_EVERY QEXISTS_TAC ["w'"; "r'"] THEN xsimpl THEN
      REPEAT STRIP_TAC THEN MAP_EVERY QEXISTS_TAC ["x"; "x'"; "x''"] THEN
      SIMP[ARITH_LIN_ss; GSYM take_fromI_def] THEN SIMP[ARITH_LIN_ss; GSYM explode_fromI_def] THEN
      xsimpl THEN ASM_MESON_TAC[NOT_LT];
      (* simp[INSTREAM_BUFFERED_BL_FD_def, REF_NUM_def, instream_buffered_inv_def] \\ xpull \\    *)
      (* xapp \\ xsimpl \\ simp[Once INSTREAM_BUFFERED_BL_FD_RW_def, REF_NUM_def] \\ xsimpl \\    *)
      (* fs[PULL_EXISTS] \\ CONV_TAC (RESORT_EXISTS_CONV List.rev) \\ asm_exists_tac \\           *)
      (* map_every qexists_tac [`explode_fromI nr content pos`,`r'`,`w'`] \\ xsimpl \\            *)
      (* simp[instream_buffered_inv_def] \\ rpt strip_tac \\ `TAKE (w' - r') (DROP r'             *)
      (* (0w::n2w (nr DIV 256)::n2w nr::h4::rest)) = TAKE (w' - r') (DROP (r' - 4) rest)` by     *)
      (* fs[] \\ CASE_TAC (kit workarounds: SIMP[ONCE ..] with the assumptions does not rewrite   *)
      (* under the binder bcontent, a name also free in the assumptions, so the first unfolding   *)
      (* is SIMP_NOASM; the kit's ASM_EXISTS_TAC also instantiates r and w, with HOL4's r' and   *)
      (* w'; HOL4's CASE_TAC names the head and tail h t, the kit's a0 a1: NAMED_CASES_ON)       *)
      SIMP[ARITH_LIN_ss; TextIOProof_INSTREAM_BUFFERED_BL_FD_def; REF_NUM_def;
           instream_buffered_inv_def] THEN
      xpull THEN xapp THEN xsimpl THEN
      SIMP_NOASM[ARITH_LIN_ss; ONCE TextIOProof_INSTREAM_BUFFERED_BL_FD_RW_def; REF_NUM_def] THEN
      xsimpl THEN RFS[ARITH_LIN_ss; PULL_EXISTS] THEN CONV_TAC (BAS6SAUX_RESORT_EXISTS_CONV rev) THEN
      ASM_EXISTS_TAC THEN QEXISTS_TAC "explode_fromI nr content pos" THEN
      xsimpl THEN SIMP[ARITH_LIN_ss; instream_buffered_inv_def] THEN REPEAT STRIP_TAC THEN
      QBY "TAKE (w' - r') (DROP r' (CONS (word 0) (CONS (word (nr DIV 256)) (CONS (word nr) (CONS h4 rest))))) = TAKE (w' - r') (DROP (r' - 4) rest)"
        (RFS[ARITH_LIN_ss]) THEN
      NAMED_CASES_ON "TAKE (w' - r') (DROP (r' - 4) rest)" [""; "h t"] THENL
       [(* cases_on `0 < nr` >-(fs[explode_fromI_def, take_fromI_def, LENGTH_TAKE,             *)
        (* NOT_NIL_EQ_LENGTH_NOT_0, DROP_NIL]) >-(simp[INSTREAM_BUFFERED_BL_FD_RW_def,           *)
        (* REF_NUM_def] \\ xsimpl \\ rpt strip_tac \\ map_every qexists_tac [`r'`, `w'`] \\      *)
        (* `nr = 0` by fs[] \\ `w' - r' = 0` by fs[] \\ xsimpl \\ fs[instream_buffered_inv_def,  *)
        (* LENGTH_explode_fromI] \\ xsimpl)                                                      *)
        QCASES_ON "0 < nr" THENL
         [RFS[ARITH_LIN_ss; explode_fromI_def; take_fromI_def; LENGTH_TAKE; NOT_NIL_EQ_LENGTH_NOT_0;
              DROP_NIL];
          SIMP[ARITH_LIN_ss; TextIOProof_INSTREAM_BUFFERED_BL_FD_RW_def; REF_NUM_def] THEN xsimpl THEN
          REPEAT STRIP_TAC THEN MAP_EVERY QEXISTS_TAC ["r'"; "w'"] THEN
          QBY "nr = 0" (RFS[ARITH_LIN_ss]) THEN QBY "w' - r' = 0" (RFS[ARITH_LIN_ss]) THEN xsimpl THEN
          RFS[ARITH_LIN_ss; instream_buffered_inv_def; LENGTH_explode_fromI] THEN xsimpl];
        (* xsimpl \\ rpt strip_tac \\ fs[instream_buffered_inv_def] \\ xsimpl \\ fs[NUM_def,       *)
        (* INT_def,INT_NUM_EXISTS] \\ simp[INSTREAM_BUFFERED_BL_FD_RW_def, REF_NUM_def] \\ xsimpl *)
        (* \\ fs[NUM_def, INT_def,INT_NUM_EXISTS, instream_buffered_inv_def] \\                   *)
        (* `t = DROP 1 (TAKE (w' - r') (DROP (r' - 4) rest))` by fs[] \\ rw[] \\                  *)
        (* simp[TAKE_SEG, DROP_SEG, SEG_SEG] \\ fs[explode_fromI_def, take_fromI_def] \\ xsimpl   *)
        (* \\ conj_tac (the one-point rule behind antecedents, a known kit gap: RIGHT_FORALL_IMP_THM *)
        (* and FORALL_UNWIND_THM2 added to the second fs, which removes the values of the two      *)
        (* references; HOL4's INT_NUM_EXISTS is INT_EXISTS_POS)                                    *)
        xsimpl THEN REPEAT STRIP_TAC THEN RFS[ARITH_LIN_ss; instream_buffered_inv_def] THEN
        xsimpl THEN RFS[ARITH_LIN_ss; ml_NUM_def; ml_INT_def; INT_EXISTS_POS] THEN
        SIMP[ARITH_LIN_ss; TextIOProof_INSTREAM_BUFFERED_BL_FD_RW_def; REF_NUM_def] THEN
        xsimpl THEN
        RFS[ARITH_LIN_ss; ml_NUM_def; ml_INT_def; INT_EXISTS_POS; instream_buffered_inv_def;
            RIGHT_FORALL_IMP_THM; FORALL_UNWIND_THM2] THEN
        QBY "t = DROP 1 (TAKE (w' - r') (DROP (r' - 4) rest))" (RFS[ARITH_LIN_ss]) THEN
        RW[ARITH_LIN_ss] THEN SIMP[ARITH_LIN_ss; TAKE_SEG; DROP_SEG; CFT3AUX_SEG_SEG] THEN
        RFS[ARITH_LIN_ss; explode_fromI_def; take_fromI_def] THEN xsimpl THEN
        CONJ_TAC THENL
         [(* qabbrev_tac `bytes = (DROP pos (MAP (n2w o ORD) content)) : word8 list` \\         *)
          (* `[h] = TAKE 1 (TAKE (w' - r') bytes)` by fs[Abbr`bytes`] \\ `1 <= (w' - r')` by    *)
          (* fs[] \\ `[h] = TAKE 1 bytes` by fs[Abbr`bytes`,TAKE_TAKE_T] \\ `bytes <> []` by      *)
          (* fs[Abbr`bytes`,LENGTH_DROP, LENGTH_TAKE, DROP_NIL] \\ `h:word8 = EL 0 bytes` by     *)
          (* fs[TAKE1] \\ `0 + pos < LENGTH (MAP (n2w o ORD) content)` by fs[Abbr`bytes`] \\     *)
          (* `h = EL pos (MAP (n2w o ORD) content)` by fs[Abbr`bytes`, EL_DROP] \\               *)
          (* `h = (n2w o ORD) (EL pos content)` by fs[EL_MAP] \\ `h = n2w (ORD (EL pos content))` *)
          (* by fs[o_THM] \\ qpat_x_assum `h = EL pos _` kall_tac \\ qpat_x_assum `h = EL 0 _`   *)
          (* kall_tac \\ qpat_x_assum `h = (n2w o ORD) _` kall_tac \\ rw[] \\                     *)
          (* fs[CHR_w2n_n2w_ORD_simp] (qabbrev_tac is ABBREV_TAC, Abbr`bytes` UNABBREV)          *)
          ABBREV_TAC `bytes = DROP pos (MAP ((word:num->byte) o ORD) content)` THEN
          QBY "[h] = TAKE 1 (TAKE (w' - r') bytes)"
            (BAS6SAUX_UNABBREV_TAC ["bytes"] THEN RFS[ARITH_LIN_ss]) THEN
          QBY "1 <= w' - r'" (RFS[ARITH_LIN_ss]) THEN
          QBY "[h] = TAKE 1 bytes" (BAS6SAUX_UNABBREV_TAC ["bytes"] THEN RFS[ARITH_LIN_ss; TAKE_TAKE_T]) THEN
          QBY "~(bytes = [])"
            (BAS6SAUX_UNABBREV_TAC ["bytes"] THEN RFS[ARITH_LIN_ss; LENGTH_DROP; LENGTH_TAKE; DROP_NIL]) THEN
          QBY "h:byte = EL 0 bytes" (RFS[ARITH_LIN_ss; TAKE1]) THEN
          QBY "0 + pos < LENGTH (MAP ((word:num->byte) o ORD) content)"
            (BAS6SAUX_UNABBREV_TAC ["bytes"] THEN RFS[ARITH_LIN_ss]) THEN
          QBY "h = EL pos (MAP ((word:num->byte) o ORD) content)"
            (BAS6SAUX_UNABBREV_TAC ["bytes"] THEN RFS[ARITH_LIN_ss; EL_DROP]) THEN
          QBY "h = ((word:num->byte) o ORD) (EL pos content)" (RFS[ARITH_LIN_ss; EL_MAP]) THEN
          QBY "h = (word:num->byte) (ORD (EL pos content))" (RFS[ARITH_LIN_ss; o_THM]) THEN
          QPAT_X_ASSUM "h = EL pos _" (K ALL_TAC) THEN QPAT_X_ASSUM "h = EL 0 _" (K ALL_TAC) THEN
          QPAT_X_ASSUM "h = (word o ORD) _" (K ALL_TAC) THEN RW[ARITH_LIN_ss] THEN
          RFS[ARITH_LIN_ss; CHR_w2n_n2w_ORD_simp];
          (* simp[SEG_TAKE_DROP] \\ fs [GSYM NOT_LESS] \\ qpat_x_assum `TAKE (w' - r') (DROP pos  *)
          (* (MAP (n2w o ORD) content)) = _ :: _` assume_tac \\ drule TAKE_DROP_EQ_CONS_IMP \\    *)
          (* rewrite_tac [GSYM SUB_PLUS] \\ simp_tac std_ss [rich_listTheory.DROP_DROP_T,DROP_TAKE] *)
          (* \\ simp []                                                                            *)
          SIMP[ARITH_LIN_ss; SEG_TAKE_DROP] THEN RFS[ARITH_LIN_ss; GSYM NOT_LESS] THEN
          QPAT_X_ASSUM "TAKE (w' - r') (DROP pos (MAP (word o ORD) content)) = CONS _ _" ASSUME_TAC THEN
          DRULE TAKE_DROP_EQ_CONS_IMP THEN REWRITE_TAC[GSYM SUB_PLUS] THEN
          SIMP_NOASM[DROP_DROP_T; DROP_TAKE] THEN SIMP[ARITH_LIN_ss]]]];
    (* simp[INSTREAM_BUFFERED_BL_FD_def, REF_NUM_def] \\ xpull \\ xapp \\ xsimpl \\              *)
    (* qexists_tac `IOFS fs` \\ simp[INSTREAM_BUFFERED_BL_FD_RW_def, REF_NUM_def] \\              *)
    (* CONV_TAC (RESORT_EXISTS_CONV List.rev) \\ xsimpl \\ asm_exists_tac \\                      *)
    (* map_every qexists_tac [`bactive`, `r'`,`w'`] \\ fs[] \\ rpt strip_tac \\ CASE_TAC          *)
    (* >-(fs[]) >-(xsimpl \\ rpt strip_tac \\ map_every qexists_tac [`r' + 1`, `w'`] \\           *)
    (* fs[instream_buffered_inv_def]) (the kit's ASM_EXISTS_TAC instantiates all four             *)
    (* existentials, bactive, r' and w' with HOL4's values)                                       *)
    SIMP[ARITH_LIN_ss; TextIOProof_INSTREAM_BUFFERED_BL_FD_def; REF_NUM_def] THEN xpull THEN
    xapp THEN xsimpl THEN QEXISTS_TAC "IOFS fs" THEN
    SIMP[ARITH_LIN_ss; TextIOProof_INSTREAM_BUFFERED_BL_FD_RW_def; REF_NUM_def] THEN
    CONV_TAC (BAS6SAUX_RESORT_EXISTS_CONV rev) THEN xsimpl THEN
    ASM_EXISTS_TAC THEN RFS[ARITH_LIN_ss] THEN REPEAT STRIP_TAC THEN CASE_TAC THENL
     [RFS[ARITH_LIN_ss];
      xsimpl THEN REPEAT STRIP_TAC THEN MAP_EVERY QEXISTS_TAC ["r' + 1"; "w'"] THEN
      RFS[ARITH_LIN_ss; instream_buffered_inv_def]]]);;
let _ = cf_save_spec "TextIOProof" "input1_IOFS_spec" input1_IOFS_spec;;

(* peekChar_IOFS_spec (HOL4 lines 2822-2941) *)
let peekChar_IOFS_spec = prove
 (CASE_TERM
  `!fd (fdv:A) fs content pos bactive.
     fsFFI_get_file_content fs fd = SOME (content,pos) ==>
     get_mode fs fd = SOME ReadMode ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       TextIO_peekChar_v [is]
       (IOFS fs STAR TextIOProof_INSTREAM_BUFFERED_FD bactive fd is)
       (POSTv chv.
          match bactive with
            CONS c cs -> set_sep_cond (OPTION_TYPE ml_CHAR (SOME ((CHR o val) c)) chv) STAR
                         IOFS fs STAR TextIOProof_INSTREAM_BUFFERED_FD bactive fd is
          | [] ->
              if LENGTH content <= pos then
                set_sep_cond (OPTION_TYPE ml_CHAR NONE chv) STAR
                IOFS (fsFFI_bumpFD fd fs 0) STAR TextIOProof_INSTREAM_BUFFERED_FD bactive fd is
              else
                SEP_EXISTS leftover.
                  set_sep_cond (OPTION_TYPE ml_CHAR (SOME (EL pos content)) chv) STAR
                  IOFS (fsFFI_bumpFD fd fs (LENGTH leftover)) STAR
                  TextIOProof_INSTREAM_BUFFERED_FD leftover fd is STAR
                  set_sep_cond (leftover = explode_fromI (LENGTH leftover) content pos /\
                                pos + LENGTH leftover <= LENGTH content))`,
  (* rpt strip_tac \\ xcf_with_def TextIO_peekChar_v_def \\ simp[INSTREAM_BUFFERED_FD_def,     *)
  (* REF_NUM_def, instream_buffered_inv_def] \\ xpull \\ xmatch \\ xlet_auto >- xsimpl \\       *)
  (* xlet_auto >- xsimpl \\ xlet `POSTv bv. & (BOOL (w = r) bv) STAR IOFS fs STAR               *)
  (* INSTREAM_BUFFERED_BL_FD_RW bcontent bactive fd r w is` >- ( xapp_spec eq_num_v_thm \\      *)
  (* xsimpl \\ `NUM w yv' /\ NUM r yv` by (rveq \\ fs[]) \\ simp[] \\                           *)
  (* fs[INSTREAM_BUFFERED_BL_FD_RW_def,NUM_def, INT_def, BOOL_def, REF_NUM_def,                 *)
  (* instream_buffered_inv_def] \\ xsimpl) \\ xif                                                 *)
  REPEAT STRIP_TAC THEN xcf_with_def (ml_prog_fetch "TextIO_peekChar_v_def") THEN
  SIMP[ARITH_LIN_ss; TextIOProof_INSTREAM_BUFFERED_FD_def; REF_NUM_def; instream_buffered_inv_def] THEN
  xpull THEN xmatch THEN
  xlet_auto THENL [xsimpl; ALL_TAC] THEN xlet_auto THENL [xsimpl; ALL_TAC] THEN
  xlet "POSTv bv. set_sep_cond (ml_BOOL (w = r) bv) STAR IOFS fs STAR TextIOProof_INSTREAM_BUFFERED_BL_FD_RW bcontent bactive fd r w is" THENL
   [xapp_spec eq_num_v_thm THEN xsimpl THEN
    QBY "ml_NUM w yv' /\\ ml_NUM r yv" (RVEQ_TAC THEN RFS[ARITH_LIN_ss]) THEN SIMP[ARITH_LIN_ss] THEN
    RFS[ARITH_LIN_ss; TextIOProof_INSTREAM_BUFFERED_BL_FD_RW_def; ml_NUM_def; ml_INT_def; ml_BOOL_def;
        REF_NUM_def; instream_buffered_inv_def] THEN
    xsimpl;
    ALL_TAC] THEN
  xif THENL
   [(* xlet `POSTv dc. SEP_EXISTS (nr:num) h4 rest. &((nr = 0 <=> STRLEN content <= pos) /\     *)
    (* LENGTH bcontent = LENGTH (0w::n2w (nr DIV 256)::n2w nr::h4::rest) /\ nr = LENGTH         *)
    (* (explode_fromI nr content pos) /\ nr <= STRLEN content - pos) STAR IOFS (bumpFD fd fs nr) *)
    (* STAR INSTREAM_BUFFERED_BL_FD (0w::n2w (nr DIV 256)::n2w nr::h4::rest) (explode_fromI nr   *)
    (* content pos) fd is`                                                                       *)
    xlet "POSTv dc. SEP_EXISTS (nr:num) h4 rest. set_sep_cond ((nr = 0 <=> LENGTH content <= pos) /\\ LENGTH bcontent = LENGTH (CONS (word 0) (CONS (word (nr DIV 256)) (CONS (word nr) (CONS h4 rest)))) /\\ nr = LENGTH (explode_fromI nr content pos) /\\ nr <= LENGTH content - pos) STAR IOFS (fsFFI_bumpFD fd fs nr) STAR TextIOProof_INSTREAM_BUFFERED_BL_FD (CONS (word 0) (CONS (word (nr DIV 256)) (CONS (word nr) (CONS h4 rest)))) (explode_fromI nr content pos) fd is" THENL
     [(* simp[Once INSTREAM_BUFFERED_BL_FD_RW_def, REF_NUM_def, instream_buffered_inv_def] \\    *)
      (* xpull \\ xapp \\ xsimpl \\ CONV_TAC(RESORT_EXISTS_CONV List.rev) \\ asm_exists_tac \\  *)
      (* map_every qexists_tac [`bactive`, `bcontent`, `content`,`pos`] \\ xsimpl \\            *)
      (* simp[Once INSTREAM_BUFFERED_BL_FD_def, REF_NUM_def, instream_buffered_inv_def] \\      *)
      (* xsimpl \\ fs[PULL_EXISTS] \\ CONV_TAC(RESORT_EXISTS_CONV List.rev) \\                   *)
      (* map_every qexists_tac [`w`,`r`] \\ xsimpl \\ fs [] \\ rpt strip_tac \\                  *)
      (* map_every qexists_tac [`x`,`x'`,`x''`] \\ simp[GSYM take_fromI_def] \\                  *)
      (* simp[GSYM explode_fromI_def] \\ xsimpl (kit workarounds as in input1_IOFS_spec: the     *)
      (* kit's ASM_EXISTS_TAC also instantiates content and pos; the last iff from both          *)
      (* assumptions about nr = 0 by MESON)                                                       *)
      SIMP[ARITH_LIN_ss; ONCE TextIOProof_INSTREAM_BUFFERED_BL_FD_RW_def; REF_NUM_def;
           instream_buffered_inv_def] THEN
      xpull THEN xapp THEN xsimpl THEN
      CONV_TAC (BAS6SAUX_RESORT_EXISTS_CONV rev) THEN ASM_EXISTS_TAC THEN
      MAP_EVERY QEXISTS_TAC ["bactive"; "bcontent"] THEN xsimpl THEN
      SIMP[ARITH_LIN_ss; ONCE TextIOProof_INSTREAM_BUFFERED_BL_FD_def; REF_NUM_def;
           instream_buffered_inv_def] THEN
      xsimpl THEN RFS[ARITH_LIN_ss; PULL_EXISTS] THEN CONV_TAC (BAS6SAUX_RESORT_EXISTS_CONV rev) THEN
      MAP_EVERY QEXISTS_TAC ["w"; "r"] THEN xsimpl THEN RFS[ARITH_LIN_ss] THEN
      REPEAT STRIP_TAC THEN MAP_EVERY QEXISTS_TAC ["x"; "x'"; "x''"] THEN
      SIMP[ARITH_LIN_ss; GSYM take_fromI_def] THEN SIMP[ARITH_LIN_ss; GSYM explode_fromI_def] THEN
      xsimpl THEN ASM_MESON_TAC[NOT_LT];
      (* simp[INSTREAM_BUFFERED_BL_FD_def, REF_NUM_def, instream_buffered_inv_def] \\ xpull \\    *)
      (* xapp \\ xsimpl \\ simp[Once INSTREAM_BUFFERED_BL_FD_RW_def, REF_NUM_def] \\ xsimpl \\    *)
      (* fs[PULL_EXISTS] \\ CONV_TAC (RESORT_EXISTS_CONV List.rev) \\ asm_exists_tac \\           *)
      (* map_every qexists_tac [`explode_fromI nr content pos`,`r'`,`w'`] \\ xsimpl \\            *)
      (* simp[instream_buffered_inv_def] \\ rpt strip_tac \\ `TAKE (w' - r') (DROP r'             *)
      (* (0w::n2w (nr DIV 256)::n2w nr::h4::rest)) = TAKE (w' - r') (DROP (r' - 4) rest)` by     *)
      (* fs[] \\ CASE_TAC (kit workarounds as in input1_IOFS_spec: SIMP_NOASM for the ONCE       *)
      (* unfolding under the binder bcontent; ASM_EXISTS_TAC also instantiates r and w; HOL4's   *)
      (* CASE_TAC names h t: NAMED_CASES_ON)                                                       *)
      SIMP[ARITH_LIN_ss; TextIOProof_INSTREAM_BUFFERED_BL_FD_def; REF_NUM_def;
           instream_buffered_inv_def] THEN
      xpull THEN xapp THEN xsimpl THEN
      SIMP_NOASM[ARITH_LIN_ss; ONCE TextIOProof_INSTREAM_BUFFERED_BL_FD_RW_def; REF_NUM_def] THEN
      xsimpl THEN RFS[ARITH_LIN_ss; PULL_EXISTS] THEN CONV_TAC (BAS6SAUX_RESORT_EXISTS_CONV rev) THEN
      ASM_EXISTS_TAC THEN QEXISTS_TAC "explode_fromI nr content pos" THEN
      xsimpl THEN SIMP[ARITH_LIN_ss; instream_buffered_inv_def] THEN REPEAT STRIP_TAC THEN
      QBY "TAKE (w' - r') (DROP r' (CONS (word 0) (CONS (word (nr DIV 256)) (CONS (word nr) (CONS h4 rest))))) = TAKE (w' - r') (DROP (r' - 4) rest)"
        (RFS[ARITH_LIN_ss]) THEN
      NAMED_CASES_ON "TAKE (w' - r') (DROP (r' - 4) rest)" [""; "h t"] THENL
       [(* cases_on `0 < nr` >-(fs[explode_fromI_def, take_fromI_def, LENGTH_TAKE,             *)
        (* NOT_NIL_EQ_LENGTH_NOT_0, DROP_NIL]) >-(simp[INSTREAM_BUFFERED_BL_FD_RW_def,           *)
        (* REF_NUM_def] \\ xsimpl \\ rpt strip_tac \\ map_every qexists_tac [`r'`, `w'`] \\      *)
        (* `nr = 0` by fs[] \\ `w' - r' = 0` by fs[] \\ xsimpl \\ fs[instream_buffered_inv_def,  *)
        (* LENGTH_explode_fromI] \\ xsimpl)                                                      *)
        QCASES_ON "0 < nr" THENL
         [RFS[ARITH_LIN_ss; explode_fromI_def; take_fromI_def; LENGTH_TAKE; NOT_NIL_EQ_LENGTH_NOT_0;
              DROP_NIL];
          SIMP[ARITH_LIN_ss; TextIOProof_INSTREAM_BUFFERED_BL_FD_RW_def; REF_NUM_def] THEN xsimpl THEN
          REPEAT STRIP_TAC THEN MAP_EVERY QEXISTS_TAC ["r'"; "w'"] THEN
          QBY "nr = 0" (RFS[ARITH_LIN_ss]) THEN QBY "w' - r' = 0" (RFS[ARITH_LIN_ss]) THEN xsimpl THEN
          RFS[ARITH_LIN_ss; instream_buffered_inv_def; LENGTH_explode_fromI] THEN xsimpl];
        (* xsimpl \\ rpt strip_tac \\ fs[instream_buffered_inv_def] \\ xsimpl \\ fs[NUM_def,       *)
        (* INT_def,INT_NUM_EXISTS] \\ simp[INSTREAM_BUFFERED_BL_FD_RW_def, REF_NUM_def] \\ xsimpl *)
        (* \\ fs[NUM_def, INT_def,INT_NUM_EXISTS, instream_buffered_inv_def] \\ xsimpl \\         *)
        (* `t = DROP 1 (TAKE (w' - r') (DROP (r' - 4) rest))` by fs[] \\ rw[] \\                  *)
        (* simp[TAKE_SEG, DROP_SEG, SEG_SEG] \\ fs[explode_fromI_def, take_fromI_def] \\ xsimpl \\ *)
        (* qabbrev_tac `bytes = (DROP pos (MAP (n2w o ORD) content)) : word8 list` \\             *)
        (* `[h] = TAKE 1 (TAKE (w' - r') bytes)` by fs[Abbr`bytes`] \\ `1 <= (w' - r')` by fs[] *)
        (* \\ `[h] = TAKE 1 bytes` by fs[Abbr`bytes`,TAKE_TAKE_T] \\ `bytes <> []` by             *)
        (* fs[Abbr`bytes`,LENGTH_DROP, LENGTH_TAKE, DROP_NIL] \\ `h:word8 = EL 0 bytes` by       *)
        (* fs[TAKE1] \\ `0 + pos < LENGTH (MAP (n2w o ORD) content)` by fs[Abbr`bytes`] \\       *)
        (* `h = EL pos (MAP (n2w o ORD) content)` by fs[Abbr`bytes`, EL_DROP] \\                 *)
        (* `h = (n2w o ORD) (EL pos content)` by fs[EL_MAP] \\ `h = n2w (ORD (EL pos content))`   *)
        (* by fs[o_THM] \\ qpat_x_assum `h = EL pos _` kall_tac \\ qpat_x_assum `h = EL 0 _`     *)
        (* kall_tac \\ qpat_x_assum `h = (n2w o ORD) _` kall_tac \\ rw[] \\                       *)
        (* fs[CHR_w2n_n2w_ORD_simp] (workarounds as in input1_IOFS_spec: the one-point rule, a    *)
        (* known kit gap, by RIGHT_FORALL_IMP_THM and FORALL_UNWIND_THM2 in the second fs;        *)
        (* qabbrev_tac is ABBREV_TAC, Abbr`bytes` UNABBREV)                                       *)
        xsimpl THEN REPEAT STRIP_TAC THEN RFS[ARITH_LIN_ss; instream_buffered_inv_def] THEN
        xsimpl THEN RFS[ARITH_LIN_ss; ml_NUM_def; ml_INT_def; INT_EXISTS_POS] THEN
        SIMP[ARITH_LIN_ss; TextIOProof_INSTREAM_BUFFERED_BL_FD_RW_def; REF_NUM_def] THEN
        xsimpl THEN
        RFS[ARITH_LIN_ss; ml_NUM_def; ml_INT_def; INT_EXISTS_POS; instream_buffered_inv_def;
            RIGHT_FORALL_IMP_THM; FORALL_UNWIND_THM2] THEN
        xsimpl THEN
        QBY "t = DROP 1 (TAKE (w' - r') (DROP (r' - 4) rest))" (RFS[ARITH_LIN_ss]) THEN
        RW[ARITH_LIN_ss] THEN SIMP[ARITH_LIN_ss; TAKE_SEG; DROP_SEG; CFT3AUX_SEG_SEG] THEN
        RFS[ARITH_LIN_ss; explode_fromI_def; take_fromI_def] THEN xsimpl THEN
        ABBREV_TAC `bytes = DROP pos (MAP ((word:num->byte) o ORD) content)` THEN
        QBY "[h] = TAKE 1 (TAKE (w' - r') bytes)"
          (BAS6SAUX_UNABBREV_TAC ["bytes"] THEN RFS[ARITH_LIN_ss]) THEN
        QBY "1 <= w' - r'" (RFS[ARITH_LIN_ss]) THEN
        QBY "[h] = TAKE 1 bytes" (BAS6SAUX_UNABBREV_TAC ["bytes"] THEN RFS[ARITH_LIN_ss; TAKE_TAKE_T]) THEN
        QBY "~(bytes = [])"
          (BAS6SAUX_UNABBREV_TAC ["bytes"] THEN RFS[ARITH_LIN_ss; LENGTH_DROP; LENGTH_TAKE; DROP_NIL]) THEN
        QBY "h:byte = EL 0 bytes" (RFS[ARITH_LIN_ss; TAKE1]) THEN
        QBY "0 + pos < LENGTH (MAP ((word:num->byte) o ORD) content)"
          (BAS6SAUX_UNABBREV_TAC ["bytes"] THEN RFS[ARITH_LIN_ss]) THEN
        QBY "h = EL pos (MAP ((word:num->byte) o ORD) content)"
          (BAS6SAUX_UNABBREV_TAC ["bytes"] THEN RFS[ARITH_LIN_ss; EL_DROP]) THEN
        QBY "h = ((word:num->byte) o ORD) (EL pos content)" (RFS[ARITH_LIN_ss; EL_MAP]) THEN
        QBY "h = (word:num->byte) (ORD (EL pos content))" (RFS[ARITH_LIN_ss; o_THM]) THEN
        QPAT_X_ASSUM "h = EL pos _" (K ALL_TAC) THEN QPAT_X_ASSUM "h = EL 0 _" (K ALL_TAC) THEN
        QPAT_X_ASSUM "h = (word o ORD) _" (K ALL_TAC) THEN RW[ARITH_LIN_ss] THEN
        RFS[ARITH_LIN_ss; CHR_w2n_n2w_ORD_simp]]];
    (* xapp \\ xsimpl \\ qexists_tac `IOFS fs` \\ CONV_TAC (RESORT_EXISTS_CONV List.rev) \\        *)
    (* xsimpl \\ qexists_tac `bactive` \\ fs [] \\ qexists_tac `bcontent` \\ fs [] \\               *)
    (* qexists_tac `fd` \\ fs [] \\ qexists_tac `r` \\ fs [] \\ qexists_tac `w` \\ fs [] \\        *)
    (* xsimpl \\ CASE_TAC >-(fs[]) \\ fs [INSTREAM_BUFFERED_BL_FD_RW_def,REF_NUM_def] \\ xsimpl \\  *)
    (* rpt strip_tac \\ gvs [] \\ qpat_x_assum `_ = _::_` $ irule_at Any o GSYM \\ fs [] \\        *)
    (* first_assum $ irule_at $ Pos hd \\ fs [] \\ fs [NUM_def,INT_def] (the goal is closed after  *)
    (* the first irule_at's fs here: the last steps have no goal left)                              *)
    xapp THEN xsimpl THEN QEXISTS_TAC "IOFS fs" THEN
    CONV_TAC (BAS6SAUX_RESORT_EXISTS_CONV rev) THEN xsimpl THEN
    QEXISTS_TAC "bactive" THEN RFS[ARITH_LIN_ss] THEN QEXISTS_TAC "bcontent" THEN RFS[ARITH_LIN_ss] THEN
    QEXISTS_TAC "fd" THEN RFS[ARITH_LIN_ss] THEN QEXISTS_TAC "r" THEN RFS[ARITH_LIN_ss] THEN
    QEXISTS_TAC "w" THEN RFS[ARITH_LIN_ss] THEN
    xsimpl THEN CASE_TAC THENL [RFS[ARITH_LIN_ss]; ALL_TAC] THEN
    RFS[ARITH_LIN_ss; TextIOProof_INSTREAM_BUFFERED_BL_FD_RW_def; REF_NUM_def] THEN
    xsimpl THEN REPEAT STRIP_TAC THEN GVS[ARITH_LIN_ss] THEN
    QPAT_X_ASSUM "_ = CONS _ _" (IRULE_AT Any o GSYM) THEN RFS[ARITH_LIN_ss] THEN
    FIRST_ASSUM (IRULE_AT (Pos hd)) THEN RFS[ARITH_LIN_ss] THEN
    RFS[ARITH_LIN_ss; ml_NUM_def; ml_INT_def]]);;
let _ = cf_save_spec "TextIOProof" "peekChar_IOFS_spec" peekChar_IOFS_spec;;

(* input1_spec (HOL4 lines 2943-2994) *)
let input1_spec = prove
 (CASE_TERM
  `!fd (fdv:A) fs content pos bactive.
     fsFFI_get_file_content fs fd = SOME (content,pos) ==>
     get_mode fs fd = SOME ReadMode ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       TextIO_input1_v [is]
       (STDIO fs STAR TextIOProof_INSTREAM_BUFFERED_FD bactive fd is)
       (POSTv chv.
          match bactive with
            CONS (c:byte) cs ->
              set_sep_cond (OPTION_TYPE ml_CHAR (SOME ((CHR o val) c)) chv) STAR
              STDIO fs STAR TextIOProof_INSTREAM_BUFFERED_FD cs fd is
          | [] ->
              if LENGTH content <= pos then
                set_sep_cond (OPTION_TYPE ml_CHAR NONE chv) STAR
                STDIO (fsFFI_bumpFD fd fs 0) STAR TextIOProof_INSTREAM_BUFFERED_FD [] fd is
              else
                SEP_EXISTS leftover.
                  set_sep_cond (OPTION_TYPE ml_CHAR (SOME (EL pos content)) chv) STAR
                  STDIO (fsFFI_bumpFD fd fs (LENGTH leftover + 1)) STAR
                  TextIOProof_INSTREAM_BUFFERED_FD leftover fd is STAR
                  set_sep_cond (leftover = explode_fromI (LENGTH leftover) content (pos + 1) /\
                                pos + LENGTH leftover + 1 <= LENGTH content))`,
  (* rw[STDIO_def] \\ xpull \\ `fd = 1 \/ fd = 2 ==> pos = LENGTH content` by (               *)
  (* fs[STD_streams_def] \\ fs[get_file_content_def] \\ pairarg_tac \\ fs[] \\                 *)
  (* rpt(first_x_assum(qspec_then`fd`mp_tac)) \\ rw[] \\ fs[] \\ metis_tac[SOME_11]) \\       *)
  (* `pos = LENGTH content ==> MIN (len + pos) (MAX pos (LENGTH content)) = LENGTH content`      *)
  (* by simp[MAX_DEF,MIN_DEF] \\ simp[STD_streams_bumpFD, STD_streams_forwardFD] \\             *)
  (* xapp_spec input1_IOFS_spec \\ mp_tac(SYM (SPEC_ALL get_file_content_numchars)) \\ rw[] \\ *)
  (* mp_tac(get_mode_with_numchars) \\ rw[] \\ instantiate \\ xsimpl \\                         *)
  (* CONV_TAC(RESORT_EXISTS_CONV List.rev) \\ qexists_tac `bactive` \\ xsimpl \\ rpt strip_tac  *)
  (* \\ simp[bumpFD_forwardFD] \\ simp[STD_streams_forwardFD] \\ fs[forwardFD_def, IOFS_def,    *)
  (* IOx_def, IO_fs_component_equality,AFUPDKEY_unchanged,AFUPDKEY_eq] \\                       *)
  (* fs[get_file_content_def, LENGTH_insert_atI, LENGTH_TAKE, LENGTH_TAKE_EQ] \\ CASE_TAC       *)
  (* >-(CASE_TAC >-(xsimpl \\ rpt strip_tac \\ qexists_tac`THE (LTL ll)` \\ xsimpl)              *)
  (* >-(xsimpl \\ rpt strip_tac \\ qexists_tac`ll` \\ xsimpl)) >-(xsimpl \\ CASE_TAC             *)
  (* >-(xsimpl \\ rpt strip_tac \\ qexists_tac `x'` \\ qexists_tac`THE (LTL ll)` \\ xsimpl)     *)
  (* >-(xsimpl \\ rpt strip_tac \\ qexists_tac`ll` \\ xsimpl)) (pairarg_tac on the triple:       *)
  (* PAIRARG_TAC twice; the leftover case ends with the goal leftover = explode_fromI ..,        *)
  (* an assumption, which HOL4's simp closes by the T form of a looping equation and the       *)
  (* kit's does not: FIRST_ASSUM ACCEPT_TAC)                                                     *)
  RW[ARITH_LIN_ss; STDIO_def] THEN xpull THEN
  QBY "fd = 1 \\/ fd = 2 ==> pos = LENGTH content"
    (RFS[ARITH_LIN_ss; STD_streams_def] THEN RFS[ARITH_LIN_ss; fsFFI_get_file_content_def] THEN
     PAIRARG_TAC THEN PAIRARG_TAC THEN RFS[ARITH_LIN_ss] THEN
     REPEAT (FIRST_X_ASSUM (QSPEC_THEN "fd" MP_TAC)) THEN RW[ARITH_LIN_ss] THEN
     RFS[ARITH_LIN_ss] THEN ASM_MESON_TAC[SOME_11]) THEN
  QBY "pos = LENGTH content ==> MIN (len + pos) (MAX pos (LENGTH content)) = LENGTH content"
    (SIMP[ARITH_LIN_ss; MAX_DEF; MIN_DEF]) THEN
  SIMP[ARITH_LIN_ss; STD_streams_bumpFD; STD_streams_forwardFD] THEN
  xapp_spec input1_IOFS_spec THEN
  MP_TAC (SYM (SPEC_ALL get_file_content_numchars)) THEN RW[ARITH_LIN_ss] THEN
  MP_TAC get_mode_with_numchars THEN RW[ARITH_LIN_ss] THEN
  cf_instantiate THEN xsimpl THEN
  CONV_TAC (BAS6SAUX_RESORT_EXISTS_CONV rev) THEN
  QEXISTS_TAC "bactive" THEN xsimpl THEN REPEAT STRIP_TAC THEN
  SIMP[ARITH_LIN_ss; bumpFD_forwardFD] THEN SIMP[ARITH_LIN_ss; STD_streams_forwardFD] THEN
  RFS[ARITH_LIN_ss; forwardFD_def; IOFS_def; cf_IOx_def; IO_fs_component_equality;
      AFUPDKEY_unchanged; AFUPDKEY_eq] THEN
  RFS[ARITH_LIN_ss; fsFFI_get_file_content_def; LENGTH_insert_atI; LENGTH_TAKE; LENGTH_TAKE_EQ] THEN
  CASE_TAC THENL
   [CASE_TAC THENL
     [xsimpl THEN REPEAT STRIP_TAC THEN QEXISTS_TAC "THE (LTL ll)" THEN xsimpl;
      xsimpl THEN REPEAT STRIP_TAC THEN QEXISTS_TAC "ll" THEN xsimpl];
    xsimpl THEN CASE_TAC THENL
     [xsimpl THEN REPEAT STRIP_TAC THEN QEXISTS_TAC "x'" THEN QEXISTS_TAC "THE (LTL ll)" THEN
      xsimpl THEN FIRST_ASSUM ACCEPT_TAC;
      xsimpl THEN REPEAT STRIP_TAC THEN QEXISTS_TAC "ll" THEN xsimpl]]);;
let _ = cf_save_spec "TextIOProof" "input1_spec" input1_spec;;

(* peekChar_spec (HOL4 lines 2996-3047) *)
let peekChar_spec = prove
 (CASE_TERM
  `!fd (fdv:A) fs content pos bactive.
     fsFFI_get_file_content fs fd = SOME (content,pos) ==>
     get_mode fs fd = SOME ReadMode ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       TextIO_peekChar_v [is]
       (STDIO fs STAR TextIOProof_INSTREAM_BUFFERED_FD bactive fd is)
       (POSTv chv.
          match bactive with
            CONS (c:byte) cs ->
              set_sep_cond (OPTION_TYPE ml_CHAR (SOME ((CHR o val) c)) chv) STAR
              STDIO fs STAR TextIOProof_INSTREAM_BUFFERED_FD bactive fd is
          | [] ->
              if LENGTH content <= pos then
                set_sep_cond (OPTION_TYPE ml_CHAR NONE chv) STAR
                STDIO (fsFFI_bumpFD fd fs 0) STAR TextIOProof_INSTREAM_BUFFERED_FD [] fd is
              else
                SEP_EXISTS leftover.
                  set_sep_cond (OPTION_TYPE ml_CHAR (SOME (EL pos content)) chv) STAR
                  STDIO (fsFFI_bumpFD fd fs (LENGTH leftover)) STAR
                  TextIOProof_INSTREAM_BUFFERED_FD leftover fd is STAR
                  set_sep_cond (leftover = explode_fromI (LENGTH leftover) content pos /\
                                pos + LENGTH leftover <= LENGTH content))`,
  (* rw[STDIO_def] \\ xpull \\ `fd = 1 \/ fd = 2 ==> pos = LENGTH content` by (               *)
  (* fs[STD_streams_def] \\ fs[get_file_content_def] \\ pairarg_tac \\ fs[] \\                 *)
  (* rpt(first_x_assum(qspec_then`fd`mp_tac)) \\ rw[] \\ fs[] \\ metis_tac[SOME_11]) \\       *)
  (* `pos = LENGTH content ==> MIN (len + pos) (MAX pos (LENGTH content)) = LENGTH content`      *)
  (* by simp[MAX_DEF,MIN_DEF] \\ simp[STD_streams_bumpFD, STD_streams_forwardFD] \\             *)
  (* xapp_spec peekChar_IOFS_spec \\ mp_tac(SYM (SPEC_ALL get_file_content_numchars)) \\ rw[] \\ *)
  (* mp_tac(get_mode_with_numchars) \\ rw[] \\ instantiate \\ xsimpl \\                         *)
  (* CONV_TAC(RESORT_EXISTS_CONV List.rev) \\ qexists_tac `bactive` \\ xsimpl \\ rpt strip_tac  *)
  (* \\ simp[bumpFD_forwardFD] \\ simp[STD_streams_forwardFD] \\ fs[forwardFD_def, IOFS_def,    *)
  (* IOx_def, IO_fs_component_equality,AFUPDKEY_unchanged,AFUPDKEY_eq] \\                       *)
  (* fs[get_file_content_def, LENGTH_insert_atI, LENGTH_TAKE, LENGTH_TAKE_EQ] \\ CASE_TAC       *)
  (* >-(CASE_TAC >-(xsimpl \\ rpt strip_tac \\ qexists_tac`THE (LTL ll)` \\ xsimpl)              *)
  (* >-(xsimpl \\ rpt strip_tac \\ qexists_tac`ll` \\ xsimpl)) >-(xsimpl \\ CASE_TAC             *)
  (* >-(xsimpl \\ rpt strip_tac \\ qexists_tac `x'` \\ qexists_tac`THE (LTL ll)` \\ xsimpl)     *)
  (* >-(xsimpl \\ rpt strip_tac \\ qexists_tac`ll` \\ xsimpl)) (pairarg_tac on the triple:       *)
  (* PAIRARG_TAC twice; the leftover case ends with the goal leftover = explode_fromI ..,        *)
  (* an assumption, which HOL4's simp closes by the T form of a looping equation and the       *)
  (* kit's does not: FIRST_ASSUM ACCEPT_TAC)                                                     *)
  RW[ARITH_LIN_ss; STDIO_def] THEN xpull THEN
  QBY "fd = 1 \\/ fd = 2 ==> pos = LENGTH content"
    (RFS[ARITH_LIN_ss; STD_streams_def] THEN RFS[ARITH_LIN_ss; fsFFI_get_file_content_def] THEN
     PAIRARG_TAC THEN PAIRARG_TAC THEN RFS[ARITH_LIN_ss] THEN
     REPEAT (FIRST_X_ASSUM (QSPEC_THEN "fd" MP_TAC)) THEN RW[ARITH_LIN_ss] THEN
     RFS[ARITH_LIN_ss] THEN ASM_MESON_TAC[SOME_11]) THEN
  QBY "pos = LENGTH content ==> MIN (len + pos) (MAX pos (LENGTH content)) = LENGTH content"
    (SIMP[ARITH_LIN_ss; MAX_DEF; MIN_DEF]) THEN
  SIMP[ARITH_LIN_ss; STD_streams_bumpFD; STD_streams_forwardFD] THEN
  xapp_spec peekChar_IOFS_spec THEN
  MP_TAC (SYM (SPEC_ALL get_file_content_numchars)) THEN RW[ARITH_LIN_ss] THEN
  MP_TAC get_mode_with_numchars THEN RW[ARITH_LIN_ss] THEN
  cf_instantiate THEN xsimpl THEN
  CONV_TAC (BAS6SAUX_RESORT_EXISTS_CONV rev) THEN
  QEXISTS_TAC "bactive" THEN xsimpl THEN REPEAT STRIP_TAC THEN
  SIMP[ARITH_LIN_ss; bumpFD_forwardFD] THEN SIMP[ARITH_LIN_ss; STD_streams_forwardFD] THEN
  RFS[ARITH_LIN_ss; forwardFD_def; IOFS_def; cf_IOx_def; IO_fs_component_equality;
      AFUPDKEY_unchanged; AFUPDKEY_eq] THEN
  RFS[ARITH_LIN_ss; fsFFI_get_file_content_def; LENGTH_insert_atI; LENGTH_TAKE; LENGTH_TAKE_EQ] THEN
  CASE_TAC THENL
   [CASE_TAC THENL
     [xsimpl THEN REPEAT STRIP_TAC THEN QEXISTS_TAC "THE (LTL ll)" THEN xsimpl;
      xsimpl THEN REPEAT STRIP_TAC THEN QEXISTS_TAC "ll" THEN xsimpl];
    xsimpl THEN CASE_TAC THENL
     [xsimpl THEN REPEAT STRIP_TAC THEN QEXISTS_TAC "x'" THEN QEXISTS_TAC "THE (LTL ll)" THEN
      xsimpl THEN FIRST_ASSUM ACCEPT_TAC;
      xsimpl THEN REPEAT STRIP_TAC THEN QEXISTS_TAC "ll" THEN xsimpl]]);;
let _ = cf_save_spec "TextIOProof" "peekChar_spec" peekChar_spec;;
