(* ========================================================================= *)
(* TextIOProof_p6: port of HOL4 basis/TextIOProofScript.sml (CakeML v3479),  *)
(* part 6 of 6 (HOL4 lines 6958-8392): the specifications                   *)
(* inputLineTokens_spec_lines, the inputAllTokens and open_option specs,    *)
(* consume_rest, the inputLine and inputLines specs, extend_array,           *)
(* inputBuff, the inputAll specs, the fold loops, foldChars and foldLines,   *)
(* with the definitions sub_spec and                                         *)
(* sub_spec_none and the few plain lemmas among them.                        *)
(*                                                                           *)
(* Plain layer, as in TextIOProof_p1.ml (notation, names).                  *)
(* cfApp (an ancestor of HOL4's cfMain) is loaded for cfApp_app in sub_spec  *)
(* and sub_spec_none.  map_n2w_ord is proved through CHR_w2n_n2w_ORD (HOL4:  *)
(* an induction with w2n_n2w).                                               *)
(* CF theorems: HOL4's statements and HOL4's tactic scripts                  *)
(* step by step with the CF tools (xcf_with_def, xlet, xlet_auto, xapp,      *)
(* xapp_spec, xsimpl, xpull, xmatch, xcon, xhandle, xcases, xfun_spec, ...); *)
(* each proof has HOL4's script in comments beside its steps, and the local  *)
(* workarounds of the kit's differences from HOL4 have comments in          *)
(* place.  Conventions as in TextIOProof_p1.ml: HOL4's fs / rw / simp / gvs *)
(* are RFS / RW / SIMP / GVS with ARITH_LIN_ss, >- and THEN1 are THENL       *)
(* [t; ALL_TAC], reverse is cfTacticsLib_REVERSE, HOL4's                     *)
(* std_preludeTheory.OPTION_TYPE_def is the translator's saved theorem       *)
(* (tr_fetch), Cases_on a list with HOL4's names NAMED_CASES_ON .. [""; "h t"].*)
(* DEVIATION (listed in the README): HOL4's TL is written DROP 1 in         *)
(* inputLineTokens_spec_lines, inputLineWith_spec_lines_and_terminator,      *)
(* inputLine_spec_lines_and_terminator, inputLineWith_spec_lines and         *)
(* inputLine_spec_lines (HOL4's TL [] = []; HOL Light's TL [] is unspecified).*)
(* The xapp registry (HOL4's DB): the specs are registered with              *)
(* cf_save_spec "TextIOProof" NAME, HOL4's [local] ones (inputBuff_spec,     *)
(* inputAll_aux_spec) with cf_save_local_spec.                               *)
(* ========================================================================= *)

needs "basis/TextIOProof_p5.ml";;
needs "characteristic/cfApp.ml";;
needs "characteristic/xcf_lib.ml";;
needs "characteristic/cfHol4TermOrder.ml";;
needs "characteristic/cfTacticsLib.ml";;
needs "characteristic/cfLetAutoLib.ml";;
needs "basis/ListProg.ml";;

type_invention_error := true;;

translation_extends "TextIOProg";;

(* ------------------------------------------------------------------------- *)
(* Local workarounds for the CF proofs of this part.  HOL4's                  *)
(* goal_assum drule and irule_at are BAS6UAUX_GOAL_ASSUM_DRULE_TAC and        *)
(* BAS6UAUX_IRULE_AT of TextIOProof_p5.ml (written for this part, moved to    *)
(* p5, which needs them first); the helpers of p1 (BAS6SAUX_...), p2          *)
(* (CFT3AUX_MIN_LE) and p5 (BAS6TAUX_...) are used where they apply.         *)
(* ------------------------------------------------------------------------- *)

(* HOL4 arithmetic's MIN_LT (numSimps puts it in HOL4's ARITH_ss; not in    *)
(* HOL Light or the kit's ARITH_LIN_ss), beside p2's                        *)
(* CFT3AUX_MIN_LE                                                            *)
let BAS6UAUX_MIN_LT = prove
 (`!n m p. (MIN m n < p <=> m < p \/ n < p) /\ (p < MIN m n <=> p < m /\ p < n)`,
  REWRITE_TAC[MIN] THEN ARITH_TAC);;

(* HOL4's irule_at Any EQ_REFL: the first conjunct l = r of the goal's body *)
(* that HOL4's unifier makes reflexive is removed, its existentials          *)
(* instantiated.  The kit's unifier (term_unify) fails (augment_insts) on    *)
(* APPEND active left = APPEND x ys, both sides compound, and                *)
(* IRULE_AT Any then takes a later conjunct: here one side is matched        *)
(* (first-order) with the other, in order, the existentials instantiated, and *)
(* the conjunct, now t = t, removed by IRULE_AT                              *)
let BAS6UAUX_IRULE_AT_EQ_REFL : tactic = fun (asl,w as g) ->
  let xs,b = strip_exists w in
  let try_c c =
    let l,r = dest_eq c in
    let fixed = subtract (union (frees l) (frees r)) xs in
    let ti,tyi = try BAS6SAUX_FO_MATCH fixed r l with Failure _ -> BAS6SAUX_FO_MATCH fixed l r in
    if tyi <> [] || exists (fun (_,v) -> not (mem v xs)) ti then failwith "match" else ti in
  let ti = tryfind try_c (kit_conj_leaves b) in
  let ti' = filter (fun (t,v) -> not (t = v)) ti in
  ((if ti' = [] then ALL_TAC else EXISTS_INST_TAC ti') THEN BAS6UAUX_IRULE_AT Any EQ_REFL) g;;

(* inputLineTokens_spec_lines (HOL4 lines 6958-7016) *)
(* HOL4's script step by step.  HOL4's goal_assum drule is                   *)
(* BAS6UAUX_GOAL_ASSUM_DRULE_TAC (the kit's IRULE_AT (Pos hd) also uses an    *)
(* implicational assumption as a rule); HOL4's fs on ~(a ==> b) splits it     *)
(* (NOT_ss, part of HOL4's srw_ss: the kit's marker); EVAL_TAC is             *)
(* simplification with the definitions it evaluates.                         *)
(* DROP 1 lines: HOL4 TL; DROP 1 as TL [] = [] in HOL4 (see the README)       *)
let inputLineTokens_spec_lines = prove
 (`ml_CHAR c0 c0v /\
   (ml_CHAR --> ml_BOOL) f fv /\ (STRING_TYPE --> (a:A->v->bool)) g gv /\ f c0 ==>
   cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
     TextIO_inputLineTokens_v [c0v; is; fv; gv]
     (STDIO fs STAR TextIOProof_INSTREAM_LINES c0 fd is lines fs)
     (POSTv v.
        SEP_EXISTS k.
          STDIO (forwardFD fs fd k) STAR
          TextIOProof_INSTREAM_LINES c0 fd is (DROP 1 lines) (forwardFD fs fd k) STAR
          set_sep_cond (OPTION_TYPE (LIST_TYPE a)
                          (OPTION_MAP (MAP g o tokens f) (oHD lines)) v))`,
  (* rpt strip_tac \\ fs [INSTREAM_LINES_def] \\ xpull                       *)
  REPEAT STRIP_TAC THEN RFS[ARITH_LIN_ss; TextIOProof_INSTREAM_LINES_def] THEN xpull THEN
  (* xapp_spec inputLineTokens_spec_STR \\ rveq                              *)
  xapp_spec inputLineTokens_spec_STR THEN RVEQ_TAC THEN
  (* strip_assume_tac (Q.SPEC `rest` split_exists) \\ simp[PULL_EXISTS]      *)
  QSPEC_THEN "rest" STRIP_ASSUME_TAC split_exists THEN SIMP[ARITH_LIN_ss; PULL_EXISTS] THEN
  (* goal_assum drule (four times)                                            *)
  REPLICATE_TAC 4 BAS6UAUX_GOAL_ASSUM_DRULE_TAC THEN
  (* CONV_TAC SWAP_EXISTS_CONV \\ qexists_tac `g` (then `fs`, `fd`, `a`)     *)
  MAP_EVERY (fun t -> CONV_TAC (GEN_REWRITE_CONV I [SWAP_EXISTS_THM]) THEN QEXISTS_TAC t)
    ["g"; "fs"; "fd"; "a"] THEN
  (* xsimpl \\ fs [] \\ rpt strip_tac                                         *)
  (* \\ qexists_tac `x` \\ qexists_tac `TL text` \\ xsimpl                    *)
  xsimpl THEN RFS[ARITH_LIN_ss] THEN REPEAT STRIP_TAC THEN
  QEXISTS_TAC "x" THEN QEXISTS_TAC "DROP 1 text" THEN xsimpl THEN
  (* reverse (Cases_on `to_read = "" ==> text <> ""`) \\ fs []               *)
  (* THEN1 (EVAL_TAC \\ fs [std_preludeTheory.OPTION_TYPE_def])              *)
  cfTacticsLib_REVERSE (QCASES_ON "to_read = [] ==> ~(text = [])") THEN
  RFS[ARITH_LIN_ss; NOT_ss] THENL
   [SIMP[lines_of_gen_def] THEN RFS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"]; ALL_TAC] THEN
  (* Cases_on `text = ""` \\ fs [] \\ fs [lines_of_gen_def]                  *)
  QCASES_ON "text = []" THEN RFS[ARITH_LIN_ss] THEN RFS[ARITH_LIN_ss; lines_of_gen_def] THENL
   [(* `~EXISTS ($= c0) to_read` by fs [EXISTS_MEM,EVERY_MEM]                *)
    (* \\ drule splitlines_at_not_exists2 \\ fs []                           *)
    (* \\ fs [strcat_def,concat_def,chr_to_str_def]                          *)
    (* \\ fs [TOKENS_eq_tokens_sym,o_DEF]                                     *)
    (* \\ fs [stringTheory.TOKENS_APPEND,stringTheory.TOKENS_def]            *)
    (* \\ Cases_on `to_read` \\ fs []                                         *)
    QBY "~EX ((=) c0) to_read" (RFS[ARITH_LIN_ss; EXISTS_MEM; EVERY_MEM]) THEN
    DRULE splitlines_at_not_exists2 THEN RFS[ARITH_LIN_ss] THEN
    RFS[ARITH_LIN_ss; strcat_def; mlstring_concat_def; chr_to_str_def] THEN
    RFS[ARITH_LIN_ss; TOKENS_eq_tokens_sym; o_DEF] THEN
    RFS[ARITH_LIN_ss; TOKENS_APPEND; TOKENS_def] THEN
    QCASES_ON "to_read" THEN RFS[ARITH_LIN_ss];
    ALL_TAC] THEN
  (* Cases_on `to_read = []` \\ fs []                                         *)
  QCASES_ON "to_read = []" THEN RFS[ARITH_LIN_ss] THENL
   [(* Cases_on `text` \\ fs [] \\ fs [splitlines_at_hd_c0]                  *)
    (* \\ fs [strcat_def,concat_def]                                          *)
    (* \\ qpat_x_assum `OPTION_TYPE _ _ _` mp_tac \\ EVAL_TAC                *)
    (* \\ fs [] \\ EVAL_TAC                                                    *)
    NAMED_CASES_ON "text" [""; "h t"] THEN RFS[ARITH_LIN_ss] THEN
    RFS[ARITH_LIN_ss; splitlines_at_hd_c0] THEN
    RFS[ARITH_LIN_ss; strcat_def; mlstring_concat_def] THEN
    QPAT_X_ASSUM "OPTION_TYPE _ _ _" MP_TAC THEN
    SIMP[TOKENS_eq_tokens_sym; chr_to_str_def; TOKENS_def; SPLITP_DEF] THEN
    RFS[ARITH_LIN_ss] THEN SIMP[TOKENS_eq_tokens_sym; chr_to_str_def; TOKENS_def; SPLITP_DEF];
    ALL_TAC] THEN
  (* `EXISTS ($= c0) rest` by (fs [] \\ Cases_on `text` \\ fs [])            *)
  (* \\ drule splitlines_at_takeUntil_exists2 \\ fs []                        *)
  QBY "EX ((=) c0) rest"
    (RFS[ARITH_LIN_ss] THEN NAMED_CASES_ON "text" [""; "h t"] THEN RFS[ARITH_LIN_ss]) THEN
  DRULE splitlines_at_takeUntil_exists2 THEN RFS[ARITH_LIN_ss] THEN
  (* `takeUntil ($= c0) (STRCAT to_read text) = to_read` by                  *)
  (*  (`~EXISTS ($= c0) to_read` by fs [EXISTS_MEM,EVERY_MEM]               *)
  (*   \\ drule takeUntil_append_not_exists_l \\ fs []                        *)
  (*   \\ Cases_on `text` \\ fs [] \\ EVAL_TAC)                               *)
  QBY "takeUntil ((=) c0) (APPEND to_read text) = to_read"
    (QBY "~EX ((=) c0) to_read" (RFS[ARITH_LIN_ss; EXISTS_MEM; EVERY_MEM]) THEN
     DRULE takeUntil_append_not_exists_l THEN RFS[ARITH_LIN_ss] THEN
     NAMED_CASES_ON "text" [""; "h t"] THEN RFS[ARITH_LIN_ss] THEN SIMP[takeUntil_def]) THEN
  (* `DROP (SUC (STRLEN to_read)) (STRCAT to_read text) = TL text` by        *)
  (*  (Cases_on `text` \\ fs [] \\ qmatch_goalsub_abbrev_tac `DROP k (xs ++ ys)` *)
  (*   \\ qsuff_tac `k = LENGTH xs` \\ fs [DROP_LENGTH_APPEND]               *)
  (*   \\ unabbrev_all_tac \\ fs []); HOL4's LIST_EQ_ss has the buffer       *)
  (* to_read ++ h::t as to_read ++ [h] ++ t (p5's BAS6TAUX_APPEND_CONS_SNOC,  *)
  (* once), which the abbreviation needs (k = LENGTH xs)                     *)
  QBY "DROP (SUC (LENGTH to_read)) (APPEND to_read text) = DROP 1 text"
    (NAMED_CASES_ON "text" [""; "h t"] THEN RFS[ARITH_LIN_ss] THEN
     ONCE_REWRITE_TAC[BAS6TAUX_APPEND_CONS_SNOC] THEN
     BAS6SAUX_MATCH_GOALSUB_ABBREV_TAC "DROP k (APPEND xs ys)" THEN
     QSUFF_TAC "k = LENGTH xs" THEN RFS[ARITH_LIN_ss; DROP_LENGTH_APPEND] THEN
     BAS6SAUX_UNABBREV_TAC ["k"; "xs"; "ys"] THEN RFS[ARITH_LIN_ss]) THEN
  (* rw [] \\ qpat_x_assum `OPTION_TYPE _ _ _` mp_tac                         *)
  (* \\ fs [TOKENS_eq_tokens_sym,o_DEF]                                       *)
  (* \\ fs [stringTheory.TOKENS_APPEND,stringTheory.TOKENS_def]              *)
  (* \\ fs [] \\ Cases_on `to_read` \\ fs [strcat_def,concat_def]            *)
  RW[ARITH_LIN_ss] THEN QPAT_X_ASSUM "OPTION_TYPE _ _ _" MP_TAC THEN
  RFS[ARITH_LIN_ss; TOKENS_eq_tokens_sym; o_DEF] THEN
  RFS[ARITH_LIN_ss; TOKENS_APPEND; TOKENS_def] THEN
  RFS[ARITH_LIN_ss] THEN QCASES_ON "to_read" THEN RFS[ARITH_LIN_ss; strcat_def; mlstring_concat_def]);;
let _ = cf_save_spec "TextIOProof" "inputLineTokens_spec_lines" inputLineTokens_spec_lines;;

(* inputAllTokens_aux_spec (HOL4 lines 7018-7061) *)
(* HOL4's script step by step.  HOL4's completeInduct_on is                  *)
(* BAS6SAUX_COMPLETE_INDUCT_ON (TextIOProof_p1.ml); ListProgTheory's         *)
(* reverse_v_thm is the translator's saved certificate (tr_fetch).           *)
(* xlet's DROP 1 lines: HOL4 TL; DROP 1 as TL [] = [] in HOL4:             *)
(* see the README.                                                           *)
let inputAllTokens_aux_spec = prove
 (`!lines acc accv fs.
     ml_CHAR c0 c0v /\
     (ml_CHAR --> ml_BOOL) f fv /\ (STRING_TYPE --> (a:A->v->bool)) g gv /\ f c0 /\
     LIST_TYPE (LIST_TYPE a) acc accv ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       TextIO_inputAllTokens_aux_v [c0v; is; fv; gv; accv]
       (STDIO fs STAR TextIOProof_INSTREAM_LINES c0 fd is lines fs)
       (POSTv v.
          SEP_EXISTS k.
            STDIO (forwardFD fs fd k) STAR
            TextIOProof_INSTREAM_LINES c0 fd is [] (forwardFD fs fd k) STAR
            set_sep_cond (LIST_TYPE (LIST_TYPE a)
                            (APPEND (REVERSE acc) (MAP (MAP g o tokens f) lines)) v))`,
  (* gen_tac \\ completeInduct_on `LENGTH lines` \\ rpt strip_tac           *)
  GEN_TAC THEN BAS6SAUX_COMPLETE_INDUCT_ON "LENGTH (lines:mlstring list)" THEN REPEAT STRIP_TAC THEN
  (* xcf_with_def TextIO_inputAllTokens_aux_v_def \\ rveq \\ fs [PULL_FORALL] *)
  xcf_with_def (ml_prog_fetch "TextIO_inputAllTokens_aux_v_def") THEN
  RVEQ_TAC THEN RFS[ARITH_LIN_ss; PULL_FORALL] THEN
  (* xlet `POSTv v. SEP_EXISTS k. STDIO (forwardFD fs fd k) *               *)
  (*   INSTREAM_LINES c0 fd is (TL lines) (forwardFD fs fd k) *             *)
  (*   & (OPTION_TYPE (LIST_TYPE a) (OPTION_MAP (MAP g o tokens f)          *)
  (*        (oHD lines)) v)`                                                 *)
  (* THEN1 (xapp_spec inputLineTokens_spec_lines \\ fs [])                   *)
  xlet "POSTv v. SEP_EXISTS k. STDIO (forwardFD fs fd k) STAR TextIOProof_INSTREAM_LINES c0 fd is (DROP 1 lines) (forwardFD fs fd k) STAR set_sep_cond (OPTION_TYPE (LIST_TYPE a) (OPTION_MAP (MAP g o tokens f) (oHD lines)) v)" THENL
   [xapp_spec inputLineTokens_spec_lines THEN RFS[ARITH_LIN_ss]; ALL_TAC] THEN
  (* Cases_on `lines` \\ fs [std_preludeTheory.OPTION_TYPE_def] \\ rveq     *)
  (* \\ xmatch \\ fs []                                                       *)
  NAMED_CASES_ON "lines" [""; "h t"] THEN RFS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"] THEN
  RVEQ_TAC THEN xmatch THEN RFS[ARITH_LIN_ss] THENL
   [(* xapp_spec (ListProgTheory.reverse_v_thm |> GEN_ALL |>               *)
    (*   Q.ISPEC `LIST_TYPE (a:'a->v->bool)`)                              *)
    (* \\ asm_exists_tac \\ fs [] \\ xsimpl \\ rw [] \\ qexists_tac `k` \\ xsimpl *)
    xapp_spec (ISPEC `LIST_TYPE (a:A->v->bool)` (GEN_ALL (tr_fetch "reverse_v_thm"))) THEN
    cfTacticsLib_asm_exists_tac THEN RFS[ARITH_LIN_ss] THEN xsimpl THEN RW[ARITH_LIN_ss] THEN
    QEXISTS_TAC "k" THEN xsimpl;
    ALL_TAC] THEN
  (* xlet_auto THEN1 (xcon \\ xsimpl \\ fs []) \\ rveq \\ fs [] \\ xapp      *)
  (xlet_auto THENL [xcon THEN xsimpl THEN RFS[ARITH_LIN_ss]; ALL_TAC]) THEN
  RVEQ_TAC THEN RFS[ARITH_LIN_ss] THEN xapp THEN
  (* qexists_tac `emp` \\ xsimpl \\ qexists_tac `t`                          *)
  (* \\ qexists_tac `forwardFD fs fd k` \\ qexists_tac `MAP g (tokens f h)::acc` *)
  (* \\ fs [LIST_TYPE_def] \\ xsimpl \\ rw [] \\ qexists_tac `x+k`          *)
  (* \\ fs [forwardFD_o] \\ xsimpl \\ pop_assum mp_tac                      *)
  (* \\ rewrite_tac [GSYM APPEND_ASSOC,APPEND]                               *)
  QEXISTS_TAC "set_sep_emp" THEN xsimpl THEN QEXISTS_TAC "t" THEN
  QEXISTS_TAC "forwardFD fs fd k" THEN QEXISTS_TAC "CONS (MAP g (tokens f h)) acc" THEN
  RFS[ARITH_LIN_ss; LIST_TYPE_def] THEN xsimpl THEN RW[ARITH_LIN_ss] THEN QEXISTS_TAC "x + k" THEN
  RFS[ARITH_LIN_ss; forwardFD_o] THEN xsimpl THEN POP_ASSUM MP_TAC THEN
  REWRITE_TAC[GSYM APPEND_ASSOC; APPEND]);;
let _ = cf_save_spec "TextIOProof" "inputAllTokens_aux_spec" inputAllTokens_aux_spec;;

(* inputAllTokens_spec (HOL4 lines 7063-7090) *)
(* HOL4's script step by step.  HOL4's irule_at with an                     *)
(* assumption leaves the remaining existentials in GEN_ALL's order          *)
(* (BAS6UAUX_IRULE_AT: the kit's IRULE_AT, then that order); HOL4's gs is   *)
(* RFS (no elimination of variables).                                       *)
let inputAllTokens_spec = prove
 (`ml_CHAR c0 c0v /\
   (ml_CHAR --> ml_BOOL) f fv /\ (STRING_TYPE --> (a:A->v->bool)) g gv /\ f c0 ==>
   cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
     TextIO_inputAllTokens_v [c0v; is; fv; gv]
     (STDIO fs STAR TextIOProof_INSTREAM_LINES c0 fd is lines fs)
     (POSTv v.
        STDIO (fastForwardFD fs fd) STAR
        TextIOProof_INSTREAM_LINES c0 fd is [] (fastForwardFD fs fd) STAR
        set_sep_cond (LIST_TYPE (LIST_TYPE a) (MAP (MAP g o tokens f) lines) v))`,
  (* rw [] \\ xcf_with_def TextIO_inputAllTokens_v_def                       *)
  (* \\ xlet_auto THEN1 (xcon \\ xsimpl \\ fs [])                            *)
  (* \\ xapp_spec inputAllTokens_aux_spec                                    *)
  (* \\ rpt (first_x_assum (irule_at Any))                                   *)
  RW[ARITH_LIN_ss] THEN xcf_with_def (ml_prog_fetch "TextIO_inputAllTokens_v_def") THEN
  (xlet_auto THENL [xcon THEN xsimpl THEN RFS[ARITH_LIN_ss]; ALL_TAC]) THEN
  xapp_spec inputAllTokens_aux_spec THEN
  REPEAT (FIRST_X_ASSUM (BAS6UAUX_IRULE_AT Any)) THEN
  (* qexists_tac `lines` \\ qexists_tac `fs` \\ qexists_tac `fd`            *)
  (* \\ qexists_tac `[]` \\ qexists_tac `emp` \\ xsimpl                      *)
  MAP_EVERY QEXISTS_TAC ["lines"; "fs"; "fd"; "[]"; "set_sep_emp"] THEN xsimpl THEN
  (* conj_tac >- fs [LIST_TYPE_def]                                          *)
  CONJ_TAC THENL [RFS[ARITH_LIN_ss; LIST_TYPE_def]; ALL_TAC] THEN
  (* rw [INSTREAM_LINES_def] \\ xsimpl \\ rw[] \\ gs[lines_of_gen_def]       *)
  (* \\ rveq \\ fs [INSTREAM_STR_fastForwardFD]                              *)
  RW[ARITH_LIN_ss; TextIOProof_INSTREAM_LINES_def] THEN xsimpl THEN RW[ARITH_LIN_ss] THEN
  RFS[ARITH_LIN_ss; lines_of_gen_def] THEN RVEQ_TAC THEN
  RFS[ARITH_LIN_ss; INSTREAM_STR_fastForwardFD]);;
let _ = cf_save_spec "TextIOProof" "inputAllTokens_spec" inputAllTokens_spec;;

(* inputAllTokensFile_spec (HOL4 lines 7092-7159) *)
(* HOL4's script step by step.  HOL4's IF_CASES_TAC is                       *)
(* COND_CASES_TAC, metis_tac[] ASM_MESON_TAC[], qabbrev_tac ABBREV_TAC,        *)
(* Abbr`fs1` BAS6SAUX_UNABBREV_TAC, $POSTv the constant (POSTv); HOL4's       *)
(* arith_ss rewrites x <= MIN m n (MIN_LE, part of HOL4's ARITH_ss): p2's      *)
(* CFT3AUX_MIN_LE in the list; HOL4's irule_at: BAS6UAUX_IRULE_AT.            *)
let inputAllTokensFile_spec = prove
 (`ml_CHAR c0 c0v /\
   FILENAME fname fnamev /\
   CARD (set_of_list (MAP FST (IO_fs_infds fs))) < MIN (IO_fs_maxFD fs) (256 EXP 8) /\
   (ml_CHAR --> ml_BOOL) f fv /\ (STRING_TYPE --> (a:A->v->bool)) g gv /\ f c0 ==>
   cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
     TextIO_inputAllTokensFile_v [c0v; fnamev; fv; gv]
     (STDIO fs)
     (POSTv sv. set_sep_cond (OPTION_TYPE (LIST_TYPE (LIST_TYPE a))
                   (if inFS_fname fs fname
                    then SOME (MAP (MAP g o tokens f) (all_lines_file_gen c0 fs fname))
                    else NONE) sv) STAR STDIO fs)`,
  (* rpt strip_tac \\ xcf_with_def TextIO_inputAllTokensFile_v_def           *)
  REPEAT STRIP_TAC THEN xcf_with_def (ml_prog_fetch "TextIO_inputAllTokensFile_v_def") THEN
  (* reverse (Cases_on `STD_streams fs`) >- (fs [STDIO_def] \\ xpull)        *)
  cfTacticsLib_REVERSE (QCASES_ON "STD_streams fs") THENL
   [RFS[ARITH_LIN_ss; STDIO_def] THEN xpull; ALL_TAC] THEN
  (* reverse (Cases_on`consistentFS fs`)                                     *)
  (* >- (fs [STDIO_def,IOFS_def,wfFS_def,consistentFS_def] \\ xpull \\ metis_tac[]) *)
  cfTacticsLib_REVERSE (QCASES_ON "consistentFS fs") THENL
   [RFS[ARITH_LIN_ss; STDIO_def; IOFS_def; wfFS_def; consistentFS_def] THEN xpull THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  (* reverse IF_CASES_TAC                                                     *)
  (* >- (xhandle`POSTe ev. &BadFileName_exn ev * STDIO fs`                   *)
  (*     >- (xlet_auto_spec (SOME openIn_STDIO_spec) \\ xsimpl)              *)
  (*     \\ fs[BadFileName_exn_def] \\ xcases \\ rw[]                        *)
  (*     \\ xcon \\ xsimpl \\ fs [std_preludeTheory.OPTION_TYPE_def])        *)
  cfTacticsLib_REVERSE COND_CASES_TAC THENL
   [xhandle "POSTe ev. set_sep_cond (BadFileName_exn ev) STAR STDIO fs" THENL
     [xlet_auto_spec (Some openIn_STDIO_spec) THEN xsimpl; ALL_TAC] THEN
    RFS[ARITH_LIN_ss; BadFileName_exn_def] THEN xcases THEN RW[ARITH_LIN_ss] THEN
    xcon THEN xsimpl THEN RFS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"];
    ALL_TAC] THEN
  (* qmatch_goalsub_abbrev_tac`$POSTv Qval` \\ xhandle`$POSTv Qval` \\ xsimpl *)
  BAS6SAUX_MATCH_GOALSUB_ABBREV_TAC "(POSTv) Qval" THEN xhandle "(POSTv) Qval" THEN xsimpl THEN
  (* xlet_auto_spec (SOME openIn_spec_lines) \\ xsimpl \\ unabbrev_all_tac   *)
  (* \\ qabbrev_tac `fs1 = openFileFS fname fs ReadMode 0`                   *)
  xlet_auto_spec (Some openIn_spec_lines) THEN xsimpl THEN BAS6SAUX_UNABBREV_TAC ["Qval"] THEN
  ABBREV_TAC `fs1 = fsFFI_openFileFS fname fs ReadMode 0` THEN
  (* xlet `(POSTv v. STDIO (fastForwardFD fs1 (nextFD fs)) *                  *)
  (*   INSTREAM_LINES c0 (nextFD fs) is [] (fastForwardFD fs1 (nextFD fs)) *  *)
  (*   & LIST_TYPE (LIST_TYPE a)                                             *)
  (*       (MAP (MAP g o tokens f) (all_lines_file_gen c0 fs fname)) v)`     *)
  (* THEN1 (xapp_spec inputAllTokens_spec \\ rpt (first_x_assum (irule_at Any)) *)
  (*   \\ qexists_tac `all_lines_file_gen c0 fs fname` \\ qexists_tac `fs1`  *)
  (*   \\ qexists_tac `nextFD fs` \\ qexists_tac `emp` \\ xsimpl \\ rw [])   *)
  xlet "POSTv v. STDIO (fastForwardFD fs1 (fsFFI_nextFD fs)) STAR TextIOProof_INSTREAM_LINES c0 (fsFFI_nextFD fs) is [] (fastForwardFD fs1 (fsFFI_nextFD fs)) STAR set_sep_cond (LIST_TYPE (LIST_TYPE a) (MAP (MAP g o tokens f) (all_lines_file_gen c0 fs fname)) v)" THENL
   [xapp_spec inputAllTokens_spec THEN REPEAT (FIRST_X_ASSUM (BAS6UAUX_IRULE_AT Any)) THEN
    MAP_EVERY QEXISTS_TAC ["all_lines_file_gen c0 fs fname"; "fs1"; "fsFFI_nextFD fs"; "set_sep_emp"] THEN
    xsimpl THEN RW[ARITH_LIN_ss];
    ALL_TAC] THEN
  (* xlet `POSTv v. STDIO fs`                                                 *)
  (* THEN1 (xapp_spec closeIn_spec_lines \\ qexists_tac `emp`               *)
  (*   \\ qexists_tac `[]` \\ qexists_tac `fastForwardFD fs1 (nextFD fs)`   *)
  (*   \\ qexists_tac `nextFD fs` \\ qexists_tac `c0` \\ xsimpl              *)
  xlet "POSTv v. STDIO fs" THENL
   [xapp_spec closeIn_spec_lines THEN
    MAP_EVERY QEXISTS_TAC ["set_sep_emp"; "[]"; "fastForwardFD fs1 (fsFFI_nextFD fs)";
                           "fsFFI_nextFD fs"; "c0"] THEN xsimpl THEN
    (* conj_tac THEN1 (fs [forwardFD_def,Abbr`fs1`]                          *)
    (*   \\ imp_res_tac fsFFIPropsTheory.nextFD_ltX \\ fs []                 *)
    (*   \\ imp_res_tac fsFFIPropsTheory.STD_streams_nextFD \\ fs [])        *)
    CONJ_TAC THENL
     [BAS6SAUX_UNABBREV_TAC ["fs1"] THEN RFS[ARITH_LIN_ss; forwardFD_def] THEN
      IMP_RES_TAC nextFD_ltX THEN RFS[ARITH_LIN_ss] THEN
      IMP_RES_TAC STD_streams_nextFD THEN RFS[ARITH_LIN_ss];
      ALL_TAC] THEN
    (* `validFileFD (nextFD fs) (fastForwardFD fs1 (nextFD fs)).infds` by    *)
    (*   (simp[validFileFD_fastForwardFD]>> simp[Abbr`fs1`]                  *)
    (*    \\ imp_res_tac fsFFIPropsTheory.nextFD_ltX \\ fs []                *)
    (*    \\ match_mp_tac validFileFD_nextFD \\ fs [])                       *)
    QBY "validFileFD (fsFFI_nextFD fs) (IO_fs_infds (fastForwardFD fs1 (fsFFI_nextFD fs)))"
      (SIMP[ARITH_LIN_ss; validFileFD_fastForwardFD] THEN BAS6SAUX_UNABBREV_TAC ["fs1"] THEN
       SIMP[ARITH_LIN_ss] THEN IMP_RES_TAC nextFD_ltX THEN RFS[ARITH_LIN_ss] THEN
       MATCH_MP_TAC validFileFD_nextFD THEN RFS[ARITH_LIN_ss]) THEN
    (* xsimpl \\ rw [Abbr`fs1`,fsFFIPropsTheory.forwardFD_ADELKEY_same]      *)
    (* \\ imp_res_tac LESS_IMP_LESS_OR_EQ                                     *)
    (* \\ imp_res_tac fsFFIPropsTheory.nextFD_leX \\ fs []                   *)
    (* \\ drule fsFFIPropsTheory.openFileFS_ADELKEY_nextFD \\ fs [] \\ xsimpl *)
    xsimpl THEN BAS6SAUX_UNABBREV_TAC ["fs1"] THEN RW[ARITH_LIN_ss; forwardFD_ADELKEY_same] THEN
    IMP_RES_TAC LESS_IMP_LESS_OR_EQ THEN IMP_RES_TAC nextFD_leX THEN
    RFS[ARITH_LIN_ss; CFT3AUX_MIN_LE] THEN
    DRULE openFileFS_ADELKEY_nextFD THEN RFS[ARITH_LIN_ss] THEN xsimpl;
    ALL_TAC] THEN
  (* xcon \\ xsimpl \\ fs [std_preludeTheory.OPTION_TYPE_def]                *)
  xcon THEN xsimpl THEN RFS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"]);;
let _ = cf_save_spec "TextIOProof" "inputAllTokensFile_spec" inputAllTokensFile_spec;;

(* open_option_SOME_fail (HOL4 lines 7161-7188) *)
(* HOL4's script step by step.                                               *)
let open_option_SOME_fail = prove
 (`OPTION_TYPE FILENAME (SOME s) fnv /\ ~inFS_fname fs s /\
   CARD (set_of_list (MAP FST (IO_fs_infds fs))) < MIN (IO_fs_maxFD fs) (256 EXP 8) ==>
   cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
     TextIO_open_option_v [fnv]
     (STDIO fs)
     (POSTv retv. STDIO fs STAR set_sep_cond (OPTION_TYPE (a:A->v->bool) NONE retv))`,
  (* rpt strip_tac \\ fs [] \\ gvs [std_preludeTheory.OPTION_TYPE_def]       *)
  (* \\ rename [`FILENAME s sv`] \\ xcf_with_def TextIO_open_option_v_def    *)
  (* \\ xmatch                                                                *)
  REPEAT STRIP_TAC THEN RFS[ARITH_LIN_ss] THEN GVS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"] THEN
  RENAME_TAC ["FILENAME s sv"] THEN xcf_with_def (ml_prog_fetch "TextIO_open_option_v_def") THEN
  xmatch THEN
  (* reverse (xhandle `(POSTve (\is. &(validFD (nextFD fs)                   *)
  (*     (openFileFS s fs ReadMode 0) /\ inFS_fname fs s) *                  *)
  (*     INSTREAM_BUFFERED_FD [] (nextFD fs) is *                            *)
  (*     STDIO (openFileFS s fs ReadMode 0))                                 *)
  (*   (\e. &(BadFileName_exn e /\ ~inFS_fname fs s) * STDIO fs))`)         *)
  (* THEN1 (gvs [BadFileName_exn_def] \\ xcases \\ xcon \\ xsimpl)            *)
  (* THEN1 (xsimpl)                                                           *)
  cfTacticsLib_REVERSE (xhandle "POSTve (\\is. set_sep_cond (fsFFI_validFD (fsFFI_nextFD fs) (fsFFI_openFileFS s fs ReadMode 0) /\\ inFS_fname fs s) STAR TextIOProof_INSTREAM_BUFFERED_FD [] (fsFFI_nextFD fs) is STAR STDIO (fsFFI_openFileFS s fs ReadMode 0)) (\\e. set_sep_cond (BadFileName_exn e /\\ ~inFS_fname fs s) STAR STDIO fs)") THENL
   [GVS[ARITH_LIN_ss; BadFileName_exn_def] THEN xcases THEN xcon THEN xsimpl; xsimpl; ALL_TAC] THEN
  (* xlet `(POSTve .. (the same) ..)`                                         *)
  (* THEN1 (xapp_spec openIn_STDIO_spec \\ fs []) \\ xsimpl                   *)
  xlet "POSTve (\\is. set_sep_cond (fsFFI_validFD (fsFFI_nextFD fs) (fsFFI_openFileFS s fs ReadMode 0) /\\ inFS_fname fs s) STAR TextIOProof_INSTREAM_BUFFERED_FD [] (fsFFI_nextFD fs) is STAR STDIO (fsFFI_openFileFS s fs ReadMode 0)) (\\e. set_sep_cond (BadFileName_exn e /\\ ~inFS_fname fs s) STAR STDIO fs)" THENL
   [xapp_spec openIn_STDIO_spec THEN RFS[ARITH_LIN_ss]; ALL_TAC] THEN
  xsimpl);;
let _ = cf_save_spec "TextIOProof" "open_option_SOME_fail" open_option_SOME_fail;;

let sub_spec_def = cake_def
  `sub_spec f (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) is fd <=>
     !fs text v.
       UNIT_TYPE one v /\ fd >= 3 /\ fd <= IO_fs_maxFD fs /\ validFileFD fd (IO_fs_infds fs) ==>
       cfApp_app p f [v] (STDIO fs STAR TextIOProof_INSTREAM_STR fd is text fs)
         (POSTv u.
            set_sep_cond (UNIT_TYPE one u /\ validFileFD fd (IO_fs_infds fs)) STAR
            STDIO (IO_fs_infds_fupd (ADELKEY fd) fs))`;;

(* open_option_SOME (HOL4 lines 7200-7246) *)
(* HOL4's script step by step.                                               *)
let open_option_SOME = prove
 (`OPTION_TYPE FILENAME (SOME s) fnv /\ inFS_fname fs s /\
   CARD (set_of_list (MAP FST (IO_fs_infds fs))) < MIN (IO_fs_maxFD fs) (256 EXP 8) /\
   file_content fs s = SOME text ==>
   cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
     TextIO_open_option_v [fnv]
     (STDIO fs)
     (POSTv retv. SEP_EXISTS is f.
        STDIO (fsFFI_openFileFS s fs ReadMode 0) STAR
        TextIOProof_INSTREAM_STR (fsFFI_nextFD fs) is text (fsFFI_openFileFS s fs ReadMode 0)
        STAR set_sep_cond
          (OPTION_TYPE (PAIR_TYPE (\(x:1) v. v = is) (\(x:1) v. v = f)) (SOME (one,one)) retv /\
           sub_spec f p is (fsFFI_nextFD fs)))`,
  (* rpt strip_tac \\ fs [] \\ gvs [std_preludeTheory.OPTION_TYPE_def]       *)
  (* \\ rename [`FILENAME s sv`] \\ xcf_with_def TextIO_open_option_v_def    *)
  (* \\ xmatch                                                                *)
  REPEAT STRIP_TAC THEN RFS[ARITH_LIN_ss] THEN GVS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"] THEN
  RENAME_TAC ["FILENAME s sv"] THEN xcf_with_def (ml_prog_fetch "TextIO_open_option_v_def") THEN
  xmatch THEN
  (* reverse (xhandle `(POSTv retv. SEP_EXISTS is f.                         *)
  (*    STDIO (openFileFS s fs ReadMode 0) *                                  *)
  (*    INSTREAM_STR (nextFD fs) is text (openFileFS s fs ReadMode 0) *       *)
  (*    & (OPTION_TYPE (PAIR_TYPE (\x v. v = is) (\x v. v = f))              *)
  (*         (SOME ((),())) retv /\ sub_spec f p is (nextFD fs)))`)          *)
  (* THEN1 (xsimpl \\ gvs [std_preludeTheory.OPTION_TYPE_def] \\ rw []        *)
  (*        \\ first_x_assum $ irule_at Any \\ fs [] \\ xsimpl)              *)
  cfTacticsLib_REVERSE (xhandle "POSTv retv. SEP_EXISTS is f. STDIO (fsFFI_openFileFS s fs ReadMode 0) STAR TextIOProof_INSTREAM_STR (fsFFI_nextFD fs) is text (fsFFI_openFileFS s fs ReadMode 0) STAR set_sep_cond (OPTION_TYPE (PAIR_TYPE (\\x v. v = is) (\\x v. v = f)) (SOME (one,one)) retv /\\ sub_spec f p is (fsFFI_nextFD fs))") THENL
   [xsimpl THEN GVS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"] THEN RW[ARITH_LIN_ss] THEN
    FIRST_X_ASSUM (BAS6UAUX_IRULE_AT Any) THEN RFS[ARITH_LIN_ss] THEN xsimpl;
    ALL_TAC] THEN
  (* drule (GEN_ALL openIn_spec_str) \\ disch_then (drule_at Any) \\ fs []  *)
  (* \\ disch_then (assume_tac o SPEC_ALL) \\ xlet_auto THEN1 xsimpl        *)
  DRULE (GEN_ALL openIn_spec_str) THEN DISCH_THEN (DRULE_AT Any) THEN RFS[ARITH_LIN_ss] THEN
  DISCH_THEN (ASSUME_TAC o SPEC_ALL) THEN (xlet_auto THENL [xsimpl; ALL_TAC]) THEN
  (* xfun_spec `f` `sub_spec f p is (nextFD fs)`                             *)
  (* THEN1 (rw [sub_spec_def] \\ first_x_assum irule \\ gvs [UNIT_TYPE_def] *)
  (*   \\ xmatch \\ xapp_spec closeIn_spec_str \\ qexists_tac `emp`          *)
  (*   \\ qexists_tac `text'` \\ qexists_tac `fs'` \\ qexists_tac `nextFD fs` *)
  (*   \\ xsimpl \\ gvs [UNIT_TYPE_def])                                      *)
  xfun_spec "f" "sub_spec f p is (fsFFI_nextFD fs)" THENL
   [RW[ARITH_LIN_ss; sub_spec_def] THEN FIRST_X_ASSUM IRULE THEN GVS[ARITH_LIN_ss; UNIT_TYPE_def] THEN
    xmatch THEN xapp_spec closeIn_spec_str THEN
    MAP_EVERY QEXISTS_TAC ["set_sep_emp"; "text'"; "fs'"; "fsFFI_nextFD fs"] THEN
    xsimpl THEN GVS[ARITH_LIN_ss; UNIT_TYPE_def];
    ALL_TAC] THEN
  (* xlet_auto THEN1 (xcon \\ xsimpl) \\ gvs [] \\ xcon \\ xsimpl            *)
  (* \\ gvs [std_preludeTheory.OPTION_TYPE_def,PAIR_TYPE_def] \\ xsimpl     *)
  (xlet_auto THENL [xcon THEN xsimpl; ALL_TAC]) THEN GVS[ARITH_LIN_ss] THEN xcon THEN xsimpl THEN
  GVS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"; PAIR_TYPE_def] THEN xsimpl);;
let _ = cf_save_spec "TextIOProof" "open_option_SOME" open_option_SOME;;

let sub_spec_none_def = cake_def
  `sub_spec_none f (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) is <=>
     !fs text v k.
       UNIT_TYPE one v ==>
       cfApp_app p f [v]
         (STDIO (forwardFD fs 0 k) STAR TextIOProof_INSTREAM_STR 0 is text (forwardFD fs 0 k))
         (POSTv u. STDIO (fastForwardFD fs 0))`;;

(* consume_rest_spec (HOL4 lines 7258-7303) *)
(* HOL4's script step by step.  HOL4's Induct is                             *)
(* HOL4_INDUCT_TAC; input1_spec_str |> Q.INST [`s`|->..] is INST; HOL4's     *)
(* irule_at generalises the theorem (BAS6UAUX_IRULE_AT).  input1_spec_str's  *)
(* DROP 1 s is HOL4's TL s (see the README): DROP 1 [] = [] here as          *)
(* HOL4's TL [] = [].                                                         *)
let consume_rest_spec = prove
 (`!s fs fd k.
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       TextIO_consume_rest_v [is]
       (STDIO (forwardFD fs fd k) STAR TextIOProof_INSTREAM_STR fd is s (forwardFD fs fd k))
       (POSTv retv. STDIO (fastForwardFD fs fd))`,
  HOL4_INDUCT_TAC THENL
   [(* rw[] \\ xcf_with_def TextIO_consume_rest_v_def                        *)
    (* \\ xlet `(POSTv chv. STDIO (fastForwardFD fs fd) *                    *)
    (*     INSTREAM_STR fd is "" (fastForwardFD fs fd) *                     *)
    (*     &OPTION_TYPE CHAR NONE chv)`                                      *)
    RW[ARITH_LIN_ss] THEN xcf_with_def (ml_prog_fetch "TextIO_consume_rest_v_def") THEN
    xlet "POSTv chv. STDIO (fastForwardFD fs fd) STAR TextIOProof_INSTREAM_STR fd is [] (fastForwardFD fs fd) STAR set_sep_cond (OPTION_TYPE ml_CHAR NONE chv)" THENL
     [(* xapp_spec (input1_spec_str |> Q.INST [`s`|->`[]`])                 *)
      (* \\ qexists_tac `emp` \\ qexists_tac `forwardFD fs fd k`            *)
      (* \\ qexists_tac `fd` \\ xsimpl \\ rw [fsFFIPropsTheory.forwardFD_o] *)
      (* \\ irule SEP_IMP_TRANS \\ irule_at Any INSTREAM_STR_fastForwardFD   *)
      (* \\ xsimpl                                                           *)
      xapp_spec (INST [`[]:char list`,`s:char list`] input1_spec_str) THEN
      MAP_EVERY QEXISTS_TAC ["set_sep_emp"; "forwardFD fs fd k"; "fd"] THEN
      xsimpl THEN RW[ARITH_LIN_ss; forwardFD_o] THEN
      IRULE SEP_IMP_TRANS THEN BAS6UAUX_IRULE_AT Any INSTREAM_STR_fastForwardFD THEN xsimpl;
      ALL_TAC] THEN
    (* gvs [std_preludeTheory.OPTION_TYPE_def] \\ xmatch \\ xvar             *)
    (* \\ fs [INSTREAM_STR_fastForwardFD] \\ xsimpl                           *)
    GVS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"] THEN xmatch THEN xvar THEN
    RFS[ARITH_LIN_ss; INSTREAM_STR_fastForwardFD] THEN xsimpl;
    ALL_TAC] THEN
  (* rw[] \\ xcf_with_def TextIO_consume_rest_v_def                          *)
  (* \\ xlet `(POSTv chv. SEP_EXISTS k. STDIO (forwardFD fs fd k) *          *)
  (*     INSTREAM_STR fd is s (forwardFD fs fd k) *                          *)
  (*     &OPTION_TYPE CHAR (SOME h) chv)`                                    *)
  RW[ARITH_LIN_ss] THEN xcf_with_def (ml_prog_fetch "TextIO_consume_rest_v_def") THEN
  xlet "POSTv chv. SEP_EXISTS k. STDIO (forwardFD fs fd k) STAR TextIOProof_INSTREAM_STR fd is s (forwardFD fs fd k) STAR set_sep_cond (OPTION_TYPE ml_CHAR (SOME h) chv)" THENL
   [(* xapp_spec (input1_spec_str |> Q.INST [`s`|->`STRING h s`])            *)
    (* \\ qexists_tac `emp` \\ qexists_tac `s` \\ qexists_tac `h`            *)
    (* \\ qexists_tac `(forwardFD fs fd k)` \\ qexists_tac `fd` \\ xsimpl     *)
    (* \\ rw [] \\ rw [fsFFIPropsTheory.forwardFD_o] \\ qexists_tac `k+x`     *)
    (* \\ xsimpl                                                               *)
    xapp_spec (INST [`CONS (h:char) s`,`s:char list`] input1_spec_str) THEN
    MAP_EVERY QEXISTS_TAC ["set_sep_emp"; "s"; "h"; "forwardFD fs fd k"; "fd"] THEN
    xsimpl THEN RW[ARITH_LIN_ss] THEN RW[ARITH_LIN_ss; forwardFD_o] THEN
    QEXISTS_TAC "k + x" THEN xsimpl;
    ALL_TAC] THEN
  (* gvs [std_preludeTheory.OPTION_TYPE_def] \\ xmatch \\ xapp               *)
  GVS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"] THEN xmatch THEN xapp);;
let _ = cf_save_spec "TextIOProof" "consume_rest_spec" consume_rest_spec;;

(* STDIO_ADELKEY (HOL4 lines 7305-7315) *)
(* HOL4's script step by step; HOL4's fs after imp_res_tac                   *)
(* nextFD_ltX rewrites x < MIN m n (MIN_LT of HOL4's ARITH_ss): here         *)
(* BAS6UAUX_MIN_LT in the list.                                              *)
let STDIO_ADELKEY = prove
 (`CARD (set_of_list (MAP FST (IO_fs_infds fs))) < MIN (IO_fs_maxFD fs) (256 EXP 8) ==>
   STDIO (IO_fs_infds_fupd (ADELKEY (fsFFI_nextFD fs))
            (forwardFD (fsFFI_openFileFS s fs ReadMode 0) (fsFFI_nextFD fs) k)) ==>>
   STDIO fs STAR cf_GC`,
  (* rw [] \\ `nextFD fs <= fs.maxFD` by                                      *)
  (*   (imp_res_tac fsFFIPropsTheory.nextFD_ltX \\ fs [])                    *)
  (* \\ fs [fsFFIPropsTheory.forwardFD_ADELKEY_same]                          *)
  (* \\ fs [fsFFIPropsTheory.openFileFS_ADELKEY_nextFD] \\ xsimpl            *)
  RW[ARITH_LIN_ss] THEN
  QBY "fsFFI_nextFD fs <= IO_fs_maxFD fs" (IMP_RES_TAC nextFD_ltX THEN RFS[ARITH_LIN_ss; BAS6UAUX_MIN_LT]) THEN
  RFS[ARITH_LIN_ss; forwardFD_ADELKEY_same] THEN
  RFS[ARITH_LIN_ss; openFileFS_ADELKEY_nextFD] THEN xsimpl);;

(* open_option_NONE (HOL4 lines 7317-7347) *)
(* HOL4's script step by step.                                               *)
let open_option_NONE = prove
 (`OPTION_TYPE (b:A->v->bool) NONE fnv /\
   TextIOProof_stdin_content fs = SOME text ==>
   cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
     TextIO_open_option_v [fnv]
     (STDIO fs)
     (POSTv retv. SEP_EXISTS is f.
        STDIO fs STAR TextIOProof_INSTREAM_STR 0 is text fs STAR
        set_sep_cond
          (OPTION_TYPE (PAIR_TYPE (\(x:1) v. v = is) (\(x:1) v. v = f)) (SOME (one,one)) retv /\
           sub_spec_none f p is))`,
  (* rpt strip_tac \\ fs [] \\ gvs [std_preludeTheory.OPTION_TYPE_def]       *)
  (* \\ xcf_with_def TextIO_open_option_v_def \\ xmatch                       *)
  (* \\ xlet_auto THEN1 (xcon \\ xsimpl)                                      *)
  (* \\ xlet_auto_spec (SOME openStdIn_spec_str) THEN1 xsimpl                *)
  REPEAT STRIP_TAC THEN RFS[ARITH_LIN_ss] THEN GVS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"] THEN
  xcf_with_def (ml_prog_fetch "TextIO_open_option_v_def") THEN xmatch THEN
  (xlet_auto THENL [xcon THEN xsimpl; ALL_TAC]) THEN
  (xlet_auto_spec (Some openStdIn_spec_str) THENL [xsimpl; ALL_TAC]) THEN
  (* xfun_spec `f` `sub_spec_none f p is`                                    *)
  (* THEN1 (rw [sub_spec_none_def] \\ first_x_assum irule                     *)
  (*   \\ gvs [UNIT_TYPE_def] \\ xmatch \\ xapp_spec consume_rest_spec)      *)
  xfun_spec "f" "sub_spec_none f p is" THENL
   [RW[ARITH_LIN_ss; sub_spec_none_def] THEN FIRST_X_ASSUM IRULE THEN
    GVS[ARITH_LIN_ss; UNIT_TYPE_def] THEN xmatch THEN xapp_spec consume_rest_spec;
    ALL_TAC] THEN
  (* xlet_auto THEN1 (xcon \\ xsimpl) \\ gvs [] \\ xcon \\ xsimpl            *)
  (* \\ gvs [std_preludeTheory.OPTION_TYPE_def,PAIR_TYPE_def] \\ xsimpl     *)
  (xlet_auto THENL [xcon THEN xsimpl; ALL_TAC]) THEN GVS[ARITH_LIN_ss] THEN xcon THEN xsimpl THEN
  GVS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"; PAIR_TYPE_def] THEN xsimpl);;
let _ = cf_save_spec "TextIOProof" "open_option_NONE" open_option_NONE;;

let inFS_fname_file_content_SOME = prove
 (`inFS_fname fs fname /\ consistentFS fs ==> ?s. file_content fs fname = SOME s`,
  REPEAT STRIP_TAC THEN
  DRULE_ALL inFS_fname_ALOOKUP_EXISTS THEN REPEAT STRIP_TAC THEN
  SIMP[file_content_def]);;

(* inputAllTokensFrom_SOME (HOL4 lines 7358-7436) *)
(* HOL4's script step by step.  HOL4's fs on ~(!x. P ==> Q)                 *)
(* splits it (NOT_ss); qabbrev_tac fs1, fd1 (HOL4 fs<subscript 1> etc.) are *)
(* ABBREV_TAC, HOL4's gvs leaves Abbrev assumptions alone (IGNASM here: the *)
(* kit's GVS eliminates the equations); OPTION_TYPE _ NONE in xlet has the  *)
(* wildcard typed (_:A->v->bool); HOL4's irule_at: BAS6UAUX_IRULE_AT.      *)
let inputAllTokensFrom_SOME = prove
 (`ml_CHAR c0 c0v /\
   OPTION_TYPE FILENAME (SOME fname) fnamev /\
   CARD (set_of_list (MAP FST (IO_fs_infds fs))) < MIN (IO_fs_maxFD fs) (256 EXP 8) /\
   (ml_CHAR --> ml_BOOL) f fv /\ (STRING_TYPE --> (a:A->v->bool)) g gv /\ f c0 ==>
   cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
     TextIO_inputAllTokensFrom_v [c0v; fnamev; fv; gv]
     (STDIO fs)
     (POSTv sv. set_sep_cond (OPTION_TYPE (LIST_TYPE (LIST_TYPE a))
                   (if inFS_fname fs fname
                    then SOME (MAP (MAP g o tokens f) (all_lines_file_gen c0 fs fname))
                    else NONE) sv) STAR STDIO fs)`,
  (* rpt strip_tac \\ xcf_with_def TextIO_inputAllTokensFrom_v_def          *)
  REPEAT STRIP_TAC THEN xcf_with_def (ml_prog_fetch "TextIO_inputAllTokensFrom_v_def") THEN
  (* reverse (Cases_on `consistentFS fs`)                                    *)
  (* THEN1 (fs [STDIO_def,IOFS_def,wfFS_def] \\ xpull                         *)
  (*   \\ fs [fsFFIPropsTheory.consistentFS_def] \\ res_tac \\ fs [])         *)
  cfTacticsLib_REVERSE (QCASES_ON "consistentFS fs") THENL
   [RFS[ARITH_LIN_ss; STDIO_def; IOFS_def; wfFS_def] THEN xpull THEN
    RFS[ARITH_LIN_ss; NOT_ss; consistentFS_def] THEN RES_TAC THEN RFS[ARITH_LIN_ss];
    ALL_TAC] THEN
  (* reverse (Cases_on `STD_streams fs`) THEN1 (fs [STDIO_def] \\ xpull)    *)
  cfTacticsLib_REVERSE (QCASES_ON "STD_streams fs") THENL
   [RFS[ARITH_LIN_ss; STDIO_def] THEN xpull; ALL_TAC] THEN
  (* reverse $ Cases_on `inFS_fname fs fname` \\ simp []                    *)
  (* >- (xlet `POSTv sv. &OPTION_TYPE _ NONE sv * STDIO fs`                 *)
  (*     >- (xapp_spec open_option_SOME_fail \\ fs []                       *)
  (*         \\ qpat_x_assum `~inFS_fname _ _` $ irule_at Any \\ fs []      *)
  (*         \\ fs [std_preludeTheory.OPTION_TYPE_def] \\ xsimpl)          *)
  (*     \\ fs [std_preludeTheory.OPTION_TYPE_def] \\ xmatch \\ xcon \\ xsimpl) *)
  cfTacticsLib_REVERSE (QCASES_ON "inFS_fname fs fname") THEN SIMP[ARITH_LIN_ss] THENL
   [xlet "POSTv sv. set_sep_cond (OPTION_TYPE (_:A->v->bool) NONE sv) STAR STDIO fs" THENL
     [xapp_spec open_option_SOME_fail THEN RFS[ARITH_LIN_ss] THEN
      QPAT_X_ASSUM "~inFS_fname _ _" (BAS6UAUX_IRULE_AT Any) THEN RFS[ARITH_LIN_ss] THEN
      RFS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"] THEN xsimpl;
      ALL_TAC] THEN
    RFS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"] THEN xmatch THEN xcon THEN xsimpl;
    ALL_TAC] THEN
  (* drule_all inFS_fname_file_content_SOME \\ strip_tac                     *)
  (* \\ drule_all_then assume_tac all_lines_file_gen_lines_of_gen             *)
  (* \\ drule_all open_option_SOME \\ rpt strip_tac                           *)
  DRULE_ALL inFS_fname_file_content_SOME THEN STRIP_TAC THEN
  DRULE_ALL all_lines_file_gen_lines_of_gen THEN DISCH_TAC THEN
  DRULE_ALL open_option_SOME THEN REPEAT STRIP_TAC THEN
  (* xlet_auto >- (xsimpl \\ rpt strip_tac \\ first_assum $ irule_at (Pos hd) *)
  (*   \\ simp [] \\ xsimpl)                                                 *)
  xlet_auto THENL
   [xsimpl THEN REPEAT STRIP_TAC THEN FIRST_ASSUM (BAS6UAUX_IRULE_AT (Pos hd)) THEN
    SIMP[ARITH_LIN_ss] THEN xsimpl;
    ALL_TAC] THEN
  (* gvs [std_preludeTheory.OPTION_TYPE_def, PAIR_TYPE_def] \\ xmatch       *)
  GVS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"; PAIR_TYPE_def] THEN xmatch THEN
  (* reverse $ xhandle `POSTv sv. STDIO fs * &(OPTION_TYPE (LIST_TYPE        *)
  (*   (LIST_TYPE a)) (SOME(MAP (MAP g o tokens f)                           *)
  (*   (all_lines_file_gen c0 fs fname)))) sv`                                *)
  (* >- (fs [std_preludeTheory.OPTION_TYPE_def] \\ xsimpl)                   *)
  cfTacticsLib_REVERSE (xhandle "POSTv sv. STDIO fs STAR set_sep_cond (OPTION_TYPE (LIST_TYPE (LIST_TYPE a)) (SOME (MAP (MAP g o tokens f) (all_lines_file_gen c0 fs fname))) sv)") THENL
   [RFS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"] THEN xsimpl; ALL_TAC] THEN
  (* qabbrev_tac `fs1 = openFileFS fname fs ReadMode 0`                     *)
  (* \\ qabbrev_tac `fd1 = nextFD fs`                                         *)
  ABBREV_TAC `fs1 = fsFFI_openFileFS fname fs ReadMode 0` THEN ABBREV_TAC `fd1 = fsFFI_nextFD fs` THEN
  (* xlet `POSTv v. STDIO (fastForwardFD fs1 fd1) *                           *)
  (*   INSTREAM_LINES c0 fd1 is [] (fastForwardFD fs1 fd1) *                 *)
  (*   &LIST_TYPE (LIST_TYPE a)                                               *)
  (*     (MAP (MAP g o tokens f) (all_lines_file_gen c0 fs fname)) v`       *)
  (* >- (xapp \\ ntac 4 $ first_assum $ irule_at (Pos hd) \\ xsimpl          *)
  (*     \\ qexistsl [`all_lines_file_gen c0 fs fname`, `fs1`, `fd1`, `emp`] *)
  (*     \\ conj_tac                                                          *)
  (*     >- (simp [INSTREAM_LINES_def] \\ xsimpl \\ qexists `s` \\ xsimpl)  *)
  (*     \\ xsimpl)                                                           *)
  xlet "POSTv v. STDIO (fastForwardFD fs1 fd1) STAR TextIOProof_INSTREAM_LINES c0 fd1 is [] (fastForwardFD fs1 fd1) STAR set_sep_cond (LIST_TYPE (LIST_TYPE a) (MAP (MAP g o tokens f) (all_lines_file_gen c0 fs fname)) v)" THENL
   [xapp THEN REPLICATE_TAC 4 (FIRST_ASSUM (BAS6UAUX_IRULE_AT (Pos hd))) THEN xsimpl THEN
    MAP_EVERY QEXISTS_TAC ["all_lines_file_gen c0 fs fname"; "fs1"; "fd1"; "set_sep_emp"] THEN
    CONJ_TAC THENL
     [SIMP[ARITH_LIN_ss; TextIOProof_INSTREAM_LINES_def] THEN xsimpl THEN QEXISTS_TAC "s" THEN
      xsimpl;
      ALL_TAC] THEN
    xsimpl;
    ALL_TAC] THEN
  (* xlet_auto >- (xcon \\ xsimpl) \\ gvs [sub_spec_def]                      *)
  (xlet_auto THENL [xcon THEN xsimpl; ALL_TAC]) THEN
  GVS[ARITH_LIN_ss; sub_spec_def; IGNASM "_ = fs1"; IGNASM "_ = fd1"] THEN
  (* xlet `POSTv u. &UNIT_TYPE () u * STDIO (fs1 with infds updated_by        *)
  (*   ADELKEY fd1)`                                                          *)
  (* >- (xapp \\ qexistsl [`emp`, `[]`, `fastForwardFD fs1 fd1`]             *)
  (*     \\ simp [INSTREAM_LINES_def, lines_of_gen_def] \\ xsimpl             *)
  (*     \\ unabbrev_all_tac \\ simp []                                       *)
  (*     \\ irule_at Any validFileFD_nextFD \\ simp []                       *)
  (*     \\ drule_then assume_tac STD_streams_nextFD \\ simp []               *)
  (*     \\ irule nextFD_leX \\ simp [])                                       *)
  xlet "POSTv u. set_sep_cond (UNIT_TYPE one u) STAR STDIO (IO_fs_infds_fupd (ADELKEY fd1) fs1)" THENL
   [xapp THEN MAP_EVERY QEXISTS_TAC ["set_sep_emp"; "[]"; "fastForwardFD fs1 fd1"] THEN
    SIMP[ARITH_LIN_ss; TextIOProof_INSTREAM_LINES_def; lines_of_gen_def] THEN xsimpl THEN
    BAS6SAUX_UNABBREV_TAC ["fs1"; "fd1"] THEN SIMP[ARITH_LIN_ss] THEN
    BAS6UAUX_IRULE_AT Any validFileFD_nextFD THEN SIMP[ARITH_LIN_ss] THEN
    DRULE_THEN ASSUME_TAC STD_streams_nextFD THEN SIMP[ARITH_LIN_ss] THEN
    IRULE nextFD_leX THEN SIMP[ARITH_LIN_ss];
    ALL_TAC] THEN
  (* xcon \\ simp [std_preludeTheory.OPTION_TYPE_def] \\ xsimpl              *)
  (* \\ unabbrev_all_tac \\ DEP_REWRITE_TAC [openFileFS_ADELKEY_nextFD]       *)
  (* \\ xsimpl \\ irule nextFD_leX \\ simp []                                  *)
  xcon THEN SIMP[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"] THEN xsimpl THEN
  BAS6SAUX_UNABBREV_TAC ["fs1"; "fd1"] THEN DEP_REWRITE_TAC[openFileFS_ADELKEY_nextFD] THEN
  xsimpl THEN IRULE nextFD_leX THEN SIMP[ARITH_LIN_ss]);;
let _ = cf_save_spec "TextIOProof" "inputAllTokensFrom_SOME" inputAllTokensFrom_SOME;;

let fs_with_infds_updated_by = prove
 (`IO_fs_infds_fupd (AFUPDKEY k f) fs =
   IO_fs_infds_fupd (combin_K (AFUPDKEY k f (IO_fs_infds fs))) fs`,
  GVS[K_THM; IO_fs_component_equality]);;

(* TODO Can we formulate this generally and stuff it into automation?      *)
(* (HOL4 comment)                                                            *)
(* STDIO_INSTREAM_STR_fastForwardFD_forwardFD (HOL4 lines 7446-7477) *)
(* HOL4's script step by step; HOL4's                                         *)
(* qmatch_goalsub_abbrev_tac is BAS6SAUX_MATCH_GOALSUB_ABBREV_TAC (first-  *)
(* order, as HOL4's), the abbreviations infds1, infds2 (HOL4 infds          *)
(* subscript 1, 2), unabbrev_all_tac BAS6SAUX_UNABBREV_TAC.                *)
let STDIO_INSTREAM_STR_fastForwardFD_forwardFD = prove
 (`?k. STDIO (fastForwardFD fs 0) STAR TextIOProof_INSTREAM_STR 0 is rest (fastForwardFD fs 0)
       ==>>
       STDIO (forwardFD fs 0 k) STAR TextIOProof_INSTREAM_STR 0 is rest (forwardFD fs 0 k)`,
  (* simp [fastForwardFD_def] \\ Cases_on `ALOOKUP fs.infds 0`               *)
  (* \\ simp [the_def] >- (qexists `0` \\ xsimpl)                             *)
  SIMP[ARITH_LIN_ss; fastForwardFD_def] THEN
  QCASES_ON "ALOOKUP (IO_fs_infds fs) 0" THEN SIMP[ARITH_LIN_ss; misc_the_def] THENL
   [QEXISTS_TAC "0" THEN xsimpl; ALL_TAC] THEN
  (* rename [`ALOOKUP _ _ = SOME x`] \\ namedCases_on `x` ["ino md off"]       *)
  (* \\ simp [] \\ Cases_on `ALOOKUP fs.inode_tbl ino` \\ simp [the_def]      *)
  (* >- (qexists `0` \\ xsimpl)                                                *)
  RENAME_TAC ["ALOOKUP _ _ = SOME x"] THEN NAMED_CASES_ON "x" ["ino md off"] THEN
  SIMP[ARITH_LIN_ss] THEN
  QCASES_ON "ALOOKUP (IO_fs_inode_tbl fs) ino" THEN SIMP[ARITH_LIN_ss; misc_the_def] THENL
   [QEXISTS_TAC "0" THEN xsimpl; ALL_TAC] THEN
  (* rename [`ALOOKUP _.inode_tbl _ = SOME x`]                               *)
  (* \\ simp [forwardFD_def, fs_with_infds_updated_by]                        *)
  RENAME_TAC ["ALOOKUP (IO_fs_inode_tbl _) _ = SOME x"] THEN
  SIMP[ARITH_LIN_ss; forwardFD_def; fs_with_infds_updated_by] THEN
  (* Cases_on `STRLEN x < off`                                                *)
  (* >- (qexists `0` \\ qmatch_goalsub_abbrev_tac                             *)
  (*       `STDIO (fs with infds := infds1) * _ ==>>                         *)
  (*        STDIO (fs with infds := infds2) * _ `                             *)
  (*     \\ `infds1 = infds2` by                                              *)
  (*       (unabbrev_all_tac \\ irule AFUPDKEY_eq \\ simp [MAX_DEF])          *)
  (*     \\ xsimpl)                                                           *)
  QCASES_ON "LENGTH x < off" THENL
   [QEXISTS_TAC "0" THEN
    BAS6SAUX_MATCH_GOALSUB_ABBREV_TAC "STDIO (IO_fs_infds_fupd (combin_K infds1) fs) STAR _ ==>> STDIO (IO_fs_infds_fupd (combin_K infds2) fs) STAR _" THEN
    QBY "infds1 = infds2"
      (BAS6SAUX_UNABBREV_TAC ["infds1"; "infds2"] THEN IRULE AFUPDKEY_eq THEN
       SIMP[ARITH_LIN_ss; MAX_DEF]) THEN
    xsimpl;
    ALL_TAC] THEN
  (* qexists `STRLEN x - off` \\ qmatch_goalsub_abbrev_tac (the same)       *)
  (* \\ `infds1 = infds2` by (the same) \\ xsimpl                             *)
  QEXISTS_TAC "LENGTH x - off" THEN
  BAS6SAUX_MATCH_GOALSUB_ABBREV_TAC "STDIO (IO_fs_infds_fupd (combin_K infds1) fs) STAR _ ==>> STDIO (IO_fs_infds_fupd (combin_K infds2) fs) STAR _" THEN
  QBY "infds1 = infds2"
    (BAS6SAUX_UNABBREV_TAC ["infds1"; "infds2"] THEN IRULE AFUPDKEY_eq THEN
     SIMP[ARITH_LIN_ss; MAX_DEF]) THEN
  xsimpl);;

(* inputAllTokensFrom_NONE (HOL4 lines 7479-7530) *)
(* HOL4's script step by step; HOL4's metis_tac (with the                    *)
(* assumptions) is ASM_MESON_TAC.                                            *)
let inputAllTokensFrom_NONE = prove
 (`ml_CHAR c0 c0v /\
   OPTION_TYPE FILENAME NONE fnamev /\ TextIOProof_stdin_content fs = SOME text /\
   (ml_CHAR --> ml_BOOL) f fv /\ (STRING_TYPE --> (a:A->v->bool)) g gv /\ f c0 ==>
   cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
     TextIO_inputAllTokensFrom_v [c0v; fnamev; fv; gv]
     (STDIO fs)
     (POSTv sv.
        STDIO (fastForwardFD fs 0) STAR
        set_sep_cond (OPTION_TYPE (LIST_TYPE (LIST_TYPE a))
          (SOME (MAP (MAP g o tokens f) (lines_of_gen c0 (implode text)))) sv))`,
  (* rpt strip_tac \\ xcf_with_def TextIO_inputAllTokensFrom_v_def          *)
  REPEAT STRIP_TAC THEN xcf_with_def (ml_prog_fetch "TextIO_inputAllTokensFrom_v_def") THEN
  (* xlet `POSTv retv. SEP_EXISTS is f. STDIO fs * INSTREAM_STR 0 is text fs *)
  (*   * &(OPTION_TYPE (PAIR_TYPE (\x v. v = is) (\x v. v = f))              *)
  (*        (SOME ((),())) retv /\ sub_spec_none f p is)`                    *)
  (* (HOL4 comment: ensures instantiation of type variables in              *)
  (*  open_option_NONE)                                                      *)
  (* >- (drule_all open_option_NONE \\ strip_tac \\ xapp)                    *)
  xlet "POSTv retv. SEP_EXISTS is f. STDIO fs STAR TextIOProof_INSTREAM_STR 0 is text fs STAR set_sep_cond (OPTION_TYPE (PAIR_TYPE (\\(x:1) v. v = is) (\\(x:1) v. v = f)) (SOME (one,one)) retv /\\ sub_spec_none f p is)" THENL
   [DRULE_ALL open_option_NONE THEN STRIP_TAC THEN xapp; ALL_TAC] THEN
  (* fs [std_preludeTheory.OPTION_TYPE_def, PAIR_TYPE_def] \\ xmatch         *)
  RFS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"; PAIR_TYPE_def] THEN xmatch THEN
  (* reverse $ xhandle `POSTv sv. STDIO (fastForwardFD fs 0) *                *)
  (*   &(OPTION_TYPE (LIST_TYPE (LIST_TYPE a)) (SOME(MAP (MAP g o tokens f)  *)
  (*     (lines_of_gen c0 (implode text))))) sv`                              *)
  (* >- (fs [std_preludeTheory.OPTION_TYPE_def] \\ xsimpl)                   *)
  cfTacticsLib_REVERSE (xhandle "POSTv sv. STDIO (fastForwardFD fs 0) STAR set_sep_cond (OPTION_TYPE (LIST_TYPE (LIST_TYPE a)) (SOME (MAP (MAP g o tokens f) (lines_of_gen c0 (implode text)))) sv)") THENL
   [RFS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"] THEN xsimpl; ALL_TAC] THEN
  (* xlet `POSTv v. STDIO (fastForwardFD fs 0) *                              *)
  (*   INSTREAM_LINES c0 0 is [] (fastForwardFD fs 0) *                      *)
  (*   &LIST_TYPE (LIST_TYPE a)                                               *)
  (*     (MAP (MAP g o tokens f) (lines_of_gen c0 (implode text))) v`        *)
  (* >- (xapp \\ ntac 4 $ first_assum $ irule_at (Pos hd) \\ xsimpl          *)
  (*     \\ qexistsl [`lines_of_gen c0 (implode text)`, `fs`, `0`, `emp`]    *)
  (*     \\ conj_tac                                                          *)
  (*     >- (simp [INSTREAM_LINES_def] \\ xsimpl \\ qexists `text` \\ xsimpl) *)
  (*     \\ xsimpl)                                                           *)
  xlet "POSTv v. STDIO (fastForwardFD fs 0) STAR TextIOProof_INSTREAM_LINES c0 0 is [] (fastForwardFD fs 0) STAR set_sep_cond (LIST_TYPE (LIST_TYPE a) (MAP (MAP g o tokens f) (lines_of_gen c0 (implode text))) v)" THENL
   [xapp THEN REPLICATE_TAC 4 (FIRST_ASSUM (BAS6UAUX_IRULE_AT (Pos hd))) THEN xsimpl THEN
    MAP_EVERY QEXISTS_TAC ["lines_of_gen c0 (implode text)"; "fs"; "0"; "set_sep_emp"] THEN
    CONJ_TAC THENL
     [SIMP[ARITH_LIN_ss; TextIOProof_INSTREAM_LINES_def] THEN xsimpl THEN
      QEXISTS_TAC "text" THEN xsimpl;
      ALL_TAC] THEN
    xsimpl;
    ALL_TAC] THEN
  (* xlet_auto >- (xcon \\ xsimpl) \\ fs [sub_spec_none_def]                 *)
  (* \\ simp [INSTREAM_LINES_def] \\ xpull                                    *)
  (xlet_auto THENL [xcon THEN xsimpl; ALL_TAC]) THEN RFS[ARITH_LIN_ss; sub_spec_none_def] THEN
  SIMP[ARITH_LIN_ss; TextIOProof_INSTREAM_LINES_def] THEN xpull THEN
  (* xlet `POSTv u. STDIO (fastForwardFD fs 0)`                               *)
  (* >- (xapp \\ qrefinel [`emp`, `rest`, `_`, `fs`] \\ xsimpl               *)
  (*     \\ metis_tac [STDIO_INSTREAM_STR_fastForwardFD_forwardFD])          *)
  xlet "POSTv u. STDIO (fastForwardFD fs 0)" THENL
   [xapp THEN QREFINEL_TAC ["set_sep_emp"; "rest"; "_"; "fs"] THEN xsimpl THEN
    ASM_MESON_TAC[STDIO_INSTREAM_STR_fastForwardFD_forwardFD];
    ALL_TAC] THEN
  (* xcon \\ xsimpl \\ simp [std_preludeTheory.OPTION_TYPE_def]              *)
  xcon THEN xsimpl THEN SIMP[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"]);;
let _ = cf_save_spec "TextIOProof" "inputAllTokensFrom_NONE" inputAllTokensFrom_NONE;;

(* inputLineWith_spec_lines_and_terminator (HOL4 lines 7532-7580) *)
(* HOL4's script step by step, as inputLineTokens_spec_lines;                *)
(* HOL4's irule_at: BAS6UAUX_IRULE_AT.  DROP 1 lines: HOL4 TL; DROP 1 as     *)
(* TL [] = [] in HOL4 (see the README).                                       *)
let inputLineWith_spec_lines_and_terminator = prove
 (`ml_CHAR c0 c0v ==>
   cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
     TextIO_inputLineWith_v [c0v; is]
     (STDIO fs STAR TextIOProof_INSTREAM_LINES c0 fd is lines fs)
     (POSTv v.
        SEP_EXISTS k.
          STDIO (forwardFD fs fd k) STAR
          TextIOProof_INSTREAM_LINES c0 fd is (DROP 1 lines) (forwardFD fs fd k) STAR
          set_sep_cond (OPTION_TYPE STRING_TYPE (oHD lines) v /\
                        !s. oHD lines = SOME s ==> ?s0. s = strcat s0 (chr_to_str c0)))`,
  (* strip_tac \\ fs [INSTREAM_LINES_def] \\ xpull                            *)
  (* \\ xapp_spec inputLineWith_spec_STR \\ rveq                               *)
  (* \\ strip_assume_tac (Q.SPEC `rest` split_exists)                          *)
  (* \\ first_assum (irule_at Any) \\ first_assum (irule_at Any)               *)
  (* \\ qexists_tac`text` \\ simp[] \\ qexists_tac `fs` \\ qexists_tac `fd`    *)
  (* \\ xsimpl \\ fs [] \\ rpt strip_tac                                        *)
  (* \\ qexists_tac `x` \\ qexists_tac `TL text` \\ xsimpl                      *)
  STRIP_TAC THEN RFS[ARITH_LIN_ss; TextIOProof_INSTREAM_LINES_def] THEN xpull THEN
  xapp_spec inputLineWith_spec_STR THEN RVEQ_TAC THEN
  QSPEC_THEN "rest" STRIP_ASSUME_TAC split_exists THEN
  FIRST_ASSUM (BAS6UAUX_IRULE_AT Any) THEN FIRST_ASSUM (BAS6UAUX_IRULE_AT Any) THEN
  QEXISTS_TAC "text" THEN SIMP[ARITH_LIN_ss] THEN QEXISTS_TAC "fs" THEN QEXISTS_TAC "fd" THEN
  xsimpl THEN RFS[ARITH_LIN_ss] THEN REPEAT STRIP_TAC THEN
  QEXISTS_TAC "x" THEN QEXISTS_TAC "DROP 1 text" THEN xsimpl THEN
  (* reverse (Cases_on `to_read = "" ==> text <> ""`) \\ fs []               *)
  (* THEN1 (EVAL_TAC \\ fs [std_preludeTheory.OPTION_TYPE_def])              *)
  cfTacticsLib_REVERSE (QCASES_ON "to_read = [] ==> ~(text = [])") THEN
  RFS[ARITH_LIN_ss; NOT_ss] THENL
   [SIMP[lines_of_gen_def] THEN RFS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"]; ALL_TAC] THEN
  (* Cases_on `text = ""` \\ fs [] \\ fs [lines_of_gen_def]                  *)
  (* THEN1 (`~EXISTS ($= c0) to_read` by fs [EXISTS_MEM,EVERY_MEM]           *)
  (*   \\ drule splitlines_at_not_exists2 \\ fs []                            *)
  (*   \\ fs [strcat_def,concat_def,chr_to_str_def]                           *)
  (*   \\ Cases_on `to_read` \\ fs [])                                        *)
  QCASES_ON "text = []" THEN RFS[ARITH_LIN_ss] THEN RFS[ARITH_LIN_ss; lines_of_gen_def] THENL
   [QBY "~EX ((=) c0) to_read" (RFS[ARITH_LIN_ss; EXISTS_MEM; EVERY_MEM]) THEN
    DRULE splitlines_at_not_exists2 THEN RFS[ARITH_LIN_ss] THEN
    RFS[ARITH_LIN_ss; strcat_def; mlstring_concat_def; chr_to_str_def] THEN
    QCASES_ON "to_read" THEN RFS[ARITH_LIN_ss];
    ALL_TAC] THEN
  (* Cases_on `to_read = []` \\ fs []                                         *)
  (* THEN1 (Cases_on `text` \\ fs [] \\ fs [splitlines_at_hd_c0]             *)
  (*   \\ fs [strcat_def,concat_def,chr_to_str_def,AllCaseEqs()])            *)
  (* (HOL4's fs closes ?s0. [c0] = explode s0 ++ [c0] with listTheory's      *)
  (* APPEND_EQ_SELF [simp], which the kit's simpset lacks: p5's              *)
  (* BAS6TAUX_APPEND_EQ_SELF in the list)                                     *)
  QCASES_ON "to_read = []" THEN RFS[ARITH_LIN_ss] THENL
   [NAMED_CASES_ON "text" [""; "h t"] THEN RFS[ARITH_LIN_ss] THEN
    RFS[ARITH_LIN_ss; splitlines_at_hd_c0] THEN
    RFS([ARITH_LIN_ss; strcat_def; mlstring_concat_def; chr_to_str_def; BAS6TAUX_APPEND_EQ_SELF] @
        all_case_eqs());
    ALL_TAC] THEN
  (* `EXISTS ($= c0) rest` by (fs [] \\ Cases_on `text` \\ fs [])            *)
  (* \\ drule splitlines_at_takeUntil_exists2 \\ fs []                        *)
  (* \\ `takeUntil ($= c0) (STRCAT to_read text) = to_read` by                *)
  (*   (`~EXISTS ($= c0) to_read` by fs [EXISTS_MEM,EVERY_MEM]                *)
  (*    \\ drule takeUntil_append_not_exists_l \\ fs []                       *)
  (*    \\ Cases_on `text` \\ fs [] \\ EVAL_TAC)                              *)
  (* \\ `DROP (SUC (STRLEN to_read)) (STRCAT to_read text) = TL text` by      *)
  (*   (as in inputLineTokens_spec_lines, BAS6TAUX_APPEND_CONS_SNOC first)   *)
  (* \\ fs [] \\ Cases_on `to_read` \\ fs [strcat_def,concat_def,chr_to_str_def] *)
  QBY "EX ((=) c0) rest"
    (RFS[ARITH_LIN_ss] THEN NAMED_CASES_ON "text" [""; "h t"] THEN RFS[ARITH_LIN_ss]) THEN
  DRULE splitlines_at_takeUntil_exists2 THEN RFS[ARITH_LIN_ss] THEN
  QBY "takeUntil ((=) c0) (APPEND to_read text) = to_read"
    (QBY "~EX ((=) c0) to_read" (RFS[ARITH_LIN_ss; EXISTS_MEM; EVERY_MEM]) THEN
     DRULE takeUntil_append_not_exists_l THEN RFS[ARITH_LIN_ss] THEN
     NAMED_CASES_ON "text" [""; "h t"] THEN RFS[ARITH_LIN_ss] THEN SIMP[takeUntil_def]) THEN
  QBY "DROP (SUC (LENGTH to_read)) (APPEND to_read text) = DROP 1 text"
    (NAMED_CASES_ON "text" [""; "h t"] THEN RFS[ARITH_LIN_ss] THEN
     ONCE_REWRITE_TAC[BAS6TAUX_APPEND_CONS_SNOC] THEN
     BAS6SAUX_MATCH_GOALSUB_ABBREV_TAC "DROP k (APPEND xs ys)" THEN
     QSUFF_TAC "k = LENGTH xs" THEN RFS[ARITH_LIN_ss; DROP_LENGTH_APPEND] THEN
     BAS6SAUX_UNABBREV_TAC ["k"; "xs"; "ys"] THEN RFS[ARITH_LIN_ss]) THEN
  RFS[ARITH_LIN_ss] THEN QCASES_ON "to_read" THEN
  RFS[ARITH_LIN_ss; strcat_def; mlstring_concat_def; chr_to_str_def]);;
let _ = cf_save_spec "TextIOProof" "inputLineWith_spec_lines_and_terminator" inputLineWith_spec_lines_and_terminator;;

(* inputLine_spec_lines_and_terminator (HOL4 lines 7582-7594) *)
(* HOL4's script step by step; xapp takes                                     *)
(* inputLineWith_spec_lines_and_terminator (HOL4's order: before the [local] *)
(* inputLineWith_spec_STR).  DROP 1 lines: HOL4 TL; DROP 1 as TL [] = [] in *)
(* HOL4 (see the README).  HOL4's #"\n" is CHR 10; the program's literal     *)
(* is the ASCII constructor form, so simp[CHAR_def] has CHR_DEF too.        *)
let inputLine_spec_lines_and_terminator = prove
 (`cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
     TextIO_inputLine_v [is]
     (STDIO fs STAR TextIOProof_INSTREAM_LINES (CHR 10) fd is lines fs)
     (POSTv v.
        SEP_EXISTS k.
          STDIO (forwardFD fs fd k) STAR
          TextIOProof_INSTREAM_LINES (CHR 10) fd is (DROP 1 lines) (forwardFD fs fd k) STAR
          set_sep_cond (OPTION_TYPE STRING_TYPE (oHD lines) v /\
                        !s. oHD lines = SOME s ==> ?s0. s = strcat s0 (chr_to_str (CHR 10))))`,
  (* xcf_with_def TextIO_inputLine_v_def >> xapp >> simp[CHAR_def]           *)
  xcf_with_def (ml_prog_fetch "TextIO_inputLine_v_def") THEN
  xapp THEN SIMP[ARITH_LIN_ss; ml_CHAR_def; CHR_DEF]);;
let _ = cf_save_spec "TextIOProof" "inputLine_spec_lines_and_terminator" inputLine_spec_lines_and_terminator;;

(* inputLineWith_spec_lines (HOL4 lines 7596-7610) *)
(* HOL4's script step by step; xapp takes                                     *)
(* inputLineWith_spec_lines_and_terminator (HOL4's order: before the [local] *)
(* inputLineWith_spec_STR); irule_at: BAS6UAUX_IRULE_AT; metis_tac          *)
(* ASM_MESON_TAC.  DROP 1 lines: HOL4 TL; DROP 1 as TL [] = [] in HOL4:     *)
(* see the README.                                                           *)
let inputLineWith_spec_lines = prove
 (`ml_CHAR c0 c0v ==>
   cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
     TextIO_inputLineWith_v [c0v; is]
     (STDIO fs STAR TextIOProof_INSTREAM_LINES c0 fd is lines fs)
     (POSTv v.
        SEP_EXISTS k.
          STDIO (forwardFD fs fd k) STAR
          TextIOProof_INSTREAM_LINES c0 fd is (DROP 1 lines) (forwardFD fs fd k) STAR
          set_sep_cond (OPTION_TYPE STRING_TYPE (oHD lines) v))`,
  (* strip_tac >> xapp >> xsimpl >> first_assum $ irule_at Any >>            *)
  (* qexistsl [`lines`, `fs`, `fd`, `GC`] >> simp[] >> xsimpl >>              *)
  (* rw[] >> metis_tac[SEP_IMP_REFL]                                           *)
  STRIP_TAC THEN xapp THEN xsimpl THEN
  FIRST_ASSUM (BAS6UAUX_IRULE_AT Any) THEN
  MAP_EVERY QEXISTS_TAC ["lines"; "fs"; "fd"; "cf_GC"] THEN SIMP[ARITH_LIN_ss] THEN xsimpl THEN
  RW[ARITH_LIN_ss] THEN ASM_MESON_TAC[SEP_IMP_REFL]);;
let _ = cf_save_spec "TextIOProof" "inputLineWith_spec_lines" inputLineWith_spec_lines;;

(* inputLine_spec_lines (HOL4 lines 7612-7623) *)
(* HOL4's script step by step; simp[CHAR_def] with CHR_DEF                 *)
(* (the program's literal is the ASCII constructor form).  DROP 1 lines:    *)
(* HOL4 TL; DROP 1 as TL [] = [] in HOL4 (see the README).                 *)
let inputLine_spec_lines = prove
 (`cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
     TextIO_inputLine_v [is]
     (STDIO fs STAR TextIOProof_INSTREAM_LINES (CHR 10) fd is lines fs)
     (POSTv v.
        SEP_EXISTS k.
          STDIO (forwardFD fs fd k) STAR
          TextIOProof_INSTREAM_LINES (CHR 10) fd is (DROP 1 lines) (forwardFD fs fd k) STAR
          set_sep_cond (OPTION_TYPE STRING_TYPE (oHD lines) v))`,
  (* xcf_with_def TextIO_inputLine_v_def >> xapp_spec inputLineWith_spec_lines *)
  (* >> simp[CHAR_def]                                                          *)
  xcf_with_def (ml_prog_fetch "TextIO_inputLine_v_def") THEN
  xapp_spec inputLineWith_spec_lines THEN SIMP[ARITH_LIN_ss; ml_CHAR_def; CHR_DEF]);;
let _ = cf_save_spec "TextIOProof" "inputLine_spec_lines" inputLine_spec_lines;;

(* inputLines_aux_spec (HOL4 lines 7625-7665) *)
(* HOL4's script step by step, as inputAllTokens_aux_spec.                  *)
(* xlet's DROP 1 lines: HOL4 TL; DROP 1 as TL [] = [] in HOL4:             *)
(* see the README.                                                           *)
let inputLines_aux_spec = prove
 (`!lines acc accv fs.
     ml_CHAR c0 c0v /\ LIST_TYPE STRING_TYPE acc accv ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       TextIO_inputLines_aux_v [c0v; is; accv]
       (STDIO fs STAR TextIOProof_INSTREAM_LINES c0 fd is lines fs)
       (POSTv v.
          SEP_EXISTS k.
            STDIO (forwardFD fs fd k) STAR
            TextIOProof_INSTREAM_LINES c0 fd is [] (forwardFD fs fd k) STAR
            set_sep_cond (LIST_TYPE STRING_TYPE (APPEND (REVERSE acc) lines) v))`,
  (* gen_tac \\ completeInduct_on `LENGTH lines` \\ rpt strip_tac           *)
  (* \\ xcf_with_def TextIO_inputLines_aux_v_def \\ rveq \\ fs [PULL_FORALL] *)
  GEN_TAC THEN BAS6SAUX_COMPLETE_INDUCT_ON "LENGTH (lines:mlstring list)" THEN REPEAT STRIP_TAC THEN
  xcf_with_def (ml_prog_fetch "TextIO_inputLines_aux_v_def") THEN
  RVEQ_TAC THEN RFS[ARITH_LIN_ss; PULL_FORALL] THEN
  (* xlet `POSTv v. SEP_EXISTS k. STDIO (forwardFD fs fd k) *               *)
  (*   INSTREAM_LINES c0 fd is (TL lines) (forwardFD fs fd k) *             *)
  (*   & (OPTION_TYPE STRING_TYPE (oHD lines) v)`                           *)
  (* THEN1 (xapp_spec inputLineWith_spec_lines \\ gvs[])                     *)
  xlet "POSTv v. SEP_EXISTS k. STDIO (forwardFD fs fd k) STAR TextIOProof_INSTREAM_LINES c0 fd is (DROP 1 lines) (forwardFD fs fd k) STAR set_sep_cond (OPTION_TYPE STRING_TYPE (oHD lines) v)" THENL
   [xapp_spec inputLineWith_spec_lines THEN GVS[ARITH_LIN_ss]; ALL_TAC] THEN
  (* Cases_on `lines` \\ fs [std_preludeTheory.OPTION_TYPE_def] \\ rveq     *)
  (* \\ xmatch \\ fs []                                                       *)
  NAMED_CASES_ON "lines" [""; "h t"] THEN RFS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"] THEN
  RVEQ_TAC THEN xmatch THEN RFS[ARITH_LIN_ss] THENL
   [(* xapp_spec (ListProgTheory.reverse_v_thm |> GEN_ALL |>               *)
    (*   Q.ISPEC `STRING_TYPE`)                                             *)
    (* \\ asm_exists_tac \\ fs [] \\ xsimpl \\ rw [] \\ qexists_tac `k` \\ xsimpl *)
    xapp_spec (ISPEC `STRING_TYPE` (GEN_ALL (tr_fetch "reverse_v_thm"))) THEN
    cfTacticsLib_asm_exists_tac THEN RFS[ARITH_LIN_ss] THEN xsimpl THEN RW[ARITH_LIN_ss] THEN
    QEXISTS_TAC "k" THEN xsimpl;
    ALL_TAC] THEN
  (* xlet_auto THEN1 (xcon \\ xsimpl \\ fs []) \\ rveq \\ fs [] \\ xapp      *)
  (xlet_auto THENL [xcon THEN xsimpl THEN RFS[ARITH_LIN_ss]; ALL_TAC]) THEN
  RVEQ_TAC THEN RFS[ARITH_LIN_ss] THEN xapp THEN
  (* qexists_tac `emp` \\ xsimpl \\ qexists_tac `t`                          *)
  (* \\ qexists_tac `forwardFD fs fd k` \\ qexists_tac `h::acc`              *)
  (* \\ fs [LIST_TYPE_def] \\ xsimpl \\ rw [] \\ qexists_tac `x+k`          *)
  (* \\ fs [forwardFD_o] \\ xsimpl \\ pop_assum mp_tac                      *)
  (* \\ rewrite_tac [GSYM APPEND_ASSOC,APPEND]                               *)
  QEXISTS_TAC "set_sep_emp" THEN xsimpl THEN QEXISTS_TAC "t" THEN
  QEXISTS_TAC "forwardFD fs fd k" THEN QEXISTS_TAC "CONS h acc" THEN
  RFS[ARITH_LIN_ss; LIST_TYPE_def] THEN xsimpl THEN RW[ARITH_LIN_ss] THEN QEXISTS_TAC "x + k" THEN
  RFS[ARITH_LIN_ss; forwardFD_o] THEN xsimpl THEN POP_ASSUM MP_TAC THEN
  REWRITE_TAC[GSYM APPEND_ASSOC; APPEND]);;
let _ = cf_save_spec "TextIOProof" "inputLines_aux_spec" inputLines_aux_spec;;

(* inputLines_spec (HOL4 lines 7667-7705) *)
(* HOL4's script step by step; HOL4's gs is RFS.  HOL4's                    *)
(* simplifier also uses pair_map_eq [simp] flipped ((a,b) = (I ## (+) x) z): *)
(* p5's BAS6TAUX_pair_map_eq_flip in the gs list.  HOL4's                    *)
(* qmatch_assum_rename_tac is RENAME_TAC.  HOL4's PairCases_on `x'` is       *)
(* PAIR_CASES_ON `x:inode#mode#num`: HOL4 names the descriptor triple x'     *)
(* (an x is free already), HOL Light's variants (names and types compared)   *)
(* name it x beside the num x (type-sensitive capture                        *)
(* avoidance).                                                               *)
let inputLines_spec = prove
 (`ml_CHAR c0 c0v ==>
   cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
     TextIO_inputLines_v [c0v; is]
     (STDIO fs STAR TextIOProof_INSTREAM_LINES c0 fd is lines fs)
     (POSTv v.
        STDIO (fastForwardFD fs fd) STAR
        TextIOProof_INSTREAM_LINES c0 fd is [] (fastForwardFD fs fd) STAR
        set_sep_cond (LIST_TYPE STRING_TYPE lines v))`,
  (* rw [] \\ xcf_with_def TextIO_inputLines_v_def                           *)
  (* \\ xlet_auto THEN1 (xcon \\ xsimpl \\ fs [])                             *)
  (* \\ xapp_spec inputLines_aux_spec \\ qexists_tac `emp`                    *)
  (* \\ qexists_tac `lines` \\ qexists_tac `fs` \\ qexists_tac `fd`          *)
  (* \\ qexists_tac `c0` \\ qexists_tac `[]` \\ xsimpl                        *)
  (* \\ conj_tac >- fs [LIST_TYPE_def]                                        *)
  RW[ARITH_LIN_ss] THEN xcf_with_def (ml_prog_fetch "TextIO_inputLines_v_def") THEN
  (xlet_auto THENL [xcon THEN xsimpl THEN RFS[ARITH_LIN_ss]; ALL_TAC]) THEN
  xapp_spec inputLines_aux_spec THEN
  MAP_EVERY QEXISTS_TAC ["set_sep_emp"; "lines"; "fs"; "fd"; "c0"; "[]"] THEN xsimpl THEN
  CONJ_TAC THENL [RFS[ARITH_LIN_ss; LIST_TYPE_def]; ALL_TAC] THEN
  (* fs [INSTREAM_LINES_def,INSTREAM_STR_def] \\ xsimpl \\ rw[]               *)
  (* \\ gs[lines_of_gen_def] \\ rveq                                          *)
  (* \\ qmatch_assum_rename_tac `get_file_content _ _ = SOME (c,off)`         *)
  (* \\ gs[] \\ rveq \\ simp [GSYM PULL_EXISTS]                               *)
  RFS[ARITH_LIN_ss; TextIOProof_INSTREAM_LINES_def; TextIOProof_INSTREAM_STR_def] THEN xsimpl THEN
  RW[ARITH_LIN_ss] THEN RFS[ARITH_LIN_ss; lines_of_gen_def; BAS6TAUX_pair_map_eq_flip] THEN
  RVEQ_TAC THEN RENAME_TAC ["fsFFI_get_file_content _ _ = SOME (c,off)"] THEN
  RFS[ARITH_LIN_ss] THEN RVEQ_TAC THEN SIMP[ARITH_LIN_ss; GSYM PULL_EXISTS] THEN
  (* conj_tac                                                                 *)
  (* >- (qexists_tac `c` \\ gs[get_file_content_def,fastForwardFD_def]       *)
  (*     \\ PairCases_on `x'`                                                  *)
  (*     \\ qmatch_assum_rename_tac `ALOOKUP _ _ = SOME (ino,mode,off')`      *)
  (*     \\ gs[] \\ simp[miscTheory.the_def,AFUPDKEY_ALOOKUP,MAX_DEF])        *)
  CONJ_TAC THENL
   [QEXISTS_TAC "c" THEN RFS[ARITH_LIN_ss; fsFFI_get_file_content_def; fastForwardFD_def] THEN
    PAIR_CASES_ON `x:inode#mode#num` THEN RENAME_TAC ["ALOOKUP _ _ = SOME (ino,mode,off')"] THEN
    RFS[ARITH_LIN_ss] THEN SIMP[ARITH_LIN_ss; misc_the_def; AFUPDKEY_ALOOKUP; MAX_DEF];
    ALL_TAC] THEN
  (* conj_tac                                                                 *)
  (* >- (gs[get_mode_def,fastForwardFD_def,get_file_content_def]             *)
  (*     \\ PairCases_on `x'`                                                  *)
  (*     \\ qmatch_assum_rename_tac `ALOOKUP _ _ = SOME (ino,mode,off')`      *)
  (*     \\ gs[] \\ simp[miscTheory.the_def,AFUPDKEY_ALOOKUP])                *)
  CONJ_TAC THENL
   [RFS[ARITH_LIN_ss; get_mode_def; fastForwardFD_def; fsFFI_get_file_content_def] THEN
    PAIR_CASES_ON `x:inode#mode#num` THEN RENAME_TAC ["ALOOKUP _ _ = SOME (ino,mode,off')"] THEN
    RFS[ARITH_LIN_ss] THEN SIMP[ARITH_LIN_ss; misc_the_def; AFUPDKEY_ALOOKUP];
    ALL_TAC] THEN
  (* xsimpl \\ simp[fastForwardFD_eq_forwardFD] \\ xsimpl                    *)
  xsimpl THEN SIMP[ARITH_LIN_ss; fastForwardFD_eq_forwardFD] THEN xsimpl);;
let _ = cf_save_spec "TextIOProof" "inputLines_spec" inputLines_spec;;

(* inputLinesFile_spec (HOL4 lines 7707-7772) *)
(* HOL4's script step by step, as inputAllTokensFile_spec (the               *)
(* same conventions).                                                          *)
let inputLinesFile_spec = prove
 (`ml_CHAR c0 c0v /\
   FILENAME f fv /\
   CARD (set_of_list (MAP FST (IO_fs_infds fs))) < MIN (IO_fs_maxFD fs) (256 EXP 8) ==>
   cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
     TextIO_inputLinesFile_v [c0v; fv]
     (STDIO fs)
     (POSTv sv. set_sep_cond (OPTION_TYPE (LIST_TYPE STRING_TYPE)
                   (if inFS_fname fs f then SOME (all_lines_file_gen c0 fs f) else NONE) sv)
                STAR STDIO fs)`,
  (* rpt strip_tac \\ xcf_with_def TextIO_inputLinesFile_v_def               *)
  REPEAT STRIP_TAC THEN xcf_with_def (ml_prog_fetch "TextIO_inputLinesFile_v_def") THEN
  (* reverse (Cases_on `STD_streams fs`) >- (fs [STDIO_def] \\ xpull)        *)
  cfTacticsLib_REVERSE (QCASES_ON "STD_streams fs") THENL
   [RFS[ARITH_LIN_ss; STDIO_def] THEN xpull; ALL_TAC] THEN
  (* reverse (Cases_on`consistentFS fs`)                                     *)
  (* >- (fs [STDIO_def,IOFS_def,wfFS_def,consistentFS_def] \\ xpull \\ metis_tac[]) *)
  cfTacticsLib_REVERSE (QCASES_ON "consistentFS fs") THENL
   [RFS[ARITH_LIN_ss; STDIO_def; IOFS_def; wfFS_def; consistentFS_def] THEN xpull THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  (* reverse IF_CASES_TAC                                                     *)
  (* >- (xhandle`POSTe ev. &BadFileName_exn ev * STDIO fs`                   *)
  (*     >- (xlet_auto_spec (SOME openIn_STDIO_spec) \\ xsimpl)              *)
  (*     \\ fs[BadFileName_exn_def] \\ xcases \\ rw[]                        *)
  (*     \\ xcon \\ xsimpl \\ fs [std_preludeTheory.OPTION_TYPE_def])        *)
  cfTacticsLib_REVERSE COND_CASES_TAC THENL
   [xhandle "POSTe ev. set_sep_cond (BadFileName_exn ev) STAR STDIO fs" THENL
     [xlet_auto_spec (Some openIn_STDIO_spec) THEN xsimpl; ALL_TAC] THEN
    RFS[ARITH_LIN_ss; BadFileName_exn_def] THEN xcases THEN RW[ARITH_LIN_ss] THEN
    xcon THEN xsimpl THEN RFS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"];
    ALL_TAC] THEN
  (* qmatch_goalsub_abbrev_tac`$POSTv Qval` \\ xhandle`$POSTv Qval` \\ xsimpl *)
  BAS6SAUX_MATCH_GOALSUB_ABBREV_TAC "(POSTv) Qval" THEN xhandle "(POSTv) Qval" THEN xsimpl THEN
  (* xlet_auto_spec (SOME openIn_spec_lines) \\ xsimpl \\ unabbrev_all_tac   *)
  (* \\ qabbrev_tac `fs1 = openFileFS f fs ReadMode 0`                       *)
  xlet_auto_spec (Some openIn_spec_lines) THEN xsimpl THEN BAS6SAUX_UNABBREV_TAC ["Qval"] THEN
  ABBREV_TAC `fs1 = fsFFI_openFileFS f fs ReadMode 0` THEN
  (* xlet `(POSTv v. STDIO (fastForwardFD fs1 (nextFD fs)) *                  *)
  (*   INSTREAM_LINES c0 (nextFD fs) is [] (fastForwardFD fs1 (nextFD fs)) *  *)
  (*   & LIST_TYPE STRING_TYPE (all_lines_file_gen c0 fs f) v)`              *)
  (* THEN1 (xapp_spec inputLines_spec \\ qexists_tac `emp`                   *)
  (*   \\ qexists_tac `all_lines_file_gen c0 fs f` \\ qexists_tac `fs1`      *)
  (*   \\ qexists_tac `nextFD fs` \\ qexists_tac `c0` \\ xsimpl \\ rw [])     *)
  xlet "POSTv v. STDIO (fastForwardFD fs1 (fsFFI_nextFD fs)) STAR TextIOProof_INSTREAM_LINES c0 (fsFFI_nextFD fs) is [] (fastForwardFD fs1 (fsFFI_nextFD fs)) STAR set_sep_cond (LIST_TYPE STRING_TYPE (all_lines_file_gen c0 fs f) v)" THENL
   [xapp_spec inputLines_spec THEN
    MAP_EVERY QEXISTS_TAC ["set_sep_emp"; "all_lines_file_gen c0 fs f"; "fs1"; "fsFFI_nextFD fs"; "c0"] THEN
    xsimpl THEN RW[ARITH_LIN_ss];
    ALL_TAC] THEN
  (* xlet `POSTv v. STDIO fs`                                                 *)
  (* THEN1 (xapp_spec closeIn_spec_lines \\ qexists_tac `emp`               *)
  (*   \\ qexists_tac `[]` \\ qexists_tac `fastForwardFD fs1 (nextFD fs)`   *)
  (*   \\ qexists_tac `nextFD fs` \\ qexists_tac `c0` (no xsimpl here)      *)
  xlet "POSTv v. STDIO fs" THENL
   [xapp_spec closeIn_spec_lines THEN
    MAP_EVERY QEXISTS_TAC ["set_sep_emp"; "[]"; "fastForwardFD fs1 (fsFFI_nextFD fs)";
                           "fsFFI_nextFD fs"; "c0"] THEN
    (* conj_tac THEN1 (fs [forwardFD_def,Abbr`fs1`]                          *)
    (*   \\ imp_res_tac fsFFIPropsTheory.nextFD_ltX \\ fs []                 *)
    (*   \\ imp_res_tac fsFFIPropsTheory.STD_streams_nextFD \\ fs [])        *)
    CONJ_TAC THENL
     [BAS6SAUX_UNABBREV_TAC ["fs1"] THEN RFS[ARITH_LIN_ss; forwardFD_def] THEN
      IMP_RES_TAC nextFD_ltX THEN RFS[ARITH_LIN_ss] THEN
      IMP_RES_TAC STD_streams_nextFD THEN RFS[ARITH_LIN_ss];
      ALL_TAC] THEN
    (* `validFileFD (nextFD fs) (fastForwardFD fs1 (nextFD fs)).infds` by    *)
    (*   (simp[validFileFD_fastForwardFD]>> simp[Abbr`fs1`]                  *)
    (*    \\ imp_res_tac fsFFIPropsTheory.nextFD_ltX \\ fs []                *)
    (*    \\ match_mp_tac validFileFD_nextFD \\ fs [])                       *)
    QBY "validFileFD (fsFFI_nextFD fs) (IO_fs_infds (fastForwardFD fs1 (fsFFI_nextFD fs)))"
      (SIMP[ARITH_LIN_ss; validFileFD_fastForwardFD] THEN BAS6SAUX_UNABBREV_TAC ["fs1"] THEN
       SIMP[ARITH_LIN_ss] THEN IMP_RES_TAC nextFD_ltX THEN RFS[ARITH_LIN_ss] THEN
       MATCH_MP_TAC validFileFD_nextFD THEN RFS[ARITH_LIN_ss]) THEN
    (* xsimpl \\ rw [Abbr`fs1`,fsFFIPropsTheory.forwardFD_ADELKEY_same]      *)
    (* \\ imp_res_tac LESS_IMP_LESS_OR_EQ                                     *)
    (* \\ imp_res_tac fsFFIPropsTheory.nextFD_leX \\ fs []                   *)
    (* \\ drule fsFFIPropsTheory.openFileFS_ADELKEY_nextFD \\ fs [] \\ xsimpl *)
    xsimpl THEN BAS6SAUX_UNABBREV_TAC ["fs1"] THEN RW[ARITH_LIN_ss; forwardFD_ADELKEY_same] THEN
    IMP_RES_TAC LESS_IMP_LESS_OR_EQ THEN IMP_RES_TAC nextFD_leX THEN
    RFS[ARITH_LIN_ss; CFT3AUX_MIN_LE] THEN
    DRULE openFileFS_ADELKEY_nextFD THEN RFS[ARITH_LIN_ss] THEN xsimpl;
    ALL_TAC] THEN
  (* xcon \\ xsimpl \\ fs [std_preludeTheory.OPTION_TYPE_def]                *)
  xcon THEN xsimpl THEN RFS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"]);;
let _ = cf_save_spec "TextIOProof" "inputLinesFile_spec" inputLinesFile_spec;;

(* inputLinesStdIn_spec (HOL4 lines 7774-7800) *)
(* HOL4's script step by step; metis_tac[] is ASM_MESON_TAC[].               *)
let inputLinesStdIn_spec = prove
 (`ml_CHAR c0 c0v /\
   TextIOProof_stdin_content fs = SOME text ==>
   cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
     TextIO_inputLinesStdIn_v [c0v]
     (STDIO fs)
     (POSTv sv.
        set_sep_cond (LIST_TYPE STRING_TYPE (lines_of_gen c0 (implode text)) sv) STAR
        STDIO (fastForwardFD fs 0))`,
  (* rpt strip_tac \\ xcf_with_def TextIO_inputLinesStdIn_v_def             *)
  (* \\ reverse (Cases_on `STD_streams fs`) >- (fs [STDIO_def] \\ xpull)     *)
  (* \\ reverse (Cases_on`consistentFS fs`)                                   *)
  (* >- (fs [STDIO_def,IOFS_def,wfFS_def,consistentFS_def] \\ xpull          *)
  (*     \\ metis_tac[])                                                      *)
  REPEAT STRIP_TAC THEN xcf_with_def (ml_prog_fetch "TextIO_inputLinesStdIn_v_def") THEN
  cfTacticsLib_REVERSE (QCASES_ON "STD_streams fs") THENL
   [RFS[ARITH_LIN_ss; STDIO_def] THEN xpull; ALL_TAC] THEN
  cfTacticsLib_REVERSE (QCASES_ON "consistentFS fs") THENL
   [RFS[ARITH_LIN_ss; STDIO_def; IOFS_def; wfFS_def; consistentFS_def] THEN xpull THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  (* xlet_auto >- (xcon \\ xsimpl)                                            *)
  (* \\ xlet_auto_spec (SOME openStdIn_spec_lines) \\ xsimpl                  *)
  (* \\ xapp_spec inputLines_spec \\ qexists_tac `emp`                        *)
  (* \\ qexists_tac `lines_of_gen c0 (implode text)` \\ qexists_tac `fs`     *)
  (* \\ qexists_tac `0` \\ qexists_tac `c0` \\ xsimpl \\ rw []                  *)
  (xlet_auto THENL [xcon THEN xsimpl; ALL_TAC]) THEN
  xlet_auto_spec (Some openStdIn_spec_lines) THEN xsimpl THEN
  xapp_spec inputLines_spec THEN
  MAP_EVERY QEXISTS_TAC ["set_sep_emp"; "lines_of_gen c0 (implode text)"; "fs"; "0"; "c0"] THEN
  xsimpl THEN RW[ARITH_LIN_ss]);;
let _ = cf_save_spec "TextIOProof" "inputLinesStdIn_spec" inputLinesStdIn_spec;;

(* extend_array_spec (HOL4 lines 7802-7812) *)
(* HOL4's script step by step; xsimpl's linear arithmetic                   *)
(* (2 * n - n) closes the goal before HOL4's last simp[DROP_REPLICATE].     *)
let extend_array_spec = prove
 (`!arrv arr.
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       TextIO_extend_array_v [arrv] (cf_W8ARRAY arrv arr)
       (POSTv v. cf_W8ARRAY v (APPEND arr (REPLICATE (LENGTH arr) (word 0))))`,
  (* rpt strip_tac \\ xcf_with_def TextIO_extend_array_v_def                *)
  (* \\ ntac 5 (xlet_auto >- xsimpl) \\ xret \\ xsimpl \\ simp[DROP_REPLICATE] *)
  REPEAT STRIP_TAC THEN xcf_with_def (ml_prog_fetch "TextIO_extend_array_v_def") THEN
  REPLICATE_TAC 5 (xlet_auto THENL [xsimpl; ALL_TAC]) THEN
  xret THEN xsimpl THEN SIMP[ARITH_LIN_ss; DROP_REPLICATE]);;
let _ = cf_save_spec "TextIOProof" "extend_array_spec" extend_array_spec;;

let map_n2w_ord = prove
 (`!xs ys. MAP ((word:num->byte) o ORD) xs = ys ==> xs = MAP (CHR o val) ys`,
  (* HOL4: Induct \\ Cases_on ys \\ gvs [] \\ rw [w2n_n2w]; here the        *)
  (* composition is the identity (CHR_w2n_n2w_ORD)                          *)
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[MAP_MAP_o; GSYM o_ASSOC; CHR_w2n_n2w_ORD; MAP_I; I_THM]);;

(* inputBuff_spec (HOL4 lines 7822-7870) *)
(* HOL4's script step by step.  HOL4's intLib.COOPER_TAC on                  *)
(* &w - &r = &(w - r): the equation moved to num (INT_EQ_SUB_RADD,           *)
(* INT_OF_NUM_ADD, INT_OF_NUM_EQ) and ASM_ARITH_TAC (as p2's                 *)
(* CFT2AUX_COOPER_TAC does for comparisons); irule_at Any EQ_REFL is         *)
(* BAS6UAUX_IRULE_AT_EQ_REFL; HOL4's EQ_IMPLIES is EQ_IMP.  HOL4's           *)
(* qpat_assum `INT (&w) v`: the assumption is ml_INT (&w) yv' here, and v    *)
(* occurs only in its hidden hypotheses (v = yv', ml_NUM w v, left by GVS);  *)
(* HOL4 takes a variable not free in the goal as a pattern variable, the     *)
(* kit's QPAT also fixes those of hidden hypotheses, so the                  *)
(* pattern has a wildcard there.                                             *)
let inputBuff_spec = prove
 (`!fd is text fs ne ie.
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       TextIO_inputBuff_v [is]
       (STDIO fs STAR TextIOProof_INSTREAM_STR' fd is text fs ne ie)
       (POSTv v.
          SEP_EXISTS xs ys.
            set_sep_cond (text = APPEND xs ys /\
                          STRING_TYPE (implode xs) v /\
                          (ne ==> LENGTH ys < LENGTH text)) STAR
            TextIOProof_INSTREAM_STR' fd is ys fs F T STAR
            STDIO fs)`,
  (* rw [INSTREAM_STR'_def] \\ xcf_with_def TextIO_inputBuff_v_def           *)
  (* \\ xpull \\ gvs [] \\ gvs [INSTREAM_BUFFERED_FD_def] \\ xpull \\ gvs []   *)
  (* \\ xmatch \\ gvs [astTheory.pat_bindings_def, REF_NUM_def]               *)
  (* \\ xpull \\ gvs []                                                        *)
  RW[ARITH_LIN_ss; TextIOProof_INSTREAM_STR'_def] THEN
  xcf_with_def (ml_prog_fetch "TextIO_inputBuff_v_def") THEN
  xpull THEN GVS[ARITH_LIN_ss] THEN
  GVS[ARITH_LIN_ss; TextIOProof_INSTREAM_BUFFERED_FD_def] THEN xpull THEN GVS[ARITH_LIN_ss] THEN
  xmatch THEN GVS[ARITH_LIN_ss; pat_bindings_def; REF_NUM_def] THEN xpull THEN GVS[ARITH_LIN_ss] THEN
  (* xlet_auto >- xsimpl \\ xlet_auto >- xsimpl \\ gvs []                     *)
  (* \\ xlet_auto >- xsimpl \\ gvs [NUM_def] \\ xlet_auto >- xsimpl           *)
  (* \\ xapp \\ gvs [NUM_def] \\ first_assum $ irule_at Any                   *)
  (xlet_auto THENL [xsimpl; ALL_TAC]) THEN (xlet_auto THENL [xsimpl; ALL_TAC]) THEN
  GVS[ARITH_LIN_ss] THEN (xlet_auto THENL [xsimpl; ALL_TAC]) THEN GVS[ARITH_LIN_ss; ml_NUM_def] THEN
  (xlet_auto THENL [xsimpl; ALL_TAC]) THEN
  xapp THEN GVS[ARITH_LIN_ss; ml_NUM_def] THEN FIRST_ASSUM (BAS6UAUX_IRULE_AT Any) THEN
  (* `&w - &r = &(w - r) :int` by                                            *)
  (*   (gvs [LESS_EQ_EXISTS,instream_buffered_inv_def]                        *)
  (*    \\ rewrite_tac [GSYM integerTheory.INT_OF_NUM_ADD] \\ intLib.COOPER_TAC) *)
  (* \\ fs [] \\ first_assum $ irule_at Any \\ qexists `bcontent` \\ simp []   *)
  (* \\ xsimpl \\ conj_tac >- gvs [instream_buffered_inv_def] \\ rw []         *)
  QBY "&w - &r = &(w - r):int"
    (GVS[ARITH_LIN_ss; LESS_EQ_EXISTS; instream_buffered_inv_def] THEN
     REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN
     REWRITE_TAC[INT_EQ_SUB_RADD; INT_OF_NUM_ADD; INT_OF_NUM_EQ] THEN ASM_ARITH_TAC) THEN
  RFS[ARITH_LIN_ss] THEN FIRST_ASSUM (BAS6UAUX_IRULE_AT Any) THEN
  QEXISTS_TAC "bcontent" THEN SIMP[ARITH_LIN_ss] THEN xsimpl THEN
  CONJ_TAC THENL [GVS[ARITH_LIN_ss; instream_buffered_inv_def]; ALL_TAC] THEN RW[ARITH_LIN_ss] THEN
  (* irule_at Any EQ_REFL \\ rename [`STRING_TYPE _ v_res`]                   *)
  (* \\ gvs [instream_buffered_inv_def]                                       *)
  (* \\ rpt $ qpat_assum `INT (&w) v` $ irule_at Any \\ gvs []                *)
  BAS6UAUX_IRULE_AT_EQ_REFL THEN RENAME_TAC ["STRING_TYPE _ v_res"] THEN
  GVS[ARITH_LIN_ss; instream_buffered_inv_def] THEN
  REPEAT (QPAT_ASSUM "ml_INT (&w) _" (BAS6UAUX_IRULE_AT Any)) THEN GVS[ARITH_LIN_ss] THEN
  (* `STRING_TYPE (implode active) v_res` by                                  *)
  (*   (pop_assum mp_tac \\ match_mp_tac EQ_IMPLIES \\ AP_THM_TAC             *)
  (*    \\ AP_TERM_TAC \\ imp_res_tac map_n2w_ord \\ fs [])                    *)
  (* \\ gvs [] \\ Cases_on `active` \\ gvs []                                   *)
  QBY "STRING_TYPE (implode active) v_res"
    (POP_ASSUM MP_TAC THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
     IMP_RES_TAC map_n2w_ord THEN RFS[ARITH_LIN_ss]) THEN
  GVS[ARITH_LIN_ss] THEN NAMED_CASES_ON "active" [""; "h t"] THEN GVS[ARITH_LIN_ss]);;
let _ = cf_save_local_spec "TextIOProof" "inputBuff_spec" inputBuff_spec;;

(* inputAll_aux_spec (HOL4 lines 7872-7925) *)
(* HOL4's script step by step.  HOL4's pop_assum $ irule_at                  *)
(* passes ASSUME t (its variables fixed): here BAS6UAUX_IRULE_AT Any o ASSUME *)
(* o concl, as BAS6UAUX_IRULE_AT generalises the free variables of a theorem  *)
(* without hypotheses (the ASSUME_TAC'd instance of INSTREAM_STR_fastForwardFD); *)
(* irule_at Any EQ_REFL is BAS6UAUX_IRULE_AT_EQ_REFL; AC STAR_ASSOC STAR_COMM *)
(* is set_sep's LSORTAUX_STAR_AC; HOL4's simplifier uses pair_map_eq flipped *)
(* (p5's BAS6TAUX_pair_map_eq_flip in the last gvs).                          *)
let inputAll_aux_spec = prove
 (`!text acc is fd fs ne ie accv.
     LIST_TYPE STRING_TYPE acc accv ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       TextIO_inputAll_aux_v [is; accv]
       (STDIO fs STAR TextIOProof_INSTREAM_STR' fd is text fs ne ie)
       (POSTv v.
          set_sep_cond (STRING_TYPE (mlstring_concat (APPEND (REVERSE acc) [implode text])) v)
          STAR TextIOProof_INSTREAM_STR fd is [] (fastForwardFD fs fd) STAR
          STDIO (fastForwardFD fs fd))`,
  (* strip_tac \\ completeInduct_on `2 * LENGTH text + if ne then 0 else 1` *)
  (* \\ rpt strip_tac \\ gvs [PULL_FORALL]                                    *)
  (* \\ xcf_with_def TextIO_inputAll_aux_v_def                                *)
  (* \\ qspecl_then [`fd`,`is`,`text`,`fs`,`ne`,`ie`] mp_tac inputBuff_spec  *)
  (* \\ strip_tac                                                              *)
  STRIP_TAC THEN
  BAS6SAUX_COMPLETE_INDUCT_ON "2 * LENGTH (text:char list) + (if ne then 0 else 1)" THEN
  REPEAT STRIP_TAC THEN GVS[ARITH_LIN_ss; PULL_FORALL] THEN
  xcf_with_def (ml_prog_fetch "TextIO_inputAll_aux_v_def") THEN
  QSPECL_THEN ["fd"; "is"; "text"; "fs"; "ne"; "ie"] MP_TAC inputBuff_spec THEN STRIP_TAC THEN
  (* xlet_auto >- (xsimpl \\ rw [] \\ irule_at Any EQ_REFL \\ gvs [] \\ xsimpl) *)
  xlet_auto THENL
   [xsimpl THEN RW[ARITH_LIN_ss] THEN BAS6UAUX_IRULE_AT_EQ_REFL THEN GVS[ARITH_LIN_ss] THEN xsimpl;
    ALL_TAC] THEN
  (* xlet_auto >- (xcon \\ xsimpl)                                            *)
  (* \\ assume_tac (refillBuffer_with_read_guard_spec_STR |> Q.INST [`input`|->`ys`]) *)
  (* \\ xlet_auto >- (xsimpl \\ rw [] \\ qexists `x` \\ xsimpl)              *)
  (* \\ rename [`nsBind <<new_acc>> new_acc_v`]                                *)
  (* \\ `LIST_TYPE STRING_TYPE (implode xs :: acc) new_acc_v` by              *)
  (*      gvs [LIST_TYPE_def]                                                 *)
  (* \\ gvs [] \\ Cases_on `ys = []` \\ gvs []                                 *)
  (* \\ xif \\ first_assum $ irule_at Any \\ simp []                           *)
  (xlet_auto THENL [xcon THEN xsimpl; ALL_TAC]) THEN
  ASSUME_TAC (INST [`ys:char list`,`input:char list`] refillBuffer_with_read_guard_spec_STR) THEN
  (xlet_auto THENL [xsimpl THEN RW[ARITH_LIN_ss] THEN QEXISTS_TAC "x" THEN xsimpl; ALL_TAC]) THEN
  RENAME_TAC ["nsBind (implode \"new_acc\") new_acc_v"] THEN
  QBY "LIST_TYPE STRING_TYPE (CONS (implode xs) acc) new_acc_v" (GVS[ARITH_LIN_ss; LIST_TYPE_def]) THEN
  GVS[ARITH_LIN_ss] THEN QCASES_ON "ys = []" THEN GVS[ARITH_LIN_ss] THEN
  xif THEN FIRST_ASSUM (BAS6UAUX_IRULE_AT Any) THEN SIMP[ARITH_LIN_ss] THENL
   [(* xlet_auto >- xsimpl \\ xapp \\ xsimpl \\ rw []                        *)
    (* \\ pop_assum $ irule_at Any \\ rw [] \\ irule SEP_IMP_TRANS           *)
    (* \\ assume_tac (INSTREAM_STR_fastForwardFD |> Q.INST [`x`|->`nr`])     *)
    (* \\ fs [AC STAR_ASSOC STAR_COMM] \\ pop_assum $ irule_at Any           *)
    (* \\ simp [INSTREAM_STR'_def,INSTREAM_STR_def] \\ xpull \\ xsimpl         *)
    (* \\ gvs []                                                              *)
    (xlet_auto THENL [xsimpl; ALL_TAC]) THEN xapp THEN xsimpl THEN RW[ARITH_LIN_ss] THEN
    POP_ASSUM (BAS6UAUX_IRULE_AT Any o ASSUME o concl) THEN RW[ARITH_LIN_ss] THEN
    IRULE SEP_IMP_TRANS THEN
    ASSUME_TAC (INST [`nr:num`,`x:num`] INSTREAM_STR_fastForwardFD) THEN
    RFS[ARITH_LIN_ss; LSORTAUX_STAR_AC] THEN
    POP_ASSUM (BAS6UAUX_IRULE_AT Any o ASSUME o concl) THEN
    SIMP[ARITH_LIN_ss; TextIOProof_INSTREAM_STR'_def; TextIOProof_INSTREAM_STR_def] THEN
    xpull THEN xsimpl THEN GVS[ARITH_LIN_ss; BAS6TAUX_pair_map_eq_flip];
    ALL_TAC] THEN
  (* simp [Once INSTREAM_STR'_get_file_content] \\ xpull \\ xapp \\ xsimpl    *)
  (* \\ qexistsl [`emp`,`ys`,`T`,`F`,`forwardFD fs fd nr`,`fd`,                *)
  (*              `implode xs :: acc`]                                         *)
  (* \\ xsimpl \\ conj_tac >- (rw [] \\ gvs []) \\ simp [concat_def] \\ rw []  *)
  (* \\ drule fsFFIPropsTheory.fastForwardFD_forwardFD \\ simp [] \\ rw []     *)
  (* \\ xsimpl                                                                  *)
  SIMP[ARITH_LIN_ss; ONCE INSTREAM_STR'_get_file_content] THEN xpull THEN xapp THEN xsimpl THEN
  MAP_EVERY QEXISTS_TAC ["set_sep_emp"; "ys"; "T"; "F"; "forwardFD fs fd nr"; "fd";
                         "CONS (implode xs) acc"] THEN
  xsimpl THEN CONJ_TAC THENL [RW[ARITH_LIN_ss] THEN GVS[ARITH_LIN_ss]; ALL_TAC] THEN
  SIMP[ARITH_LIN_ss; mlstring_concat_def] THEN RW[ARITH_LIN_ss] THEN
  DRULE fastForwardFD_forwardFD THEN SIMP[ARITH_LIN_ss] THEN RW[ARITH_LIN_ss] THEN xsimpl);;
let _ = cf_save_local_spec "TextIOProof" "inputAll_aux_spec" inputAll_aux_spec;;

(* inputAll_spec (HOL4 lines 7927-7944) *)
(* HOL4's script step by step.                                               *)
let inputAll_spec = prove
 (`cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
     TextIO_inputAll_v [is]
     (STDIO fs STAR TextIOProof_INSTREAM_STR fd is text fs)
     (POSTv v.
        set_sep_cond (STRING_TYPE (implode text) v) STAR
        TextIOProof_INSTREAM_STR fd is [] (fastForwardFD fs fd) STAR
        STDIO (fastForwardFD fs fd))`,
  (* xcf_with_def TextIO_inputAll_v_def \\ simp [GSYM INSTREAM_STR'_F_F]     *)
  (* \\ xlet_auto >- (xcon \\ xsimpl)                                          *)
  (* \\ qspecl_then [`text`,`[]`,`is`,`fd`,`fs`,`F`,`F`] mp_tac              *)
  (*      inputAll_aux_spec                                                   *)
  (* \\ simp [LIST_TYPE_def] \\ strip_tac \\ xapp                              *)
  (* \\ simp [GSYM INSTREAM_STR'_F_F] \\ xsimpl                                *)
  xcf_with_def (ml_prog_fetch "TextIO_inputAll_v_def") THEN SIMP[ARITH_LIN_ss; GSYM INSTREAM_STR'_F_F] THEN
  (xlet_auto THENL [xcon THEN xsimpl; ALL_TAC]) THEN
  QSPECL_THEN ["text"; "[]"; "is"; "fd"; "fs"; "F"; "F"] MP_TAC inputAll_aux_spec THEN
  SIMP[ARITH_LIN_ss; LIST_TYPE_def] THEN STRIP_TAC THEN xapp THEN
  SIMP[ARITH_LIN_ss; GSYM INSTREAM_STR'_F_F] THEN xsimpl);;
let _ = cf_save_spec "TextIOProof" "inputAll_spec" inputAll_spec;;

(* inputAllFrom_SOME_spec (HOL4 lines 7946-8002) *)
(* HOL4's script step by step.  HOL4's SEP_EXISTS TYPE in the                *)
(* xlet is typed (TYPE:A->v->bool) (HOL4 invents its type); the            *)
(* abbreviations ofs, fd, rofs stay through gvs (IGNASM: HOL4's Abbrev);    *)
(* metis_tac is ASM_MESON_TAC; irule_at BAS6UAUX_IRULE_AT.                 *)
let inputAllFrom_SOME_spec = prove
 (`!p fs fname fnamev.
     OPTION_TYPE FILENAME (SOME fname) fnamev /\
     CARD (set_of_list (MAP FST (IO_fs_infds fs))) < MIN (IO_fs_maxFD fs) (256 EXP 8) ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       TextIO_inputAllFrom_v [fnamev]
       (STDIO fs)
       (POSTv sv.
          set_sep_cond (OPTION_TYPE STRING_TYPE
                          (OPTION_BIND (file_content fs fname) (SOME o implode)) sv) STAR
          STDIO fs)`,
  (* rw[] >> xcf_with_def TextIO_inputAllFrom_v_def >>                       *)
  (* reverse $ cases_on `inFS_fname fs fname`                                 *)
  (* >- (xlet `POSTv sv. (SEP_EXISTS TYPE. &OPTION_TYPE TYPE NONE sv) *       *)
  (*        STDIO fs`                                                         *)
  (*     >- (xapp_spec open_option_SOME_fail >> qexistsl [`emp`,`fs`,`ARB`] >> *)
  (*         xsimpl >> qexists `fname` >> simp[] >> metis_tac[]) >>          *)
  (*     gs[std_preludeTheory.OPTION_TYPE_def] >> xmatch >> xcon >> xsimpl >> *)
  (*     gs[inFS_fname_def,file_content_def] >>                               *)
  (*     cases_on `ALOOKUP fs.files fname` >> gs[] >>                         *)
  (*     simp[std_preludeTheory.OPTION_TYPE_def])                             *)
  RW[ARITH_LIN_ss] THEN xcf_with_def (ml_prog_fetch "TextIO_inputAllFrom_v_def") THEN
  cfTacticsLib_REVERSE (QCASES_ON "inFS_fname fs fname") THENL
   [xlet "POSTv sv. (SEP_EXISTS (TYPE:A->v->bool). set_sep_cond (OPTION_TYPE TYPE NONE sv)) STAR STDIO fs" THENL
     [xapp_spec open_option_SOME_fail THEN MAP_EVERY QEXISTS_TAC ["set_sep_emp"; "fs"; "ARB"] THEN
      xsimpl THEN QEXISTS_TAC "fname" THEN SIMP[ARITH_LIN_ss] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    RFS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"] THEN xmatch THEN xcon THEN xsimpl THEN
    RFS[ARITH_LIN_ss; inFS_fname_def; file_content_def] THEN
    QCASES_ON "ALOOKUP (IO_fs_files fs) fname" THEN RFS[ARITH_LIN_ss] THEN
    SIMP[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"];
    ALL_TAC] THEN
  (* reverse $ cases_on `consistentFS fs`                                     *)
  (* >- (gs[STDIO_def, IOFS_def, wfFS_def] >> xpull >> gs[consistentFS_def] >> *)
  (*     metis_tac[]) >>                                                      *)
  (* reverse $ cases_on `STD_streams fs` >- (gs[STDIO_def] >> xpull) >>       *)
  cfTacticsLib_REVERSE (QCASES_ON "consistentFS fs") THENL
   [RFS[ARITH_LIN_ss; STDIO_def; IOFS_def; wfFS_def] THEN xpull THEN
    RFS[ARITH_LIN_ss; consistentFS_def] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  cfTacticsLib_REVERSE (QCASES_ON "STD_streams fs") THENL
   [RFS[ARITH_LIN_ss; STDIO_def] THEN xpull; ALL_TAC] THEN
  (* `?text. file_content fs fname = SOME text` by (                         *)
  (*     drule_all_then assume_tac inFS_fname_ALOOKUP_EXISTS >> gs[] >>       *)
  (*     simp[file_content_def]) >>                                           *)
  (* xlet_auto_spec (SOME open_option_SOME)                                   *)
  (* >- (gvs[std_preludeTheory.OPTION_TYPE_def,PAIR_TYPE_def] >> xsimpl) >>   *)
  (* qpat_x_assum `OPTION_TYPE _ _ _` mp_tac >>                               *)
  (* simp[Once std_preludeTheory.OPTION_TYPE_def,PAIR_TYPE_def] >> rw[] >>    *)
  (* xmatch >>                                                                *)
  QBY "?text. file_content fs fname = SOME text"
    (DRULE_ALL inFS_fname_ALOOKUP_EXISTS THEN DISCH_TAC THEN RFS[ARITH_LIN_ss] THEN
     SIMP[ARITH_LIN_ss; file_content_def]) THEN
  xlet_auto_spec (Some open_option_SOME) THENL
   [GVS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"; PAIR_TYPE_def] THEN xsimpl; ALL_TAC] THEN
  QPAT_X_ASSUM "OPTION_TYPE _ _ _" MP_TAC THEN
  SIMP[ARITH_LIN_ss; ONCE (tr_fetch "OPTION_TYPE_def"); PAIR_TYPE_def] THEN RW[ARITH_LIN_ss] THEN
  xmatch THEN
  (* reverse $ xhandle `POSTv sv. &OPTION_TYPE STRING_TYPE                     *)
  (*   (SOME (implode text)) sv * STDIO fs` >- xsimpl >>                       *)
  (* qmatch_goalsub_abbrev_tac `INSTREAM_STR fd _ _ ofs` >>                     *)
  (* xlet `POSTv sv. &STRING_TYPE (implode text) sv *                          *)
  (*   INSTREAM_STR fd is [] (fastForwardFD ofs fd) *                          *)
  (*   STDIO (fastForwardFD ofs fd)`                                           *)
  (* >- (xapp_spec inputAll_spec >> qexistsl [`emp`,`text`,`ofs`,`fd`] >>      *)
  (*     xsimpl) >>                                                            *)
  (* qmatch_goalsub_abbrev_tac `INSTREAM_STR _ _ _ rofs` >>                     *)
  (* xlet_auto >- (xcon >> xsimpl) >> gvs[sub_spec_def] >>                      *)
  cfTacticsLib_REVERSE (xhandle "POSTv sv. set_sep_cond (OPTION_TYPE STRING_TYPE (SOME (implode text)) sv) STAR STDIO fs") THENL
   [xsimpl; ALL_TAC] THEN
  BAS6SAUX_MATCH_GOALSUB_ABBREV_TAC "TextIOProof_INSTREAM_STR fd _ _ ofs" THEN
  xlet "POSTv sv. set_sep_cond (STRING_TYPE (implode text) sv) STAR TextIOProof_INSTREAM_STR fd is [] (fastForwardFD ofs fd) STAR STDIO (fastForwardFD ofs fd)" THENL
   [xapp_spec inputAll_spec THEN MAP_EVERY QEXISTS_TAC ["set_sep_emp"; "text"; "ofs"; "fd"] THEN
    xsimpl;
    ALL_TAC] THEN
  BAS6SAUX_MATCH_GOALSUB_ABBREV_TAC "TextIOProof_INSTREAM_STR _ _ _ rofs" THEN
  (xlet_auto THENL [xcon THEN xsimpl; ALL_TAC]) THEN
  GVS[ARITH_LIN_ss; sub_spec_def; IGNASM "_ = ofs"; IGNASM "_ = fd"; IGNASM "_ = rofs"] THEN
  (* xlet `POSTv uv. &UNIT_TYPE () uv * STDIO (rofs with infds updated_by     *)
  (*   ADELKEY fd)`                                                            *)
  (* >- (first_x_assum $ xapp_spec >> qexistsl [`emp`,`[]`,`rofs`] >> xsimpl >> *)
  (*     unabbrev_all_tac >> simp[validFileFD_fastForwardFD] >>               *)
  (*     irule_at Any validFileFD_nextFD >>                                    *)
  (*     simp[nextFD_leX,GE,STD_streams_nextFD]) >>                           *)
  (* xcon >> simp[std_preludeTheory.OPTION_TYPE_def] >> xsimpl >>              *)
  (* unabbrev_all_tac >>                                                       *)
  (* simp[fastForwardFD_ADELKEY_same,nextFD_leX,openFileFS_ADELKEY_nextFD] >>   *)
  (* xsimpl                                                                     *)
  xlet "POSTv uv. set_sep_cond (UNIT_TYPE one uv) STAR STDIO (IO_fs_infds_fupd (ADELKEY fd) rofs)" THENL
   [FIRST_X_ASSUM xapp_spec THEN MAP_EVERY QEXISTS_TAC ["set_sep_emp"; "[]"; "rofs"] THEN xsimpl THEN
    BAS6SAUX_UNABBREV_TAC ["ofs"; "fd"; "rofs"] THEN SIMP[ARITH_LIN_ss; validFileFD_fastForwardFD] THEN
    BAS6UAUX_IRULE_AT Any validFileFD_nextFD THEN
    SIMP[ARITH_LIN_ss; nextFD_leX; GE; STD_streams_nextFD];
    ALL_TAC] THEN
  xcon THEN SIMP[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"] THEN xsimpl THEN
  BAS6SAUX_UNABBREV_TAC ["ofs"; "fd"; "rofs"] THEN
  SIMP[ARITH_LIN_ss; fastForwardFD_ADELKEY_same; nextFD_leX; openFileFS_ADELKEY_nextFD] THEN xsimpl);;
let _ = cf_save_spec "TextIOProof" "inputAllFrom_SOME_spec" inputAllFrom_SOME_spec;;

(* inputAllFrom_NONE_spec (HOL4 lines 8004-8034) *)
(* HOL4's script step by step.  HOL4's qx_genl_tac is                        *)
(* cfTacticsLib_qx_gen_tac on each name; metis_tac is ASM_MESON_TAC;         *)
(* irule_at BAS6UAUX_IRULE_AT.                                               *)
let inputAllFrom_NONE_spec = prove
 (`!p fs TYPE fnamev text.
     OPTION_TYPE (TYPE:A->v->bool) NONE fnamev /\ TextIOProof_stdin_content fs = SOME text ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       TextIO_inputAllFrom_v [fnamev]
       (STDIO fs)
       (POSTv sv.
          set_sep_cond (OPTION_TYPE STRING_TYPE (SOME (implode text)) sv) STAR
          STDIO (fastForwardFD fs 0))`,
  (* rw[] >> xcf_with_def TextIO_inputAllFrom_v_def >>                       *)
  (* reverse $ cases_on `STD_streams fs` >- (gs[STDIO_def] >> xpull) >>        *)
  (* xlet_auto_spec (SOME open_option_NONE)                                    *)
  (* >- (xsimpl >> qx_genl_tac [`retv`,`is`,`f`] >> rw[] >>                     *)
  (*     first_assum $ irule_at Any >> xsimpl) >>                              *)
  (* gvs[std_preludeTheory.OPTION_TYPE_def,PAIR_TYPE_def] >> xmatch >>         *)
  RW[ARITH_LIN_ss] THEN xcf_with_def (ml_prog_fetch "TextIO_inputAllFrom_v_def") THEN
  cfTacticsLib_REVERSE (QCASES_ON "STD_streams fs") THENL
   [RFS[ARITH_LIN_ss; STDIO_def] THEN xpull; ALL_TAC] THEN
  xlet_auto_spec (Some open_option_NONE) THENL
   [xsimpl THEN MAP_EVERY cfTacticsLib_qx_gen_tac ["retv"; "is"; "f"] THEN RW[ARITH_LIN_ss] THEN
    FIRST_ASSUM (BAS6UAUX_IRULE_AT Any) THEN xsimpl;
    ALL_TAC] THEN
  GVS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"; PAIR_TYPE_def] THEN xmatch THEN
  (* reverse $ xhandle `POSTv sv. STDIO (fastForwardFD fs 0) *               *)
  (*   &OPTION_TYPE STRING_TYPE (SOME (implode text)) sv`                     *)
  (* >- (simp[std_preludeTheory.OPTION_TYPE_def] >> xsimpl) >>                *)
  (* xlet `POSTv sv. &STRING_TYPE (implode text) sv *                         *)
  (*   STDIO (fastForwardFD fs 0) * INSTREAM_STR 0 is [] (fastForwardFD fs 0)` *)
  (* >- (xapp >> qexistsl [`emp`,`text`,`fs`,`0`] >> xsimpl) >>               *)
  (* xlet_auto >- (xcon >> xsimpl) >> gs[sub_spec_none_def] >>                *)
  cfTacticsLib_REVERSE (xhandle "POSTv sv. STDIO (fastForwardFD fs 0) STAR set_sep_cond (OPTION_TYPE STRING_TYPE (SOME (implode text)) sv)") THENL
   [SIMP[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"] THEN xsimpl; ALL_TAC] THEN
  xlet "POSTv sv. set_sep_cond (STRING_TYPE (implode text) sv) STAR STDIO (fastForwardFD fs 0) STAR TextIOProof_INSTREAM_STR 0 is [] (fastForwardFD fs 0)" THENL
   [xapp THEN MAP_EVERY QEXISTS_TAC ["set_sep_emp"; "text"; "fs"; "0"] THEN xsimpl; ALL_TAC] THEN
  (xlet_auto THENL [xcon THEN xsimpl; ALL_TAC]) THEN RFS[ARITH_LIN_ss; sub_spec_none_def] THEN
  (* xlet `POSTv v. STDIO (fastForwardFD fs 0)`                                *)
  (* >- (first_x_assum $ xapp_spec >> qrefinel [`emp`,`[]`,`_`,`fs`] >>       *)
  (*     xsimpl >> metis_tac [STDIO_INSTREAM_STR_fastForwardFD_forwardFD]) >> *)
  (* xcon >> xsimpl >> simp[std_preludeTheory.OPTION_TYPE_def]                  *)
  xlet "POSTv v. STDIO (fastForwardFD fs 0)" THENL
   [FIRST_X_ASSUM xapp_spec THEN QREFINEL_TAC ["set_sep_emp"; "[]"; "_"; "fs"] THEN xsimpl THEN
    ASM_MESON_TAC[STDIO_INSTREAM_STR_fastForwardFD_forwardFD];
    ALL_TAC] THEN
  xcon THEN xsimpl THEN SIMP[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"]);;
let _ = cf_save_spec "TextIOProof" "inputAllFrom_NONE_spec" inputAllFrom_NONE_spec;;

(* fold_chars_loop_thm (HOL4 lines 8036-8092) *)
(* HOL4's script step by step; HOL4's mllist$foldl is                       *)
(* mllist_foldl.  input1_spec_str's DROP 1 s is HOL4's TL s                 *)
(* (see the README).                                                         *)
let fold_chars_loop_thm = prove
 (`!is a f fv s y yv fs fd.
     (ml_CHAR --> a --> a) f fv /\ (a:A->v->bool) y yv ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       TextIO_fold_chars_loop_v [fv; is; yv]
       (STDIO fs STAR TextIOProof_INSTREAM_STR fd is s fs)
       (POSTv retv. SEP_EXISTS k.
          STDIO (forwardFD fs fd k) STAR
          TextIOProof_INSTREAM_STR fd is [] (forwardFD fs fd k) STAR
          set_sep_cond (a (mllist_foldl f y s) retv))`,
  (* ntac 4 strip_tac \\ Induct                                               *)
  REPLICATE_TAC 4 STRIP_TAC THEN HOL4_INDUCT_TAC THENL
   [(* rw [] \\ xcf_with_def TextIO_fold_chars_loop_v_def                     *)
    (* \\ xlet `(POSTv chv. SEP_EXISTS k. STDIO (forwardFD fs fd k) *        *)
    (*     INSTREAM_STR fd is [] (forwardFD fs fd k) *                       *)
    (*     &OPTION_TYPE CHAR NONE chv)`                                       *)
    (* THEN1 (xapp_spec (input1_spec_str |> Q.INST [`s`|->`[]`])            *)
    (*   \\ qexists_tac `emp` \\ qexists_tac `fs` \\ qexists_tac `fd`         *)
    (*   \\ xsimpl \\ rw [] \\ qexists_tac `x` \\ xsimpl)                      *)
    (* \\ gvs [std_preludeTheory.OPTION_TYPE_def] \\ xmatch \\ xvar          *)
    (* \\ fs [mllistTheory.foldl_def] \\ xsimpl \\ qexists_tac `k` \\ xsimpl  *)
    RW[ARITH_LIN_ss] THEN xcf_with_def (ml_prog_fetch "TextIO_fold_chars_loop_v_def") THEN
    xlet "POSTv chv. SEP_EXISTS k. STDIO (forwardFD fs fd k) STAR TextIOProof_INSTREAM_STR fd is [] (forwardFD fs fd k) STAR set_sep_cond (OPTION_TYPE ml_CHAR NONE chv)" THENL
     [xapp_spec (INST [`[]:char list`,`s:char list`] input1_spec_str) THEN
      MAP_EVERY QEXISTS_TAC ["set_sep_emp"; "fs"; "fd"] THEN xsimpl THEN RW[ARITH_LIN_ss] THEN
      QEXISTS_TAC "x" THEN xsimpl;
      ALL_TAC] THEN
    GVS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"] THEN xmatch THEN xvar THEN
    RFS[ARITH_LIN_ss; mllist_foldl_def] THEN xsimpl THEN QEXISTS_TAC "k" THEN xsimpl;
    ALL_TAC] THEN
  (* rw[] \\ xcf_with_def TextIO_fold_chars_loop_v_def                        *)
  (* \\ xlet `(POSTv chv. SEP_EXISTS k. STDIO (forwardFD fs fd k) *          *)
  (*     INSTREAM_STR fd is s (forwardFD fs fd k) *                          *)
  (*     &OPTION_TYPE CHAR (SOME h) chv)`                                     *)
  (* THEN1 (xapp_spec (input1_spec_str |> Q.INST [`s`|->`STRING h s`])      *)
  (*   \\ qexists_tac `emp` \\ qexists_tac `s` \\ qexists_tac `h`             *)
  (*   \\ qexists_tac `fs` \\ qexists_tac `fd` \\ xsimpl \\ rw []             *)
  (*   \\ qexists_tac `x` \\ xsimpl)                                          *)
  RW[ARITH_LIN_ss] THEN xcf_with_def (ml_prog_fetch "TextIO_fold_chars_loop_v_def") THEN
  xlet "POSTv chv. SEP_EXISTS k. STDIO (forwardFD fs fd k) STAR TextIOProof_INSTREAM_STR fd is s (forwardFD fs fd k) STAR set_sep_cond (OPTION_TYPE ml_CHAR (SOME h) chv)" THENL
   [xapp_spec (INST [`CONS (h:char) s`,`s:char list`] input1_spec_str) THEN
    MAP_EVERY QEXISTS_TAC ["set_sep_emp"; "s"; "h"; "fs"; "fd"] THEN xsimpl THEN RW[ARITH_LIN_ss] THEN
    QEXISTS_TAC "x" THEN xsimpl;
    ALL_TAC] THEN
  (* gvs [std_preludeTheory.OPTION_TYPE_def] \\ xmatch                        *)
  (* \\ xlet_auto THEN1 xsimpl \\ first_x_assum drule \\ strip_tac \\ xapp   *)
  GVS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"] THEN xmatch THEN
  (xlet_auto THENL [xsimpl; ALL_TAC]) THEN FIRST_X_ASSUM DRULE THEN STRIP_TAC THEN xapp THEN
  (* qexists_tac `emp` \\ qexists_tac `(forwardFD fs fd k)` \\ qexists_tac `fd` *)
  (* \\ xsimpl \\ rw [] \\ qexists_tac `x+k`                                  *)
  (* \\ fs [fsFFIPropsTheory.forwardFD_o] \\ xsimpl \\ fs [mllistTheory.foldl_def] *)
  MAP_EVERY QEXISTS_TAC ["set_sep_emp"; "forwardFD fs fd k"; "fd"] THEN xsimpl THEN
  RW[ARITH_LIN_ss] THEN QEXISTS_TAC "x + k" THEN RFS[ARITH_LIN_ss; forwardFD_o] THEN xsimpl THEN
  RFS[ARITH_LIN_ss; mllist_foldl_def]);;
let _ = cf_save_spec "TextIOProof" "fold_chars_loop_thm" fold_chars_loop_thm;;

(* fold_lines_loop_thm (HOL4 lines 8094-8154) *)
(* HOL4's script step by step, as fold_chars_loop_thm;                      *)
(* inputLineWith_spec_lines' DROP 1 lines is HOL4's TL lines                *)
(* (see the README).                                                         *)
let fold_lines_loop_thm = prove
 (`!is a f fv s y yv fs fd c0 c0v.
     ml_CHAR c0 c0v /\
     (STRING_TYPE --> a --> a) f fv /\ (a:A->v->bool) y yv ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       TextIO_fold_lines_loop_v [c0v; fv; is; yv]
       (STDIO fs STAR TextIOProof_INSTREAM_LINES c0 fd is s fs)
       (POSTv retv. SEP_EXISTS k.
          STDIO (forwardFD fs fd k) STAR
          TextIOProof_INSTREAM_LINES c0 fd is [] (forwardFD fs fd k) STAR
          set_sep_cond (a (mllist_foldl f y s) retv))`,
  (* ntac 4 strip_tac \\ Induct                                               *)
  REPLICATE_TAC 4 STRIP_TAC THEN HOL4_INDUCT_TAC THENL
   [(* rw [] \\ xcf_with_def TextIO_fold_lines_loop_v_def                     *)
    (* \\ xlet `(POSTv chv. SEP_EXISTS k. STDIO (forwardFD fs fd k) *        *)
    (*     INSTREAM_LINES c0 fd is [] (forwardFD fs fd k) *                  *)
    (*     &OPTION_TYPE STRING_TYPE NONE chv)`                                *)
    (* THEN1 (xapp_spec (inputLineWith_spec_lines |> Q.INST [`lines`|->`[]`]) *)
    (*   \\ qexists_tac `emp` \\ qexists_tac `fs` \\ qexists_tac `fd`         *)
    (*   \\ qexists_tac `c0` \\ xsimpl \\ rw [] \\ qexists_tac `x` \\ xsimpl)   *)
    (* \\ gvs [std_preludeTheory.OPTION_TYPE_def] \\ xmatch \\ xvar          *)
    (* \\ fs [mllistTheory.foldl_def] \\ xsimpl \\ qexists_tac `k` \\ xsimpl  *)
    RW[ARITH_LIN_ss] THEN xcf_with_def (ml_prog_fetch "TextIO_fold_lines_loop_v_def") THEN
    xlet "POSTv chv. SEP_EXISTS k. STDIO (forwardFD fs fd k) STAR TextIOProof_INSTREAM_LINES c0 fd is [] (forwardFD fs fd k) STAR set_sep_cond (OPTION_TYPE STRING_TYPE NONE chv)" THENL
     [xapp_spec (INST [`[]:mlstring list`,`lines:mlstring list`] inputLineWith_spec_lines) THEN
      MAP_EVERY QEXISTS_TAC ["set_sep_emp"; "fs"; "fd"; "c0"] THEN xsimpl THEN RW[ARITH_LIN_ss] THEN
      QEXISTS_TAC "x" THEN xsimpl;
      ALL_TAC] THEN
    GVS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"] THEN xmatch THEN xvar THEN
    RFS[ARITH_LIN_ss; mllist_foldl_def] THEN xsimpl THEN QEXISTS_TAC "k" THEN xsimpl;
    ALL_TAC] THEN
  (* rw[] \\ xcf_with_def TextIO_fold_lines_loop_v_def                        *)
  (* \\ xlet `(POSTv chv. SEP_EXISTS k. STDIO (forwardFD fs fd k) *          *)
  (*     INSTREAM_LINES c0 fd is s (forwardFD fs fd k) *                     *)
  (*     &OPTION_TYPE STRING_TYPE (SOME h) chv)`                              *)
  (* THEN1 (xapp_spec (inputLineWith_spec_lines |> Q.INST [`lines`|->`h::s`]) *)
  (*   \\ qexists_tac `emp` \\ qexists_tac `s` \\ qexists_tac `h`             *)
  (*   \\ qexists_tac `fs` \\ qexists_tac `fd` \\ qexists_tac `c0`           *)
  (*   \\ xsimpl \\ rw [] \\ qexists_tac `x` \\ xsimpl)                        *)
  RW[ARITH_LIN_ss] THEN xcf_with_def (ml_prog_fetch "TextIO_fold_lines_loop_v_def") THEN
  xlet "POSTv chv. SEP_EXISTS k. STDIO (forwardFD fs fd k) STAR TextIOProof_INSTREAM_LINES c0 fd is s (forwardFD fs fd k) STAR set_sep_cond (OPTION_TYPE STRING_TYPE (SOME h) chv)" THENL
   [xapp_spec (INST [`CONS (h:mlstring) s`,`lines:mlstring list`] inputLineWith_spec_lines) THEN
    MAP_EVERY QEXISTS_TAC ["set_sep_emp"; "s"; "h"; "fs"; "fd"; "c0"] THEN xsimpl THEN RW[ARITH_LIN_ss] THEN
    QEXISTS_TAC "x" THEN xsimpl;
    ALL_TAC] THEN
  (* gvs [std_preludeTheory.OPTION_TYPE_def] \\ xmatch                        *)
  (* \\ xlet_auto THEN1 xsimpl \\ first_x_assum drule \\ strip_tac \\ xapp   *)
  GVS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"] THEN xmatch THEN
  (xlet_auto THENL [xsimpl; ALL_TAC]) THEN FIRST_X_ASSUM DRULE THEN STRIP_TAC THEN xapp THEN
  (* qexists_tac `emp` \\ asm_exists_tac \\ qexists_tac `(forwardFD fs fd k)`  *)
  (* \\ qexists_tac `fd`                                                       *)
  (* \\ xsimpl \\ rw [] \\ qexists_tac `x+k`                                  *)
  (* \\ fs [fsFFIPropsTheory.forwardFD_o] \\ xsimpl \\ fs [mllistTheory.foldl_def] *)
  QEXISTS_TAC "set_sep_emp" THEN cfTacticsLib_asm_exists_tac THEN
  MAP_EVERY QEXISTS_TAC ["forwardFD fs fd k"; "fd"] THEN xsimpl THEN
  RW[ARITH_LIN_ss] THEN QEXISTS_TAC "x + k" THEN RFS[ARITH_LIN_ss; forwardFD_o] THEN xsimpl THEN
  RFS[ARITH_LIN_ss; mllist_foldl_def]);;
let _ = cf_save_spec "TextIOProof" "fold_lines_loop_thm" fold_lines_loop_thm;;

(* foldChars_SOME (HOL4 lines 8156-8228) *)
(* HOL4's script step by step.  HOL4's SIMP_RULE std_ss []                  *)
(* evaluates 256 ** 8 (std_ss has numSimps.REDUCE_ss) as the assumption has *)
(* it: cfHeapsBaseLib's bool_ss and NUM_REDUCE_CONV here; HOL4's fs uses    *)
(* MEM, here IN set_of_list (IN_SET_OF_LIST); the abbreviation fs1 stays    *)
(* through rw/fs/gvs (IGNASM: HOL4's Abbrev); drule's antecedents are       *)
(* curried here: REWRITE_RULE[IMP_IMP] before HOL4's impl_tac               *)
(* (ANTS_TAC); metis_tac is ASM_MESON_TAC; irule_at BAS6UAUX_IRULE_AT.     *)
let foldChars_SOME = prove
 (`(ml_CHAR --> a --> a) f fv /\ (a:A->v->bool) x xv /\
   OPTION_TYPE FILENAME (SOME s) fnv /\
   CARD (set_of_list (MAP FST (IO_fs_infds fs))) < MIN (IO_fs_maxFD fs) (256 EXP 8) ==>
   cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
     TextIO_foldChars_v [fv; xv; fnv]
     (STDIO fs)
     (POSTv retv. STDIO fs STAR
        set_sep_cond (OPTION_TYPE a (OPTION_MAP (mllist_foldl f x) (file_content fs s)) retv))`,
  (* rpt strip_tac \\ xcf_with_def TextIO_foldChars_v_def                    *)
  (* \\ reverse (Cases_on `STD_streams fs`) THEN1 (fs [STDIO_def] \\ xpull)   *)
  (* \\ reverse (Cases_on `consistentFS fs`)                                  *)
  (* THEN1 (fs [STDIO_def,IOFS_def,wfFS_def] \\ xpull                         *)
  (*   \\ fs [fsFFIPropsTheory.consistentFS_def] \\ res_tac \\ fs [])          *)
  REPEAT STRIP_TAC THEN xcf_with_def (ml_prog_fetch "TextIO_foldChars_v_def") THEN
  cfTacticsLib_REVERSE (QCASES_ON "STD_streams fs") THENL
   [RFS[ARITH_LIN_ss; STDIO_def] THEN xpull; ALL_TAC] THEN
  cfTacticsLib_REVERSE (QCASES_ON "consistentFS fs") THENL
   [RFS[ARITH_LIN_ss; STDIO_def; IOFS_def; wfFS_def] THEN xpull THEN
    RFS[ARITH_LIN_ss; NOT_ss; consistentFS_def] THEN RES_TAC THEN RFS[ARITH_LIN_ss];
    ALL_TAC] THEN
  (* Cases_on `file_content fs s` \\ fs []                                    *)
  (* THEN1 (xlet `POSTv retv. STDIO fs * &OPTION_TYPE a NONE retv`           *)
  (*   THEN1 (xapp_spec open_option_SOME_fail \\ fs []                        *)
  (*     \\ first_assum $ irule_at Any \\ fs []                                *)
  (*     \\ fs [file_content_def,AllCaseEqs(),inFS_fname_def]                 *)
  (*     \\ fs [consistentFS_def] \\ res_tac \\ fs [MEM_MAP,ALOOKUP_NONE]     *)
  (*     \\ metis_tac [])                                                      *)
  (*   \\ gvs [std_preludeTheory.OPTION_TYPE_def] \\ xmatch \\ xcon \\ xsimpl) *)
  QCASES_ON "file_content fs s" THEN RFS[ARITH_LIN_ss] THENL
   [xlet "POSTv retv. STDIO fs STAR set_sep_cond (OPTION_TYPE a NONE retv)" THENL
     [xapp_spec open_option_SOME_fail THEN RFS[ARITH_LIN_ss] THEN
      FIRST_ASSUM (BAS6UAUX_IRULE_AT Any) THEN RFS[ARITH_LIN_ss] THEN
      RFS([ARITH_LIN_ss; file_content_def; inFS_fname_def] @ all_case_eqs()) THEN
      RFS[ARITH_LIN_ss; consistentFS_def] THEN RES_TAC THEN
      RFS[ARITH_LIN_ss; MEM_MAP; ALOOKUP_NONE; IN_SET_OF_LIST] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    GVS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"] THEN xmatch THEN xcon THEN xsimpl;
    ALL_TAC] THEN
  (* full_simp_tac std_ss [] \\ rename [`file_content fs s = SOME text`]      *)
  (* \\ `inFS_fname fs s` by fs [inFS_fname_def,file_content_def,AllCaseEqs()] *)
  (* \\ drule_all (SIMP_RULE std_ss [] open_option_SOME)                       *)
  (* \\ disch_then (assume_tac o SPEC_ALL)                                     *)
  (* \\ xlet_auto THEN1 (xsimpl \\ gvs [std_preludeTheory.OPTION_TYPE_def,     *)
  (*      PAIR_TYPE_def] \\ xsimpl)                                            *)
  (* \\ gvs [std_preludeTheory.OPTION_TYPE_def,PAIR_TYPE_def] \\ xmatch         *)
  cfTacticsLib_std_full_simp_tac [] THEN RENAME_TAC ["file_content fs s = SOME text"] THEN
  QBY "inFS_fname fs s" (RFS([ARITH_LIN_ss; inFS_fname_def; file_content_def] @ all_case_eqs())) THEN
  DRULE_ALL (CONV_RULE (CAKE_SIMPLIFY_CONV cfHeapsBaseLib_bool_ss [] THENC NUM_REDUCE_CONV)
               open_option_SOME) THEN
  DISCH_THEN (ASSUME_TAC o SPEC_ALL) THEN
  xlet_auto THENL
   [xsimpl THEN GVS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"; PAIR_TYPE_def] THEN xsimpl; ALL_TAC] THEN
  GVS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"; PAIR_TYPE_def] THEN xmatch THEN
  (* reverse (xhandle `(POSTv retv. STDIO fs *                                *)
  (*   & (OPTION_TYPE a (SOME (mllist$foldl f x text)) retv))`)               *)
  (* THEN1 (xsimpl \\ rw [] \\ gvs [std_preludeTheory.OPTION_TYPE_def,PAIR_TYPE_def]) *)
  cfTacticsLib_REVERSE (xhandle "POSTv retv. STDIO fs STAR set_sep_cond (OPTION_TYPE a (SOME (mllist_foldl f x text)) retv)") THENL
   [xsimpl THEN RW[ARITH_LIN_ss] THEN GVS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"; PAIR_TYPE_def];
    ALL_TAC] THEN
  (* drule_all fold_chars_loop_thm \\ qabbrev_tac `fs1 = openFileFS s fs ReadMode 0` *)
  (* \\ disch_then (qspecl_then [`p`,`is`,`text`,`fs1`,`nextFD fs`] assume_tac) *)
  (* \\ xlet_auto THEN1 (xsimpl  \\ rw [] \\ qexists_tac `x'` \\ xsimpl)          *)
  (* \\ xlet_auto THEN1 (xcon \\ xsimpl) \\ fs [sub_spec_def]                    *)
  DRULE_ALL fold_chars_loop_thm THEN ABBREV_TAC `fs1 = fsFFI_openFileFS s fs ReadMode 0` THEN
  DISCH_THEN (QSPECL_THEN ["p"; "is"; "text"; "fs1"; "fsFFI_nextFD fs"] ASSUME_TAC) THEN
  (xlet_auto THENL
    [xsimpl THEN RW[ARITH_LIN_ss; IGNASM "_ = fs1"] THEN QEXISTS_TAC "x'" THEN xsimpl; ALL_TAC]) THEN
  (xlet_auto THENL [xcon THEN xsimpl; ALL_TAC]) THEN RFS[ARITH_LIN_ss; sub_spec_def; IGNASM "_ = fs1"] THEN
  (* last_x_assum drule                                                         *)
  (* \\ disch_then (qspecl_then [`forwardFD fs1 (nextFD fs) k`,`""`] mp_tac)    *)
  (* \\ impl_tac                                                                *)
  (* THEN1 (fs [Abbr`fs1`,validFileFD_forwardFD]                                *)
  (*   \\ irule_at Any validFileFD_nextFD \\ fs []                              *)
  (*   \\ imp_res_tac LESS_IMP_LESS_OR_EQ                                        *)
  (*   \\ imp_res_tac fsFFIPropsTheory.nextFD_leX \\ fs []                       *)
  (*   \\ imp_res_tac fsFFIPropsTheory.STD_streams_nextFD \\ fs [])              *)
  LAST_X_ASSUM DRULE THEN
  DISCH_THEN (QSPECL_THEN ["forwardFD fs1 (fsFFI_nextFD fs) k"; "[]"] (MP_TAC o REWRITE_RULE[IMP_IMP])) THEN
  ANTS_TAC THENL
   [BAS6SAUX_UNABBREV_TAC ["fs1"] THEN RFS[ARITH_LIN_ss; validFileFD_forwardFD] THEN
    BAS6UAUX_IRULE_AT Any validFileFD_nextFD THEN RFS[ARITH_LIN_ss] THEN
    IMP_RES_TAC LESS_IMP_LESS_OR_EQ THEN IMP_RES_TAC nextFD_leX THEN RFS[ARITH_LIN_ss] THEN
    IMP_RES_TAC STD_streams_nextFD THEN RFS[ARITH_LIN_ss];
    ALL_TAC] THEN
  (* strip_tac \\ xlet_auto THEN1 (xsimpl \\ gvs [UNIT_TYPE_def])               *)
  (* \\ xcon \\ xsimpl \\ gvs [std_preludeTheory.OPTION_TYPE_def,PAIR_TYPE_def]  *)
  (* \\ unabbrev_all_tac \\ irule STDIO_ADELKEY \\ fs []                         *)
  STRIP_TAC THEN (xlet_auto THENL [xsimpl THEN GVS[ARITH_LIN_ss; UNIT_TYPE_def; IGNASM "_ = fs1"]; ALL_TAC]) THEN
  xcon THEN xsimpl THEN GVS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"; PAIR_TYPE_def; IGNASM "_ = fs1"] THEN
  BAS6SAUX_UNABBREV_TAC ["fs1"] THEN IRULE STDIO_ADELKEY THEN RFS[ARITH_LIN_ss]);;
let _ = cf_save_spec "TextIOProof" "foldChars_SOME" foldChars_SOME;;

(* foldChars_NONE (HOL4 lines 8230-8267) *)
(* HOL4's script step by step, as foldChars_SOME.                            *)
let foldChars_NONE = prove
 (`(ml_CHAR --> a --> a) f fv /\ (a:A->v->bool) x xv /\
   OPTION_TYPE FILENAME NONE fnv /\
   TextIOProof_stdin_content fs = SOME text ==>
   cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
     TextIO_foldChars_v [fv; xv; fnv]
     (STDIO fs)
     (POSTv retv. STDIO (fastForwardFD fs 0) STAR
        set_sep_cond (OPTION_TYPE a (SOME (mllist_foldl f x text)) retv))`,
  (* rpt strip_tac \\ xcf_with_def TextIO_foldChars_v_def                    *)
  (* \\ drule_all (SIMP_RULE std_ss [] open_option_NONE)                       *)
  (* \\ disch_then (assume_tac o SPEC_ALL)                                     *)
  (* \\ xlet_auto THEN1 (xsimpl \\ gvs [std_preludeTheory.OPTION_TYPE_def,     *)
  (*      PAIR_TYPE_def] \\ xsimpl)                                            *)
  (* \\ gvs [std_preludeTheory.OPTION_TYPE_def,PAIR_TYPE_def] \\ xmatch         *)
  REPEAT STRIP_TAC THEN xcf_with_def (ml_prog_fetch "TextIO_foldChars_v_def") THEN
  DRULE_ALL (CONV_RULE (CAKE_SIMPLIFY_CONV cfHeapsBaseLib_bool_ss [] THENC NUM_REDUCE_CONV)
               open_option_NONE) THEN
  DISCH_THEN (ASSUME_TAC o SPEC_ALL) THEN
  xlet_auto THENL
   [xsimpl THEN GVS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"; PAIR_TYPE_def] THEN xsimpl; ALL_TAC] THEN
  GVS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"; PAIR_TYPE_def] THEN xmatch THEN
  (* reverse (xhandle `(POSTv retv. STDIO (fastForwardFD fs 0) *              *)
  (*   & (OPTION_TYPE a (SOME (mllist$foldl f x text)) retv))`)               *)
  (* THEN1 (xsimpl \\ rw [] \\ gvs [std_preludeTheory.OPTION_TYPE_def,PAIR_TYPE_def]) *)
  cfTacticsLib_REVERSE (xhandle "POSTv retv. STDIO (fastForwardFD fs 0) STAR set_sep_cond (OPTION_TYPE a (SOME (mllist_foldl f x text)) retv)") THENL
   [xsimpl THEN RW[ARITH_LIN_ss] THEN GVS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"; PAIR_TYPE_def];
    ALL_TAC] THEN
  (* drule_all fold_chars_loop_thm                                              *)
  (* \\ disch_then (qspecl_then [`p`,`is`,`text`,`fs`,`0`] assume_tac)          *)
  (* \\ xlet_auto THEN1 (xsimpl  \\ rw [] \\ qexists_tac `x'` \\ xsimpl)          *)
  (* \\ xlet_auto THEN1 (xcon \\ xsimpl) \\ fs [sub_spec_none_def]               *)
  (* \\ last_x_assum drule \\ disch_then (qspecl_then [`fs`,`""`,`k`] mp_tac)    *)
  (* \\ strip_tac \\ xlet_auto THEN1 (qexists_tac `emp` \\ xsimpl)              *)
  (* \\ xcon \\ xsimpl \\ gvs [std_preludeTheory.OPTION_TYPE_def,PAIR_TYPE_def]  *)
  DRULE_ALL fold_chars_loop_thm THEN
  DISCH_THEN (QSPECL_THEN ["p"; "is"; "text"; "fs"; "0"] ASSUME_TAC) THEN
  (xlet_auto THENL [xsimpl THEN RW[ARITH_LIN_ss] THEN QEXISTS_TAC "x'" THEN xsimpl; ALL_TAC]) THEN
  (xlet_auto THENL [xcon THEN xsimpl; ALL_TAC]) THEN RFS[ARITH_LIN_ss; sub_spec_none_def] THEN
  LAST_X_ASSUM DRULE THEN DISCH_THEN (QSPECL_THEN ["fs"; "[]"; "k"] MP_TAC) THEN STRIP_TAC THEN
  (xlet_auto THENL [QEXISTS_TAC "set_sep_emp" THEN xsimpl; ALL_TAC]) THEN
  xcon THEN xsimpl THEN GVS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"; PAIR_TYPE_def]);;
let _ = cf_save_spec "TextIOProof" "foldChars_NONE" foldChars_NONE;;

(* foldLines_SOME (HOL4 lines 8269-8348) *)
(* HOL4's script step by step, as foldChars_SOME (the same                  *)
(* conventions); HOL4's full_simp_tac (std_ss ++ sep_cond_ss) [] is          *)
(* cfTacticsLib_std_full_simp_tac [] (sep_cond_ss moves conditions in star   *)
(* chains: none are left here).                                              *)
let foldLines_SOME = prove
 (`ml_CHAR c0 c0v /\
   (STRING_TYPE --> a --> a) f fv /\ (a:A->v->bool) x xv /\
   OPTION_TYPE FILENAME (SOME s) fnv /\
   CARD (set_of_list (MAP FST (IO_fs_infds fs))) < MIN (IO_fs_maxFD fs) (256 EXP 8) ==>
   cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
     TextIO_foldLines_v [c0v; fv; xv; fnv]
     (STDIO fs)
     (POSTv retv. STDIO fs STAR
        set_sep_cond (OPTION_TYPE a
          (OPTION_MAP (mllist_foldl f x o lines_of_gen c0 o implode) (file_content fs s))
          retv))`,
  (* rpt strip_tac \\ xcf_with_def TextIO_foldLines_v_def                    *)
  (* \\ reverse (Cases_on `STD_streams fs`) THEN1 (fs [STDIO_def] \\ xpull)   *)
  (* \\ reverse (Cases_on `consistentFS fs`)                                  *)
  (* THEN1 (fs [STDIO_def,IOFS_def,wfFS_def] \\ xpull                         *)
  (*   \\ fs [fsFFIPropsTheory.consistentFS_def] \\ res_tac \\ fs [])          *)
  REPEAT STRIP_TAC THEN xcf_with_def (ml_prog_fetch "TextIO_foldLines_v_def") THEN
  cfTacticsLib_REVERSE (QCASES_ON "STD_streams fs") THENL
   [RFS[ARITH_LIN_ss; STDIO_def] THEN xpull; ALL_TAC] THEN
  cfTacticsLib_REVERSE (QCASES_ON "consistentFS fs") THENL
   [RFS[ARITH_LIN_ss; STDIO_def; IOFS_def; wfFS_def] THEN xpull THEN
    RFS[ARITH_LIN_ss; NOT_ss; consistentFS_def] THEN RES_TAC THEN RFS[ARITH_LIN_ss];
    ALL_TAC] THEN
  (* Cases_on `file_content fs s` \\ fs []                                    *)
  (* THEN1 (xlet `POSTv retv. STDIO fs * &OPTION_TYPE a NONE retv`           *)
  (*   THEN1 (xapp_spec open_option_SOME_fail \\ fs []                        *)
  (*     \\ first_assum $ irule_at Any \\ fs []                                *)
  (*     \\ fs [file_content_def,AllCaseEqs(),inFS_fname_def]                 *)
  (*     \\ fs [consistentFS_def] \\ res_tac \\ fs [MEM_MAP,ALOOKUP_NONE]     *)
  (*     \\ metis_tac [])                                                      *)
  (*   \\ gvs [std_preludeTheory.OPTION_TYPE_def] \\ xmatch \\ xcon \\ xsimpl) *)
  QCASES_ON "file_content fs s" THEN RFS[ARITH_LIN_ss] THENL
   [xlet "POSTv retv. STDIO fs STAR set_sep_cond (OPTION_TYPE a NONE retv)" THENL
     [xapp_spec open_option_SOME_fail THEN RFS[ARITH_LIN_ss] THEN
      FIRST_ASSUM (BAS6UAUX_IRULE_AT Any) THEN RFS[ARITH_LIN_ss] THEN
      RFS([ARITH_LIN_ss; file_content_def; inFS_fname_def] @ all_case_eqs()) THEN
      RFS[ARITH_LIN_ss; consistentFS_def] THEN RES_TAC THEN
      RFS[ARITH_LIN_ss; MEM_MAP; ALOOKUP_NONE; IN_SET_OF_LIST] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    GVS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"] THEN xmatch THEN xcon THEN xsimpl;
    ALL_TAC] THEN
  (* full_simp_tac std_ss [] \\ rename [`file_content fs s = SOME text`]      *)
  (* \\ `inFS_fname fs s` by fs [inFS_fname_def,file_content_def,AllCaseEqs()] *)
  (* \\ drule_all (SIMP_RULE std_ss [] open_option_SOME)                       *)
  (* \\ disch_then (assume_tac o SPEC_ALL)                                     *)
  (* \\ xlet_auto THEN1 (xsimpl \\ gvs [std_preludeTheory.OPTION_TYPE_def,     *)
  (*      PAIR_TYPE_def] \\ xsimpl)                                            *)
  (* \\ gvs [std_preludeTheory.OPTION_TYPE_def,PAIR_TYPE_def] \\ xmatch         *)
  cfTacticsLib_std_full_simp_tac [] THEN RENAME_TAC ["file_content fs s = SOME text"] THEN
  QBY "inFS_fname fs s" (RFS([ARITH_LIN_ss; inFS_fname_def; file_content_def] @ all_case_eqs())) THEN
  DRULE_ALL (CONV_RULE (CAKE_SIMPLIFY_CONV cfHeapsBaseLib_bool_ss [] THENC NUM_REDUCE_CONV)
               open_option_SOME) THEN
  DISCH_THEN (ASSUME_TAC o SPEC_ALL) THEN
  xlet_auto THENL
   [xsimpl THEN GVS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"; PAIR_TYPE_def] THEN xsimpl; ALL_TAC] THEN
  GVS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"; PAIR_TYPE_def] THEN xmatch THEN
  (* reverse (xhandle `(POSTv retv. STDIO fs * & (OPTION_TYPE a              *)
  (*   (SOME (mllist$foldl f x (lines_of_gen c0 (implode text)))) retv))`)    *)
  (* THEN1 (xsimpl \\ rw [] \\ gvs [std_preludeTheory.OPTION_TYPE_def,PAIR_TYPE_def]) *)
  cfTacticsLib_REVERSE (xhandle "POSTv retv. STDIO fs STAR set_sep_cond (OPTION_TYPE a (SOME (mllist_foldl f x (lines_of_gen c0 (implode text)))) retv)") THENL
   [xsimpl THEN RW[ARITH_LIN_ss] THEN GVS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"; PAIR_TYPE_def];
    ALL_TAC] THEN
  (* drule_all fold_lines_loop_thm \\ qabbrev_tac `fs1 = openFileFS s fs ReadMode 0` *)
  (* \\ disch_then (qspecl_then [`p`,`is`,`lines_of_gen c0 (implode text)`,   *)
  (*                             `fs1`,`nextFD fs`] assume_tac)                *)
  (* \\ fs [INSTREAM_LINES_def,SEP_CLAUSES,app_SEP_EXISTS]                    *)
  (* \\ pop_assum $ qspec_then `text` mp_tac \\ fs [SEP_CLAUSES] \\ rw []     *)
  (* \\ full_simp_tac (std_ss ++ sep_cond_ss) [] \\ fs []                      *)
  (* \\ xlet_auto THEN1 (xsimpl  \\ rw [] \\ qexists_tac `x'` \\ xsimpl)          *)
  (* \\ xlet_auto THEN1 (xcon \\ xsimpl) \\ fs [sub_spec_def]                    *)
  DRULE_ALL fold_lines_loop_thm THEN ABBREV_TAC `fs1 = fsFFI_openFileFS s fs ReadMode 0` THEN
  DISCH_THEN (QSPECL_THEN ["p"; "is"; "lines_of_gen c0 (implode text)"; "fs1"; "fsFFI_nextFD fs"]
                ASSUME_TAC) THEN
  RFS[ARITH_LIN_ss; TextIOProof_INSTREAM_LINES_def; SEP_CLAUSES; app_SEP_EXISTS; IGNASM "_ = fs1"] THEN
  POP_ASSUM (QSPEC_THEN "text" MP_TAC) THEN RFS[ARITH_LIN_ss; SEP_CLAUSES; IGNASM "_ = fs1"] THEN
  RW[ARITH_LIN_ss; IGNASM "_ = fs1"] THEN cfTacticsLib_std_full_simp_tac [] THEN
  RFS[ARITH_LIN_ss; IGNASM "_ = fs1"] THEN
  (xlet_auto THENL
    [xsimpl THEN RW[ARITH_LIN_ss; IGNASM "_ = fs1"] THEN QEXISTS_TAC "x'" THEN xsimpl; ALL_TAC]) THEN
  (xlet_auto THENL [xcon THEN xsimpl; ALL_TAC]) THEN RFS[ARITH_LIN_ss; sub_spec_def; IGNASM "_ = fs1"] THEN
  (* last_x_assum drule                                                         *)
  (* \\ disch_then (qspecl_then [`forwardFD fs1 (nextFD fs) k`,`""`] mp_tac)    *)
  (* \\ impl_tac                                                                *)
  (* THEN1 (fs [Abbr`fs1`,validFileFD_forwardFD]                                *)
  (*   \\ irule_at Any validFileFD_nextFD \\ fs []                              *)
  (*   \\ imp_res_tac LESS_IMP_LESS_OR_EQ                                        *)
  (*   \\ imp_res_tac fsFFIPropsTheory.nextFD_leX \\ fs []                       *)
  (*   \\ imp_res_tac fsFFIPropsTheory.STD_streams_nextFD \\ fs [])              *)
  LAST_X_ASSUM DRULE THEN
  DISCH_THEN (QSPECL_THEN ["forwardFD fs1 (fsFFI_nextFD fs) k"; "[]"] (MP_TAC o REWRITE_RULE[IMP_IMP])) THEN
  ANTS_TAC THENL
   [BAS6SAUX_UNABBREV_TAC ["fs1"] THEN RFS[ARITH_LIN_ss; validFileFD_forwardFD] THEN
    BAS6UAUX_IRULE_AT Any validFileFD_nextFD THEN RFS[ARITH_LIN_ss] THEN
    IMP_RES_TAC LESS_IMP_LESS_OR_EQ THEN IMP_RES_TAC nextFD_leX THEN RFS[ARITH_LIN_ss] THEN
    IMP_RES_TAC STD_streams_nextFD THEN RFS[ARITH_LIN_ss];
    ALL_TAC] THEN
  (* strip_tac \\ xlet_auto THEN1 (xsimpl \\ gvs [UNIT_TYPE_def])               *)
  (* \\ xcon \\ xsimpl \\ gvs [std_preludeTheory.OPTION_TYPE_def,PAIR_TYPE_def]  *)
  (* \\ unabbrev_all_tac \\ irule STDIO_ADELKEY \\ fs []                         *)
  STRIP_TAC THEN (xlet_auto THENL [xsimpl THEN GVS[ARITH_LIN_ss; UNIT_TYPE_def; IGNASM "_ = fs1"]; ALL_TAC]) THEN
  xcon THEN xsimpl THEN GVS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"; PAIR_TYPE_def; IGNASM "_ = fs1"] THEN
  BAS6SAUX_UNABBREV_TAC ["fs1"] THEN IRULE STDIO_ADELKEY THEN RFS[ARITH_LIN_ss]);;
let _ = cf_save_spec "TextIOProof" "foldLines_SOME" foldLines_SOME;;

(* foldLines_NONE (HOL4 lines 8350-8392) *)
(* HOL4's script step by step, as foldChars_NONE and                        *)
(* foldLines_SOME.                                                           *)
let foldLines_NONE = prove
 (`ml_CHAR c0 c0v /\
   (STRING_TYPE --> a --> a) f fv /\ (a:A->v->bool) x xv /\
   OPTION_TYPE FILENAME NONE fnv /\
   TextIOProof_stdin_content fs = SOME text ==>
   cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
     TextIO_foldLines_v [c0v; fv; xv; fnv]
     (STDIO fs)
     (POSTv retv. STDIO (fastForwardFD fs 0) STAR
        set_sep_cond (OPTION_TYPE a
          (SOME (mllist_foldl f x (lines_of_gen c0 (implode text)))) retv))`,
  (* rpt strip_tac \\ xcf_with_def TextIO_foldLines_v_def                    *)
  (* \\ drule_all (SIMP_RULE std_ss [] open_option_NONE)                       *)
  (* \\ disch_then (assume_tac o SPEC_ALL)                                     *)
  (* \\ xlet_auto THEN1 (xsimpl \\ gvs [std_preludeTheory.OPTION_TYPE_def,     *)
  (*      PAIR_TYPE_def] \\ xsimpl)                                            *)
  (* \\ gvs [std_preludeTheory.OPTION_TYPE_def,PAIR_TYPE_def] \\ xmatch         *)
  REPEAT STRIP_TAC THEN xcf_with_def (ml_prog_fetch "TextIO_foldLines_v_def") THEN
  DRULE_ALL (CONV_RULE (CAKE_SIMPLIFY_CONV cfHeapsBaseLib_bool_ss [] THENC NUM_REDUCE_CONV)
               open_option_NONE) THEN
  DISCH_THEN (ASSUME_TAC o SPEC_ALL) THEN
  xlet_auto THENL
   [xsimpl THEN GVS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"; PAIR_TYPE_def] THEN xsimpl; ALL_TAC] THEN
  GVS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"; PAIR_TYPE_def] THEN xmatch THEN
  (* reverse (xhandle `(POSTv retv. STDIO (fastForwardFD fs 0) * & (OPTION_TYPE a *)
  (*   (SOME (mllist$foldl f x (lines_of_gen c0 (implode text)))) retv))`)    *)
  (* THEN1 (xsimpl \\ rw [] \\ gvs [std_preludeTheory.OPTION_TYPE_def,PAIR_TYPE_def]) *)
  cfTacticsLib_REVERSE (xhandle "POSTv retv. STDIO (fastForwardFD fs 0) STAR set_sep_cond (OPTION_TYPE a (SOME (mllist_foldl f x (lines_of_gen c0 (implode text)))) retv)") THENL
   [xsimpl THEN RW[ARITH_LIN_ss] THEN GVS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"; PAIR_TYPE_def];
    ALL_TAC] THEN
  (* drule_all fold_lines_loop_thm                                              *)
  (* \\ disch_then (qspecl_then [`p`,`is`,`lines_of_gen c0 (implode text)`,    *)
  (*                             `fs`,`0`] assume_tac)                          *)
  (* \\ fs [INSTREAM_LINES_def,SEP_CLAUSES,app_SEP_EXISTS]                     *)
  (* \\ pop_assum $ qspec_then `text` mp_tac                                    *)
  (* \\ full_simp_tac (std_ss ++ sep_cond_ss) [] \\ fs [SEP_CLAUSES] \\ rw []   *)
  (* \\ xlet_auto THEN1 (xsimpl \\ rw [] \\ qexists_tac `x'` \\ xsimpl)           *)
  (* \\ xlet_auto THEN1 (xcon \\ xsimpl) \\ fs [sub_spec_none_def]               *)
  (* \\ last_x_assum drule \\ disch_then (qspecl_then [`fs`,`[]`,`k`] mp_tac)    *)
  (* \\ simp [] \\ strip_tac \\ xlet_auto THEN1 (qexists_tac `emp` \\ xsimpl)   *)
  (* \\ xcon \\ xsimpl \\ gvs [std_preludeTheory.OPTION_TYPE_def,PAIR_TYPE_def]  *)
  DRULE_ALL fold_lines_loop_thm THEN
  DISCH_THEN (QSPECL_THEN ["p"; "is"; "lines_of_gen c0 (implode text)"; "fs"; "0"] ASSUME_TAC) THEN
  RFS[ARITH_LIN_ss; TextIOProof_INSTREAM_LINES_def; SEP_CLAUSES; app_SEP_EXISTS] THEN
  POP_ASSUM (QSPEC_THEN "text" MP_TAC) THEN cfTacticsLib_std_full_simp_tac [] THEN
  RFS[ARITH_LIN_ss; SEP_CLAUSES] THEN RW[ARITH_LIN_ss] THEN
  (xlet_auto THENL [xsimpl THEN RW[ARITH_LIN_ss] THEN QEXISTS_TAC "x'" THEN xsimpl; ALL_TAC]) THEN
  (xlet_auto THENL [xcon THEN xsimpl; ALL_TAC]) THEN RFS[ARITH_LIN_ss; sub_spec_none_def] THEN
  LAST_X_ASSUM DRULE THEN DISCH_THEN (QSPECL_THEN ["fs"; "[]"; "k"] MP_TAC) THEN
  SIMP[ARITH_LIN_ss] THEN STRIP_TAC THEN
  (xlet_auto THENL [QEXISTS_TAC "set_sep_emp" THEN xsimpl; ALL_TAC]) THEN
  xcon THEN xsimpl THEN GVS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"; PAIR_TYPE_def]);;
let _ = cf_save_spec "TextIOProof" "foldLines_NONE" foldLines_NONE;;
