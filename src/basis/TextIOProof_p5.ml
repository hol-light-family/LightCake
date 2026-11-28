(* ========================================================================= *)
(* TextIOProof_p5: port of HOL4 basis/TextIOProofScript.sml (CakeML v3479),  *)
(* part 5 of 6 (HOL4 lines 5495-6957): a layer that makes                    *)
(* buffered I/O nicer to work with: INSTREAM_STR, INSTREAM_STR',            *)
(* splitlines_at, lines_of_gen, INSTREAM_LINES and their lemmas (with the    *)
(* splitlines_at copies of the splitlines lemmas); the specifications        *)
(* input1/peekChar/openIn/openStdIn/closeIn _str and _lines, find_surplus,   *)
(* inputUntil_1, refillBuffer _STR, inputUntil_2, inputLineWith and          *)
(* inputLineTokens _STR, with the gen_inputLine lemmas.                      *)
(*                                                                           *)
(* Plain layer, as in TextIOProof_p1.ml (notation and                      *)
(* names).  INSTREAM_STR, INSTREAM_STR' and                                 *)
(* INSTREAM_LINES are TextIOProof_INSTREAM_STR, ... (names.tsv); HOL4's      *)
(* FRONT is BUTLAST; HOL4's character c0 of the _gen functions is any        *)
(* character.  Helpers that are not HOL4 theorems have the prefix BAS6PAUX_.*)
(* Proofs that do not follow HOL4's steps: the _fd_neq lemmas (the two      *)
(* descriptors split), INSTREAM_STR_add_stdout (both sides rewritten with   *)
(* INSTREAM_STR_fd_neq), the _get_file_content lemmas (the condition split),*)
(* the splitlines_at lemmas (misc's splitlines proofs with c0, and          *)
(* BAS6PAUX_FIELDS_EX), TOKENS_EQ_SING (SPLITP_NIL_SND_EVERY; HOL4's        *)
(* SPLITP_EVERY is not ported), fastForwardFD_eq_forwardFD (the cases of    *)
(* fastForwardFD), gen_inputLine_lem2 and gen_inputLine_cons (case splits).  *)
(*                                                                           *)
(* CF layer: the 21 specifications input1_spec_str ..                       *)
(* inputLineTokens_spec_STR, with HOL4's statements                         *)
(* and HOL4's tactic scripts step by step with                              *)
(* the CF tools; each local difference from HOL4's step has a comment at    *)
(* the step.  Statement change (see the README): HOL4's TL is DROP 1 in     *)
(* input1_spec_str, inputLineWith_spec_STR and inputLineTokens_spec_STR, as *)
(* TL [] = [] in HOL4.  The helpers have the prefix                         *)
(* BAS6TAUX_ (the section before input1_spec_str, with the                  *)
(* BAS6UAUX_ irule_at helpers that part 6 also uses).  Every spec is        *)
(* registered for xapp with cf_save_spec, HOL4's [local] ones with           *)
(* cf_save_local_spec; the fastForwardFD lemmas are not registered.        *)
(* ========================================================================= *)

needs "basis/TextIOProof_p4.ml";;
needs "characteristic/xcf_lib.ml";;
needs "characteristic/cfAppLib.ml";;
needs "characteristic/cfHol4TermOrder.ml";;
needs "characteristic/cfTacticsLib.ml";;
needs "characteristic/cfLetAutoLib.ml";;
needs "basis/ListProg.ml";;

type_invention_error := true;;

translation_extends "TextIOProg";;

let TextIOProof_INSTREAM_STR_def = cake_def
  `TextIOProof_INSTREAM_STR fd is (str:char list) fs =
     SEP_EXISTS read active left.
       TextIOProof_INSTREAM_BUFFERED_FD (MAP (word o ORD) active) fd is STAR
       set_sep_cond (str = APPEND active left /\
                     fsFFI_get_file_content fs fd =
                       SOME (APPEND read str, LENGTH read + LENGTH active) /\
                     get_mode fs fd = SOME ReadMode)`;;

let INSTREAM_STR_fd_neq = prove
 (`STD_streams fs ==>
   TextIOProof_INSTREAM_STR fd is s fs =
   TextIOProof_INSTREAM_STR fd is s fs STAR set_sep_cond (~(fd = 1) /\ ~(fd = 2))`,
  STRIP_TAC THEN
  DRULE_THEN ASSUME_TAC STD_streams_get_mode THEN
  (* HOL4: Cases_on fd <> 1 /\ fd <> 2 \\ gvs (whose strip splits the       *)
  (* disjunction fd = 1 \/ fd = 2); here the two descriptors are split       *)
  ASM_CASES_TAC `fd = 1` THEN ASM_CASES_TAC `fd = 2` THEN
  GVS[TextIOProof_INSTREAM_STR_def; SEP_CLAUSES]);;

let INSTREAM_STR_add_stdout = prove
 (`STD_streams fs ==>
   TextIOProof_INSTREAM_STR fd is rest (TextIOProof_add_stdo 1 "stdout" fs s) =
   TextIOProof_INSTREAM_STR fd is rest fs`,
  (* HOL4: both sides through STAR_def and cond_def with instantiate and   *)
  (* DEP_REWRITE_TAC [get_file_content_add_stdout]; here both are rewritten *)
  (* with INSTREAM_STR_fd_neq and compared under fd <> 1, fd <> 2           *)
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o INST [`s:mlstring`,`out:mlstring`] o
    MATCH_MP STD_streams_add_stdout) THEN
  ONCE_REWRITE_TAC[MATCH_MP INSTREAM_STR_fd_neq (ASSUME `STD_streams fs`)] THEN
  ONCE_REWRITE_TAC[MATCH_MP INSTREAM_STR_fd_neq
    (ASSUME `STD_streams (TextIOProof_add_stdo 1 "stdout" fs s)`)] THEN
  ASM_CASES_TAC `~(fd = 1) /\ ~(fd = 2)` THEN ASM_REWRITE_TAC[SEP_CLAUSES] THEN
  SIMP[TextIOProof_INSTREAM_STR_def; get_file_content_add_stdout; get_mode_add_stdo]);;

let TextIOProof_INSTREAM_STR'_def = cake_def
  `TextIOProof_INSTREAM_STR' fd is (str:char list) fs non_empty is_empty =
     SEP_EXISTS read active left.
       TextIOProof_INSTREAM_BUFFERED_FD (MAP (word o ORD) active) fd is STAR
       set_sep_cond (str = APPEND active left /\
                     (non_empty ==> ~(active = [])) /\ (is_empty ==> active = []) /\
                     fsFFI_get_file_content fs fd =
                       SOME (APPEND read str, LENGTH read + LENGTH active) /\
                     get_mode fs fd = SOME ReadMode)`;;

(* HOL4 [local] *)
let INSTREAM_STR'_F_F = prove
 (`TextIOProof_INSTREAM_STR' fd is input fs F F = TextIOProof_INSTREAM_STR fd is input fs`,
  GVS[TextIOProof_INSTREAM_STR'_def; TextIOProof_INSTREAM_STR_def]);;

(* Useful for applying fastForwardFD_forwardFD *)
let INSTREAM_STR'_get_file_content = prove
 (`TextIOProof_INSTREAM_STR' fd is s (forwardFD fs fd k) ne ie =
   TextIOProof_INSTREAM_STR' fd is s (forwardFD fs fd k) ne ie STAR
   set_sep_cond (?content pos. fsFFI_get_file_content fs fd = SOME (content,pos) /\
                               pos + k <= LENGTH content)`,
  (* HOL4: qmatch_goalsub_abbrev_tac &P \\ Cases_on P; here the condition *)
  (* is split directly (GVS drops the abbreviation's equation)              *)
  ASM_CASES_TAC `?content pos. fsFFI_get_file_content fs fd = SOME (content,pos) /\
                               pos + k <= LENGTH (content:char list)` THEN
  ASM_REWRITE_TAC[SEP_CLAUSES] THEN
  SIMP[FUN_EQ_THM; SEP_F_def] THEN REPEAT STRIP_TAC THEN
  GVS[TextIOProof_INSTREAM_STR'_def; SEP_EXISTS_THM; STAR_def; set_sep_cond_def;
      EXISTS_PAIR_THM; PAIR_MAP_THM; I_THM; LENGTH_APPEND; ARITH_ss]);;

(* Useful for applying fastForwardFD_forwardFD *)
let INSTREAM_STR_get_file_content = prove
 (`TextIOProof_INSTREAM_STR fd is s (forwardFD fs fd k) =
   TextIOProof_INSTREAM_STR fd is s (forwardFD fs fd k) STAR
   set_sep_cond (?content pos. fsFFI_get_file_content fs fd = SOME (content,pos) /\
                               pos + k <= LENGTH content)`,
  REWRITE_TAC[GSYM INSTREAM_STR'_F_F; GSYM INSTREAM_STR'_get_file_content]);;

let splitlines_at_def = cake_def
  `splitlines_at c0 ls =
     let lines = FIELDS ((=) c0) ls in
     if NULL (LAST lines) then BUTLAST lines else lines`;;

let lines_of_gen_def = cake_def
  `lines_of_gen c0 s =
     MAP (\x. strcat (implode x) (chr_to_str c0)) (splitlines_at c0 (explode s))`;;

(* TODO Maybe splitlines should be defined exactly like this (HOL4). *)
let splitlines_at_splitlines = prove
 (`splitlines_at (CHR 10) s = splitlines s`,
  SIMP[splitlines_at_def; splitlines_def]);;

(* TODO Maybe lines_of should be defined exactly like this (HOL4). *)
let lines_of_gen_lines_of = prove
 (`lines_of_gen (CHR 10) s = fsFFIProps_lines_of s`,
  SIMP[lines_of_gen_def; fsFFIProps_lines_of_def; splitlines_at_splitlines; chr_to_str_def]);;

let TextIOProof_INSTREAM_LINES_def = cake_def
  `TextIOProof_INSTREAM_LINES c0 fd is (lines:mlstring list) fs =
     SEP_EXISTS rest.
       TextIOProof_INSTREAM_STR fd is rest fs STAR
       set_sep_cond (lines_of_gen c0 (implode rest) = lines)`;;

(* Useful for applying fastForwardFD_forwardFD *)
let INSTREAM_LINES_get_file_content = prove
 (`TextIOProof_INSTREAM_LINES c0 fd is lines (forwardFD fs fd k) =
   TextIOProof_INSTREAM_LINES c0 fd is lines (forwardFD fs fd k) STAR
   set_sep_cond (?content pos. fsFFI_get_file_content fs fd = SOME (content,pos) /\
                               pos + k <= LENGTH content)`,
  (* HOL4: through FUN_EQ_THM, SEP_EXISTS_THM, cond_def and STAR_def with   *)
  (* metis_tac; here the condition is split (true: emp, false: SEP_F)       *)
  SIMP[TextIOProof_INSTREAM_LINES_def; ONCE INSTREAM_STR_get_file_content] THEN
  ASM_CASES_TAC `?content pos. fsFFI_get_file_content fs fd = SOME (content,pos) /\
                               pos + k <= LENGTH (content:char list)` THEN
  ASM_REWRITE_TAC[SEP_CLAUSES]);;

let INSTREAM_LINES_fd_neq = prove
 (`STD_streams fs ==>
   TextIOProof_INSTREAM_LINES c0 fd is s fs =
   TextIOProof_INSTREAM_LINES c0 fd is s fs STAR set_sep_cond (~(fd = 1) /\ ~(fd = 2))`,
  STRIP_TAC THEN
  DRULE_THEN ASSUME_TAC STD_streams_get_mode THEN
  ASM_CASES_TAC `fd = 1` THEN ASM_CASES_TAC `fd = 2` THEN
  GVS[TextIOProof_INSTREAM_LINES_def; TextIOProof_INSTREAM_STR_def; SEP_CLAUSES]);;

let INSTREAM_LINES_add_stdout = prove
 (`STD_streams fs ==>
   TextIOProof_INSTREAM_LINES c0 fd is rest (TextIOProof_add_stdo 1 "stdout" fs s) =
   TextIOProof_INSTREAM_LINES c0 fd is rest fs`,
  (* HOL4: simp [INSTREAM_LINES_def, Once INSTREAM_STR_add_stdout]; the     *)
  (* kit's ONCE did not use the antecedent STD_streams fs for the condition  *)
  DISCH_TAC THEN SIMP[TextIOProof_INSTREAM_LINES_def; INSTREAM_STR_add_stdout]);;

(* TODO: COPIED THEOREMS ABOUT splitlines (HOL4 comment); the proofs follow *)
(* misc's splitlines lemmas, with c0 for the newline                         *)
let splitlines_at_next = prove
 (`splitlines_at c0 ls = CONS ln lns ==>
   splitlines_at c0 (DROP (SUC (LENGTH ln)) ls) = lns /\ ln <<= ls /\
   (LENGTH ln < LENGTH ls ==> APPEND ln [c0] <<= ls)`,
  REWRITE_TAC[splitlines_at_def; LET_DEF; LET_END_DEF] THEN
  MP_TAC(ISPEC `FIELDS ((=) c0) ls` list_CASES) THEN
  REWRITE_TAC[FIELDS_NEQ_NIL] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:char list` (X_CHOOSE_THEN `t:(char list)list`
    ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `LENGTH (h:char list) < LENGTH (ls:char list)` THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP FIELDS_next) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `c:char`
      (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM)))) THEN
    SUBGOAL_THEN `~(t:(char list)list = [])` ASSUME_TAC THENL
     [ASM_MESON_TAC[FIELDS_NEQ_NIL]; ALL_TAC] THEN
    ASM_REWRITE_TAC[LAST; BUTLAST] THEN
    COND_CASES_TAC THEN REWRITE_TAC[CONS_11] THEN
    DISCH_THEN(CONJUNCTS_THEN (SUBST_ALL_TAC o SYM)) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[IS_PREFIX_APPEND1];
    MP_TAC(ISPECL [`(=) (c0:char)`; `ls:char list`; `h:char list`;
                   `t:(char list)list`] FIELDS_full) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN SUBST_ALL_TAC) THEN
    REWRITE_TAC[LAST; BUTLAST] THEN
    COND_CASES_TAC THEN REWRITE_TAC[NOT_NIL_CONS; CONS_11] THEN
    DISCH_THEN(CONJUNCTS_THEN (SUBST_ALL_TAC o SYM)) THEN
    SIMP_TAC[DROP_LENGTH_TOO_LONG; ARITH_RULE `n <= SUC n`] THEN
    REWRITE_TAC[FIELDS_def; LAST; BUTLAST; NULL; IS_PREFIX_REFL; LT_REFL]]);;

(* HOL4: Theorem splitlines_at_nil[simp] = EVAL "splitlines_at c0 """ *)
let splitlines_at_nil = prove
 (`splitlines_at c0 [] = []`,
  REWRITE_TAC[splitlines_at_def; LET_DEF; LET_END_DEF; FIELDS_def; LAST; BUTLAST; NULL]);;
let _ = cake_add_simps [splitlines_at_nil];;

let splitlines_at_eq_nil = prove
 (`splitlines_at c0 ls = [] <=> ls = []`,
  (* misc's splitlines_eq_nil, with c0 *)
  EQ_TAC THENL [ALL_TAC; DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[splitlines_at_nil]] THEN
  REWRITE_TAC[splitlines_at_def; LET_DEF; LET_END_DEF] THEN
  MP_TAC(ISPEC `FIELDS ((=) c0) ls` list_CASES) THEN
  REWRITE_TAC[FIELDS_NEQ_NIL] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:char list` (X_CHOOSE_THEN `t:(char list)list`
    ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[LAST; BUTLAST] THEN
  ASM_CASES_TAC `t:(char list)list = []` THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN REWRITE_TAC[NOT_CONS_NIL] THEN
  SUBGOAL_THEN `FIELDS ((=) c0) ls = [[]]` MP_TAC THENL
   [ASM_REWRITE_TAC[CONS_11] THEN ASM_MESON_TAC[NULL_EQ]; ALL_TAC] THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN DISCH_TAC THEN
  MP_TAC(INST [`(=) (c0:char)`,`P:char->bool`] (SPEC `ls:char list` LENGTH_FIELDS)) THEN
  MP_TAC(INST [`(=) (c0:char)`,`P:char->bool`] (SPEC `ls:char list` CONCAT_FIELDS)) THEN
  ASM_REWRITE_TAC[FLAT; APPEND; LENGTH; ARITH_RULE `SUC 0 = n + 1 <=> n = 0`;
                  LENGTH_EQ_NIL] THEN
  REWRITE_TAC[IMP_IMP] THEN DISCH_THEN(MP_TAC o MATCH_MP (MESON[]
   `[] = FILTER (P:char->bool) l /\ FILTER (Q:char->bool) l = []
    ==> FILTER P l = [] /\ FILTER Q l = []`)) THEN
  REWRITE_TAC[FILTER_EQ_NIL] THEN
  STRUCT_CASES_TAC(ISPEC `ls:char list` list_CASES) THEN
  REWRITE_TAC[ALL; o_THM; NOT_CONS_NIL] THEN CONV_TAC TAUT);;
let _ = cake_add_simps [splitlines_at_eq_nil];;

let lines_of_gen_nil = prove
 (`lines_of_gen c0 s = [] <=> s = implode ""`,
  SIMP[lines_of_gen_def; MAP_EQ_NIL; splitlines_at_eq_nil] THEN
  MESON_TAC[explode_implode; implode_explode]);;
let _ = cake_add_simps [lines_of_gen_nil];;

let splitlines_at_CONS_FST_SPLITP = prove
 (`splitlines_at c0 ls = CONS ln lns ==> FST (SPLITP ((=) c0) ls) = ln`,
  (* HOL4: cases on ls with FIELDS_def and every_case_tac; here the first   *)
  (* field (BAS6PAUX_FIELDS_EX)                                              *)
  REWRITE_TAC[splitlines_at_def; LET_DEF; LET_END_DEF; SPLITP_takeUntil_dropUntil] THEN
  ONCE_REWRITE_TAC[BAS6PAUX_FIELDS_EX] THEN
  ASM_CASES_TAC `EX ((=) (c0:char)) ls` THEN ASM_REWRITE_TAC[LAST; BUTLAST; FIELDS_NEQ_NIL] THEN
  COND_CASES_TAC THEN SIMP[CONS_11; NOT_CONS_NIL] THEN
  ASM_MESON_TAC[takeUntil_not_exists]);;

let splitlines_at_not_exists2 = prove
 (`!l. ~EX ((=) c0) l ==> splitlines_at c0 l = if l = [] then [] else [l]`,
  (* HOL4: case analysis of SPLITP; here BAS6PAUX_FIELDS_EX *)
  REPEAT STRIP_TAC THEN REWRITE_TAC[splitlines_at_def; LET_DEF; LET_END_DEF] THEN
  ONCE_REWRITE_TAC[BAS6PAUX_FIELDS_EX] THEN ASM_REWRITE_TAC[LAST; BUTLAST; NULL_EQ]);;

let FIELDS_hd_c0 = prove
 (`!t. FIELDS ((=) c0) (CONS c0 t) = CONS [] (FIELDS ((=) c0) t)`,
  REPEAT STRIP_TAC THEN SIMP[FIELDS_def; SPLITP_DEF; NULL; TL]);;

let SPLITP_takeUntil_c0 = prove
 (`!l. SPLITP ((=) (c0:A)) l = (takeUntil ((=) c0) l, DROP (LENGTH (takeUntil ((=) c0) l)) l)`,
  REWRITE_TAC[SPLITP_takeUntil_dropUntil; GSYM BAS6PAUX_dropUntil_DROP]);;

let FIELDS_takeUntil_c0 = prove
 (`!l. LENGTH (takeUntil ((=) c0) l) < LENGTH l ==>
       FIELDS ((=) c0) l =
       CONS (takeUntil ((=) c0) l)
            (FIELDS ((=) c0) (TL (DROP (LENGTH (takeUntil ((=) c0) l)) l)))`,
  (* as FIELDS_takeUntil *)
  REWRITE_TAC[GSYM LENGTH_takeUntil_exists; GSYM BAS6PAUX_dropUntil_DROP] THEN
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC LAND_CONV [BAS6PAUX_FIELDS_EX] THEN
  ASM_REWRITE_TAC[]);;

(* splitlines_at by the first line (as BAS6PAUX_splitlines_EX) *)
let BAS6PAUX_splitlines_at_EX = prove
 (`!l. EX ((=) c0) l ==>
       splitlines_at c0 l =
       CONS (takeUntil ((=) c0) l) (splitlines_at c0 (TL (dropUntil ((=) c0) l)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[splitlines_at_def; LET_DEF; LET_END_DEF] THEN
  SUBGOAL_THEN
   `FIELDS ((=) c0) l =
    CONS (takeUntil ((=) c0) l) (FIELDS ((=) c0) (TL (dropUntil ((=) c0) l)))`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [BAS6PAUX_FIELDS_EX] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LAST; BUTLAST; FIELDS_NEQ_NIL] THEN
  COND_CASES_TAC THEN REWRITE_TAC[]);;

let splitlines_at_hd_c0 = prove
 (`!t. splitlines_at c0 (CONS c0 t) = CONS [] (splitlines_at c0 t)`,
  GEN_TAC THEN MP_TAC(SPEC `CONS (c0:char) t` BAS6PAUX_splitlines_at_EX) THEN
  REWRITE_TAC[EX; takeUntil_def; dropUntil_def; TL]);;

let splitlines_at_takeUntil_exists = prove
 (`!l. EX ((=) c0) l ==>
       splitlines_at c0 l =
       CONS (takeUntil ((=) c0) l)
            (splitlines_at c0 (TL (DROP (LENGTH (takeUntil ((=) c0) l)) l)))`,
  REWRITE_TAC[GSYM BAS6PAUX_dropUntil_DROP; BAS6PAUX_splitlines_at_EX]);;

let splitlines_at_takeUntil_exists2 = prove
 (`!l. EX ((=) c0) l ==>
       splitlines_at c0 l =
       CONS (takeUntil ((=) c0) l)
            (splitlines_at c0 (DROP (SUC (LENGTH (takeUntil ((=) c0) l))) l))`,
  REPEAT STRIP_TAC THEN IMP_RES_TAC splitlines_at_takeUntil_exists THEN
  POP_ASSUM SUBST1_TAC THEN
  SUBGOAL_THEN `LENGTH (takeUntil ((=) (c0:char)) l) < LENGTH l`
    (fun th -> REWRITE_TAC[MATCH_MP BAS6PAUX_TL_DROP th]) THEN
  ASM_MESON_TAC[LENGTH_takeUntil_exists]);;

(* END TODO COPIED (HOL4 comment) *)

(* HOL4 [local] *)
let MAP_MAP_n2w_ORD = prove
 (`(!xs. MAP ((word:num->byte) o ORD) (MAP (CHR o (val:byte->num)) xs) = xs) /\
   (!xs. MAP (CHR o (val:byte->num)) (MAP ((word:num->byte) o ORD) xs) = xs)`,
  CONJ_TAC THEN LIST_INDUCT_TAC THEN FS[MAP; o_THM; BAS6PAUX_word_ORD_eq]);;

(* ------------------------------------------------------------------------- *)
(* Local workarounds for the CF proofs below (differences of the kit from    *)
(* HOL4).  HOL4's srw_ss has listSimps.LIST_EQ_ss,                           *)
(* which cancels common prefixes and suffixes of list equations, and         *)
(* arithmetic that turns 0 = m + n into m = 0 /\ n = 0; the kit's simpset    *)
(* has neither, so the simplifications HOL4's steps rely on are given as the *)
(* lemmas below, in the simp lists where HOL4's step needs them.  Also:     *)
(* HOL4's GEN_ALL (variables in Term.compare order, the largest outermost)  *)
(* is cfLetAutoLib's CFT3AUX_GEN_ALL; HOL4's MP_CANON is REWRITE_RULE       *)
(* [IMP_IMP] (as TR2AUX_MP_CANON); HOL4's fs is RFS, its rfs FS.            *)
(* ------------------------------------------------------------------------- *)

(* HOL4 LIST_EQ_ss: l1 ++ h::t = l2 ++ t (common suffix t) *)
let BAS6TAUX_APPEND_CONS_EQ = prove
 (`!l1 (h:A) t l2. APPEND l1 (CONS h t) = APPEND l2 t <=> l2 = APPEND l1 [h]`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `APPEND l1 (CONS (h:A) t) = APPEND (APPEND l1 [h]) t` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM APPEND_ASSOC; APPEND]; ALL_TAC] THEN
  REWRITE_TAC[APPEND_11] THEN MESON_TAC[]);;

(* HOL4 listTheory APPEND_EQ_SELF (LIST_EQ_ss): l2 = l1 ++ l2 *)
let BAS6TAUX_APPEND_EQ_SELF = prove
 (`!l1 (l2:A list). l2 = APPEND l1 l2 <=> l1 = []`,
  REPEAT GEN_TAC THEN EQ_TAC THEN SIMP_TAC[APPEND] THEN
  DISCH_THEN(MP_TAC o AP_TERM `LENGTH:A list->num`) THEN
  REWRITE_TAC[LENGTH_APPEND; ARITH_RULE `n = m + n <=> m = 0`; LENGTH_EQ_NIL]);;

(* HOL4's arithmetic: 0 = m + n *)
let BAS6TAUX_ZERO_EQ_ADD = ARITH_RULE `!m n. 0 = m + n <=> m = 0 /\ n = 0`;;

(* BAS6TAUX_EQ_RES_CANON (HOL4's RES_CANON of an iff) is in TextIOProof_p4 *)

(* HOL4 LIST_EQ_ss's normal form of a buffer l1 ++ h::t is l1 ++ [h] ++ t;  *)
(* where HOL4's next steps need that shape (qmatch_goalsub_abbrev_tac        *)
(* `DROP k (xs ++ ys)` with k = LENGTH xs), the kit's l1 ++ h::t is put in  *)
(* it with this rewrite (once)                                              *)
let BAS6TAUX_APPEND_CONS_SNOC = prove
 (`!l1 (h:A) t. APPEND l1 (CONS h t) = APPEND (APPEND l1 [h]) t`,
  REWRITE_TAC[GSYM APPEND_ASSOC; APPEND]);;

(* HOL4's simplifier also rewrites with the flipped form of a rule           *)
(* (l = r) <=> P when P is not a variable or constant equation (Cond_rewr,   *)
(* flip_eqp), so pairTheory's pair_map_eq [simp] also rewrites               *)
(* (w,v) = (f ## g) p; the kit's simplifier does not flip: that form here    *)
let BAS6TAUX_pair_map_eq_flip = prove
 (`((w,v) = ((f:A->C) ## (g:B->D)) p) <=> (?x y. (p = (x,y)) /\ (w = f x) /\ (v = g y))`,
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [EQ_SYM_EQ] THEN REWRITE_TAC[pair_map_eq]);;

(* HOL4's irule_at and goal_assum drule (written for part 6 and defined     *)
(* here, with their names, because this part needs them first)              *)
(*                                                                           *)
(* T /\ t = t, the first leaf conjunct (HOL4 strip_conj order) of a          *)
(* conjunction rewritten by th (its conclusion, alpha-equivalent) to T and   *)
(* removed, the nesting of the other conjuncts kept (HOL4 EVERY_CONJ_CONV    *)
(* with T_and)                                                               *)
let BAS6UAUX_DROP_FIRST_CONJ_CONV (th:thm) : conv =
  let t_and = CONJUNCT1 (SPEC_ALL AND_CLAUSES) in
  let rec conv tm =
    if is_conj tm then
      let l,_ = dest_conj tm in
      if is_conj l then LAND_CONV conv tm
      else (LAND_CONV (fun _ -> EQT_INTRO th) THENC REWR_CONV t_and) tm
    else EQT_INTRO th in
  conv;;

(* HOL4 goal_assum drule (Tactical.goal_assum with mp_then (Pos hd)): for the *)
(* goal ?xs. b, the first conjunct of b (strip_conj, all conjunctions       *)
(* flattened) is matched first-order (HOL4 PART_MATCH', match_term: the      *)
(* goal's free variables and types fixed) with the conclusions of the       *)
(* assumptions, newest first; the matched xs are instantiated, the conjunct *)
(* is removed (rewritten to T), the other xs stay existential in their      *)
(* order.  The kit's IRULE_AT (Pos hd) also uses an implicational           *)
(* assumption as a rule (its conclusion matched, its antecedent added),     *)
(* which HOL4's drule here does not.                                        *)
let BAS6UAUX_GOAL_ASSUM_DRULE_TAC : tactic = fun (asl,w as g) ->
  let xs,b = strip_exists w in
  if xs = [] then failwith "BAS6UAUX_GOAL_ASSUM_DRULE_TAC: not an existential" else
  let c1 = hd (conjuncts b) in
  let fixed = subtract (frees c1) xs in
  let try_asm (_,th) =
    let ti,tyi = BAS6SAUX_FO_MATCH fixed c1 (concl th) in
    if tyi <> [] || exists (fun (t,v) -> not (mem v xs)) ti
    then failwith "match" else (th,ti) in
  let th,ti = tryfind try_asm asl in
  let ti' = filter (fun (t,v) -> not (t = v)) ti in
  ((if ti' = [] then ALL_TAC else EXISTS_INST_TAC ti') THEN
   CONV_TAC (fun tm ->
     let ys,_ = strip_exists tm in
     itlist (fun _ c -> BINDER_CONV c) ys (BAS6UAUX_DROP_FIRST_CONJ_CONV th) tm)) g;;

(* HOL4's irule_at pos th (Tactic.irule_at: irule th, else goal_assum       *)
(* (resolve_then pos mp_tac th)): resolve_then generalises the free         *)
(* variables of th (GEN_ALL, those of its hypotheses kept), which the kit's *)
(* IRULE_AT keeps fixed; and its postprocess GEN_ALLs the variables left,   *)
(* so HOL4's goal has the remaining existentials in GEN_ALL's order (a      *)
(* HOLset in Term.compare order, generalised smallest first: the largest    *)
(* outermost), where the kit's IRULE_AT keeps the goal's order.  Here       *)
(* IRULE_AT with GEN_ALL th, then the existential prefix reordered so       *)
(* (HOL4's Term.compare: cfHol4TermOrder)                                    *)
let BAS6UAUX_GEN_ALL_ORDER_CONV : conv = fun tm ->
  let vs,_ = strip_exists tm in
  let sorted = rev (cf_hol4_sorted_terms vs) in
  if sorted = vs then REFL tm else BAS6SAUX_RESORT_EXISTS_CONV (fun _ -> sorted) tm;;

(* HOL4's resolve_then (UDISCH') also takes the existentials of the goal's  *)
(* conjuncts apart (each a new variable, its body's conjuncts split): here   *)
(* they are pulled out of the conjunctions of the body first (the kit's      *)
(* IRULE_AT does not reach them in (?x. P x) /\ Q)                           *)
let rec BAS6UAUX_PULL_CONJ_EXISTS_CONV tm =
  if is_exists tm then BINDER_CONV BAS6UAUX_PULL_CONJ_EXISTS_CONV tm
  else if is_conj tm then
    let pull t =
      let l,r = dest_conj t in
      if is_exists l then REWR_CONV LEFT_AND_EXISTS_THM t
      else if is_exists r then REWR_CONV RIGHT_AND_EXISTS_THM t
      else failwith "pull" in
    (BINOP_CONV BAS6UAUX_PULL_CONJ_EXISTS_CONV THENC
     TRY_CONV (pull THENC BAS6UAUX_PULL_CONJ_EXISTS_CONV)) tm
  else REFL tm;;

(* The kit's IRULE_AT finds no unifier when the bound variables of a lambda *)
(* in the conjunct and in th have different names (kit_unify compares them *)
(* by name: (\(x:1) v. v = x') against (\(x':1) v'. v' = x)):               *)
(* th's bound variables are given the conjunct's names at the corresponding *)
(* positions first (alpha-equivalent theorem), for each candidate conjunct   *)
let rec BAS6UAUX_ALIGN_CONV (p:term) : conv = fun t ->
  match p,t with
    Abs(v,b),Abs(w,c) ->
      let w' = mk_var (fst (dest_var v), type_of w) in
      let th1 = if w' = w || vfree_in w' c then REFL t else ALPHA_CONV w' t in
      let w'',c' = dest_abs (rand (concl th1)) in
      TRANS th1 (ABS w'' (BAS6UAUX_ALIGN_CONV b c'))
  | Comb(f,x),Comb(g,y) -> MK_COMB (BAS6UAUX_ALIGN_CONV f g, BAS6UAUX_ALIGN_CONV x y)
  | _ -> REFL t;;

(* c on the conclusion of a rule !xs. a1 ==> .. ==> c *)
let rec BAS6UAUX_RULE_CONCL_CONV (c:conv) : conv = fun t ->
  if is_forall t then BINDER_CONV (BAS6UAUX_RULE_CONCL_CONV c) t
  else if is_imp t then RAND_CONV (BAS6UAUX_RULE_CONCL_CONV c) t
  else c t;;

(* The kit's IRULE_AT renames th's variables apart from the goal's by name *)
(* and type; once the unification instantiates a polymorphic variable (x:A *)
(* of EQ_REFL) to the type of a goal variable of its name (x:char list),    *)
(* the two are confused.  th's quantified variables are renamed              *)
(* apart by name first (primes, as HOL4's variants)                          *)
let BAS6UAUX_RENAME_FORALLS_CONV (avoid:string list) : conv =
  let rec go avoid t =
    if is_forall t then
      let v,_ = dest_forall t in
      let n,ty = dest_var v in
      let rec fresh s = if mem s avoid then fresh (s ^ "'") else s in
      let n' = fresh n in
      let th = if n' = n then REFL t else GEN_ALPHA_CONV (mk_var (n',ty)) t in
      TRANS th (BINDER_CONV (go (n' :: avoid)) (rand (concl th)))
    else REFL t in
  go avoid;;

let BAS6UAUX_IRULE_AT pos (th:thm) : tactic = fun (asl,w as g) ->
  let gnames = map (fst o dest_var)
    (itlist (fun (_,a) acc -> union (variables (concl a)) acc) asl (variables w)) in
  let th1 = CONV_RULE (BAS6UAUX_RENAME_FORALLS_CONV gnames) (GEN_ALL th) in
  (CONV_TAC BAS6UAUX_PULL_CONJ_EXISTS_CONV THEN
   (fun (_,w as g) ->
      let leaves = kit_conj_leaves (snd (strip_exists w)) in
      let attempt i =
        let th2 = CONV_RULE (BAS6UAUX_RULE_CONCL_CONV (BAS6UAUX_ALIGN_CONV (el i leaves))) th1 in
        IRULE_AT (Pos (fun ls -> el i ls)) th2 in
      match pos with
        Any -> (IRULE th1 ORELSE FIRST (map attempt (0--(length leaves - 1)))) g
      | Pos f -> attempt (index (f leaves) leaves) g
      | _ -> IRULE_AT pos th1 g) THEN
   TRY (CONV_TAC BAS6UAUX_GEN_ALL_ORDER_CONV)) g;;

(* HOL4's xlet_auto on List.map finds ListProg's map_1_v_thm (DB.matchp on  *)
(* the constant map_1_v).  The translator's saved theorems are keyed by     *)
(* HOL4's theorem name only, and SetProg's map_1_v_thm (of SetProg_map_1_v) *)
(* replaces ListProg's, so the CF tools find no specification for map_1_v   *)
(* (a difference of the CF tools from HOL4).  Here ListProg's               *)
(* certificate, from the translator's list of certificates, as the CF tools *)
(* turn a translator specification into an app specification (find_spec,   *)
(* xlet_find_spec, xlet_app_auto)                                          *)
let BAS6TAUX_map_1_v_thm =
  let (_,_,_,th,_,_) =
    find (fun (_,_,_,th,_,_) ->
            try rand (concl (tr_UNDISCH_ALL th)) = `map_1_v` with Failure _ -> false)
         (get_v_thms ()) in
  th;;

let BAS6TAUX_map_1_v_spec =
  CFT3AUX_GEN_ALL (DISCH_ALL (CFT3AUX_SPEC_ALL
    (app_of_Arrow_rule
       (dest_ffi_proj (type_of `p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)`))
       BAS6TAUX_map_1_v_thm)));;

(* input1_spec_str (HOL4 lines 5843-5891) *)
(* HOL4's script step by step.  HOL4 TL; DROP 1 as TL [] = []               *)
(* in HOL4, see the README (INSTREAM_STR fd is (DROP 1 s) below).            *)
(* Local workarounds: HOL4's MP_CANON is                            *)
(* REWRITE_RULE[IMP_IMP]; HOL4's rfs is FS, its fs RFS; HOL4's srw_ss        *)
(* LIST_EQ_ss removes the existential read' (read ++ h::t = read' ++ t) and  *)
(* gives the buffer the shape MAP f read ++ [f h] ++ MAP f t that HOL4's     *)
(* qmatch_goalsub_abbrev_tac `DROP k (xs ++ ys)` takes: BAS6TAUX_APPEND_CONS_EQ *)
(* and BAS6TAUX_APPEND_CONS_SNOC; HOL4's Abbr`zs`, Abbr`ys` are              *)
(* BAS6SAUX_UNABBREV_TAC                                                     *)
let input1_spec_str = prove
 (`cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
     TextIO_input1_v [is]
     (STDIO fs STAR TextIOProof_INSTREAM_STR fd is s fs)
     (POSTv chv.
        SEP_EXISTS k.
          STDIO (forwardFD fs fd k) STAR
          TextIOProof_INSTREAM_STR fd is (DROP 1 s) (forwardFD fs fd k) STAR
          set_sep_cond (OPTION_TYPE ml_CHAR (oHD s) chv))`,
  (* simp_tac bool_ss [INSTREAM_STR_def,SEP_CLAUSES] \\ xpull *)
  CONV_TAC (cfHeapsBaseLib_bool_ss_conv [TextIOProof_INSTREAM_STR_def; SEP_CLAUSES]) THEN xpull THEN
  (* match_mp_tac (MP_CANON app_wgframe) *)
  MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] app_wgframe) THEN
  (* mp_tac (GEN_ALL input1_spec) \\ fs [] \\ rpt (disch_then drule) \\           *)
  (* disch_then (qspecl_then [`p`,`is`,`MAP (n2w o ORD) active`] mp_tac)          *)
  MP_TAC (CFT3AUX_GEN_ALL input1_spec) THEN RFS[ARITH_LIN_ss] THEN REPEAT (DISCH_THEN DRULE) THEN
  DISCH_THEN (QSPECL_THEN ["p"; "is"; "MAP (word o ORD) active"] MP_TAC) THEN
  (* strip_tac \\ asm_exists_tac \\ fs [] \\ rfs [] \\ pop_assum kall_tac *)
  STRIP_TAC THEN cfTacticsLib_asm_exists_tac THEN RFS[ARITH_LIN_ss] THEN
  FS[ARITH_LIN_ss] THEN POP_ASSUM (K ALL_TAC) THEN
  (* reverse (Cases_on `active`) \\ fs [] THEN1 (xsimpl \\ fs [] \\ rw [] \\      *)
  (* qexists_tac `0` \\ qexists_tac `t` \\ qexists_tac `left` \\ fs [ADD1] \\ xsimpl) *)
  (NAMED_CASES_ON "active" [""; "h t"] THEN RFS[ARITH_LIN_ss]) THENL
   [ALL_TAC;
    xsimpl THEN RFS[ARITH_LIN_ss; BAS6TAUX_APPEND_CONS_EQ] THEN RW[ARITH_LIN_ss] THEN
    QEXISTS_TAC "0" THEN QEXISTS_TAC "t" THEN QEXISTS_TAC "left" THEN
    RFS[ARITH_LIN_ss; ADD1] THEN xsimpl] THEN
  (* TOP_CASE_TAC THEN1 (fs [] \\ Cases_on `s` \\ rveq \\ fs [] \\ xsimpl \\ fs [] \\ *)
  (* rw [] \\ xsimpl)                                                                *)
  TOP_CASE_TAC THENL
   [RFS[ARITH_LIN_ss] THEN QCASES_ON "s" THEN RVEQ_TAC THEN RFS[ARITH_LIN_ss] THEN
    xsimpl THEN RFS[ARITH_LIN_ss] THEN RW[ARITH_LIN_ss] THEN xsimpl;
    ALL_TAC] THEN
  (* xsimpl \\ rveq \\ fs [] \\ Cases_on `left` \\ fs [EL_LENGTH_APPEND] *)
  xsimpl THEN RVEQ_TAC THEN RFS[ARITH_LIN_ss] THEN
  NAMED_CASES_ON "left" [""; "h t"] THEN
  RFS[ARITH_LIN_ss; EL_LENGTH_APPEND; BAS6TAUX_APPEND_CONS_EQ] THEN
  (* fs [ADD1] \\ rw [] \\ fs [explode_fromI_def,take_fromI_def] \\ ntac 2 (pop_assum mp_tac) *)
  RFS[ARITH_LIN_ss; ADD1] THEN RW[ARITH_LIN_ss] THEN
  RFS[ARITH_LIN_ss; explode_fromI_def; take_fromI_def] THEN REPLICATE_TAC 2 (POP_ASSUM MP_TAC) THEN
  (* qmatch_goalsub_abbrev_tac `DROP k (xs ++ ys)` \\ `k = LENGTH xs` by fs [Abbr`k`,Abbr`xs`] *)
  (* \\ fs [rich_listTheory.DROP_LENGTH_APPEND] \\ rw []                                     *)
  ONCE_REWRITE_TAC[BAS6TAUX_APPEND_CONS_SNOC] THEN
  BAS6SAUX_MATCH_GOALSUB_ABBREV_TAC "DROP k (APPEND xs ys)" THEN
  QBY "k = LENGTH (xs:byte list)" (BAS6SAUX_UNABBREV_TAC ["k"; "xs"] THEN RFS[ARITH_LIN_ss]) THEN
  RFS[ARITH_LIN_ss; DROP_LENGTH_APPEND] THEN RW[ARITH_LIN_ss] THEN
  (* qexists_tac `LENGTH x + 1` \\ qexists_tac `MAP (CHR o w2n) x` \\                *)
  (* qexists_tac `DROP (LENGTH x) t` \\ fs [MAP_MAP_n2w_ORD] \\ xsimpl                *)
  QEXISTS_TAC "LENGTH x + 1" THEN QEXISTS_TAC "MAP (CHR o val) x" THEN
  QEXISTS_TAC "DROP (LENGTH x) t" THEN RFS[ARITH_LIN_ss; MAP_MAP_n2w_ORD] THEN xsimpl THEN
  (* qmatch_goalsub_abbrev_tac `STRCAT zs _` \\ qsuff_tac `zs = TAKE (LENGTH x) t` THEN1 *)
  (* simp [TAKE_DROP] \\ fs [Abbr`zs`]                                                   *)
  BAS6SAUX_MATCH_GOALSUB_ABBREV_TAC "APPEND zs _" THEN
  QSUFF_TAC "zs = TAKE (LENGTH x) t" THENL [SIMP[ARITH_LIN_ss; TAKE_DROP]; ALL_TAC] THEN
  BAS6SAUX_UNABBREV_TAC ["zs"] THEN RFS[ARITH_LIN_ss] THEN
  (* qpat_x_assum `x = _` (fn th => CONV_TAC (RATOR_CONV (ONCE_REWRITE_CONV [th]))) \\ *)
  (* fs [MAP_TAKE] \\ fs [Abbr`ys`,MAP_MAP_n2w_ORD]                                     *)
  QPAT_X_ASSUM "x = _" (fun th -> CONV_TAC (RATOR_CONV (ONCE_REWRITE_CONV [th]))) THEN
  RFS[ARITH_LIN_ss; MAP_TAKE] THEN BAS6SAUX_UNABBREV_TAC ["ys"] THEN
  RFS[ARITH_LIN_ss; MAP_MAP_n2w_ORD]);;
let _ = cf_save_spec "TextIOProof" "input1_spec_str" input1_spec_str;;

(* peekChar_spec_str (HOL4 lines 5893-5934) *)
(* HOL4's script step by step; local workarounds as in                       *)
(* input1_spec_str (MP_CANON, rfs as FS; here the kit's simpset removes the *)
(* existentials as HOL4's does); HOL4's qabbrev_tac is ABBREV_TAC           *)
let peekChar_spec_str = prove
 (`cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
     TextIO_peekChar_v [is]
     (STDIO fs STAR TextIOProof_INSTREAM_STR fd is s fs)
     (POSTv chv.
        SEP_EXISTS k.
          STDIO (forwardFD fs fd k) STAR
          TextIOProof_INSTREAM_STR fd is s (forwardFD fs fd k) STAR
          set_sep_cond (OPTION_TYPE ml_CHAR (oHD s) chv))`,
  (* simp_tac bool_ss [INSTREAM_STR_def,SEP_CLAUSES] \\ xpull *)
  CONV_TAC (cfHeapsBaseLib_bool_ss_conv [TextIOProof_INSTREAM_STR_def; SEP_CLAUSES]) THEN xpull THEN
  (* match_mp_tac (MP_CANON app_wgframe) *)
  MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] app_wgframe) THEN
  (* mp_tac (GEN_ALL peekChar_spec) \\ fs [] \\ rpt (disch_then drule) \\         *)
  (* disch_then (qspecl_then [`p`,`is`,`MAP (n2w o ORD) active`] mp_tac)          *)
  MP_TAC (CFT3AUX_GEN_ALL peekChar_spec) THEN RFS[ARITH_LIN_ss] THEN REPEAT (DISCH_THEN DRULE) THEN
  DISCH_THEN (QSPECL_THEN ["p"; "is"; "MAP (word o ORD) active"] MP_TAC) THEN
  (* strip_tac \\ asm_exists_tac \\ fs [] \\ rfs [] \\ pop_assum kall_tac *)
  STRIP_TAC THEN cfTacticsLib_asm_exists_tac THEN RFS[ARITH_LIN_ss] THEN
  FS[ARITH_LIN_ss] THEN POP_ASSUM (K ALL_TAC) THEN
  (* reverse (Cases_on `active`) \\ fs [] THEN1 (xsimpl \\ fs [] \\ rw [] \\      *)
  (* qexists_tac `0` \\ qexists_tac `h::t` \\ qexists_tac `left` \\ fs [ADD1] \\  *)
  (* xsimpl)                                                                       *)
  (NAMED_CASES_ON "active" [""; "h t"] THEN RFS[ARITH_LIN_ss]) THENL
   [ALL_TAC;
    xsimpl THEN RFS[ARITH_LIN_ss] THEN RW[ARITH_LIN_ss] THEN
    QEXISTS_TAC "0" THEN QEXISTS_TAC "CONS h t" THEN QEXISTS_TAC "left" THEN
    RFS[ARITH_LIN_ss; ADD1] THEN xsimpl] THEN
  (* TOP_CASE_TAC THEN1 (fs [] \\ Cases_on `s` \\ rveq \\ fs [] \\ xsimpl \\ fs [] \\ *)
  (* rw [] \\ xsimpl)                                                                *)
  TOP_CASE_TAC THENL
   [RFS[ARITH_LIN_ss] THEN QCASES_ON "s" THEN RVEQ_TAC THEN RFS[ARITH_LIN_ss] THEN
    xsimpl THEN RFS[ARITH_LIN_ss] THEN RW[ARITH_LIN_ss] THEN xsimpl;
    ALL_TAC] THEN
  (* xsimpl \\ rveq \\ fs [] \\ rw [] \\ qexists_tac `MAP (CHR o w2n) x` \\          *)
  (* qexists_tac `DROP (LENGTH x) left` \\ fs [] \\ fs [MAP_MAP_n2w_ORD] \\ xsimpl   *)
  xsimpl THEN RVEQ_TAC THEN RFS[ARITH_LIN_ss] THEN RW[ARITH_LIN_ss] THEN
  QEXISTS_TAC "MAP (CHR o val) x" THEN QEXISTS_TAC "DROP (LENGTH x) left" THEN
  RFS[ARITH_LIN_ss] THEN RFS[ARITH_LIN_ss; MAP_MAP_n2w_ORD] THEN xsimpl THEN
  (* reverse conj_tac >- (Cases_on `left` \\ fs [EL_LENGTH_APPEND]) *)
  CONJ_TAC THENL [ALL_TAC; NAMED_CASES_ON "left" [""; "h t"] THEN RFS[ARITH_LIN_ss; EL_LENGTH_APPEND]] THEN
  (* fs [explode_fromI_def,take_fromI_def] \\ qabbrev_tac `k = LENGTH x` \\            *)
  (* fs [MAP_TAKE,MAP_DROP] \\ fs [MAP_MAP_n2w_ORD,rich_listTheory.DROP_LENGTH_APPEND] *)
  RFS[ARITH_LIN_ss; explode_fromI_def; take_fromI_def] THEN
  ABBREV_TAC `k = LENGTH (x:byte list)` THEN
  RFS[ARITH_LIN_ss; MAP_TAKE; MAP_DROP] THEN RFS[ARITH_LIN_ss; MAP_MAP_n2w_ORD; DROP_LENGTH_APPEND]);;
let _ = cf_save_spec "TextIOProof" "peekChar_spec_str" peekChar_spec_str;;

(* peekChar_spec_lines (HOL4 lines 5936-5973) *)
(* HOL4's script step by step.  HOL4's METIS_PROVE [] of                     *)
(* x = y ==> f x z ==> f y z is MESON[] (types given); HOL4's EVAL_TAC is    *)
(* SIMP[takeUntil_def] (the definition it unfolds here), IF_CASES_TAC is   *)
(* COND_CASES_TAC                                                            *)
let peekChar_spec_lines = prove
 (CASE_TERM
  `cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
     TextIO_peekChar_v [is]
     (STDIO fs STAR TextIOProof_INSTREAM_LINES c0 fd is s fs)
     (POSTv chv.
        SEP_EXISTS k.
          STDIO (forwardFD fs fd k) STAR
          TextIOProof_INSTREAM_LINES c0 fd is s (forwardFD fs fd k) STAR
          set_sep_cond (OPTION_TYPE ml_CHAR
             (match s with [] -> NONE | CONS l ls -> oHD (APPEND (explode l) [c0])) chv))`,
  (* simp_tac bool_ss [INSTREAM_LINES_def,SEP_CLAUSES] \\ xpull \\                  *)
  (* xapp_spec peekChar_spec_str \\ qexists_tac `emp` \\ xsimpl                      *)
  CONV_TAC (cfHeapsBaseLib_bool_ss_conv [TextIOProof_INSTREAM_LINES_def; SEP_CLAUSES]) THEN
  xpull THEN xapp_spec peekChar_spec_str THEN QEXISTS_TAC "set_sep_emp" THEN xsimpl THEN
  (* qexists_tac `rest` \\ qexists_tac `fs` \\ qexists_tac `fd` \\ xsimpl \\ rw [] \\    *)
  (* qexists_tac `x` \\ qexists_tac `rest` \\ xsimpl \\ fs [lines_of_gen_def]           *)
  QEXISTS_TAC "rest" THEN QEXISTS_TAC "fs" THEN QEXISTS_TAC "fd" THEN xsimpl THEN RW[ARITH_LIN_ss] THEN
  QEXISTS_TAC "x" THEN QEXISTS_TAC "rest" THEN xsimpl THEN RFS[ARITH_LIN_ss; lines_of_gen_def] THEN
  (* pop_assum mp_tac \\ match_mp_tac (METIS_PROVE [] ``x = y ==> f x z ==> f y z``) *)
  POP_ASSUM MP_TAC THEN
  MATCH_MP_TAC (MESON[] `!(x:A) y (f:A->B->bool) z. x = y ==> f x z ==> f y z`) THEN
  (* Cases_on `~EXISTS ($= c0) rest` >- (drule splitlines_at_not_exists2 \\ fs [] \\ *)
  (* Cases_on `rest` \\ fs [])                                                        *)
  QCASES_ON "~EX ((=) c0) rest" THENL
   [DRULE splitlines_at_not_exists2 THEN RFS[ARITH_LIN_ss] THEN QCASES_ON "rest" THEN
    RFS[ARITH_LIN_ss];
    ALL_TAC] THEN
  (* fs [] \\ drule splitlines_at_takeUntil_exists \\ rw [] \\ Cases_on `rest` \\ fs [] \\ *)
  (* gvs [] \\ EVAL_TAC \\ IF_CASES_TAC \\ gvs [] \\ IF_CASES_TAC \\ gvs [] \\ gvs[ORD_11] *)
  RFS[ARITH_LIN_ss] THEN DRULE splitlines_at_takeUntil_exists THEN RW[ARITH_LIN_ss] THEN
  QCASES_ON "rest" THEN RFS[ARITH_LIN_ss] THEN GVS[ARITH_LIN_ss] THEN
  SIMP[ARITH_LIN_ss; takeUntil_def] THEN COND_CASES_TAC THEN GVS[ARITH_LIN_ss] THEN
  COND_CASES_TAC THEN GVS[ARITH_LIN_ss] THEN GVS[ARITH_LIN_ss; ORD_11]);;
let _ = cf_save_spec "TextIOProof" "peekChar_spec_lines" peekChar_spec_lines;;

let file_content_def = cake_def
  `file_content fs fname =
     match ALOOKUP (IO_fs_files fs) fname with
       NONE -> NONE
     | SOME ino -> ALOOKUP (IO_fs_inode_tbl fs) (File ino)`;;

let TextIOProof_stdin_content_def = cake_def
  `TextIOProof_stdin_content fs =
     if ALOOKUP (IO_fs_infds fs) 0 = SOME (UStream (implode "stdin"),ReadMode,0)
     then SOME (THE (ALOOKUP (IO_fs_inode_tbl fs) (UStream (implode "stdin"))))
     else NONE`;;

(* openStdIn_spec_str (HOL4 lines 5989-6020) *)
(* HOL4's script step by step.  Local workarounds: NOT_ss in               *)
(* the fs of the case wfFS (HOL4's fs has NOT_ss in bool_ss), IN_SET_OF_LIST *)
(* with MEM_MAP (MEM and IN set differ here), HOL4's imp_res_tac takes the  *)
(* iff ALOOKUP_FAILS in its RES_CANON form (BAS6TAUX_EQ_RES_CANON), HOL4's   *)
(* Abbr`aa`, Abbr`bb` are BAS6SAUX_UNABBREV_TAC                              *)
let openStdIn_spec_str = prove
 (`TextIOProof_stdin_content fs = SOME text /\
   UNIT_TYPE one uv ==>
   cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
     TextIO_openStdIn_v [uv]
     (STDIO fs)
     (POSTv is. STDIO fs STAR TextIOProof_INSTREAM_STR 0 is text fs)`,
  (* rw[stdin_content_def,AllCaseEqs()] *)
  RW(ARITH_LIN_ss :: TextIOProof_stdin_content_def :: all_case_eqs()) THEN
  (* reverse(Cases_on`STD_streams fs`) >- (fs[STDIO_def] \\ xpull ) *)
  QCASES_ON "STD_streams fs" THENL [ALL_TAC; RFS[ARITH_LIN_ss; STDIO_def] THEN xpull] THEN
  (* reverse(Cases_on`?ll. wfFS (fs with numchars := ll)`) >- (fs[STDIO_def,IOFS_def] \\ xpull) *)
  QCASES_ON "?ll. wfFS (IO_fs_numchars_fupd (combin_K ll) fs)" THENL
   [ALL_TAC; RFS[ARITH_LIN_ss; NOT_ss; STDIO_def; IOFS_def] THEN xpull] THEN
  (* `?cnt. get_file_content fs 0 = SOME (cnt,0)` by (...) *)
  QBY "?cnt. fsFFI_get_file_content fs 0 = SOME (cnt,0)"
   ((* simp[get_file_content_def, PULL_EXISTS] \\ fs[STD_streams_def] *)
    SIMP[ARITH_LIN_ss; fsFFI_get_file_content_def; PULL_EXISTS] THEN
    RFS[ARITH_LIN_ss; STD_streams_def] THEN
    (* last_x_assum(qspecl_then[`0`,`ReadMode`,`inp`]mp_tac) \\ simp[] \\ strip_tac *)
    LAST_X_ASSUM (QSPECL_THEN ["0"; "ReadMode"; "inp"] MP_TAC) THEN SIMP[ARITH_LIN_ss] THEN
    STRIP_TAC THEN
    (* fs[wfFS_def] \\ imp_res_tac ALOOKUP_MEM \\ first_x_assum(qspec_then`0`mp_tac) *)
    RFS[ARITH_LIN_ss; wfFS_def] THEN IMP_RES_TAC ALOOKUP_MEM THEN
    FIRST_X_ASSUM (QSPEC_THEN "0" MP_TAC) THEN
    (* simp[MEM_MAP, PULL_EXISTS, EXISTS_PROD] \\ disch_then drule \\ strip_tac *)
    SIMP[ARITH_LIN_ss; MEM_MAP; PULL_EXISTS; EXISTS_PROD; IN_SET_OF_LIST] THEN
    DISCH_THEN DRULE THEN STRIP_TAC THEN
    (* qmatch_goalsub_abbrev_tac`ALOOKUP aa bb = SOME _` \\ Cases_on`ALOOKUP aa bb` \\ *)
    (* fs[Abbr`aa`,Abbr`bb`] \\ imp_res_tac ALOOKUP_FAILS \\ fs[]                      *)
    BAS6SAUX_MATCH_GOALSUB_ABBREV_TAC "ALOOKUP aa bb = SOME _" THEN
    QCASES_ON "ALOOKUP aa bb" THEN BAS6SAUX_UNABBREV_TAC ["aa"; "bb"] THEN RFS[ARITH_LIN_ss] THEN
    IMP_RES_TAC (BAS6TAUX_EQ_RES_CANON ALOOKUP_FAILS) THEN RFS[ARITH_LIN_ss]) THEN
  (* rw [INSTREAM_STR_def,SEP_CLAUSES] \\ match_mp_tac (MP_CANON app_wgframe) *)
  RW[ARITH_LIN_ss; TextIOProof_INSTREAM_STR_def; SEP_CLAUSES] THEN
  MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] app_wgframe) THEN
  (* mp_tac (GEN_ALL openStdIn_STDIO_spec) \\ disch_then drule \\                  *)
  (* disch_then (qspecl_then [`p`,`fs`] assume_tac)                                *)
  MP_TAC (CFT3AUX_GEN_ALL openStdIn_STDIO_spec) THEN DISCH_THEN DRULE THEN
  DISCH_THEN (QSPECL_THEN ["p"; "fs"] ASSUME_TAC) THEN
  (* asm_exists_tac \\ xsimpl \\ gvs [get_file_content_def,AllCaseEqs(),get_mode_def] *)
  (* (HOL4's xsimpl removes the existentials read active left with srw_ss's      *)
  (* LIST_EQ_ss and arithmetic, 0 = LENGTH x + LENGTH x' and cnt = x ++ cnt, and  *)
  (* its next hsimpl round cancels the stream; here the kit's simpset lacks them  *)
  (* (HOL4's LIST_EQ_ss): the gvs has them (BAS6TAUX_APPEND_EQ_SELF,              *)
  (* BAS6TAUX_ZERO_EQ_ADD, LENGTH_EQ_NIL), then xsimpl again)                     *)
  cfTacticsLib_asm_exists_tac THEN xsimpl THEN
  GVS(ARITH_LIN_ss :: BAS6TAUX_APPEND_EQ_SELF :: BAS6TAUX_ZERO_EQ_ADD :: LENGTH_EQ_NIL ::
      fsFFI_get_file_content_def :: get_mode_def :: all_case_eqs()) THEN
  xsimpl);;
let _ = cf_save_spec "TextIOProof" "openStdIn_spec_str" openStdIn_spec_str;;

(* openIn_spec_str (HOL4 lines 6022-6047) *)
(* HOL4's script step by step; HOL4's CaseEq "option" is                      *)
(* case_eq "option", MP_CANON REWRITE_RULE[IMP_IMP]                           *)
let openIn_spec_str = prove
 (`FILENAME s sv /\
   CARD (set_of_list (MAP FST (IO_fs_infds fs))) < MIN (IO_fs_maxFD fs) (256 EXP 8) /\
   file_content fs s = SOME text ==>
   cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
     TextIO_openIn_v [sv]
     (STDIO fs)
     (POSTv is.
        STDIO (fsFFI_openFileFS s fs ReadMode 0) STAR
        TextIOProof_INSTREAM_STR (fsFFI_nextFD fs) is text (fsFFI_openFileFS s fs ReadMode 0))`,
  (* rw [INSTREAM_STR_def,SEP_CLAUSES] \\ match_mp_tac (MP_CANON app_wgframe) \\        *)
  (* mp_tac (GEN_ALL openIn_STDIO_spec) \\ rpt (disch_then drule) \\ fs [] \\            *)
  (* rpt (disch_then drule)                                                             *)
  RW[ARITH_LIN_ss; TextIOProof_INSTREAM_STR_def; SEP_CLAUSES] THEN
  MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] app_wgframe) THEN
  MP_TAC (CFT3AUX_GEN_ALL openIn_STDIO_spec) THEN REPEAT (DISCH_THEN DRULE) THEN RFS[ARITH_LIN_ss] THEN
  REPEAT (DISCH_THEN DRULE) THEN
  (* `inFS_fname fs s` by fs [inFS_fname_def,file_content_def,CaseEq"option"] *)
  QBY "inFS_fname fs s" (RFS[ARITH_LIN_ss; inFS_fname_def; file_content_def; case_eq "option"]) THEN
  (* disch_then (qspec_then `p` mp_tac) \\ strip_tac \\ asm_exists_tac \\           *)
  (* asm_rewrite_tac [] \\ xsimpl \\ fs [] \\ rw []                                  *)
  DISCH_THEN (QSPEC_THEN "p" MP_TAC) THEN STRIP_TAC THEN cfTacticsLib_asm_exists_tac THEN
  ASM_REWRITE_TAC[] THEN xsimpl THEN RFS[ARITH_LIN_ss] THEN RW[ARITH_LIN_ss] THEN
  (* qexists_tac `[]` \\ qexists_tac `[]` \\ qexists_tac `THE (file_content fs s)` \\ xsimpl *)
  QEXISTS_TAC "[]" THEN QEXISTS_TAC "[]" THEN QEXISTS_TAC "THE (file_content fs s)" THEN xsimpl THEN
  (* imp_res_tac nextFD_ltX \\                                                            *)
  (* fs [inFS_fname_def,file_content_def,CaseEq"option",openFileFS_def,openFile_def] \\   *)
  (* fs [get_file_content_def,get_mode_def]                                               *)
  IMP_RES_TAC nextFD_ltX THEN
  RFS[ARITH_LIN_ss; inFS_fname_def; file_content_def; case_eq "option"; fsFFI_openFileFS_def;
      fsFFI_openFile_def] THEN
  RFS[ARITH_LIN_ss; fsFFI_get_file_content_def; get_mode_def]);;
let _ = cf_save_spec "TextIOProof" "openIn_spec_str" openIn_spec_str;;

(* closeIn_spec_str (HOL4 lines 6049-6066) *)
(* HOL4's script step by step; HOL4's GEN_ALL (Term.compare                *)
(* order) is cfLetAutoLib's CFT3AUX_GEN_ALL                                    *)
let closeIn_spec_str = prove
 (`fd >= 3 /\ fd <= IO_fs_maxFD fs ==>
   cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
     TextIO_closeIn_v [is]
     (STDIO fs STAR TextIOProof_INSTREAM_STR fd is text fs)
     (POSTve
        (\u. set_sep_cond (UNIT_TYPE one u /\ validFileFD fd (IO_fs_infds fs)) STAR
             STDIO (IO_fs_infds_fupd (ADELKEY fd) fs))
        (\e. set_sep_cond (InvalidFD_exn e /\ ~validFileFD fd (IO_fs_infds fs)) STAR
             STDIO fs))`,
  (* rw [INSTREAM_STR_def,SEP_CLAUSES] \\ xpull \\ match_mp_tac (MP_CANON app_wgframe) *)
  RW[ARITH_LIN_ss; TextIOProof_INSTREAM_STR_def; SEP_CLAUSES] THEN xpull THEN
  MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] app_wgframe) THEN
  (* mp_tac (GEN_ALL closeIn_STDIO_spec) \\ disch_then drule \\ disch_then drule \\  *)
  (* disch_then (qspecl_then [`p`,`is`,`MAP (n2w o ORD) active`] mp_tac)            *)
  MP_TAC (CFT3AUX_GEN_ALL closeIn_STDIO_spec) THEN DISCH_THEN DRULE THEN DISCH_THEN DRULE THEN
  DISCH_THEN (QSPECL_THEN ["p"; "is"; "MAP (word o ORD) active"] MP_TAC) THEN
  (* strip_tac \\ asm_exists_tac \\ asm_rewrite_tac [] \\ pop_assum kall_tac \\ xsimpl *)
  STRIP_TAC THEN cfTacticsLib_asm_exists_tac THEN ASM_REWRITE_TAC[] THEN POP_ASSUM (K ALL_TAC) THEN
  xsimpl);;
let _ = cf_save_spec "TextIOProof" "closeIn_spec_str" closeIn_spec_str;;

let toString_STRING = prove
 (`chr_to_str h = implode (CONS h [])`,
  (* HOL4: EVAL_TAC *)
  REWRITE_TAC[chr_to_str_def]);;

let TOKENS_EQ_SING = prove
 (`ALL ((~) o f) xs /\ ~(xs = []) ==> TOKENS f xs = [xs]`,
  (* HOL4: SPLITP_EVERY (rich_list, not ported): SPLITP_NIL_SND_EVERY *)
  STRIP_TAC THEN
  QBY "SPLITP f xs = (xs,[])" (ASM_REWRITE_TAC[SPLITP_NIL_SND_EVERY]) THEN
  QCASES_ON "xs" THEN FS[TOKENS_def] THEN
  FS[pair_CASE; NULL; TOKENS_def]);;

let TOKENS_CONS = prove
 (`f x ==> TOKENS f (CONS x xs) = TOKENS f xs`,
  FS[TOKENS_def; SPLITP_DEF; pair_CASE; NULL; TL]);;

(* openStdIn_spec_lines (HOL4 lines 6089-6103) *)
(* HOL4's script step by step *)
let openStdIn_spec_lines = prove
 (`TextIOProof_stdin_content fs = SOME text /\
   UNIT_TYPE one uv ==>
   cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
     TextIO_openStdIn_v [uv]
     (STDIO fs)
     (POSTv is. STDIO fs STAR
                TextIOProof_INSTREAM_LINES c0 0 is (lines_of_gen c0 (implode text)) fs)`,
  (* rw [INSTREAM_LINES_def,SEP_CLAUSES] \\ xapp_spec openStdIn_spec_str \\ *)
  (* qexists_tac `emp` \\ first_x_assum $ irule_at (Pos hd)                 *)
  RW[ARITH_LIN_ss; TextIOProof_INSTREAM_LINES_def; SEP_CLAUSES] THEN xapp_spec openStdIn_spec_str THEN
  QEXISTS_TAC "set_sep_emp" THEN FIRST_X_ASSUM (IRULE_AT (Pos hd)) THEN
  (* xsimpl \\ rw [] \\ qexists_tac `text` \\ fs [] \\ xsimpl *)
  xsimpl THEN RW[ARITH_LIN_ss] THEN QEXISTS_TAC "text" THEN RFS[ARITH_LIN_ss] THEN xsimpl);;
let _ = cf_save_spec "TextIOProof" "openStdIn_spec_lines" openStdIn_spec_lines;;

(* TODO: copied from fsFFIProps (HOL4 comment).  HOL4: Overload           *)
(* all_lines_inode_gen = (\c0 fs ino. lines_of_gen c0 (implode (THE       *)
(* (ALOOKUP fs.inode_tbl ino)))), written out (beta-reduced)               *)
let all_lines_file_gen_def = cake_def
  `all_lines_file_gen c0 fs fname =
     lines_of_gen c0
       (implode (THE (ALOOKUP (IO_fs_inode_tbl fs)
                        (File (THE (ALOOKUP (IO_fs_files fs) fname))))))`;;

(* end TODO: copied from fsFFIProps (HOL4 comment) *)

let all_lines_file_gen_all_lines_file = prove
 (`all_lines_file_gen (CHR 10) fs f = all_lines_file fs f`,
  RW[all_lines_file_def; all_lines_file_gen_def; fsFFIProps_lines_of_def; lines_of_gen_def;
     splitlines_at_def; splitlines_def; chr_to_str_def]);;
let _ = cake_add_simps [all_lines_file_gen_all_lines_file];;

(* TODO Move to fsFFIProps? (HOL4 comment) *)
let all_lines_file_gen_lines_of_gen = prove
 (`file_content fs fname = SOME s ==>
   all_lines_file_gen c0 fs fname = lines_of_gen c0 (implode s)`,
  SIMP(file_content_def :: all_case_eqs()) THEN
  REPEAT STRIP_TAC THEN
  SIMP[all_lines_file_gen_def; lines_of_gen_def]);;

(* openIn_spec_lines (HOL4 lines 6134-6161) *)
(* HOL4's script step by step; HOL4's metis_tac [] uses the                  *)
(* assumptions (ASM_MESON_TAC), GEN_ALL is CFT3AUX_GEN_ALL                    *)
let openIn_spec_lines = prove
 (`FILENAME s sv /\
   CARD (set_of_list (MAP FST (IO_fs_infds fs))) < MIN (IO_fs_maxFD fs) (256 EXP 8) /\
   inFS_fname fs s ==>
   cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
     TextIO_openIn_v [sv]
     (STDIO fs)
     (POSTv is.
        STDIO (fsFFI_openFileFS s fs ReadMode 0) STAR
        TextIOProof_INSTREAM_LINES c0 (fsFFI_nextFD fs) is (all_lines_file_gen c0 fs s)
          (fsFFI_openFileFS s fs ReadMode 0))`,
  (* reverse (Cases_on `consistentFS fs`) THEN1 (fs [STDIO_def,IOFS_def,wfFS_def] \\ *)
  (* rw [] \\ xpull \\ fs [consistentFS_def] \\ metis_tac [])                        *)
  QCASES_ON "consistentFS fs" THENL
   [ALL_TAC;
    RFS[ARITH_LIN_ss; STDIO_def; IOFS_def; wfFS_def] THEN RW[ARITH_LIN_ss] THEN xpull THEN
    RFS[ARITH_LIN_ss; consistentFS_def] THEN ASM_MESON_TAC[]] THEN
  (* rw [INSTREAM_LINES_def,SEP_CLAUSES] \\ match_mp_tac (MP_CANON app_wgframe) \\     *)
  (* mp_tac (GEN_ALL openIn_spec_str) \\ rpt (disch_then drule) \\ fs [] \\             *)
  (* rpt (disch_then drule) \\ fs [all_lines_file_gen_def,file_content_def]            *)
  RW[ARITH_LIN_ss; TextIOProof_INSTREAM_LINES_def; SEP_CLAUSES] THEN
  MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] app_wgframe) THEN
  MP_TAC (CFT3AUX_GEN_ALL openIn_spec_str) THEN REPEAT (DISCH_THEN DRULE) THEN RFS[ARITH_LIN_ss] THEN
  REPEAT (DISCH_THEN DRULE) THEN RFS[ARITH_LIN_ss; all_lines_file_gen_def; file_content_def] THEN
  (* drule fsFFIPropsTheory.inFS_fname_ALOOKUP_EXISTS \\ disch_then drule \\ strip_tac \\ *)
  (* fs [] \\ rename [`_ = SOME content`]                                                *)
  DRULE inFS_fname_ALOOKUP_EXISTS THEN DISCH_THEN DRULE THEN STRIP_TAC THEN RFS[ARITH_LIN_ss] THEN
  RENAME_TAC ["_ = SOME content"] THEN
  (* disch_then (qspec_then `p` mp_tac) \\ strip_tac \\ asm_exists_tac \\           *)
  (* asm_rewrite_tac [] \\ xsimpl \\ fs [] \\ rw [] \\ qexists_tac `content` \\      *)
  (* xsimpl \\ fs []                                                                 *)
  DISCH_THEN (QSPEC_THEN "p" MP_TAC) THEN STRIP_TAC THEN cfTacticsLib_asm_exists_tac THEN
  ASM_REWRITE_TAC[] THEN xsimpl THEN RFS[ARITH_LIN_ss] THEN RW[ARITH_LIN_ss] THEN
  QEXISTS_TAC "content" THEN xsimpl THEN RFS[ARITH_LIN_ss]);;
let _ = cf_save_spec "TextIOProof" "openIn_spec_lines" openIn_spec_lines;;

(* closeIn_spec_lines (HOL4 lines 6163-6180) *)
(* HOL4's script step by step; HOL4's GEN_ALL is                            *)
(* CFT3AUX_GEN_ALL                                                           *)
let closeIn_spec_lines = prove
 (`fd >= 3 /\ fd <= IO_fs_maxFD fs ==>
   cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
     TextIO_closeIn_v [is]
     (STDIO fs STAR TextIOProof_INSTREAM_LINES c0 fd is lines fs)
     (POSTve
        (\u. set_sep_cond (UNIT_TYPE one u /\ validFileFD fd (IO_fs_infds fs)) STAR
             STDIO (IO_fs_infds_fupd (ADELKEY fd) fs))
        (\e. set_sep_cond (InvalidFD_exn e /\ ~validFileFD fd (IO_fs_infds fs)) STAR
             STDIO fs))`,
  (* rw [INSTREAM_LINES_def,SEP_CLAUSES] \\ xpull \\ match_mp_tac (MP_CANON app_wgframe) *)
  RW[ARITH_LIN_ss; TextIOProof_INSTREAM_LINES_def; SEP_CLAUSES] THEN xpull THEN
  MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] app_wgframe) THEN
  (* mp_tac (GEN_ALL closeIn_spec_str) \\ disch_then drule \\ disch_then drule \\   *)
  (* disch_then (qspecl_then [`rest`,`p`,`is`] mp_tac)                               *)
  MP_TAC (CFT3AUX_GEN_ALL closeIn_spec_str) THEN DISCH_THEN DRULE THEN DISCH_THEN DRULE THEN
  DISCH_THEN (QSPECL_THEN ["rest"; "p"; "is"] MP_TAC) THEN
  (* strip_tac \\ asm_exists_tac \\ asm_rewrite_tac [] \\ pop_assum kall_tac \\ xsimpl *)
  STRIP_TAC THEN cfTacticsLib_asm_exists_tac THEN ASM_REWRITE_TAC[] THEN POP_ASSUM (K ALL_TAC) THEN
  xsimpl);;
let _ = cf_save_spec "TextIOProof" "closeIn_spec_lines" closeIn_spec_lines;;

(* HOL4 [local] *)
let split_exists = prove
 (`!input:char list. ?to_read text.
     input = APPEND to_read text /\
     ((~(text = []) ==> HD text = c0) /\ ALL (\c. ~(c = c0)) to_read)`,
  LIST_INDUCT_TAC THEN FS[] THEN
  QCASES_ON "h = c0" THENL
   [MAP_EVERY QEXISTS_TAC ["[]:char list"; "CONS h (APPEND to_read text)"] THEN
    SIMP[APPEND; ALL; HD; NOT_CONS_NIL];
    MAP_EVERY QEXISTS_TAC ["CONS h to_read"; "text"] THEN SIMP[APPEND; ALL]]);;

(* HOL4 [local] *)
let fastForwardFD_eq_forwardFD = prove
 (`!fs fd c off x.
     fsFFI_get_file_content fs fd = SOME (c,off) /\ LENGTH c = off + x ==>
     forwardFD fs fd x = fastForwardFD fs fd`,
  (* HOL4: unfolding with get_file_content_def and PairCases_on; here     *)
  (* BAS6PAUX_fastForwardFD_cases and AFUPDKEY_eq                          *)
  REPEAT GEN_TAC THEN REWRITE_TAC[fsFFI_get_file_content_def] THEN
  QCASES_ON "ALOOKUP (IO_fs_infds fs) fd" THEN REWRITE_TAC[OPTION_BIND_DEF; option_DISTINCT] THEN
  RENAME1 "ALOOKUP (IO_fs_infds fs) fd = SOME v" THEN PAIR_CASES_ON `v:inode#mode#num` THEN
  ASM_REWRITE_TAC[] THEN CAKE_REWRITE_TAC[] THEN
  QCASES_ON "ALOOKUP (IO_fs_inode_tbl fs) v0" THEN
  ASM_REWRITE_TAC[OPTION_BIND_DEF; option_DISTINCT; SOME_11; PAIR_EQ] THEN
  STRIP_TAC THEN RVEQ_TAC THEN
  MP_TAC(ISPECL [`fs:IO_fs`; `fd:num`; `v0:inode`; `v1:mode`; `off:num`; `c:char list`]
           BAS6PAUX_fastForwardFD_cases) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o last o CONJUNCTS) THEN
  REWRITE_TAC[forwardFD_def; IO_fs_component_equality] THEN SIMP[] THEN
  MATCH_MP_TAC AFUPDKEY_eq THEN SIMP[FORALL_PAIR_THM; PAIR_MAP_THM; I_THM; PAIR_EQ] THEN
  REWRITE_TAC[MAX] THEN ASM_ARITH_TAC);;

(* HOL4 [local] *)
let fastForwardFD_same_infds = prove
 (`!fs n. MAP FST (IO_fs_infds (fastForwardFD fs n)) = MAP FST (IO_fs_infds fs)`,
  RW[fastForwardFD_def] THEN
  BAS4AUX_FF_CASES_TAC "fs" "n" THEN
  SIMP[MAP_FST_AFUPDKEY]);;

(* INSTREAM_STR_fastForwardFD (HOL4 lines 6220-6241); a heap entailment proved with xsimpl *)
(* HOL4's script step by step.  Local workarounds: the rw after               *)
(* xsimpl has the flipped pair_map_eq (BAS6TAUX_pair_map_eq_flip; HOL4's     *)
(* simplifier flips it itself); HOL4's gs [get_mode_def, ..] of the second   *)
(* conjunct is GVS (the kit's RFS keeps the equation z = x of the two        *)
(* lookups that HOL4's gs does not produce); qmatch_assum_rename_tac and     *)
(* rename are RENAME_TAC, PairCases_on is PAIR_CASES_ON                      *)
let INSTREAM_STR_fastForwardFD = prove
 (`STDIO (forwardFD fs fd x) STAR TextIOProof_INSTREAM_STR fd is [] (forwardFD fs fd x) ==>>
   STDIO (fastForwardFD fs fd) STAR TextIOProof_INSTREAM_STR fd is [] (fastForwardFD fs fd)
   STAR cf_GC`,
  (* rw [INSTREAM_STR_def] \\ xsimpl \\ rw[] \\ gs[] \\ rveq *)
  RW[ARITH_LIN_ss; TextIOProof_INSTREAM_STR_def] THEN
  xsimpl THEN RW[ARITH_LIN_ss; BAS6TAUX_pair_map_eq_flip] THEN RFS[ARITH_LIN_ss] THEN RVEQ_TAC THEN
  (* qmatch_assum_rename_tac `get_file_content _ _ = SOME (c,off)` \\ gs[] \\ rveq \\ *)
  (* simp [GSYM PULL_EXISTS]                                                         *)
  RENAME_TAC ["fsFFI_get_file_content _ _ = SOME (c,off)"] THEN
  RFS[ARITH_LIN_ss] THEN RVEQ_TAC THEN SIMP[ARITH_LIN_ss; GSYM PULL_EXISTS] THEN
  (* conj_tac >- (qexists_tac `c` \\ gs[get_file_content_def,fastForwardFD_def] \\      *)
  (* rename [`ALOOKUP fs.infds fd = SOME zz`] \\ PairCases_on `zz` \\                   *)
  (* qmatch_assum_rename_tac `ALOOKUP _ _ = SOME (ino,mode,off')` \\ gs[] \\             *)
  (* simp[miscTheory.the_def,AFUPDKEY_ALOOKUP,MAX_DEF])                                 *)
  CONJ_TAC THENL
   [QEXISTS_TAC "c" THEN RFS[ARITH_LIN_ss; fsFFI_get_file_content_def; fastForwardFD_def] THEN
    RENAME_TAC ["ALOOKUP (IO_fs_infds fs) fd = SOME zz"] THEN PAIR_CASES_ON `zz:inode#mode#num` THEN
    RENAME_TAC ["ALOOKUP _ _ = SOME (ino,mode,off')"] THEN
    RFS[ARITH_LIN_ss] THEN SIMP[ARITH_LIN_ss; misc_the_def; AFUPDKEY_ALOOKUP; MAX_DEF];
    ALL_TAC] THEN
  (* conj_tac >- (gs[get_mode_def,fastForwardFD_def,get_file_content_def] \\           *)
  (* rename [`ALOOKUP fs.infds fd = SOME zz`] \\ PairCases_on `zz` \\                   *)
  (* qmatch_assum_rename_tac `ALOOKUP _ _ = SOME (ino,mode,off')` \\ gs[] \\             *)
  (* simp[miscTheory.the_def,AFUPDKEY_ALOOKUP])                                         *)
  CONJ_TAC THENL
   [GVS[ARITH_LIN_ss; get_mode_def; fastForwardFD_def; fsFFI_get_file_content_def] THEN
    RENAME_TAC ["ALOOKUP (IO_fs_infds fs) fd = SOME zz"] THEN PAIR_CASES_ON `zz:inode#mode#num` THEN
    RENAME_TAC ["ALOOKUP _ _ = SOME (ino,mode,off')"] THEN RFS[ARITH_LIN_ss] THEN
    SIMP[ARITH_LIN_ss; misc_the_def; AFUPDKEY_ALOOKUP];
    ALL_TAC] THEN
  (* xsimpl \\ simp[fastForwardFD_eq_forwardFD] \\ xsimpl *)
  xsimpl THEN SIMP[ARITH_LIN_ss; fastForwardFD_eq_forwardFD] THEN xsimpl);;

(* INSTREAM_LINES_fastForwardFD (HOL4 lines 6243-6250); a heap entailment proved with xsimpl *)
(* HOL4's script step by step *)
let INSTREAM_LINES_fastForwardFD = prove
 (`STDIO (forwardFD fs fd x) STAR TextIOProof_INSTREAM_LINES c0 fd is [] (forwardFD fs fd x)
   ==>>
   STDIO (fastForwardFD fs fd) STAR TextIOProof_INSTREAM_LINES c0 fd is [] (fastForwardFD fs fd)
   STAR cf_GC`,
  (* simp [INSTREAM_LINES_def] \\ xsimpl \\ simp [INSTREAM_STR_fastForwardFD] *)
  SIMP[ARITH_LIN_ss; TextIOProof_INSTREAM_LINES_def] THEN xsimpl THEN
  SIMP[ARITH_LIN_ss; INSTREAM_STR_fastForwardFD]);;

(* HOL4: Termination WF_REL_TAC measure (\(c,wl,i,j). LENGTH wl + 1 - i) *)
let find_surplus_fun_def = cake_def_wf
  `MEASURE (\p:char#byte list#num#num. (LENGTH (FST (SND p)) + 1) - FST (SND (SND p)))`
  (REWRITE_TAC[measure_THM] THEN ARITH_TAC)
  `find_surplus_fun c (wl:byte list) (i:num) (j:num) =
     if i = j \/ LENGTH wl < i \/ LENGTH wl < j then NONE else
     if ORD c = val (EL i wl) then SOME i else
       find_surplus_fun c wl (i + 1) j`;;

let find_surplus_fun_ind = cake_ind "find_surplus_fun";;

(* find_surplus (HOL4 lines 6262-6303) *)
(* HOL4's script step by step.  Local workarounds: HOL4's                     *)
(* gvs [PULL_FORALL] removes the induction's m = LENGTH wl' - i' behind the  *)
(* antecedent m < LENGTH wl - i (UNWIND_FORALL_CONV through the implication  *)
(* chain; the kit's one-point rule needs the antecedents conjoined: IMP_IMP) *)
(* and its arithmetic normal form of the hypothesis differs from the kit's   *)
(* (HOL4 LENGTH wl' < i' + LENGTH wl - i, here i + LENGTH wl' - i' <         *)
(* LENGTH wl): the fact for the drule below is stated in the kit's form;     *)
(* HOL4's case analysis of the word and the character (word8_to_char ..) is  *)
(* VAL_BOUND with ORD_CHR_RWT and CHR_ORD; IF_CASES_TAC is COND_CASES_TAC,   *)
(* impl_tac ANTS_TAC, qid_spec_tac SPEC_TAC, completeInduct_on               *)
(* BAS6SAUX_COMPLETE_INDUCT_ON                                               *)
let find_surplus = prove
 (`ml_CHAR c cv /\ ml_NUM i iv /\ ml_NUM j jv /\ i <= j /\ j <= LENGTH wl /\ av = Loc T a ==>
   cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
     TextIO_find_surplus_v [cv; av; iv; jv]
     (a ~~>> W8array wl)
     (POSTv retv.
        a ~~>> W8array wl STAR
        set_sep_cond (OPTION_TYPE ml_NUM (find_surplus_fun c wl i j) retv))`,
  (* qid_spec_tac `iv` \\ qid_spec_tac `i` \\ completeInduct_on `LENGTH wl - i` \\ *)
  (* rw [] \\ gvs [PULL_FORALL]                                                    *)
  SPEC_TAC(`iv:v`,`iv:v`) THEN SPEC_TAC(`i:num`,`i:num`) THEN
  BAS6SAUX_COMPLETE_INDUCT_ON "LENGTH wl - i" THEN
  RW[ARITH_LIN_ss] THEN GVS[ARITH_LIN_ss; PULL_FORALL; IMP_IMP] THEN
  (* xcf_with_def TextIO_find_surplus_v_def \\ xlet_auto >- xsimpl \\            *)
  (* simp [Once find_surplus_fun_def]                                             *)
  xcf_with_def (ml_prog_fetch "TextIO_find_surplus_v_def") THEN
  (xlet_auto THENL [xsimpl; ALL_TAC]) THEN SIMP[ARITH_LIN_ss; ONCE find_surplus_fun_def] THEN
  (* IF_CASES_TAC \\ gvs [] \\ xif \\ first_x_assum $ irule_at $ Pos hd \\ simp [] *)
  (* >- (xcon \\ gvs [std_preludeTheory.OPTION_TYPE_def] \\ xsimpl)                 *)
  (COND_CASES_TAC THEN GVS[ARITH_LIN_ss] THEN xif THEN FIRST_X_ASSUM (IRULE_AT (Pos hd)) THEN
   SIMP[ARITH_LIN_ss]) THENL
   [xcon THEN GVS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"] THEN xsimpl; ALL_TAC] THEN
  (* `i < LENGTH wl` by gvs [] \\                                                  *)
  (* xlet `POSTv retv. a ~~>> W8array wl STAR cond (WORD (EL i wl) retv)`           *)
  (* >- (xapp \\ simp [W8ARRAY_def] \\ xsimpl \\ metis_tac [])                       *)
  QBY "i < LENGTH (wl:byte list)" (GVS[ARITH_LIN_ss]) THEN
  xlet "POSTv retv. a ~~>> W8array wl STAR set_sep_cond (ml_WORD (EL i wl) retv)" THENL
   [xapp THEN SIMP[ARITH_LIN_ss; cf_W8ARRAY_def] THEN xsimpl THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  (* xlet_auto >- xsimpl \\ xlet_auto >- xsimpl *)
  REPLICATE_TAC 2 (xlet_auto THENL [xsimpl; ALL_TAC]) THEN
  (* `word8_to_char (EL i wl) = c <=> ORD c = w2n (EL i wl)` by (gvs [] \\           *)
  (* Cases_on `EL i wl` \\ gvs [] \\ Cases_on `c` \\ gvs []) \\ gvs []               *)
  QBY "CHR (val (EL i wl)) = c <=> ORD c = val (EL i (wl:byte list))"
   (MP_TAC (ISPEC `EL i (wl:byte list)` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
    CONV_TAC NUM_REDUCE_CONV THEN MESON_TAC[ORD_CHR_RWT; CHR_ORD]) THEN
  GVS[ARITH_LIN_ss] THEN
  (* IF_CASES_TAC \\ gvs [] \\ xif \\ first_x_assum $ irule_at $ Pos hd \\ simp [] *)
  (* >- (xcon \\ gvs [std_preludeTheory.OPTION_TYPE_def] \\ xsimpl)                 *)
  (COND_CASES_TAC THEN GVS[ARITH_LIN_ss] THEN xif THEN FIRST_X_ASSUM (IRULE_AT (Pos hd)) THEN
   SIMP[ARITH_LIN_ss]) THENL
   [xcon THEN GVS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"] THEN xsimpl; ALL_TAC] THEN
  (* xlet_auto >- xsimpl \\ `LENGTH wl < (i+1) + LENGTH wl - i` by gvs[] \\          *)
  (* last_x_assum drule \\ disch_then drule \\ impl_tac >- gvs [] \\ strip_tac \\ xapp *)
  (xlet_auto THENL [xsimpl; ALL_TAC]) THEN
  QBY "i + LENGTH wl - (i + 1) < LENGTH (wl:byte list)" (GVS[ARITH_LIN_ss]) THEN
  (* (HOL4's drule leaves the remaining antecedents conjoined for impl_tac;   *)
  (* the kit's DRULE curries them: IMP_IMP first)                            *)
  LAST_X_ASSUM DRULE THEN DISCH_THEN DRULE THEN REWRITE_TAC[IMP_IMP] THEN
  ANTS_TAC THENL [GVS[ARITH_LIN_ss]; ALL_TAC] THEN STRIP_TAC THEN xapp);;
let _ = cf_save_spec "TextIOProof" "find_surplus" find_surplus;;

(* HOL4 [local] *)
let to_W8ARRAY = prove
 (`loc ~~>> W8array bcontent = cf_W8ARRAY (Loc T loc) bcontent`,
  GVS[cf_W8ARRAY_def; cond_STAR; FUN_EQ_THM; SEP_EXISTS_THM]);;

(* HOL4 [local] *)
let ind_surplus_fun_eq_NONE = prove
 (`!c bcontent r w.
     w <= LENGTH bcontent /\ r <= w /\
     (!i. r <= i /\ i < w ==> ~(val (EL i bcontent) = ORD c)) ==>
     find_surplus_fun c bcontent r w = NONE`,
  MATCH_MP_TAC find_surplus_fun_ind THEN RW[] THEN
  ONCE_REWRITE_TAC[find_surplus_fun_def] THEN
  RW[ARITH_ss] THEN FS[ARITH_ss] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN RW[ARITH_ss] THEN ASM_MESON_TAC[LE_REFL; LTE_TRANS]);;

(* HOL4 [local] *)
let ind_surplus_fun_eq_SOME = prove
 (`!c bcontent r w.
     w <= LENGTH bcontent /\ r <= j /\ j < LENGTH bcontent /\
     val (EL j bcontent) = ORD c /\ r < w /\ j < w /\
     (!i. r <= i /\ i < j ==> ~(val (EL i bcontent) = ORD c)) ==>
     find_surplus_fun c bcontent r w = SOME j`,
  (* HOL4: Cases_on r = j \\ gvs []; the induction theorem names r as i  *)
  MATCH_MP_TAC find_surplus_fun_ind THEN RW[] THEN
  ONCE_REWRITE_TAC[find_surplus_fun_def] THEN
  QCASES_ON "i = j" THENL [GVS[ARITH_ss]; ALL_TAC] THEN
  QBY "~(ORD c = val (EL i wl))" (ASM_MESON_TAC[LE_REFL; LE_LT]) THEN
  RW[ARITH_ss] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN RW[ARITH_ss] THEN
  ASM_MESON_TAC[ARITH_RULE `i + 1 <= i' ==> i <= i'`]);;

(* inputUntil_1_not_found (HOL4 lines 6333-6371) *)
(* HOL4's script step by step; HOL4's irule is cf_irule (one                *)
(* goal: the kit's IRULE splits the conjunction), EVERY_EL is EVERY_EL,     *)
(* std_preludeTheory's OPTION_TYPE_def and SUM_TYPE_def the translator's    *)
(* saved theorems (tr_fetch); irule_at Any is IRULE_AT Any                   *)
let inputUntil_1_not_found = prove
 (`ml_CHAR c cv /\ ALL (\w. ~(val w = ORD c)) bactive ==>
   cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
     TextIO_inputUntil_1_v [is; cv]
     (TextIOProof_INSTREAM_BUFFERED_FD bactive fd is)
     (POSTv retv.
        TextIOProof_INSTREAM_BUFFERED_FD [] fd is STAR
        set_sep_cond (SUM_TYPE STRING_TYPE STRING_TYPE
                        (INL (implode (MAP (CHR o val) bactive))) retv))`,
  (* rw [] \\ gvs [PULL_FORALL] \\ xcf_with_def TextIO_inputUntil_1_v_def \\          *)
  (* simp[INSTREAM_BUFFERED_FD_def] \\ xpull \\ xmatch \\ simp [REF_NUM_def] \\ xpull *)
  RW[ARITH_LIN_ss] THEN GVS[ARITH_LIN_ss; PULL_FORALL] THEN
  xcf_with_def (ml_prog_fetch "TextIO_inputUntil_1_v_def") THEN
  SIMP[ARITH_LIN_ss; TextIOProof_INSTREAM_BUFFERED_FD_def] THEN xpull THEN xmatch THEN
  SIMP[ARITH_LIN_ss; REF_NUM_def] THEN xpull THEN
  (* xlet_auto >- xsimpl \\ xlet_auto >- xsimpl \\ gvs [W8ARRAY_def] \\ xpull \\      *)
  (* xlet_auto \\ gvs [] >- (xsimpl \\ gvs [instream_buffered_inv_def])               *)
  REPLICATE_TAC 2 (xlet_auto THENL [xsimpl; ALL_TAC]) THEN
  GVS[ARITH_LIN_ss; cf_W8ARRAY_def] THEN xpull THEN
  (xlet_auto THEN GVS[ARITH_LIN_ss]) THENL
   [xsimpl THEN GVS[ARITH_LIN_ss; instream_buffered_inv_def]; ALL_TAC] THEN
  (* `find_surplus_fun c bcontent r w = NONE` by (gvs [instream_buffered_inv_def] \\  *)
  (* irule ind_surplus_fun_eq_NONE \\ gvs [] \\ gvs [EVERY_EL,EL_TAKE,EL_DROP] \\     *)
  (* rw [] \\ qpat_x_assum `r <= i` mp_tac \\ simp [LESS_EQ_EXISTS] \\ rw [] \\ gvs []) *)
  QBY "find_surplus_fun c bcontent r w = NONE"
   (GVS[ARITH_LIN_ss; instream_buffered_inv_def] THEN cf_irule ind_surplus_fun_eq_NONE THEN
    GVS[ARITH_LIN_ss] THEN GVS[ARITH_LIN_ss; EVERY_EL; EL_TAKE; EL_DROP] THEN
    RW[ARITH_LIN_ss] THEN QPAT_X_ASSUM "r <= i" MP_TAC THEN SIMP[ARITH_LIN_ss; LESS_EQ_EXISTS] THEN
    RW[ARITH_LIN_ss] THEN GVS[ARITH_LIN_ss]) THEN
  (* gvs [std_preludeTheory.OPTION_TYPE_def] \\ xmatch \\ xlet_auto >- xsimpl \\     *)
  (* xlet_auto >- xsimpl \\ gvs [GSYM W8ARRAY_def] \\ gvs [to_W8ARRAY]                *)
  GVS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"] THEN xmatch THEN
  REPLICATE_TAC 2 (xlet_auto THENL [xsimpl; ALL_TAC]) THEN
  GVS[ARITH_LIN_ss; GSYM cf_W8ARRAY_def] THEN GVS[ARITH_LIN_ss; to_W8ARRAY] THEN
  (* xlet_auto >- (xsimpl \\ gvs [instream_buffered_inv_def]) \\ xcon \\ xsimpl \\      *)
  (* rpt $ first_assum $ irule_at Any \\ gvs [std_preludeTheory.SUM_TYPE_def] \\        *)
  (* pop_assum mp_tac \\ gvs [] \\ gvs [instream_buffered_inv_def]                     *)
  xlet_auto THENL [xsimpl THEN GVS[ARITH_LIN_ss; instream_buffered_inv_def]; ALL_TAC] THEN
  xcon THEN xsimpl THEN REPEAT (FIRST_ASSUM (IRULE_AT Any)) THEN
  GVS[ARITH_LIN_ss; tr_fetch "SUM_TYPE_def"] THEN
  POP_ASSUM MP_TAC THEN GVS[ARITH_LIN_ss] THEN GVS[ARITH_LIN_ss; instream_buffered_inv_def]);;
let _ = cf_save_spec "TextIOProof" "inputUntil_1_not_found" inputUntil_1_not_found;;

(* HOL4 [local] *)
let TAKE_LENGTH_ADD1 = prove
 (`TAKE (LENGTH xs + 1) (APPEND xs (CONS (y:A) ys)) = APPEND xs [y]`,
  QBY "APPEND xs (CONS y ys) = APPEND (APPEND xs [y]) (ys:A list)"
    (REWRITE_TAC[GSYM APPEND_ASSOC; APPEND]) THEN
  QBY "LENGTH xs + 1 = LENGTH (APPEND xs [y:A])" (REWRITE_TAC[LENGTH_APPEND; LENGTH] THEN ARITH_TAC) THEN
  ASM_REWRITE_TAC[TAKE_LENGTH_APPEND]);;

(* inputUntil_1_found (HOL4 lines 6381-6434) *)
(* HOL4's script step by step; as inputUntil_1_not_found.                    *)
(* Local workarounds: LESS_EQ_EXISTS is HOL Light's LE_EXISTS (its variable  *)
(* is d where HOL4's is p); HOL4's simp has LESS_MOD (MOD_LT here); the last *)
(* gvs proves ?unused'. old ++ bs1 ++ [c] ++ bs2 ++ unused = .. ++ unused'   *)
(* with HOL4's LIST_EQ_ss, here the witness unused (no LIST_EQ_ss in the kit) *)
let inputUntil_1_found = prove
 (`ml_CHAR c cv /\ ALL (\w. ~(val w = ORD c)) bs1 ==>
   cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
     TextIO_inputUntil_1_v [is; cv]
     (TextIOProof_INSTREAM_BUFFERED_FD (APPEND bs1 (CONS (word (ORD c)) bs2)) fd is)
     (POSTv retv.
        TextIOProof_INSTREAM_BUFFERED_FD bs2 fd is STAR
        set_sep_cond (SUM_TYPE STRING_TYPE STRING_TYPE
                        (INR (implode (APPEND (MAP (CHR o val) bs1) [c]))) retv))`,
  (* rw [] \\ gvs [PULL_FORALL] \\ xcf_with_def TextIO_inputUntil_1_v_def \\          *)
  (* simp[INSTREAM_BUFFERED_FD_def] \\ xpull \\ xmatch \\ simp [REF_NUM_def] \\ xpull *)
  RW[ARITH_LIN_ss] THEN GVS[ARITH_LIN_ss; PULL_FORALL] THEN
  xcf_with_def (ml_prog_fetch "TextIO_inputUntil_1_v_def") THEN
  SIMP[ARITH_LIN_ss; TextIOProof_INSTREAM_BUFFERED_FD_def] THEN xpull THEN xmatch THEN
  SIMP[ARITH_LIN_ss; REF_NUM_def] THEN xpull THEN
  (* xlet_auto >- xsimpl \\ xlet_auto >- xsimpl \\ gvs [W8ARRAY_def] \\ xpull \\      *)
  (* xlet_auto \\ gvs [] >- (xsimpl \\ gvs [instream_buffered_inv_def])               *)
  REPLICATE_TAC 2 (xlet_auto THENL [xsimpl; ALL_TAC]) THEN
  GVS[ARITH_LIN_ss; cf_W8ARRAY_def] THEN xpull THEN
  (xlet_auto THEN GVS[ARITH_LIN_ss]) THENL
   [xsimpl THEN GVS[ARITH_LIN_ss; instream_buffered_inv_def]; ALL_TAC] THEN
  (* `find_surplus_fun c bcontent r w = SOME (r + LENGTH bs1)` by                    *)
  (* (gvs [instream_buffered_inv_def] \\ irule ind_surplus_fun_eq_SOME \\ gvs [] \\   *)
  (* `r <= LENGTH bcontent` by gvs [] \\ drule LESS_EQ_LENGTH \\ strip_tac \\ gvs [] \\ *)
  (* gvs [rich_listTheory.DROP_LENGTH_APPEND,EL_APPEND2] \\                           *)
  (* simp [LESS_EQ_EXISTS,PULL_EXISTS] \\ gvs [LIST_EQ_REWRITE,ADD1,EL_TAKE,EVERY_EL] \\ *)
  (* rpt strip_tac >- (first_x_assum $ qspec_then `p` mp_tac \\ gvs [EL_APPEND1] \\     *)
  (* metis_tac []) \\ first_x_assum $ qspec_then `LENGTH bs1` mp_tac \\                 *)
  (* rewrite_tac [APPEND,GSYM APPEND_ASSOC] \\ fs [EL_APPEND2] \\                       *)
  (* disch_then $ assume_tac o SYM \\ gvs [ORD_BOUND])                                  *)
  QBY "find_surplus_fun c bcontent r w = SOME (r + LENGTH (bs1:byte list))"
   (GVS[ARITH_LIN_ss; instream_buffered_inv_def] THEN cf_irule ind_surplus_fun_eq_SOME THEN
    GVS[ARITH_LIN_ss] THEN
    QBY "r <= LENGTH (bcontent:byte list)" (GVS[ARITH_LIN_ss]) THEN
    DRULE LESS_EQ_LENGTH THEN STRIP_TAC THEN GVS[ARITH_LIN_ss] THEN
    GVS[ARITH_LIN_ss; DROP_LENGTH_APPEND; EL_APPEND2] THEN
    SIMP[ARITH_LIN_ss; LESS_EQ_EXISTS; PULL_EXISTS] THEN
    GVS[ARITH_LIN_ss; LIST_EQ_REWRITE; ADD1; EL_TAKE; EVERY_EL] THEN
    REPEAT STRIP_TAC THENL
     [FIRST_X_ASSUM (QSPEC_THEN "d" MP_TAC) THEN GVS[ARITH_LIN_ss; EL_APPEND1] THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM (QSPEC_THEN "LENGTH (bs1:byte list)" MP_TAC) THEN
    REWRITE_TAC[APPEND; GSYM APPEND_ASSOC] THEN RFS[ARITH_LIN_ss; EL_APPEND2] THEN
    DISCH_THEN (ASSUME_TAC o SYM) THEN GVS[ARITH_LIN_ss; ORD_BOUND] THEN
    SIMP[ARITH_LIN_ss; ORD_BOUND; MOD_LT]) THEN
  (* gvs [std_preludeTheory.OPTION_TYPE_def] \\ xmatch \\ xlet_auto >- xsimpl (four  *)
  (* times) \\ gvs [GSYM W8ARRAY_def] \\ gvs [to_W8ARRAY]                              *)
  GVS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"] THEN xmatch THEN
  REPLICATE_TAC 4 (xlet_auto THENL [xsimpl; ALL_TAC]) THEN
  GVS[ARITH_LIN_ss; GSYM cf_W8ARRAY_def] THEN GVS[ARITH_LIN_ss; to_W8ARRAY] THEN
  (* xlet_auto >- (xsimpl \\ gvs [instream_buffered_inv_def]) \\ xcon \\ xsimpl \\      *)
  (* rpt $ first_assum $ irule_at Any \\ gvs [std_preludeTheory.SUM_TYPE_def] \\        *)
  (* pop_assum mp_tac \\ gvs [] \\ gvs [instream_buffered_inv_alt]                     *)
  xlet_auto THENL [xsimpl THEN GVS[ARITH_LIN_ss; instream_buffered_inv_def]; ALL_TAC] THEN
  xcon THEN xsimpl THEN REPEAT (FIRST_ASSUM (IRULE_AT Any)) THEN
  GVS[ARITH_LIN_ss; tr_fetch "SUM_TYPE_def"] THEN
  POP_ASSUM MP_TAC THEN GVS[ARITH_LIN_ss] THEN GVS[ARITH_LIN_ss; instream_buffered_inv_alt] THEN
  (* rewrite_tac [APPEND,GSYM APPEND_ASSOC,DROP_LENGTH_APPEND,TAKE_LENGTH_ADD1] \\     *)
  (* simp [] \\ strip_tac \\ qexists_tac `old ++ bs1 ++ [n2w (ORD c)]` \\ gvs []       *)
  REWRITE_TAC[APPEND; GSYM APPEND_ASSOC; DROP_LENGTH_APPEND; TAKE_LENGTH_ADD1] THEN
  SIMP[ARITH_LIN_ss] THEN STRIP_TAC THEN
  QEXISTS_TAC "APPEND (APPEND old bs1) [word (ORD c)]" THEN GVS[ARITH_LIN_ss] THEN
  QEXISTS_TAC "unused" THEN REWRITE_TAC[GSYM APPEND_ASSOC; APPEND]);;
let _ = cf_save_spec "TextIOProof" "inputUntil_1_found" inputUntil_1_found;;

(* HOL4 [local] *)
let not_EVERY_imp = prove
 (`!xs. ~ALL p xs ==> ?ys z zs. xs = APPEND ys (CONS (z:A) zs) /\ ALL p ys /\ ~p z`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN
  ASM_CASES_TAC `(p:A->bool) h` THEN ASM_REWRITE_TAC[] THENL
   [DISCH_TAC THEN
    FIRST_X_ASSUM(fun th -> MP_TAC(MP th (ASSUME `~ALL (p:A->bool) t`))) THEN
    STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`CONS (h:A) ys`; `z:A`; `zs:A list`] THEN
    ASM_REWRITE_TAC[APPEND; ALL];
    MAP_EVERY EXISTS_TAC [`[]:A list`; `h:A`; `t:A list`] THEN
    ASM_REWRITE_TAC[APPEND; ALL]]);;

(* inputUntil_1_spec (HOL4 lines 6444-6488) *)
(* HOL4's script step by step.  HOL4's first_assum $ irule_at                *)
(* (Pos hd) is BAS6UAUX_IRULE_AT (the existentials left in HOL4's GEN_ALL    *)
(* order); HOL4's simp has LESS_MOD (MOD_LT here, with ORD_BOUND); the last  *)
(* existential (left) is removed by HOL4's LIST_EQ_ss, here given             *)
(* (no LIST_EQ_ss in the kit); HOL4's read' is read here (no constant read)   *)
let inputUntil_1_spec = prove
 (`ml_CHAR c cv ==>
   cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
     TextIO_inputUntil_1_v [is; cv]
     (TextIOProof_INSTREAM_STR' fd is input fs non_empty is_empty)
     (POSTv retv.
        SEP_EXISTS bs1 bs2 is_empty1.
          TextIOProof_INSTREAM_STR' fd is bs2 fs F is_empty1 STAR
          set_sep_cond (input = APPEND bs1 bs2 /\
                        (non_empty ==> ~(bs1 = [])) /\
                        (ALL (\v. ~(v = c)) bs1 /\ is_empty1 /\
                         SUM_TYPE STRING_TYPE STRING_TYPE (INL (implode bs1)) retv \/
                         ALL (\v. ~(v = c)) (BUTLAST bs1) /\ LAST bs1 = c /\ ~(bs1 = []) /\
                         SUM_TYPE STRING_TYPE STRING_TYPE (INR (implode bs1)) retv)))`,
  (* gvs [INSTREAM_STR'_def] \\ rw [] \\ xpull \\ gvs [] \\                       *)
  (* Cases_on `EVERY (\v. v <> c) active`                                          *)
  GVS[ARITH_LIN_ss; TextIOProof_INSTREAM_STR'_def] THEN RW[ARITH_LIN_ss] THEN xpull THEN
  GVS[ARITH_LIN_ss] THEN QCASES_ON "ALL (\v. ~(v = c)) active" THENL
   [(* xapp_spec inputUntil_1_not_found \\ gvs [PULL_EXISTS] \\                     *)
    (* first_assum $ irule_at (Pos hd) \\ qexists_tac `fd` \\ gvs [] \\              *)
    (* qexists_tac `(MAP (n2w o ORD) active)` \\ gvs [] \\ xsimpl \\ conj_tac         *)
    (* >- gvs [EVERY_MEM,MEM_MAP,PULL_EXISTS,ORD_BOUND,ORD_11] \\ rw [] \\            *)
    (* qexists_tac `active` \\ gvs [] \\ qexists_tac `T` \\ gvs [] \\ xsimpl \\       *)
    (* disj1_tac \\ gvs [MAP_MAP_o,o_DEF,ORD_BOUND]                                  *)
    xapp_spec inputUntil_1_not_found THEN GVS[ARITH_LIN_ss; PULL_EXISTS] THEN
    FIRST_ASSUM (BAS6UAUX_IRULE_AT (Pos hd)) THEN QEXISTS_TAC "fd" THEN GVS[ARITH_LIN_ss] THEN
    QEXISTS_TAC "MAP (word o ORD) active" THEN GVS[ARITH_LIN_ss] THEN xsimpl THEN
    CONJ_TAC THENL
     [GVS[ARITH_LIN_ss; EVERY_MEM; MEM_MAP; PULL_EXISTS; ORD_BOUND; ORD_11; MOD_LT]; ALL_TAC] THEN
    RW[ARITH_LIN_ss] THEN QEXISTS_TAC "active" THEN GVS[ARITH_LIN_ss] THEN
    QEXISTS_TAC "T" THEN GVS[ARITH_LIN_ss] THEN xsimpl THEN DISJ1_TAC THEN
    GVS[ARITH_LIN_ss; MAP_MAP_o; o_DEF; ORD_BOUND; MOD_LT];
    ALL_TAC] THEN
  (* drule not_EVERY_imp \\ strip_tac \\ gvs [] \\ xapp_spec inputUntil_1_found \\   *)
  (* gvs [PULL_EXISTS] \\ first_assum $ irule_at (Pos hd) \\ qexists_tac `fd` \\     *)
  (* gvs [] \\ qexists_tac `(MAP (n2w o ORD) zs)` \\ gvs [] \\                         *)
  (* qexists_tac `(MAP (n2w o ORD) ys)` \\ gvs []                                      *)
  DRULE not_EVERY_imp THEN STRIP_TAC THEN GVS[ARITH_LIN_ss] THEN
  xapp_spec inputUntil_1_found THEN GVS[ARITH_LIN_ss; PULL_EXISTS] THEN
  FIRST_ASSUM (BAS6UAUX_IRULE_AT (Pos hd)) THEN QEXISTS_TAC "fd" THEN GVS[ARITH_LIN_ss] THEN
  QEXISTS_TAC "MAP (word o ORD) zs" THEN GVS[ARITH_LIN_ss] THEN
  QEXISTS_TAC "MAP (word o ORD) ys" THEN GVS[ARITH_LIN_ss] THEN
  (* rewrite_tac [GSYM APPEND_ASSOC,APPEND] \\                                        *)
  (* fs [EVERY_MAP,o_DEF,ORD_BOUND,ORD_11,MAP_MAP_o] \\ xsimpl \\ rw []                 *)
  REWRITE_TAC[GSYM APPEND_ASSOC; APPEND] THEN
  RFS[ARITH_LIN_ss; EVERY_MAP; o_DEF; ORD_BOUND; ORD_11; MAP_MAP_o; MOD_LT] THEN
  xsimpl THEN RW[ARITH_LIN_ss] THEN
  (* qexists_tac `STRCAT ys (STRING c "")` \\ gvs [] \\ qexists_tac `F` \\ gvs [] \\   *)
  (* qexists_tac `read' ++ ys ++ [c]` \\ gvs [] \\ qexists_tac `zs` \\ gvs [] \\        *)
  (* xsimpl \\ asm_rewrite_tac [GSYM SNOC_APPEND,FRONT_SNOC]                            *)
  QEXISTS_TAC "APPEND ys (CONS c [])" THEN GVS[ARITH_LIN_ss] THEN QEXISTS_TAC "F" THEN
  GVS[ARITH_LIN_ss] THEN QEXISTS_TAC "APPEND (APPEND read ys) [c]" THEN GVS[ARITH_LIN_ss] THEN
  QEXISTS_TAC "zs" THEN GVS[ARITH_LIN_ss] THEN
  QEXISTS_TAC "left" THEN REWRITE_TAC[GSYM APPEND_ASSOC; APPEND] THEN
  xsimpl THEN ASM_REWRITE_TAC[GSYM SNOC_APPEND; FRONT_SNOC]);;
let _ = cf_save_spec "TextIOProof" "inputUntil_1_spec" inputUntil_1_spec;;

(* refillBuffer_with_read_spec_STR (HOL4 lines 6490-6535) *)
(* HOL4's script step by step.  Local workarounds: HOL4's gvs                *)
(* eliminates left of input = left (the larger variable in Term.compare,     *)
(* Tactic.orient), the kit's GVS input: HOL4's input is left here; HOL4's    *)
(* read' is read (no constant read); irule_at is BAS6UAUX_IRULE_AT; HOL4's   *)
(* gvs splits the assumption ~(~(fd = 1) /\ ~(fd = 2)) into two cases, here  *)
(* DISJ_CASES_TAC with DE_MORGAN_THM                                          *)
let refillBuffer_with_read_spec_STR = prove
 (`cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
     TextIO_refillBuffer_with_read_v [is]
     (STDIO fs STAR TextIOProof_INSTREAM_STR' fd is input fs F T)
     (POSTv retv.
        SEP_EXISTS nr.
          STDIO (forwardFD fs fd nr) STAR
          TextIOProof_INSTREAM_STR' fd is input (forwardFD fs fd nr) (~NULL input) (NULL input))`,
  (* simp [Once STDIO_def] \\ gvs [INSTREAM_STR'_def] \\ rw [] \\ xpull \\ gvs [] \\     *)
  (* gvs [INSTREAM_BUFFERED_FD_def] \\ rw [] \\ xpull \\ gvs [] \\                        *)
  (* xapp_spec refillBuffer_with_read_spec \\ gvs []                                      *)
  SIMP[ARITH_LIN_ss; ONCE STDIO_def] THEN
  GVS[ARITH_LIN_ss; TextIOProof_INSTREAM_STR'_def] THEN RW[ARITH_LIN_ss] THEN xpull THEN
  GVS[ARITH_LIN_ss] THEN
  GVS[ARITH_LIN_ss; TextIOProof_INSTREAM_BUFFERED_FD_def] THEN RW[ARITH_LIN_ss] THEN xpull THEN
  GVS[ARITH_LIN_ss] THEN xapp_spec refillBuffer_with_read_spec THEN GVS[ARITH_LIN_ss] THEN
  (* `get_mode (fs with numchars := ll) fd = SOME ReadMode /\ get_file_content        *)
  (* (fs with numchars := ll) fd = SOME (STRCAT read' input,STRLEN read')` by           *)
  (* gvs [get_mode_def,get_file_content_def] \\ rpt $ first_assum $ irule_at $ Pos hd   *)
  QBY "get_mode (IO_fs_numchars_fupd (combin_K ll) fs) fd = SOME ReadMode /\ fsFFI_get_file_content (IO_fs_numchars_fupd (combin_K ll) fs) fd = SOME (APPEND read left,LENGTH read)"
    (GVS[ARITH_LIN_ss; get_mode_def; fsFFI_get_file_content_def]) THEN
  REPEAT (FIRST_ASSUM (BAS6UAUX_IRULE_AT (Pos hd))) THEN
  (* gvs [INSTREAM_BUFFERED_BL_FD_def] \\ xsimpl \\ gvs [PULL_EXISTS] \\               *)
  (* rpt $ first_assum $ irule_at $ Pos hd \\ qexists_tac `emp` \\ gvs [SEP_CLAUSES] \\ *)
  (* gvs [REF_NUM_def] \\ xsimpl \\ rw [] \\ Cases_on `x = 0` \\ gvs [NULL_EQ]          *)
  GVS[ARITH_LIN_ss; TextIOProof_INSTREAM_BUFFERED_BL_FD_def] THEN xsimpl THEN
  GVS[ARITH_LIN_ss; PULL_EXISTS] THEN REPEAT (FIRST_ASSUM (BAS6UAUX_IRULE_AT (Pos hd))) THEN
  QEXISTS_TAC "set_sep_emp" THEN GVS[ARITH_LIN_ss; SEP_CLAUSES] THEN
  GVS[ARITH_LIN_ss; REF_NUM_def] THEN xsimpl THEN RW[ARITH_LIN_ss] THEN
  (QCASES_ON "x = 0" THEN GVS[ARITH_LIN_ss; NULL_EQ]) THENL
   [(* first_x_assum $ irule_at $ Pos hd \\ rw [] \\ gvs [bumpFD_0,STDIO_def] \\     *)
    (* xsimpl \\ qexists_tac `THE (LTL ll)` \\ gvs [] \\ xsimpl                        *)
    FIRST_X_ASSUM (BAS6UAUX_IRULE_AT (Pos hd)) THEN RW[ARITH_LIN_ss] THEN
    GVS[ARITH_LIN_ss; bumpFD_0; STDIO_def] THEN xsimpl THEN
    QEXISTS_TAC "THE (LTL ll)" THEN GVS[ARITH_LIN_ss] THEN xsimpl;
    ALL_TAC] THEN
  (* drule LESS_EQ_LENGTH \\ strip_tac \\ gvs [] \\ irule_at Any EQ_REFL \\           *)
  (* qsuff_tac `explode_fromI (STRLEN ys1) (STRCAT (STRCAT read' ys1) ys2)             *)
  (* (STRLEN read') = MAP (n2w o ORD) ys1`                                             *)
  DRULE LESS_EQ_LENGTH THEN STRIP_TAC THEN GVS[ARITH_LIN_ss] THEN
  BAS6UAUX_IRULE_AT Any EQ_REFL THEN
  QSUFF_TAC "explode_fromI (LENGTH ys1) (APPEND (APPEND read ys1) ys2) (LENGTH read) = MAP (word o ORD) (ys1:char list)" THENL
   [(* rw [] \\ gvs [] \\ first_x_assum $ irule_at $ Pos hd \\ rw [] \\                 *)
    (* gvs [bumpFD_forwardFD,fsFFIPropsTheory.forwardFD_numchars,STDIO_def] \\ xsimpl \\ *)
    (* qexists_tac `THE (LTL ll)` \\ xsimpl \\ DEP_REWRITE_TAC [STD_streams_forwardFD] \\  *)
    (* gvs [] \\ gvs [get_file_content_def] \\ PairCases_on `x` \\ gvs [get_mode_def] \\   *)
    (* gvs [STD_streams_def] \\ CCONTR_TAC \\ gvs [] \\                                    *)
    (* first_x_assum $ qspecl_then [`2`,`WriteMode`,`STRLEN err`] mp_tac \\                *)
    (* first_x_assum $ qspecl_then [`1`,`WriteMode`,`STRLEN out`] mp_tac \\ gvs []        *)
    RW[ARITH_LIN_ss] THEN GVS[ARITH_LIN_ss] THEN FIRST_X_ASSUM (BAS6UAUX_IRULE_AT (Pos hd)) THEN
    RW[ARITH_LIN_ss] THEN GVS[ARITH_LIN_ss; bumpFD_forwardFD; forwardFD_numchars; STDIO_def] THEN
    xsimpl THEN QEXISTS_TAC "THE (LTL ll)" THEN xsimpl THEN
    DEP_REWRITE_TAC[STD_streams_forwardFD] THEN GVS[ARITH_LIN_ss] THEN
    GVS[ARITH_LIN_ss; fsFFI_get_file_content_def] THEN PAIR_CASES_ON `x:inode#mode#num` THEN
    GVS[ARITH_LIN_ss; get_mode_def] THEN GVS[ARITH_LIN_ss; STD_streams_def] THEN
    CCONTR_TAC THEN GVS[ARITH_LIN_ss] THEN
    FIRST_X_ASSUM (DISJ_CASES_TAC o REWRITE_RULE[DE_MORGAN_THM]) THEN GVS[ARITH_LIN_ss] THEN
    FIRST_X_ASSUM (QSPECL_THEN ["2"; "WriteMode"; "LENGTH err"] MP_TAC) THEN
    FIRST_X_ASSUM (QSPECL_THEN ["1"; "WriteMode"; "LENGTH out"] MP_TAC) THEN GVS[ARITH_LIN_ss];
    ALL_TAC] THEN
  (* gvs [explode_fromI_def,take_fromI_def] \\                                           *)
  (* `STRLEN read' = LENGTH ((MAP (n2w o ORD) read'):word8 list)` by gvs [] \\           *)
  (* asm_rewrite_tac [DROP_LENGTH_APPEND,listTheory.TAKE_LENGTH_ID_rwt2,GSYM APPEND_ASSOC] *)
  (* \\ `STRLEN ys1 = LENGTH ((MAP (n2w o ORD) ys1):word8 list)` by simp [] \\           *)
  (* asm_rewrite_tac [TAKE_LENGTH_APPEND,GSYM APPEND_ASSOC]                              *)
  GVS[ARITH_LIN_ss; explode_fromI_def; take_fromI_def] THEN
  QBY "LENGTH (read:char list) = LENGTH ((MAP (word o ORD) read):byte list)" (GVS[ARITH_LIN_ss]) THEN
  ASM_REWRITE_TAC[DROP_LENGTH_APPEND; TAKE_LENGTH_ID_rwt2; GSYM APPEND_ASSOC] THEN
  QBY "LENGTH (ys1:char list) = LENGTH ((MAP (word o ORD) ys1):byte list)" (SIMP[ARITH_LIN_ss]) THEN
  ASM_REWRITE_TAC[TAKE_LENGTH_APPEND; GSYM APPEND_ASSOC]);;
let _ = cf_save_spec "TextIOProof" "refillBuffer_with_read_spec_STR" refillBuffer_with_read_spec_STR;;

(* refillBuffer_with_read_guard_spec_STR (HOL4 lines 6537-6566) *)
(* HOL4's script step by step.  HOL4's DISCH_ALL eq_v_thm |>                 *)
(* GEN_ALL |> ISPEC NUM is ISPEC ml_NUM (p2's eq_v_thm); irule_at is         *)
(* BAS6UAUX_IRULE_AT; the first gvs has the flipped pair_map_eq              *)
(* (BAS6TAUX_pair_map_eq_flip: HOL4's simplifier flips it itself)            *)
let refillBuffer_with_read_guard_spec_STR = prove
 (`cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
     TextIO_refillBuffer_with_read_guard_v [is]
     (STDIO fs STAR TextIOProof_INSTREAM_STR' fd is input fs F T)
     (POSTv retv.
        SEP_EXISTS nr.
          STDIO (forwardFD fs fd nr) STAR
          TextIOProof_INSTREAM_STR' fd is input (forwardFD fs fd nr) (~NULL input) (NULL input)
          STAR set_sep_cond (ml_BOOL (NULL input) retv))`,
  (* rw [] \\ gvs [PULL_FORALL] \\ xcf_with_def TextIO_refillBuffer_with_read_guard_v_def \\ *)
  (* xlet_auto_spec (SOME refillBuffer_with_read_spec_STR) >- (qexists_tac `emp` \\        *)
  (* qexists_tac `input` \\ qexists_tac `fs` \\ qexists_tac `fd` \\ xsimpl \\ rw [] \\      *)
  (* qexists_tac `x` \\ xsimpl)                                                              *)
  RW[ARITH_LIN_ss] THEN GVS[ARITH_LIN_ss; PULL_FORALL] THEN
  xcf_with_def (ml_prog_fetch "TextIO_refillBuffer_with_read_guard_v_def") THEN
  xlet_auto_spec (Some refillBuffer_with_read_spec_STR) THENL
   [QEXISTS_TAC "set_sep_emp" THEN QEXISTS_TAC "input" THEN QEXISTS_TAC "fs" THEN
    QEXISTS_TAC "fd" THEN xsimpl THEN RW[ARITH_LIN_ss] THEN QEXISTS_TAC "x" THEN xsimpl;
    ALL_TAC] THEN
  (* gvs [INSTREAM_STR'_def,INSTREAM_BUFFERED_FD_def,REF_NUM_def] \\ xpull \\ xmatch \\    *)
  (* xlet_auto >- xsimpl \\ xlet_auto >- xsimpl \\                                          *)
  (* xapp_spec (DISCH_ALL eq_v_thm |> GEN_ALL |> ISPEC ``NUM``) \\                           *)
  (* gvs [EqualityType_NUM_BOOL] \\ rpt $ first_assum $ irule_at Any \\ xsimpl \\ rw [] \\  *)
  (* rpt $ first_assum $ irule_at Any \\ xsimpl \\ gvs [NULL_EQ] \\                          *)
  (* gvs [instream_buffered_inv_alt] \\ Cases_on `active = ""` \\ gvs[]                      *)
  GVS[ARITH_LIN_ss; TextIOProof_INSTREAM_STR'_def; TextIOProof_INSTREAM_BUFFERED_FD_def;
      REF_NUM_def; BAS6TAUX_pair_map_eq_flip] THEN xpull THEN
  xmatch THEN REPLICATE_TAC 2 (xlet_auto THENL [xsimpl; ALL_TAC]) THEN
  xapp_spec (ISPEC `ml_NUM` (GEN_ALL (DISCH_ALL eq_v_thm))) THEN
  GVS[ARITH_LIN_ss; EqualityType_NUM_BOOL] THEN REPEAT (FIRST_ASSUM (BAS6UAUX_IRULE_AT Any)) THEN
  xsimpl THEN RW[ARITH_LIN_ss] THEN REPEAT (FIRST_ASSUM (BAS6UAUX_IRULE_AT Any)) THEN xsimpl THEN
  GVS[ARITH_LIN_ss; NULL_EQ] THEN GVS[ARITH_LIN_ss; instream_buffered_inv_alt] THEN
  QCASES_ON "active = []" THEN GVS[ARITH_LIN_ss]);;
let _ = cf_save_spec "TextIOProof" "refillBuffer_with_read_guard_spec_STR" refillBuffer_with_read_guard_spec_STR;;

let takeUnitlIncl_append = prove
 (`!bs1 bs2 p. ALL (\x. ~p x) bs1 ==>
     takeUntilIncl p (APPEND bs1 bs2) = APPEND bs1 (takeUntilIncl p (bs2:char list))`,
  LIST_INDUCT_TAC THEN GVS[takeUntilIncl_def; ALL; APPEND]);;

let gen_inputLine_lem1 = prove
 (`!bs1 bs2. ALL (\v. ~(v = c)) bs1 ==>
     gen_inputLine c (APPEND bs1 bs2) = strcat (implode bs1) (gen_inputLine c bs2) /\
     dropUntilIncl ((=) c) (APPEND bs1 bs2) = dropUntilIncl ((=) c) bs2`,
  (* HOL4: Induct with strcat_def, concat_def and EVERY_MEM; here          *)
  (* implode_STRCAT and the cases of EX                                     *)
  REPEAT STRIP_TAC THENL
   [REWRITE_TAC[gen_inputLine_def; EXISTS_APPEND] THEN
    SUBGOAL_THEN `~EX ((=) c) (bs1:char list)` ASSUME_TAC THENL
     [UNDISCH_TAC `ALL (\v. ~(v = c)) (bs1:char list)` THEN
      REWRITE_TAC[GSYM NOT_EX] THEN MATCH_MP_TAC(TAUT `(b <=> a) ==> (~a ==> ~b)`) THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
    REWRITE_TAC[GSYM implode_STRCAT; GSYM APPEND_ASSOC] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC takeUnitlIncl_append THEN
    UNDISCH_TAC `ALL (\v. ~(v = c)) (bs1:char list)` THEN
    MATCH_MP_TAC(TAUT `(a <=> b) ==> a ==> b`) THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN MESON_TAC[];
    POP_ASSUM MP_TAC THEN SPEC_TAC(`bs1:char list`,`bs1:char list`) THEN
    LIST_INDUCT_TAC THEN SIMP[dropUntilIncl_def; dropUntil_def; APPEND; ALL] THEN
    FS[dropUntilIncl_def]]);;

let gen_inputLine_lem2 = prove
 (`ALL (\v. ~(v = LAST bs1)) (BUTLAST bs1) /\ ~(bs1 = []) ==>
   gen_inputLine (LAST bs1) (APPEND bs1 bs2) = implode bs1 /\
   dropUntilIncl ((=) (LAST bs1)) (APPEND bs1 bs2) = bs2`,
  (* HOL4: Cases_on bs1 using SNOC_CASES; here bs1 = APPEND f [x] *)
  STRIP_TAC THEN
  SUBGOAL_THEN `?f (x:char). bs1 = APPEND f [x]` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[APPEND_BUTLAST_LAST]; ALL_TAC] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[BUTLAST_APPEND; LAST_APPEND; LAST; BUTLAST; NOT_CONS_NIL;
                              APPEND_NIL]) THEN
  REWRITE_TAC[BUTLAST_APPEND; LAST_APPEND; LAST; NOT_CONS_NIL; GSYM APPEND_ASSOC; APPEND] THEN
  ASM_SIMP_TAC[gen_inputLine_lem1] THEN
  REWRITE_TAC[gen_inputLine_def; EX; takeUntilIncl_def; dropUntilIncl_def; dropUntil_def;
              BAS6PAUX_DROP1_CONS; implode_STRCAT]);;

(* inputUntil_2_spec_STR_lemma (HOL4 lines 6607-6705); HOL4 [local] *)
(* HOL4 [local]; HOL4's script step by step.  Local                          *)
(* workarounds (differences of the kit and the CF tools from HOL4):          *)
(* HOL4's gvs [PULL_FORALL] removes the induction's m behind an antecedent   *)
(* (IMP_IMP first; the hypothesis is then conjoined: HOL4's two impl_tac are *)
(* ANTS_TAC with CONJ_TAC); irule_at is BAS6UAUX_IRULE_AT; HOL4's >~        *)
(* [`INL`] takes the INL goal, the first here;                               *)
(* HOL4's conj_tac >- EVAL_TAC after qexists_tac F/T is done by the gvs      *)
(* here (the kit's simpset evaluates BOOL F (Boolv F)); the gvs after the    *)
(* unfolding of INSTREAM_STR has the flipped pair_map_eq; HOL4's arithmetic  *)
(* normal form of the length test differs (the fact is stated in the kit's   *)
(* form); HOL4's rename [`STRCAT y1 y2 = STRCAT _ _`] fails on the bound     *)
(* wildcards: its names y1 y2 are x' x'' here                                 *)
let inputUntil_2_spec_STR_lemma = prove
 (`!input acc accv fs.
     ml_CHAR c cv /\ LIST_TYPE STRING_TYPE acc accv /\ ~(acc = []) ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       TextIO_inputUntil_2_v [is; cv; accv]
       (STDIO fs STAR TextIOProof_INSTREAM_STR' fd is input fs T F)
       (POSTv retv.
          SEP_EXISTS nr.
            STDIO (forwardFD fs fd nr) STAR
            TextIOProof_INSTREAM_STR fd is (dropUntilIncl ((=) c) input) (forwardFD fs fd nr)
            STAR set_sep_cond (OPTION_TYPE STRING_TYPE
                   (SOME (strcat (mlstring_concat (REVERSE acc)) (gen_inputLine c input)))
                   retv))`,
  (* gen_tac \\ completeInduct_on `LENGTH input` \\ rw [] \\ gvs [PULL_FORALL] \\     *)
  (* xcf_with_def TextIO_inputUntil_2_v_def                                           *)
  GEN_TAC THEN BAS6SAUX_COMPLETE_INDUCT_ON "LENGTH (input:char list)" THEN
  RW[ARITH_LIN_ss] THEN GVS[ARITH_LIN_ss; PULL_FORALL; IMP_IMP] THEN
  xcf_with_def (ml_prog_fetch "TextIO_inputUntil_2_v_def") THEN
  (* xlet_auto_spec (SOME (inputUntil_1_spec |> Q.INST [`non_empty`|->`T`,            *)
  (* `is_empty`|->`F`])) >- (rw [] \\ xsimpl \\ rw [] \\ qexists_tac `STDIO fs` \\     *)
  (* xsimpl \\ qexists_tac `fs` \\ xsimpl \\ rw [] \\ irule_at (Pos hd) EQ_REFL \\     *)
  (* gvs [] >- (qexists_tac `T` \\ gvs [] \\ xsimpl) \\ qexists_tac `x''` \\ gvs [] \\  *)
  (* xsimpl)                                                                           *)
  (* (the continuation is split into its two cases INL, INR: three goals)      *)
  xlet_auto_spec (Some (INST [`T`,`non_empty:bool`; `F`,`is_empty:bool`] inputUntil_1_spec)) THENL
   [RW[ARITH_LIN_ss] THEN xsimpl THEN RW[ARITH_LIN_ss] THEN
    QEXISTS_TAC "STDIO fs" THEN xsimpl THEN QEXISTS_TAC "fs" THEN xsimpl THEN RW[ARITH_LIN_ss] THEN
    (BAS6UAUX_IRULE_AT (Pos hd) EQ_REFL THEN GVS[ARITH_LIN_ss]) THENL
     [QEXISTS_TAC "T" THEN GVS[ARITH_LIN_ss] THEN xsimpl;
      QEXISTS_TAC "x''" THEN GVS[ARITH_LIN_ss] THEN xsimpl];
    ALL_TAC; ALL_TAC] THEN
  (* gvs [] >~ [`INL`] >- (..) *)
  GVS[ARITH_LIN_ss] THENL
   [(* gvs [std_preludeTheory.SUM_TYPE_def] \\ xmatch \\                              *)
    (* xlet_auto_spec (SOME (refillBuffer_with_read_guard_spec_STR |> Q.INST [..,       *)
    (* `input`|->`bs2`] |> ONCE_REWRITE_RULE [STAR_COMM])) >- (qexists_tac `emp` \\    *)
    (* qexists_tac `fs` \\ gvs [] \\ xsimpl \\ gvs [] \\ rw [] \\ qexists_tac `x` \\    *)
    (* xsimpl \\ gvs []) \\ gvs []                                                     *)
    GVS[ARITH_LIN_ss; tr_fetch "SUM_TYPE_def"] THEN xmatch THEN
    xlet_auto_spec (Some (ONCE_REWRITE_RULE[STAR_COMM]
      (INST [`bs2:char list`,`input:char list`] refillBuffer_with_read_guard_spec_STR))) THENL
     [QEXISTS_TAC "set_sep_emp" THEN QEXISTS_TAC "fs" THEN GVS[ARITH_LIN_ss] THEN xsimpl THEN
      GVS[ARITH_LIN_ss] THEN RW[ARITH_LIN_ss] THEN QEXISTS_TAC "x" THEN xsimpl THEN GVS[ARITH_LIN_ss];
      ALL_TAC] THEN
    GVS[ARITH_LIN_ss] THEN
    (* reverse $ Cases_on `bs2 = []` \\ gvs [BOOL_def] \\ xif *)
    (cfTacticsLib_REVERSE (QCASES_ON "bs2 = []") THEN GVS[ARITH_LIN_ss; ml_BOOL_def] THEN xif) THENL
     [(* qexists_tac `F` \\ gvs [BOOL_def,semanticPrimitivesTheory.Boolv_def] \\        *)
      (* conj_tac >- EVAL_TAC \\ xlet_auto >- (xcon \\ xsimpl) \\                       *)
      (* last_x_assum $ qspecl_then [`bs2`,`implode bs1 :: acc`,`v`,`forwardFD fs fd nr`] *)
      (* mp_tac \\ impl_tac >- (Cases_on `bs1` \\ gvs[]) \\ impl_tac >- (gvs [] \\        *)
      (* EVAL_TAC \\ gvs [STRING_TYPE_def]) \\ strip_tac \\ xapp \\ qexists_tac `emp` \\   *)
      (* xsimpl \\ gvs [concat_append,gen_inputLine_lem1,concat_sing] \\ rw [] \\          *)
      (* gvs [fsFFIPropsTheory.forwardFD_o] \\ qexists_tac `nr + x` \\ gvs [] \\ xsimpl     *)
      QEXISTS_TAC "F" THEN GVS[ARITH_LIN_ss; ml_BOOL_def; semanticPrimitives_Boolv_def] THEN
      (xlet_auto THENL [xcon THEN xsimpl; ALL_TAC]) THEN
      LAST_X_ASSUM (QSPECL_THEN ["bs2"; "CONS (implode bs1) acc"; "v"; "forwardFD fs fd nr"] MP_TAC) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [QCASES_ON "bs1" THEN GVS[ARITH_LIN_ss];
          GVS[ARITH_LIN_ss] THEN SIMP[ARITH_LIN_ss; LIST_TYPE_def] THEN
          GVS[ARITH_LIN_ss; STRING_TYPE_def]];
        ALL_TAC] THEN
      STRIP_TAC THEN xapp THEN QEXISTS_TAC "set_sep_emp" THEN xsimpl THEN
      GVS[ARITH_LIN_ss; concat_append; gen_inputLine_lem1; concat_sing] THEN RW[ARITH_LIN_ss] THEN
      GVS[ARITH_LIN_ss; forwardFD_o] THEN QEXISTS_TAC "nr + x" THEN GVS[ARITH_LIN_ss] THEN xsimpl;
      ALL_TAC] THEN
    (* qexists_tac `T` \\ gvs [BOOL_def,semanticPrimitivesTheory.Boolv_def] \\          *)
    (* conj_tac >- EVAL_TAC \\ xlet_auto >- (xcon \\ xsimpl) \\ xlet_auto >- xsimpl \\    *)
    (* xlet_auto >- (xcon \\ xsimpl) \\                                                    *)
    (* `LIST_TYPE STRING_TYPE (toString c :: implode bs1 :: acc) v'` by gvs [LIST_TYPE_def] *)
    QEXISTS_TAC "T" THEN GVS[ARITH_LIN_ss; ml_BOOL_def; semanticPrimitives_Boolv_def] THEN
    (xlet_auto THENL [xcon THEN xsimpl; ALL_TAC]) THEN (xlet_auto THENL [xsimpl; ALL_TAC]) THEN
    (xlet_auto THENL [xcon THEN xsimpl; ALL_TAC]) THEN
    QBY "LIST_TYPE STRING_TYPE (CONS (chr_to_str c) (CONS (implode bs1) acc)) v'"
      (GVS[ARITH_LIN_ss; LIST_TYPE_def]) THEN
    (* xlet `POSTv retv. INSTREAM_STR' fd is "" (forwardFD fs fd nr) F T STAR STDIO (..) STAR *)
    (* & LIST_TYPE STRING_TYPE (REVERSE (toString c::implode bs1::acc)) retv`               *)
    (* >- (xapp_spec (ListProgTheory.reverse_v_thm |> GEN_ALL |> ISPEC ``STRING_TYPE``) \\   *)
    (* gvs [] \\ pop_assum $ irule_at $ Pos hd \\ xsimpl)                                    *)
    xlet "POSTv retv. TextIOProof_INSTREAM_STR' fd is [] (forwardFD fs fd nr) F T STAR STDIO (forwardFD fs fd nr) STAR set_sep_cond (LIST_TYPE STRING_TYPE (REVERSE (CONS (chr_to_str c) (CONS (implode bs1) acc))) retv)" THENL
     [xapp_spec (ISPEC `STRING_TYPE` (GEN_ALL (tr_fetch "reverse_v_thm"))) THEN GVS[ARITH_LIN_ss] THEN
      POP_ASSUM (BAS6UAUX_IRULE_AT (Pos hd)) THEN xsimpl;
      ALL_TAC] THEN
    (* xlet_auto >- xsimpl (three times) \\ gvs [concat_append,concat_sing] \\           *)
    (* `STRLEN bs1 + (strlen (concat (REVERSE acc)) + 1) = 1 <=> F` by (Cases_on `bs1` \\ *)
    (* gvs []) \\ gvs [] \\ xif \\ first_x_assum $ irule_at $ Pos hd \\ gvs [] \\ xcon \\  *)
    (* xsimpl \\ gvs [std_preludeTheory.OPTION_TYPE_def] \\ qexists_tac `nr`              *)
    REPLICATE_TAC 3 (xlet_auto THENL [xsimpl; ALL_TAC]) THEN
    GVS[ARITH_LIN_ss; concat_append; concat_sing] THEN
    QBY "LENGTH (bs1:char list) + strlen (mlstring_concat (REVERSE acc)) + 1 = 1 <=> F"
      (QCASES_ON "bs1" THEN GVS[ARITH_LIN_ss]) THEN GVS[ARITH_LIN_ss] THEN
    xif THEN FIRST_X_ASSUM (BAS6UAUX_IRULE_AT (Pos hd)) THEN GVS[ARITH_LIN_ss] THEN
    xcon THEN xsimpl THEN GVS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"] THEN QEXISTS_TAC "nr" THEN
    (* drule gen_inputLine_lem1 \\ disch_then $ qspec_then `[]` mp_tac \\ gvs [] \\          *)
    (* gvs [dropUntilIncl_def,mllistTheory.dropUntil_def,gen_inputLine_def] \\               *)
    (* gvs [chr_to_str_def] \\ strip_tac \\ gvs [INSTREAM_STR_def,INSTREAM_STR'_def] \\      *)
    (* xsimpl \\ rpt gen_tac \\ strip_tac \\ gvs [] \\ xsimpl                                *)
    DRULE gen_inputLine_lem1 THEN DISCH_THEN (QSPEC_THEN "[]" MP_TAC) THEN GVS[ARITH_LIN_ss] THEN
    GVS[ARITH_LIN_ss; dropUntilIncl_def; dropUntil_def; gen_inputLine_def] THEN
    GVS[ARITH_LIN_ss; chr_to_str_def] THEN STRIP_TAC THEN
    GVS[ARITH_LIN_ss; TextIOProof_INSTREAM_STR_def; TextIOProof_INSTREAM_STR'_def;
        BAS6TAUX_pair_map_eq_flip] THEN
    xsimpl THEN REPEAT GEN_TAC THEN STRIP_TAC THEN GVS[ARITH_LIN_ss; BAS6TAUX_pair_map_eq_flip] THEN
    xsimpl;
    ALL_TAC] THEN
  (* gvs [std_preludeTheory.SUM_TYPE_def] \\ xmatch \\                                   *)
  (* xlet `POSTv retv. INSTREAM_STR' fd is bs2 fs F is_empty1 STAR STDIO fs STAR          *)
  (* & STRING_TYPE (concat (REVERSE (implode bs1::acc))) retv`                            *)
  GVS[ARITH_LIN_ss; tr_fetch "SUM_TYPE_def"] THEN xmatch THEN
  xlet "POSTv retv. TextIOProof_INSTREAM_STR' fd is bs2 fs F is_empty1 STAR STDIO fs STAR set_sep_cond (STRING_TYPE (mlstring_concat (REVERSE (CONS (implode bs1) acc))) retv)" THENL
   [(* Cases_on `acc` \\ gvs [LIST_TYPE_def] \\ xmatch \\ xlet_auto >- (xcon \\ xsimpl) \\ *)
    (* `LIST_TYPE STRING_TYPE (implode bs1 :: h :: t) v` by gvs [LIST_TYPE_def] \\          *)
    (* xlet `POSTv retv. .. & LIST_TYPE STRING_TYPE (REVERSE (implode bs1::h::t)) retv`     *)
    (* >- (xapp_spec (ListProgTheory.reverse_v_thm |> GEN_ALL |> ISPEC ``STRING_TYPE``) \\  *)
    (* gvs [] \\ pop_assum $ irule_at $ Pos hd \\ xsimpl) \\ xapp \\                        *)
    (* pop_assum $ irule_at Any \\ xsimpl                                                   *)
    NAMED_CASES_ON "acc" [""; "h t"] THEN GVS[ARITH_LIN_ss; LIST_TYPE_def] THEN
    xmatch THEN (xlet_auto THENL [xcon THEN xsimpl; ALL_TAC]) THEN
    QBY "LIST_TYPE STRING_TYPE (CONS (implode bs1) (CONS h t)) v" (GVS[ARITH_LIN_ss; LIST_TYPE_def]) THEN
    xlet "POSTv retv. TextIOProof_INSTREAM_STR' fd is bs2 fs F is_empty1 STAR STDIO fs STAR set_sep_cond (LIST_TYPE STRING_TYPE (REVERSE (CONS (implode bs1) (CONS h t))) retv)" THENL
     [xapp_spec (ISPEC `STRING_TYPE` (GEN_ALL (tr_fetch "reverse_v_thm"))) THEN GVS[ARITH_LIN_ss] THEN
      POP_ASSUM (BAS6UAUX_IRULE_AT (Pos hd)) THEN xsimpl;
      ALL_TAC] THEN
    xapp THEN POP_ASSUM (BAS6UAUX_IRULE_AT Any) THEN xsimpl;
    ALL_TAC] THEN
  (* xcon \\ xsimpl \\ gvs [std_preludeTheory.OPTION_TYPE_def] \\ qexists_tac `0` \\        *)
  (* gvs [forwardFD_0,gen_inputLine_lem2,concat_append,concat_sing] \\                       *)
  (* gvs [INSTREAM_STR_def,INSTREAM_STR'_def] \\ xsimpl \\ rpt gen_tac \\ strip_tac \\       *)
  (* rename [`STRCAT y1 y2 = STRCAT _ _`] \\ qexists_tac `y1` \\ qexists_tac `y2` \\ gvs [] \\ *)
  (* xsimpl                                                                                  *)
  xcon THEN xsimpl THEN GVS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"] THEN
  QEXISTS_TAC "0" THEN GVS[ARITH_LIN_ss; forwardFD_0; gen_inputLine_lem2; concat_append; concat_sing] THEN
  GVS[ARITH_LIN_ss; TextIOProof_INSTREAM_STR_def; TextIOProof_INSTREAM_STR'_def] THEN xsimpl THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  QEXISTS_TAC "x'" THEN QEXISTS_TAC "x''" THEN GVS[ARITH_LIN_ss] THEN xsimpl);;
let _ = cf_save_local_spec "TextIOProof" "inputUntil_2_spec_STR_lemma" inputUntil_2_spec_STR_lemma;;

(* inputUntil_2_spec_STR (HOL4 lines 6707-6801) *)
(* HOL4's script step by step; the local workarounds of                       *)
(* inputUntil_2_spec_STR_lemma above (irule_at, BOOL after qexists_tac,      *)
(* flipped pair_map_eq, the rename with bound                                 *)
(* wildcards: its y1 y2 are x' x'' here); HOL4's concat_def is                *)
(* mlstring_concat_def                                                         *)
let inputUntil_2_spec_STR = prove
 (`ml_CHAR c cv /\ LIST_TYPE STRING_TYPE [] accv ==>
   cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
     TextIO_inputUntil_2_v [is; cv; accv]
     (STDIO fs STAR TextIOProof_INSTREAM_STR fd is input fs)
     (POSTv retv.
        SEP_EXISTS nr.
          STDIO (forwardFD fs fd nr) STAR
          TextIOProof_INSTREAM_STR fd is (dropUntilIncl ((=) c) input) (forwardFD fs fd nr)
          STAR set_sep_cond (OPTION_TYPE STRING_TYPE
                 (if input = [] then NONE else SOME (gen_inputLine c input)) retv))`,
  (* strip_tac \\ gvs [PULL_FORALL] \\ xcf_with_def TextIO_inputUntil_2_v_def \\       *)
  (* xlet_auto_spec (SOME (inputUntil_1_spec |> Q.INST [`non_empty`|->`F`,            *)
  (* `is_empty`|->`F`] |> REWRITE_RULE [INSTREAM_STR'_F_F])) >- (rw [] \\ xsimpl \\    *)
  (* rw [] \\ qexists_tac `STDIO fs` \\ xsimpl \\ qexists_tac `input` \\               *)
  (* qexists_tac `fs` \\ qexists_tac `fd` \\ xsimpl \\ rw [] \\ qexists_tac `x` \\      *)
  (* qexists_tac `x'` \\ gvs [] >- (qexists_tac `T` \\ gvs [] \\ xsimpl) \\             *)
  (* qexists_tac `x''` \\ gvs [] \\ xsimpl)                                            *)
  STRIP_TAC THEN GVS[ARITH_LIN_ss; PULL_FORALL] THEN
  xcf_with_def (ml_prog_fetch "TextIO_inputUntil_2_v_def") THEN
  xlet_auto_spec (Some (REWRITE_RULE[INSTREAM_STR'_F_F]
    (INST [`F`,`non_empty:bool`; `F`,`is_empty:bool`] inputUntil_1_spec))) THENL
   [RW[ARITH_LIN_ss] THEN xsimpl THEN RW[ARITH_LIN_ss] THEN
    QEXISTS_TAC "STDIO fs" THEN xsimpl THEN QEXISTS_TAC "input" THEN QEXISTS_TAC "fs" THEN
    QEXISTS_TAC "fd" THEN xsimpl THEN RW[ARITH_LIN_ss] THEN
    (QEXISTS_TAC "x" THEN QEXISTS_TAC "x'" THEN GVS[ARITH_LIN_ss]) THENL
     [QEXISTS_TAC "T" THEN GVS[ARITH_LIN_ss] THEN xsimpl;
      QEXISTS_TAC "x''" THEN GVS[ARITH_LIN_ss] THEN xsimpl];
    ALL_TAC; ALL_TAC] THEN
  (* gvs [] >~ [`INL`] >- (..) *)
  GVS[ARITH_LIN_ss] THENL
   [(* gvs [std_preludeTheory.SUM_TYPE_def] \\ xmatch \\                               *)
    (* xlet_auto_spec (SOME (refillBuffer_with_read_guard_spec_STR |> Q.INST [..,        *)
    (* `input`|->`bs2`] |> ONCE_REWRITE_RULE [STAR_COMM])) >- (qexists_tac `emp` \\     *)
    (* qexists_tac `fs` \\ qexists_tac `fd` \\ qexists_tac `bs2` \\ gvs [] \\ xsimpl \\ *)
    (* gvs [] \\ rw [] \\ qexists_tac `x` \\ xsimpl \\ gvs []) \\ gvs [] \\ reverse xif  *)
    GVS[ARITH_LIN_ss; tr_fetch "SUM_TYPE_def"] THEN xmatch THEN
    xlet_auto_spec (Some (ONCE_REWRITE_RULE[STAR_COMM]
      (INST [`bs2:char list`,`input:char list`] refillBuffer_with_read_guard_spec_STR))) THENL
     [QEXISTS_TAC "set_sep_emp" THEN QEXISTS_TAC "fs" THEN QEXISTS_TAC "fd" THEN
      QEXISTS_TAC "bs2" THEN GVS[ARITH_LIN_ss] THEN xsimpl THEN GVS[ARITH_LIN_ss] THEN
      RW[ARITH_LIN_ss] THEN QEXISTS_TAC "x" THEN xsimpl THEN GVS[ARITH_LIN_ss];
      ALL_TAC] THEN
    (GVS[ARITH_LIN_ss] THEN cfTacticsLib_REVERSE xif) THENL
     [(* xlet_auto >- (xcon \\ xsimpl) \\                                              *)
      (* `LIST_TYPE STRING_TYPE [implode bs1] v` by gvs [LIST_TYPE_def] \\               *)
      (* mp_tac inputUntil_2_spec_STR_lemma \\ disch_then (drule_then drule) \\ gvs [] \\ *)
      (* disch_then $ qspecl_then [`bs2`,`forwardFD fs fd nr`] assume_tac \\ xapp \\      *)
      (* qexists_tac `emp` \\ xsimpl \\ gvs [concat_append,gen_inputLine_lem1,concat_sing] *)
      (* \\ rw [] \\ gvs [fsFFIPropsTheory.forwardFD_o] \\ qexists_tac `nr + x` \\ gvs [] *)
      (* \\ xsimpl                                                                         *)
      (xlet_auto THENL [xcon THEN xsimpl; ALL_TAC]) THEN
      QBY "LIST_TYPE STRING_TYPE [implode bs1] v" (GVS[ARITH_LIN_ss; LIST_TYPE_def]) THEN
      MP_TAC inputUntil_2_spec_STR_lemma THEN DISCH_THEN (DRULE_THEN DRULE) THEN GVS[ARITH_LIN_ss] THEN
      DISCH_THEN (QSPECL_THEN ["bs2"; "forwardFD fs fd nr"] ASSUME_TAC) THEN
      xapp THEN QEXISTS_TAC "set_sep_emp" THEN xsimpl THEN
      GVS[ARITH_LIN_ss; concat_append; gen_inputLine_lem1; concat_sing] THEN RW[ARITH_LIN_ss] THEN
      GVS[ARITH_LIN_ss; forwardFD_o] THEN QEXISTS_TAC "nr + x" THEN GVS[ARITH_LIN_ss] THEN xsimpl;
      ALL_TAC] THEN
    (* xlet_auto >- (xcon \\ xsimpl) \\ xlet_auto >- xsimpl \\ xlet_auto >- (xcon \\     *)
    (* xsimpl) \\ `LIST_TYPE STRING_TYPE (toString c :: implode bs1 :: []) v'` by gvs   *)
    (* [LIST_TYPE_def] \\ xlet `POSTv retv. .. & LIST_TYPE STRING_TYPE (REVERSE          *)
    (* (toString c::implode bs1::[])) retv` >- (xapp_spec (ListProgTheory.reverse_v_thm  *)
    (* |> GEN_ALL |> ISPEC ``STRING_TYPE``) \\ gvs [] \\ pop_assum $ irule_at $ Pos hd \\ *)
    (* xsimpl) \\ xlet_auto >- xsimpl (three times) \\ gvs [concat_append,concat_sing]   *)
    (xlet_auto THENL [xcon THEN xsimpl; ALL_TAC]) THEN (xlet_auto THENL [xsimpl; ALL_TAC]) THEN
    (xlet_auto THENL [xcon THEN xsimpl; ALL_TAC]) THEN
    QBY "LIST_TYPE STRING_TYPE [chr_to_str c; implode bs1] v'" (GVS[ARITH_LIN_ss; LIST_TYPE_def]) THEN
    xlet "POSTv retv. TextIOProof_INSTREAM_STR' fd is [] (forwardFD fs fd nr) F T STAR STDIO (forwardFD fs fd nr) STAR set_sep_cond (LIST_TYPE STRING_TYPE (REVERSE [chr_to_str c; implode bs1]) retv)" THENL
     [xapp_spec (ISPEC `STRING_TYPE` (GEN_ALL (tr_fetch "reverse_v_thm"))) THEN GVS[ARITH_LIN_ss] THEN
      POP_ASSUM (BAS6UAUX_IRULE_AT (Pos hd)) THEN xsimpl;
      ALL_TAC] THEN
    REPLICATE_TAC 3 (xlet_auto THENL [xsimpl; ALL_TAC]) THEN
    GVS[ARITH_LIN_ss; concat_append; concat_sing] THEN
    xif THENL
     [(* xcon \\ xsimpl \\ gvs [concat_def,chr_to_str_def] \\                             *)
      (* gvs [std_preludeTheory.OPTION_TYPE_def] \\                                       *)
      (* gvs [dropUntilIncl_def,mllistTheory.dropUntil_def,gen_inputLine_def] \\           *)
      (* gvs [INSTREAM_STR_def,INSTREAM_STR'_def] \\ xsimpl \\ qexists_tac `nr` \\         *)
      (* rpt gen_tac \\ strip_tac \\ gvs [] \\ xsimpl                                      *)
      xcon THEN xsimpl THEN GVS[ARITH_LIN_ss; mlstring_concat_def; chr_to_str_def] THEN
      GVS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"] THEN
      GVS[ARITH_LIN_ss; dropUntilIncl_def; dropUntil_def; gen_inputLine_def] THEN
      GVS[ARITH_LIN_ss; TextIOProof_INSTREAM_STR_def; TextIOProof_INSTREAM_STR'_def;
          BAS6TAUX_pair_map_eq_flip] THEN
      xsimpl THEN QEXISTS_TAC "nr" THEN REPEAT GEN_TAC THEN STRIP_TAC THEN GVS[ARITH_LIN_ss] THEN
      xsimpl;
      ALL_TAC] THEN
    (* xcon \\ xsimpl \\ `bs1 <> []` by (Cases_on `bs1` \\ gvs [concat_def,chr_to_str_def]) *)
    (* \\ gvs [std_preludeTheory.OPTION_TYPE_def] \\ qexists_tac `nr` \\                   *)
    (* drule gen_inputLine_lem1 \\ disch_then $ qspec_then `[]` mp_tac \\ gvs [] \\        *)
    (* strip_tac \\ gvs [] \\                                                              *)
    (* gvs [dropUntilIncl_def,mllistTheory.dropUntil_def,gen_inputLine_def] \\             *)
    (* gvs [chr_to_str_def,concat_def,strcat_def] \\ gvs [INSTREAM_STR_def,INSTREAM_STR'_def] *)
    (* \\ xsimpl \\ rpt gen_tac \\ strip_tac \\ gvs [] \\ xsimpl                          *)
    xcon THEN xsimpl THEN
    QBY "~(bs1:char list = [])" (QCASES_ON "bs1" THEN GVS[ARITH_LIN_ss; mlstring_concat_def; chr_to_str_def]) THEN
    GVS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"] THEN QEXISTS_TAC "nr" THEN
    DRULE gen_inputLine_lem1 THEN DISCH_THEN (QSPEC_THEN "[]" MP_TAC) THEN GVS[ARITH_LIN_ss] THEN
    STRIP_TAC THEN GVS[ARITH_LIN_ss] THEN
    GVS[ARITH_LIN_ss; dropUntilIncl_def; dropUntil_def; gen_inputLine_def] THEN
    GVS[ARITH_LIN_ss; chr_to_str_def; mlstring_concat_def; strcat_def] THEN
    GVS[ARITH_LIN_ss; TextIOProof_INSTREAM_STR_def; TextIOProof_INSTREAM_STR'_def;
        BAS6TAUX_pair_map_eq_flip] THEN
    xsimpl THEN REPEAT GEN_TAC THEN STRIP_TAC THEN GVS[ARITH_LIN_ss; BAS6TAUX_pair_map_eq_flip] THEN
    xsimpl;
    ALL_TAC] THEN
  (* gvs [std_preludeTheory.SUM_TYPE_def] \\ xmatch \\ xlet `POSTv retv. INSTREAM_STR'  *)
  (* fd is bs2 fs F is_empty1 STAR STDIO fs STAR & STRING_TYPE (implode bs1) retv`      *)
  (* >- (gvs [LIST_TYPE_def] \\ xmatch \\ xvar \\ xsimpl)                                *)
  GVS[ARITH_LIN_ss; tr_fetch "SUM_TYPE_def"] THEN xmatch THEN
  xlet "POSTv retv. TextIOProof_INSTREAM_STR' fd is bs2 fs F is_empty1 STAR STDIO fs STAR set_sep_cond (STRING_TYPE (implode bs1) retv)" THENL
   [GVS[ARITH_LIN_ss; LIST_TYPE_def] THEN xmatch THEN xvar THEN xsimpl; ALL_TAC] THEN
  (* xcon \\ xsimpl \\ gvs [std_preludeTheory.OPTION_TYPE_def] \\ qexists_tac `0` \\       *)
  (* gvs [forwardFD_0,gen_inputLine_lem2,concat_append,concat_sing] \\                    *)
  (* gvs [INSTREAM_STR_def,INSTREAM_STR'_def] \\ xsimpl \\ rpt gen_tac \\ strip_tac \\    *)
  (* rename [`STRCAT y1 y2 = STRCAT _ _`] \\ qexists_tac `y1` \\ qexists_tac `y2` \\        *)
  (* gvs [] \\ xsimpl                                                                       *)
  xcon THEN xsimpl THEN GVS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"] THEN QEXISTS_TAC "0" THEN
  GVS[ARITH_LIN_ss; forwardFD_0; gen_inputLine_lem2; concat_append; concat_sing] THEN
  GVS[ARITH_LIN_ss; TextIOProof_INSTREAM_STR_def; TextIOProof_INSTREAM_STR'_def] THEN xsimpl THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  QEXISTS_TAC "x'" THEN QEXISTS_TAC "x''" THEN GVS[ARITH_LIN_ss] THEN xsimpl);;
let _ = cf_save_spec "TextIOProof" "inputUntil_2_spec_STR" inputUntil_2_spec_STR;;

let dropUntilIncl_empty = prove
 (`ALL (\c. ~(c = c0)) ls ==> dropUntilIncl ((=) c0) ls = ([]:char list)`,
  (* HOL4: through NOT_EXISTS_FRONT_dropUntilIncl_eq_nil; here directly    *)
  SPEC_TAC(`ls:char list`,`ls:char list`) THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ALL; dropUntilIncl_def; dropUntil_def; DROP_DEF] THEN
  STRIP_TAC THEN SUBGOAL_THEN `~(c0:char = h)` (fun th -> REWRITE_TAC[th]) THENL
   [UNDISCH_TAC `~(h:char = c0)` THEN MESON_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[dropUntilIncl_def] o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[]);;

let dropUntilIncl_cons = prove
 (`dropUntilIncl P (CONS (x:A) xs) = if P x then xs else dropUntilIncl P xs`,
  REWRITE_TAC[dropUntilIncl_def; dropUntil_def] THEN COND_CASES_TAC THEN
  REWRITE_TAC[BAS6PAUX_DROP1_CONS]);;

let takeUntilIncl_cons2 = prove
 (`takeUntilIncl P (CONS (x:A) xs) = if P x then [x] else CONS x (takeUntilIncl P xs)`,
  REWRITE_TAC[takeUntilIncl_def]);;

let implode_cons_str = prove
 (`strcat (chr_to_str c) (implode cs) = implode (CONS c cs)`,
  REWRITE_TAC[chr_to_str_def; GSYM implode_STRCAT; APPEND]);;

let gen_inputLine_cons = prove
 (`gen_inputLine c (CONS x xs) =
   if x = c then chr_to_str c else strcat (chr_to_str x) (gen_inputLine c xs)`,
  (* HOL4: rw [gen_inputLine_def] \\ gvs [..] \\ gvs [EVERY_MEM,EXISTS_MEM]; *)
  (* here the cases x = c and x <> c                                         *)
  REWRITE_TAC[gen_inputLine_def; EX; takeUntilIncl_def] THEN
  ASM_CASES_TAC `x:char = c` THEN ASM_REWRITE_TAC[chr_to_str_def] THEN
  SUBGOAL_THEN `~(c:char = x)` (fun th -> REWRITE_TAC[th]) THENL
   [UNDISCH_TAC `~(x:char = c)` THEN MESON_TAC[]; ALL_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[APPEND; GSYM implode_STRCAT]);;

(* inputLineWith_spec_STR (HOL4 lines 6849-6900); HOL4 [local] *)
(* HOL4 [local]; HOL4's script step by step.  HOL4 TL; DROP 1               *)
(* as TL [] = [] in HOL4, see the README (INSTREAM_STR fd is (DROP 1        *)
(* text) below).  HOL4's goal_assum drule is BAS6UAUX_GOAL_ASSUM_DRULE_TAC; *)
(* the kit's case splits name a list's head and tail a0 a1 where HOL4 has h *)
(* t: HOL4's t is a1 below                                                   *)
let inputLineWith_spec_STR = prove
 (CASE_TERM
  `ml_CHAR c0 c0v /\
   ALL (\c. ~(c = c0)) to_read /\
   (~(text = []) ==> HD text = c0) ==>
   cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
     TextIO_inputLineWith_v [c0v; is]
     (STDIO fs STAR TextIOProof_INSTREAM_STR fd is (APPEND to_read text) fs)
     (POSTv v. SEP_EXISTS k.
        set_sep_cond (OPTION_TYPE STRING_TYPE
          (match to_read with
             [] -> (if text = [] then NONE else SOME (chr_to_str c0))
           | _ -> SOME (implode (APPEND to_read [c0]))) v) STAR
        STDIO (forwardFD fs fd k) STAR
        TextIOProof_INSTREAM_STR fd is (DROP 1 text) (forwardFD fs fd k))`,
  (* rpt strip_tac \\ xcf_with_def TextIO_inputLineWith_v_def \\                  *)
  (* xlet_auto THEN1 (xcon \\ xsimpl) \\ xapp_spec inputUntil_2_spec_STR \\         *)
  (* simp[LIST_TYPE_def] \\ goal_assum drule \\ qexists_tac`emp` \\                 *)
  (* qexists_tac`STRCAT to_read text` \\ qexists_tac`fs` \\ qexists_tac`fd` \\      *)
  (* xsimpl \\ rw[]                                                                 *)
  REPEAT STRIP_TAC THEN xcf_with_def (ml_prog_fetch "TextIO_inputLineWith_v_def") THEN
  (xlet_auto THENL [xcon THEN xsimpl; ALL_TAC]) THEN xapp_spec inputUntil_2_spec_STR THEN
  SIMP[ARITH_LIN_ss; LIST_TYPE_def] THEN BAS6UAUX_GOAL_ASSUM_DRULE_TAC THEN
  QEXISTS_TAC "set_sep_emp" THEN QEXISTS_TAC "APPEND to_read text" THEN QEXISTS_TAC "fs" THEN
  QEXISTS_TAC "fd" THEN xsimpl THEN RW[ARITH_LIN_ss] THENL
   [(* >- (simp[dropUntilIncl_empty]>> qexists_tac`x`>>xsimpl)                     *)
    SIMP[ARITH_LIN_ss; dropUntilIncl_empty] THEN QEXISTS_TAC "x" THEN xsimpl;
    (* >- (simp[dropUntilIncl_empty]>> qexists_tac`x`>>xsimpl>> every_case_tac>>   *)
    (* gvs[gen_inputLine_def]>> `~EXISTS ($= c0) t` by gvs[o_DEF,EVERY_MEM]>>      *)
    (* gvs[])                                                                       *)
    SIMP[ARITH_LIN_ss; dropUntilIncl_empty] THEN QEXISTS_TAC "x" THEN xsimpl THEN
    EVERY_CASE_TAC THEN GVS[ARITH_LIN_ss; gen_inputLine_def] THEN
    QBY "~EX ((=) c0) a1" (GVS[ARITH_LIN_ss; o_DEF; EVERY_MEM]) THEN GVS[ARITH_LIN_ss];
    ALL_TAC] THEN
  (* qexists_tac`x`>>xsimpl>> every_case_tac>>gvs[]                                *)
  QEXISTS_TAC "x" THEN xsimpl THEN EVERY_CASE_TAC THEN GVS[ARITH_LIN_ss] THENL
   [(* >- (Cases_on`text`>>gvs[gen_inputLine_def]>> fs[takeUntilIncl_def,          *)
    (* dropUntilIncl_def,mllistTheory.dropUntil_def,chr_to_str_def]>> xsimpl)       *)
    QCASES_ON "text" THEN GVS[ARITH_LIN_ss; gen_inputLine_def] THEN
    RFS[ARITH_LIN_ss; takeUntilIncl_def; dropUntilIncl_def; dropUntil_def; chr_to_str_def] THEN
    xsimpl;
    ALL_TAC] THEN
  (* gvs[gen_inputLine_cons,dropUntilIncl_cons]>> drule gen_inputLine_lem1>>       *)
  (* disch_then(qspec_then`text` assume_tac)>>gvs[]>>                              *)
  GVS[ARITH_LIN_ss; gen_inputLine_cons; dropUntilIncl_cons] THEN DRULE gen_inputLine_lem1 THEN
  DISCH_THEN (QSPEC_THEN "text" ASSUME_TAC) THEN GVS[ARITH_LIN_ss] THEN
  (* Cases_on`text`>>gvs[gen_inputLine_def]>> fs[takeUntilIncl_def,                *)
  (* dropUntilIncl_def,mllistTheory.dropUntil_def,chr_to_str_def]>> xsimpl>>       *)
  (* simp[GSYM implode_cons_str]>> simp[chr_to_str_def]>> fs[implode_STRCAT]       *)
  QCASES_ON "text" THEN GVS[ARITH_LIN_ss; gen_inputLine_def] THEN
  RFS[ARITH_LIN_ss; takeUntilIncl_def; dropUntilIncl_def; dropUntil_def; chr_to_str_def] THEN
  xsimpl THEN SIMP[ARITH_LIN_ss; GSYM implode_cons_str] THEN SIMP[ARITH_LIN_ss; chr_to_str_def] THEN
  RFS[ARITH_LIN_ss; implode_STRCAT]);;
let _ = cf_save_local_spec "TextIOProof" "inputLineWith_spec_STR" inputLineWith_spec_STR;;

(* inputLineTokens_spec_STR (HOL4 lines 6902-6956); HOL4 [local] *)
(* HOL4 [local]; HOL4's script step by step.  HOL4 TL; DROP 1               *)
(* as TL [] = [] in HOL4, see the README (INSTREAM_STR fd is (DROP 1        *)
(* text) below).  HOL4's xlet_auto on List.map is xlet_auto_spec with        *)
(* ListProg's map_1_v_thm (BAS6TAUX_map_1_v_spec: the CF tools find SetProg's *)
(* theorem of that name); the kit's case splits name a list's head and tail *)
(* a0 a1 where HOL4 has h t; HOL4's EVAL_TAC is simplification              *)
(* with the definitions it evaluates; HOL4's IF_CASES_TAC is COND_CASES_TAC *)
let inputLineTokens_spec_STR = prove
 (`ml_CHAR c0 c0v /\
   (ml_CHAR --> ml_BOOL) f fv /\
   (STRING_TYPE --> (a:A->v->bool)) g gv /\
   ALL (\c. ~(c = c0)) to_read /\
   (~(text = []) ==> HD text = c0) /\
   f c0 ==>
   cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
     TextIO_inputLineTokens_v [c0v; is; fv; gv]
     (STDIO fs STAR TextIOProof_INSTREAM_STR fd is (APPEND to_read text) fs)
     (POSTv v. SEP_EXISTS k.
        set_sep_cond (OPTION_TYPE (LIST_TYPE a)
          (OPTION_MAP (MAP g o tokens f)
             (if NULL text /\ NULL to_read then NONE else SOME (implode to_read))) v) STAR
        STDIO (forwardFD fs fd k) STAR
        TextIOProof_INSTREAM_STR fd is (DROP 1 text) (forwardFD fs fd k))`,
  (* rpt strip_tac \\ xcf_with_def TextIO_inputLineTokens_v_def \\                 *)
  (* xlet_auto_spec (SOME inputLineWith_spec_STR) >- (qexists_tac`emp`>>          *)
  (* qexists_tac`fs`>> qexists_tac`fd`>> xsimpl>>rw[] >- (qexists_tac`x`>>xsimpl)>> *)
  (* qexists_tac`x`>>xsimpl)                                                      *)
  REPEAT STRIP_TAC THEN xcf_with_def (ml_prog_fetch "TextIO_inputLineTokens_v_def") THEN
  xlet_auto_spec (Some inputLineWith_spec_STR) THENL
   [QEXISTS_TAC "set_sep_emp" THEN QEXISTS_TAC "fs" THEN QEXISTS_TAC "fd" THEN xsimpl THEN
    RW[ARITH_LIN_ss] THENL [QEXISTS_TAC "x" THEN xsimpl; QEXISTS_TAC "x" THEN xsimpl];
    ALL_TAC] THEN
  (* pop_assum mp_tac>>reverse TOP_CASE_TAC >- (strip_tac>>                        *)
  (* gvs[std_preludeTheory.OPTION_TYPE_def]>> xmatch>> xlet_auto >- xsimpl>>         *)
  (* xlet_auto >- xsimpl>> xcon>>xsimpl>> qexists_tac`k`>>xsimpl>>                  *)
  (* `TOKENS f (STRCAT (h::t) (STRING c0 "")) = TOKENS f (h :: t)` by               *)
  (* (DEP_REWRITE_TAC[TOKENS_APPEND]>>gvs[]>> EVAL_TAC)>> gvs[TOKENS_eq_tokens_sym]) *)
  POP_ASSUM MP_TAC THEN cfTacticsLib_REVERSE TOP_CASE_TAC THENL
   [STRIP_TAC THEN GVS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"] THEN xmatch THEN
    (xlet_auto THENL [xsimpl; ALL_TAC]) THEN
    (xlet_auto_spec (Some BAS6TAUX_map_1_v_spec) THENL [xsimpl; ALL_TAC]) THEN
    xcon THEN xsimpl THEN QEXISTS_TAC "k" THEN xsimpl THEN
    QBY "TOKENS f (APPEND (CONS a0 a1) [c0]) = TOKENS f (CONS a0 a1)"
      (DEP_REWRITE_TAC[TOKENS_APPEND] THEN GVS[ARITH_LIN_ss] THEN SIMP[TOKENS_def]) THEN
    GVS[ARITH_LIN_ss; TOKENS_eq_tokens_sym];
    ALL_TAC] THEN
  (* IF_CASES_TAC>> gvs[NULL_EQ,std_preludeTheory.OPTION_TYPE_def]>> strip_tac>>xmatch *)
  (* >- (xcon>>xsimpl>> qexists_tac`k`>>xsimpl)>>                                     *)
  COND_CASES_TAC THEN GVS[ARITH_LIN_ss; NULL_EQ; tr_fetch "OPTION_TYPE_def"] THEN
  STRIP_TAC THEN xmatch THENL
   [xcon THEN xsimpl THEN QEXISTS_TAC "k" THEN xsimpl; ALL_TAC] THEN
  (* xlet_auto >- xsimpl>> xlet_auto >- xsimpl>> xcon>>xsimpl>> qexists_tac`k`>>xsimpl>> *)
  (* pop_assum mp_tac>> simp[TOKENS_eq_tokens_sym]>> EVAL_TAC>>                        *)
  (* gvs[TOKENS_def,LIST_TYPE_def]: here the EVAL_TAC (SIMP, with the assumption       *)
  (* f (HD text)) proves the goal                                                      *)
  (xlet_auto THENL [xsimpl; ALL_TAC]) THEN
  (xlet_auto_spec (Some BAS6TAUX_map_1_v_spec) THENL [xsimpl; ALL_TAC]) THEN
  xcon THEN xsimpl THEN QEXISTS_TAC "k" THEN xsimpl THEN
  POP_ASSUM MP_TAC THEN SIMP[ARITH_LIN_ss; TOKENS_eq_tokens_sym] THEN
  SIMP[TOKENS_def; SPLITP_DEF] THEN GVS[ARITH_LIN_ss; TOKENS_def; LIST_TYPE_def]);;
let _ = cf_save_local_spec "TextIOProof" "inputLineTokens_spec_STR" inputLineTokens_spec_STR;;
