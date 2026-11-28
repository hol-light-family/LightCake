(* ========================================================================= *)
(* TextIOProof_p4: port of HOL4 basis/TextIOProofScript.sml (CakeML v3479),  *)
(* part 4 of 6 (HOL4 lines 4334-5494): the FILTER, isPREFIX                 *)
(* and LENGTH lemmas of dropUntilIncl, takeUntilIncl and splitlines, the    *)
(* SEG lemmas, forwardFD_lineForwardFD_not_in_buffer; the specifications    *)
(* input_aux .. input and print_list.                                        *)
(*                                                                           *)
(* Plain layer, as in TextIOProof_p1.ml and _p3.ml (notation                *)
(* and names; HOL4's completeInduct_on `LENGTH l` used for the tail only is *)
(* a structural induction).  Helpers that are not HOL4                     *)
(* theorems have the prefix BAS6PAUX_.  Proofs that do not follow HOL4's    *)
(* steps: NULL_LAST_FIELDS (through BAS6PAUX_NULL_LAST_FIELDS, by length    *)
(* induction and BAS6PAUX_FIELDS_EX), the splitlines length lemmas (the     *)
(* first line of splitlines, BAS6PAUX_splitlines_EX, and                    *)
(* BAS6PAUX_LENGTH_splitlines), isPREFIX_dropUntilIncl_LENGTH_FILTER and     *)
(* the SEG/prefix lemmas (TAKE forms instead of length inductions),          *)
(* forwardFD_lineForwardFD_not_in_buffer (BAS6PAUX_LENGTH_takeUntilIncl).    *)
(*                                                                           *)
(* CF layer: the specifications input_aux_w_content_spec,                   *)
(* input_aux_spec, input_spec and print_list_spec, with HOL4's statements   *)
(* and HOL4's tactic scripts                                                *)
(* step by step with the CF tools; each local difference from HOL4's step  *)
(* has a comment at the step (mostly the kit's arithmetic).  Its helpers    *)
(* have the prefix BAS6TAUX_ (the section                                   *)
(* before input_aux_w_content_spec).  Every spec is registered for xapp     *)
(* with cf_save_spec (HOL4 save_thm).                                       *)
(* ========================================================================= *)

needs "basis/TextIOProof_p3.ml";;
needs "characteristic/xcf_lib.ml";;
needs "characteristic/cfTacticsLib.ml";;
needs "characteristic/cfLetAutoLib.ml";;

type_invention_error := true;;

translation_extends "TextIOProg";;

(* DROP 1 of a cons (dropUntilIncl is DROP 1 of dropUntil) *)
let BAS6PAUX_DROP1_CONS = prove
 (`!(h:A) t. DROP 1 (CONS h t) = t`,
  REWRITE_TAC[DROP_DEF] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[DROP_0]);;

let FILTER_dropUntilIncl = prove
 (`!ls. (EX P ls ==> FILTER P (dropUntilIncl P ls) = TL (FILTER P (ls:A list))) /\
        (~EX P ls ==> FILTER P (dropUntilIncl P ls) = [])`,
  REWRITE_TAC[dropUntilIncl_def] THEN LIST_INDUCT_TAC THEN
  SIMP[EX; FILTER; dropUntil_def; DROP_DEF] THEN
  QCASES_ON "(P:A->bool) h" THEN SIMP[TL; FILTER; BAS6PAUX_DROP1_CONS]);;

let isPREFIX_FILTER = prove
 (`!ls bs. ls <<= bs ==> FILTER P ls <<= FILTER (P:A->bool) bs`,
  LIST_INDUCT_TAC THEN SIMP[FILTER; isPREFIX_THM] THEN
  GEN_TAC THEN QCASES_ON "bs" THEN SIMP[isPREFIX_THM; FILTER] THEN
  STRIP_TAC THEN RVEQ_TAC THEN COND_CASES_TAC THEN SIMP[isPREFIX_THM]);;

let LENGTH_FILTER_EXISTS = prove
 (`!ls. (EX P ls ==> 0 < LENGTH (FILTER P (ls:A list))) /\
        (~EX P ls ==> LENGTH (FILTER P ls) = 0)`,
  LIST_INDUCT_TAC THEN FS[EX; FILTER; LENGTH] THEN
  COND_CASES_TAC THEN FS[LENGTH; LT_0]);;

let LENGTH_isPREFIX = prove
 (`!ls bs. ls <<= bs ==> LENGTH (ls:A list) <= LENGTH bs`,
  LIST_INDUCT_TAC THEN SIMP[isPREFIX_THM; LENGTH; LE_0] THEN
  GEN_TAC THEN QCASES_ON "bs" THEN SIMP[isPREFIX_THM; LENGTH; LE_SUC]);;

let isPREFIX_dropUntilIncl_LENGTH_FILTER = prove
 (`!ls bs.
     ls <<= dropUntilIncl P bs ==>
     (EX P bs ==> LENGTH (FILTER P ls) < LENGTH (FILTER P (bs:A list))) /\
     (~EX P bs ==> LENGTH (FILTER P ls) = 0)`,
  (* HOL4: completeInduct_on LENGTH ls with a case analysis; here from the  *)
  (* prefix of the filtered lists (isPREFIX_FILTER, FILTER_dropUntilIncl)    *)
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP isPREFIX_FILTER) THEN
  MP_TAC(SPEC `bs:A list` FILTER_dropUntilIncl) THEN
  MP_TAC(SPEC `bs:A list` LENGTH_FILTER_EXISTS) THEN
  ASM_REWRITE_TAC[] THENL
   [DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN(MP_TAC o MATCH_MP LENGTH_isPREFIX) THEN
    SUBGOAL_THEN `~(FILTER P (bs:A list) = [])` (fun th -> SIMP[LENGTH_TL; th]) THENL
     [ASM_MESON_TAC[LENGTH; LT_REFL]; ASM_ARITH_TAC];
    DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN
    SIMP[isPREFIX_NILR; LENGTH]]);;

let isPREFIX_EQ_LENGTH = prove
 (`!ls rs. (LENGTH ls = LENGTH rs /\ ls <<= rs) <=> ls = (rs:A list)`,
  LIST_INDUCT_TAC THEN GEN_TAC THEN QCASES_ON "rs" THEN
  SIMP[LENGTH; isPREFIX_THM; NOT_SUC; SUC_INJ; CONS_11; IS_PREFIX_REFL; NOT_CONS_NIL] THEN
  ASM_MESON_TAC[]);;

let BAS6PAUX_takeUntil_dropUntil = prove
 (`!P (l:A list). APPEND (takeUntil P l) (dropUntil P l) = l`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN SIMP[takeUntil_def; dropUntil_def; APPEND] THEN
  COND_CASES_TAC THEN SIMP[APPEND]);;

let BAS6PAUX_dropUntil_CONS = prove
 (`!P (l:A list). EX P l ==> ?x r. dropUntil P l = CONS x r /\ P x`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[EX; dropUntil_def] THEN
  COND_CASES_TAC THEN SIMP[] THEN ASM_MESON_TAC[]);;

(* the last field of FIELDS P ls is empty exactly when the last character   *)
(* satisfies P (the HOL4 proofs of the next two theorems go through        *)
(* FIELDS_next and FIELDS_full)                                              *)
let BAS6PAUX_NULL_LAST_FIELDS = prove
 (`!P ls. ~(ls = []) ==> (NULL (LAST (FIELDS P ls)) <=> P (LAST ls))`,
  GEN_TAC THEN GEN_TAC THEN WF_INDUCT_TAC `LENGTH (ls:char list)` THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[BAS6PAUX_FIELDS_EX] THEN COND_CASES_TAC THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[LAST; NULL_EQ] THEN
    MP_TAC(ISPECL [`CHR 0`; `ls:char list`] MEM_LAST_NOT_NIL) THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~EX (P:char->bool) ls` THEN
    REWRITE_TAC[GSYM EX_MEM] THEN MESON_TAC[]] THEN
  REWRITE_TAC[LAST; FIELDS_NEQ_NIL] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `x:char` (X_CHOOSE_THEN `r:char list` STRIP_ASSUME_TAC) o
    MATCH_MP BAS6PAUX_dropUntil_CONS) THEN
  MP_TAC(ISPECL [`P:char->bool`; `ls:char list`] BAS6PAUX_takeUntil_dropUntil) THEN
  ASM_REWRITE_TAC[TL] THEN DISCH_TAC THEN
  SUBGOAL_THEN `LAST (ls:char list) = if r = [] then x else LAST r` SUBST1_TAC THENL
   [FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
    REWRITE_TAC[LAST_APPEND; LAST; NOT_CONS_NIL];
    ALL_TAC] THEN
  COND_CASES_TAC THENL [ASM_REWRITE_TAC[FIELDS_def; LAST; NULL]; ALL_TAC] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[IMP_IMP]) THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [SYM th]) THEN
  REWRITE_TAC[LENGTH_APPEND; LENGTH] THEN ARITH_TAC);;

let NULL_LAST_FIELDS_IMPL_P_LAST = prove
 (`!ls. ~(ls = []) ==> (NULL (LAST (FIELDS P ls)) ==> P (LAST ls))`,
  MESON_TAC[BAS6PAUX_NULL_LAST_FIELDS]);;

let P_LAST_IMPL_NULL_LAST_FIELDS = prove
 (`!ls. ~(ls = []) ==> (P (LAST ls) ==> NULL (LAST (FIELDS P ls)))`,
  MESON_TAC[BAS6PAUX_NULL_LAST_FIELDS]);;

let NULL_LAST_FIELDS_THM = prove
 (`!P ls. ~(ls = []) ==> (P (LAST ls) <=> NULL (LAST (FIELDS P ls)))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [SIMP[P_LAST_IMPL_NULL_LAST_FIELDS]; SIMP[NULL_LAST_FIELDS_IMPL_P_LAST]]);;

let EXISTS_dropUntilIncl_right = prove
 (`!P (ls:A list). EX P ls /\ ~P (LAST ls) ==> ~(dropUntilIncl P ls = [])`,
  REWRITE_TAC[dropUntilIncl_def] THEN
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[EX] THEN
  ASM_CASES_TAC `t:A list = []` THEN ASM_REWRITE_TAC[LAST; EX] THENL
   [MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[dropUntil_def] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[BAS6PAUX_DROP1_CONS] THEN ASM_MESON_TAC[]);;

let EXISTS_dropUntilIncl_left = prove
 (`!P (ls:A list). ~(ls = []) /\ ~(dropUntilIncl P ls = []) ==> EX P ls`,
  REWRITE_TAC[dropUntilIncl_def] THEN
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[EX; NOT_CONS_NIL] THEN
  REWRITE_TAC[dropUntil_def] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `t:A list = []` THEN ASM_REWRITE_TAC[dropUntil_def; DROP_DEF] THEN
  ASM_MESON_TAC[]);;

let NOT_EXISTS_FRONT = prove
 (`!ls. EX P ls /\ ~EX P (BUTLAST ls) ==> P (LAST (ls:A list))`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[EX; LAST; BUTLAST] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[EX] THEN
  REWRITE_TAC[DE_MORGAN_THM] THEN REPEAT STRIP_TAC THEN ASM_MESON_TAC[]);;

let EXISTS_FRONT_dropUntilIncl_neq_nil = prove
 (`!ls. ~(ls = []) /\ EX P (BUTLAST ls) ==> ~(dropUntilIncl P (ls:A list) = [])`,
  REWRITE_TAC[dropUntilIncl_def] THEN LIST_INDUCT_TAC THEN REWRITE_TAC[NOT_CONS_NIL] THEN
  ASM_CASES_TAC `t:A list = []` THEN ASM_REWRITE_TAC[BUTLAST; EX] THEN
  REWRITE_TAC[dropUntil_def] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[BAS6PAUX_DROP1_CONS] THEN ASM_MESON_TAC[]);;

let NOT_EXISTS_FRONT_dropUntilIncl_eq_nil = prove
 (`!ls. ~(ls = []) /\ ~EX P (BUTLAST ls) ==> dropUntilIncl P (ls:A list) = []`,
  REWRITE_TAC[dropUntilIncl_def] THEN LIST_INDUCT_TAC THEN REWRITE_TAC[NOT_CONS_NIL] THEN
  ASM_CASES_TAC `t:A list = []` THEN ASM_REWRITE_TAC[BUTLAST; EX; DE_MORGAN_THM] THEN
  REWRITE_TAC[dropUntil_def] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[BAS6PAUX_DROP1_CONS; dropUntil_def; DROP_DEF] THEN ASM_MESON_TAC[]);;

let NOT_EXISTS_FRONT_takeUntil_eq_FRONT = prove
 (`!ls. EX P ls /\ ~EX P (BUTLAST ls) ==> takeUntil P (ls:A list) = BUTLAST ls`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[EX] THEN
  ASM_CASES_TAC `t:A list = []` THEN ASM_REWRITE_TAC[BUTLAST; EX; takeUntil_def] THENL
   [MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[DE_MORGAN_THM] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[CONS_11] THEN
  ASM_MESON_TAC[]);;

let NOT_EXISTS_FRONT_takeUntilIncl_eq_FRONT_LAST = prove
 (`!ls. EX P ls /\ ~EX P (BUTLAST ls) ==>
        takeUntilIncl P (ls:A list) = APPEND (BUTLAST ls) [LAST ls]`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[EX] THEN
  ASM_CASES_TAC `t:A list = []` THEN
  ASM_REWRITE_TAC[BUTLAST; LAST; EX; takeUntilIncl_def; APPEND] THENL
   [MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[DE_MORGAN_THM] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[CONS_11] THEN
  ASM_MESON_TAC[]);;

let EXISTS_takeUntilIncl_APPEND_takeUntil_EL = prove
 (`!ls. EX P ls ==>
        takeUntilIncl P (ls:A list) =
          APPEND (takeUntil P ls) [EL (LENGTH (takeUntil P ls)) ls] /\
        P (EL (LENGTH (takeUntil P ls)) ls)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[EX; takeUntilIncl_def; takeUntil_def] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[APPEND; LENGTH; EL; HD; TL] THEN
  ASM_MESON_TAC[CONS_11]);;

let EXISTS_FRONT_dropUntilIncl_thm = prove
 (`!P (ls:A list). ~(ls = []) ==> (EX P (BUTLAST ls) <=> ~(dropUntilIncl P ls = []))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [ASM_MESON_TAC[EXISTS_FRONT_dropUntilIncl_neq_nil];
    ASM_MESON_TAC[NOT_EXISTS_FRONT_dropUntilIncl_eq_nil]]);;

let EXISTS_FRONT_LAST_dropUntilIncl_eq = prove
 (`!P (ls:A list). ~(ls = []) /\ EX P (BUTLAST ls) ==> LAST (dropUntilIncl P ls) = LAST ls`,
  REWRITE_TAC[dropUntilIncl_def] THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[NOT_CONS_NIL] THEN
  ASM_CASES_TAC `t:A list = []` THEN ASM_REWRITE_TAC[BUTLAST; LAST; EX] THEN
  REWRITE_TAC[dropUntil_def] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[BAS6PAUX_DROP1_CONS] THEN ASM_MESON_TAC[]);;

let LENGTH_FILTER_dropUntilIncl_one_less = prove
 (`!ls. ~(ls = []) /\ EX P (BUTLAST ls) ==>
        LENGTH (FILTER P (dropUntilIncl P ls)) = LENGTH (FILTER P (ls:A list)) - 1`,
  REWRITE_TAC[dropUntilIncl_def] THEN LIST_INDUCT_TAC THEN REWRITE_TAC[NOT_CONS_NIL] THEN
  ASM_CASES_TAC `t:A list = []` THEN ASM_REWRITE_TAC[BUTLAST; EX; FILTER] THEN
  REWRITE_TAC[dropUntil_def] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[BAS6PAUX_DROP1_CONS; LENGTH; SUC_SUB1] THEN ASM_MESON_TAC[]);;

let LENGTH_FILTER_dropUntilIncl = prove
 (`!ls. ~(ls = []) /\ EX P (BUTLAST ls) ==>
        LENGTH (FILTER P (dropUntilIncl P ls)) < LENGTH (FILTER P (ls:A list))`,
  (* HOL4: completeInduct_on LENGTH ls; here from the _one_less version   *)
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `ls:A list` LENGTH_FILTER_dropUntilIncl_one_less) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC(ARITH_RULE `0 < n ==> n - 1 < n`) THEN
  MP_TAC(SPEC `ls:A list` LENGTH_FILTER_EXISTS) THEN
  SUBGOAL_THEN `EX P (ls:A list)` (fun th -> SIMP[th]) THEN
  ASM_MESON_TAC[APPEND_BUTLAST_LAST; EXISTS_APPEND]);;

let NOT_EXISTS_FRONT_FILTER = prove
 (`!ls. ~(ls = []) /\ ~EX P (BUTLAST ls) /\ EX P ls ==> FILTER P (ls:A list) = [LAST ls]`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[NOT_CONS_NIL] THEN
  ASM_CASES_TAC `t:A list = []` THEN ASM_REWRITE_TAC[BUTLAST; LAST; EX; FILTER] THENL
   [MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[DE_MORGAN_THM] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[]);;

(* dropUntilIncl is the tail of dropUntil when an element satisfies P *)
let BAS6PAUX_dropUntilIncl_TL = prove
 (`!P (l:A list). EX P l ==> dropUntilIncl P l = TL (dropUntil P l)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `r:A list` STRIP_ASSUME_TAC) o
    MATCH_MP BAS6PAUX_dropUntil_CONS) THEN
  ASM_REWRITE_TAC[dropUntilIncl_def; BAS6PAUX_DROP1_CONS; TL]);;

let LENGTH_splitlines_dropUntilIncl = prove
 (`!ls (n:B).
     EX ((=) (CHR 10)) ls ==>
     LENGTH (splitlines (dropUntilIncl ((=) (CHR 10)) ls)) < LENGTH (splitlines ls)`,
  (* HOL4: completeInduct_on LENGTH ls through LENGTH_splitlines and the     *)
  (* FRONT/LAST lemmas; here splitlines ls is the first line followed by     *)
  (* splitlines (dropUntilIncl ..) (BAS6PAUX_splitlines_EX)                 *)
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV)
    [MATCH_MP BAS6PAUX_splitlines_EX th]) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP BAS6PAUX_dropUntilIncl_TL th]) THEN
  REWRITE_TAC[LENGTH] THEN ARITH_TAC);;

let LENGTH_splitlines_dropUntilIncl_one_less = prove
 (`!ls (n:B).
     EX ((=) (CHR 10)) ls ==>
     LENGTH (splitlines (dropUntilIncl ((=) (CHR 10)) ls)) = LENGTH (splitlines ls) - 1`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV o RAND_CONV)
    [MATCH_MP BAS6PAUX_splitlines_EX th]) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP BAS6PAUX_dropUntilIncl_TL th]) THEN
  REWRITE_TAC[LENGTH] THEN ARITH_TAC);;

let DROP_LENGTH_takeUntil_eq_dropUntil = prove
 (`!ls. DROP (LENGTH (takeUntil P ls)) ls = dropUntil P (ls:A list)`,
  REWRITE_TAC[GSYM BAS6PAUX_dropUntil_DROP]);;

let LENGTH_splitlines_append_exists_r = prove
 (`!ls rs. ~EX ((=) (CHR 10)) ls /\ EX ((=) (CHR 10)) rs ==>
           LENGTH (splitlines (APPEND ls rs)) = LENGTH (splitlines rs)`,
  (* HOL4: completeInduct_on LENGTH ls through splitlines_append_not_exists_l *)
  (* and LENGTH_splitlines_dropUntilIncl_one_less; here both first lines     *)
  (* are followed by the same lines (splitlines_append_exists_r)              *)
  REPEAT STRIP_TAC THEN
  MP_TAC(INST [`rs:char list`,`r:char list`] (SPEC `ls:char list` splitlines_append_exists_r)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP splitlines_takeUntil_exists) THEN
  REWRITE_TAC[LENGTH]);;

(* the number of lines of a nonempty string: its newlines, and one more if *)
(* it does not end with a newline (LENGTH_splitlines, NULL_LAST_FIELDS)     *)
let BAS6PAUX_LENGTH_splitlines = prove
 (`!l. ~(l = []) ==>
       LENGTH (splitlines l) =
       LENGTH (FILTER ((=) (CHR 10)) l) + (if LAST l = CHR 10 then 0 else 1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `l:char list` LENGTH_splitlines) THEN
  MP_TAC(ISPECL [`(=) (CHR 10)`; `l:char list`] BAS6PAUX_NULL_LAST_FIELDS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN COND_CASES_TAC THEN SIMP[ADD_CLAUSES]);;

let LENGTH_splitlines_append_same = prove
 (`!ls rs.
     ~(ls = []) /\ LAST ls = LAST rs /\
     LENGTH (splitlines ls) < LENGTH (splitlines rs) ==>
     LENGTH (splitlines (APPEND ls xs)) < LENGTH (splitlines (APPEND rs xs))`,
  (* HOL4: the cases of the last character of xs with NULL_LAST_FIELDS_THM   *)
  (* and LENGTH_splitlines; here BAS6PAUX_LENGTH_splitlines                  *)
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `xs:char list = []` THEN
  ASM_REWRITE_TAC[APPEND_NIL] THEN
  SUBGOAL_THEN `~(rs:char list = [])` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `LENGTH (splitlines ls) < LENGTH (splitlines ([]:char list))` THEN
    REWRITE_TAC[splitlines_nil; LENGTH] THEN ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `LENGTH (splitlines ls) < LENGTH (splitlines (rs:char list))` THEN
  SIMP[BAS6PAUX_LENGTH_splitlines; APPEND_EQ_NIL; LAST_APPEND; FILTER_APPEND;
           LENGTH_APPEND] THEN
  ARITH_TAC);;

let dropUntilIncl_eq_TL_dropUntil = prove
 (`!ls. ~(dropUntil P ls = []) ==> dropUntilIncl P (ls:A list) = TL (dropUntil P ls)`,
  GEN_TAC THEN REWRITE_TAC[dropUntilIncl_def] THEN
  SPEC_TAC(`dropUntil P (ls:A list)`, `d:A list`) THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[NOT_CONS_NIL; BAS6PAUX_DROP1_CONS; TL]);;

let DROP_SUC_DROP_1_DROP = prove
 (`!(ls:A list) n. DROP (SUC n) ls = DROP 1 (DROP n ls)`,
  REWRITE_TAC[ADD1; DROP_DROP_T] THEN REWRITE_TAC[ADD_SYM]);;

let isPREFIX_TAKE_LENGTH = prove
 (`!ls rs. ls <<= rs <=> ls = TAKE (LENGTH ls) (rs:A list) /\ LENGTH ls <= LENGTH rs`,
  LIST_INDUCT_TAC THEN GEN_TAC THEN QCASES_ON "rs" THEN
  SIMP[isPREFIX_THM; TAKE_DEF; LENGTH; LE_0; NOT_CONS_NIL; NOT_SUC; SUC_SUB1;
           CONS_11; LE_SUC; ARITH_RULE `~(SUC n <= 0)`] THEN
  MESON_TAC[]);;

let isPREFIX_LENGTH_LEQ = prove
 (`!ls rs. ls <<= rs ==> LENGTH ls <= LENGTH (rs:A list)`,
  REWRITE_TAC[LENGTH_isPREFIX]);;

let isPREFIX_SEG = prove
 (`!ls rs. ls <<= rs <=> ls = SEG (LENGTH ls) 0 (rs:A list) /\ LENGTH ls <= LENGTH rs`,
  REWRITE_TAC[isPREFIX_TAKE_LENGTH; SEG_DEF; DROP_0]);;

let dropUntilIncl_takeUntilIncl = prove
 (`!ls. dropUntilIncl P ls = DROP (LENGTH (takeUntilIncl P ls)) (ls:A list)`,
  REWRITE_TAC[dropUntilIncl_def] THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[dropUntil_def; takeUntilIncl_def; LENGTH; DROP_DEF] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[BAS6PAUX_DROP1_CONS; LENGTH; NOT_SUC; SUC_SUB1] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[DROP_0]);;

let SEG_dropUntilIncl_SEG_takeUntilIncl = prove
 (`!ls. SEG n 0 (dropUntilIncl P ls) = SEG n (LENGTH (takeUntilIncl P ls)) (ls:A list)`,
  REWRITE_TAC[SEG_DEF; DROP_0; GSYM dropUntilIncl_takeUntilIncl]);;

let isPREFIX_dropUntilIncl_eq_SEG_LENGTH_takeUntilIncl = prove
 (`!ls rs. ls <<= dropUntilIncl P rs ==>
           ls = SEG (LENGTH ls) (LENGTH (takeUntilIncl P rs)) (rs:A list)`,
  (* HOL4: completeInduct_on LENGTH ls; here by the TAKE form of prefixes *)
  REWRITE_TAC[isPREFIX_TAKE_LENGTH; SEG_DEF; GSYM dropUntilIncl_takeUntilIncl] THEN
  MESON_TAC[]);;

let SEG_APPEND_part_of_DROP = prove
 (`!ls n k. ~(ls = []) /\ n + k <= LENGTH ls ==>
            APPEND (SEG n k ls) (DROP (n + k) ls) = DROP k (ls:A list)`,
  REWRITE_TAC[SEG_DEF; GSYM DROP_DROP_T; TAKE_DROP]);;

let isPREFIX_MAP = prove
 (`!ls rs. ls <<= rs ==> MAP (f:A->B) ls <<= MAP f rs`,
  LIST_INDUCT_TAC THEN GEN_TAC THEN QCASES_ON "rs" THEN
  SIMP[isPREFIX_THM; MAP; NOT_CONS_NIL; CONS_11]);;

let LENGTH_takeUntilIncl_DROP_PREFIX = prove
 (`!ls xs. ~EX P xs /\ xs <<= ls ==>
           LENGTH (takeUntilIncl P (DROP (LENGTH xs) ls)) =
           LENGTH (DROP (LENGTH xs) (takeUntilIncl P (ls:A list)))`,
  LIST_INDUCT_TAC THEN GEN_TAC THEN QCASES_ON "xs" THEN
  SIMP[isPREFIX_THM; EX; LENGTH; DROP_DEF; takeUntilIncl_def; NOT_SUC; SUC_SUB1;
       DROP_0; LENGTH_DROP] THEN
  REWRITE_TAC[DE_MORGAN_THM] THEN STRIP_TAC THEN RVEQ_TAC THEN
  ASM_REWRITE_TAC[LENGTH] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a1:A list`) THEN ASM_REWRITE_TAC[LENGTH_DROP] THEN ARITH_TAC);;

let takeUntilIncl_eq_takeUntil_append = prove
 (`!ls c. EX ((=) c) ls /\ (=) c a ==>
          takeUntilIncl ((=) c) ls = APPEND (takeUntil ((=) c) ls) [a:A]`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[EX; takeUntilIncl_def; takeUntil_def] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN SIMP[APPEND] THEN ASM_MESON_TAC[]);;

(* the length of takeUntilIncl: one more than takeUntil when an element     *)
(* satisfies P (the HOL4 proof of the next theorem uses                     *)
(* LENGTH_takeUntil_takeUntilIncl and the cases of EXISTS)                  *)
let BAS6PAUX_LENGTH_takeUntilIncl = prove
 (`!P (l:A list).
     LENGTH (takeUntilIncl P l) =
     LENGTH (takeUntil P l) + (if NULL (dropUntil P l) then 0 else 1)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[takeUntilIncl_def; takeUntil_def; dropUntil_def; LENGTH; NULL; ADD_CLAUSES] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[LENGTH; NULL] THEN ARITH_TAC);;

let forwardFD_lineForwardFD_not_in_buffer = prove
 (`!buff fs fd extra.
     fsFFI_get_file_content fs fd = SOME (content,pos) /\
     (extra <<= dropUntilIncl ((=) (word 10:byte))
                  (MAP ((word:num->byte) o ORD) (DROP pos content)) \/
      extra = []) /\
     ~EX ((=) (word 10:byte)) buff ==>
     forwardFD fs fd (LENGTH extra + LENGTH (takeUntilIncl ((=) (CHR 10)) (DROP pos content))) =
     TextIOProof_lineForwardFD buff fs fd extra`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_REWRITE_TAC[TextIOProof_lineForwardFD_def] THEN CAKE_REWRITE_TAC[] THEN
  COND_CASES_TAC THENL
   [REWRITE_TAC[SPLITP_takeUntil_dropUntil] THEN CAKE_REWRITE_TAC[] THEN AP_TERM_TAC THEN
    REWRITE_TAC[BAS6PAUX_LENGTH_takeUntilIncl; ADD_ASSOC];
    ALL_TAC] THEN
  SUBGOAL_THEN `DROP pos (content:char list) = []` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC DROP_LENGTH_TOO_LONG THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `extra:byte list = []` SUBST1_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_disj o concl)) THEN
    REWRITE_TAC[MAP; dropUntilIncl_def; dropUntil_def; DROP_DEF; isPREFIX_NILR];
    REWRITE_TAC[LENGTH; takeUntilIncl_def; ADD_CLAUSES; forwardFD_0]]);;

(* Helpers of the CF theorems (prefix BAS6TAUX_)                             *)

(* HOL4's imp_res_tac takes a theorem !xs. A <=> B in its RES_CANON form,    *)
(* the implications !xs. A ==> B and !xs. B ==> A; the kit's IMP_RES_TAC     *)
(* resolves implications only (an iff adds nothing; BAS6SAUX_IFF_RES_CANON   *)
(* is the same for !xs. A ==> (B <=> C))                                     *)
let BAS6TAUX_EQ_RES_CANON (th:thm) : thm =
  let lr,rl = EQ_IMP_RULE (SPEC_ALL th) in
  CONJ (GEN_ALL lr) (GEN_ALL rl);;

(* HOL4 listTheory's TAKE_TAKE_MIN (in neither HOL Light nor src/hol4; the   *)
(* word_to_stackProof lemma of that name has MIN m n)                        *)
let BAS6TAUX_TAKE_TAKE_MIN = prove
 (`!m n (l:A list). TAKE n (TAKE m l) = TAKE (MIN n m) l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MIN] THEN COND_CASES_TAC THENL
   [ASM_SIMP_TAC[TAKE_TAKE_T];
    MATCH_MP_TAC TAKE_LENGTH_TOO_LONG THEN REWRITE_TAC[LENGTH_TAKE_EQ_MIN] THEN
    POP_ASSUM MP_TAC THEN ARITH_TAC]);;

(* input_aux_w_content_spec (HOL4 lines 5063-5090) *)
(* HOL4's script step by step *)
let input_aux_w_content_spec = prove
 (`!len lenv outbuf is.
     ml_NUM len lenv /\ ml_NUM off offv /\ len + off <= LENGTH outcont /\
     len <= LENGTH bactive ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       TextIO_input_aux_v [is; outbuf; offv; lenv]
       (cf_W8ARRAY outbuf outcont STAR
        TextIOProof_INSTREAM_BUFFERED_BL_FD bcontent bactive fd is)
       (POSTv nReadv. set_sep_cond (ml_NUM len nReadv) STAR
          cf_W8ARRAY outbuf (insert_atI (TAKE len bactive) off outcont) STAR
          TextIOProof_INSTREAM_BUFFERED_BL_FD bcontent (DROP len bactive) fd is)`,
  (* rpt strip_tac \\ xcf_with_def TextIO_input_aux_v_def *)
  REPEAT STRIP_TAC THEN xcf_with_def (ml_prog_fetch "TextIO_input_aux_v_def") THEN
  (* fs[INSTREAM_BUFFERED_BL_FD_def, REF_NUM_def] \\ xpull *)
  RFS[ARITH_LIN_ss; TextIOProof_INSTREAM_BUFFERED_BL_FD_def; REF_NUM_def] THEN xpull THEN
  (* xmatch \\ xlet_auto >- xsimpl *)
  xmatch THEN (xlet_auto THENL [xsimpl; ALL_TAC]) THEN
  (* fs[instream_buffered_inv_def] *)
  RFS[ARITH_LIN_ss; instream_buffered_inv_def] THEN
  (* xlet_auto >-xsimpl (three times) *)
  REPLICATE_TAC 3 (xlet_auto THENL [xsimpl; ALL_TAC]) THEN
  (* xvar \\ xsimpl *)
  xvar THEN xsimpl THEN
  (* map_every qexists_tac [`r+len`,`w`] \\ fs[] *)
  MAP_EVERY QEXISTS_TAC ["r + len"; "w"] THEN RFS[ARITH_LIN_ss] THEN
  (* conj_tac >-(simp[DROP_SEG, TAKE_SEG] \\ simp[SEG_SEG])                *)
  (*          >-(fs[DROP_NIL,insert_atI_def] \\ simp[DROP_SEG, TAKE_SEG] \\ *)
  (*             simp[SEG_SEG])  (HOL4 rich_list's SEG_SEG: CFT3AUX_SEG_SEG) *)
  CONJ_TAC THENL
   [SIMP[ARITH_LIN_ss; DROP_SEG; TAKE_SEG] THEN SIMP[ARITH_LIN_ss; CFT3AUX_SEG_SEG];
    RFS[ARITH_LIN_ss; DROP_NIL; insert_atI_def] THEN SIMP[ARITH_LIN_ss; DROP_SEG; TAKE_SEG] THEN
    SIMP[ARITH_LIN_ss; CFT3AUX_SEG_SEG]]);;
let _ = cf_save_spec "TextIOProof" "input_aux_w_content_spec" input_aux_w_content_spec;;

(* input_aux_spec (HOL4 lines 5092-5119) *)
(* HOL4's script step by step *)
let input_aux_spec = prove
 (`!len lenv outbuf is.
     ml_NUM len lenv /\ ml_NUM off offv /\ len + off <= LENGTH outcont /\
     len <= LENGTH bactive ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       TextIO_input_aux_v [is; outbuf; offv; lenv]
       (cf_W8ARRAY outbuf outcont STAR
        TextIOProof_INSTREAM_BUFFERED_FD bactive fd is)
       (POSTv nReadv. set_sep_cond (ml_NUM len nReadv) STAR
          cf_W8ARRAY outbuf (insert_atI (TAKE len bactive) off outcont) STAR
          TextIOProof_INSTREAM_BUFFERED_FD (DROP len bactive) fd is)`,
  (* rpt strip_tac \\ xcf_with_def TextIO_input_aux_v_def *)
  REPEAT STRIP_TAC THEN xcf_with_def (ml_prog_fetch "TextIO_input_aux_v_def") THEN
  (* fs[INSTREAM_BUFFERED_FD_def, REF_NUM_def] \\ xpull *)
  RFS[ARITH_LIN_ss; TextIOProof_INSTREAM_BUFFERED_FD_def; REF_NUM_def] THEN xpull THEN
  (* xmatch \\ xlet_auto >- xsimpl *)
  xmatch THEN (xlet_auto THENL [xsimpl; ALL_TAC]) THEN
  (* fs[instream_buffered_inv_def] *)
  RFS[ARITH_LIN_ss; instream_buffered_inv_def] THEN
  (* xlet_auto >-xsimpl (three times) *)
  REPLICATE_TAC 3 (xlet_auto THENL [xsimpl; ALL_TAC]) THEN
  (* xvar \\ xsimpl *)
  xvar THEN xsimpl THEN
  (* map_every qexists_tac [`r+len`,`w`] \\ fs[] *)
  MAP_EVERY QEXISTS_TAC ["r + len"; "w"] THEN RFS[ARITH_LIN_ss] THEN
  (* conj_tac >-(simp[DROP_SEG, TAKE_SEG] \\ simp[SEG_SEG])                *)
  (*          >-(fs[DROP_NIL,insert_atI_def] \\ simp[DROP_SEG, TAKE_SEG] \\ *)
  (*             simp[SEG_SEG])  (HOL4 rich_list's SEG_SEG: CFT3AUX_SEG_SEG) *)
  CONJ_TAC THENL
   [SIMP[ARITH_LIN_ss; DROP_SEG; TAKE_SEG] THEN SIMP[ARITH_LIN_ss; CFT3AUX_SEG_SEG];
    RFS[ARITH_LIN_ss; DROP_NIL; insert_atI_def] THEN SIMP[ARITH_LIN_ss; DROP_SEG; TAKE_SEG] THEN
    SIMP[ARITH_LIN_ss; CFT3AUX_SEG_SEG]]);;
let _ = cf_save_spec "TextIOProof" "input_aux_spec" input_aux_spec;;

(* input_spec (HOL4 lines 5121-5472) *)
(* HOL4's script step by step.  Local workarounds: the kit's                 *)
(* ARITH_LIN_ss does not decide a linear fact from two assumptions as        *)
(* HOL4's ARITH_ss does, nor discharge such side conditions of conditional   *)
(* rewrites: there ASM_ARITH_TAC follows HOL4's fs, and the                  *)
(* list equations that HOL4's last fs of a case proves are closed by hand    *)
(* (close_tac and the steps after the fs); HOL4's facts stated in its simp   *)
(* normal form (the counts of raw_input, the MIN facts) are stated in the    *)
(* kit's form; HOL4's script has the input_aux branch after reverse xif      *)
(* twice and four xlet_auto before the second input_aux, where the CF tools  *)
(* give two goals and three lets (one copy, three steps);                    *)
(* imp_res_tac with an iff is BAS6TAUX_EQ_RES_CANON; HOL4's names of the     *)
(* pulled variables x'3' and x' are x''' and x' here, x'' and x'''' in the   *)
(* first branch (see there), and its v_6 is v''''''                          *)
let input_spec = prove
 (`!fd (fdv:A) fs content pos off offv req reqv buf bufv bactive (pbactive:B).
     ml_NUM off offv /\ ml_NUM req reqv /\
     fsFFI_get_file_content fs fd = SOME (content,pos) ==>
     get_mode fs fd = SOME ReadMode ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       TextIO_input_v [is; bufv; offv; reqv]
       (STDIO fs STAR cf_W8ARRAY bufv buf STAR TextIOProof_INSTREAM_BUFFERED_FD bactive fd is)
       (POSTve
         (\nv. SEP_EXISTS pbactive.
            set_sep_cond (ml_NUM (MIN req ((LENGTH content - pos) + LENGTH bactive)) nv /\
                          req + off <= LENGTH buf) STAR
            TextIOProof_INSTREAM_BUFFERED_FD pbactive fd is STAR
            cf_W8ARRAY bufv
              (insert_atI (APPEND (TAKE req bactive)
                                  (TAKE (req - LENGTH bactive)
                                        (DROP pos (MAP (word o ORD) content))))
                          off buf) STAR
            STDIO (fsFFI_fsupdate fs fd 0
                     (MIN (((req + LENGTH pbactive) - LENGTH bactive) + pos)
                          (MAX pos (LENGTH content)))
                     content))
         (\e. set_sep_cond (IllegalArgument_exn e /\ LENGTH buf < req + off) STAR
              STDIO fs STAR cf_W8ARRAY bufv buf STAR
              TextIOProof_INSTREAM_BUFFERED_FD bactive fd is))`,
  let close_tac =
    (* the list equation HOL4's last fs proves: the two DROPs of the copied   *)
    (* parts are empty and the offsets of the last DROP agree (by hand: the   *)
    (* side conditions need the context)                                       *)
    SUBGOAL_THEN `LENGTH (TAKE (w - r) (DROP r (bcontent:byte list))) = w - r` ASSUME_TAC THENL
     [MATCH_MP_TAC LENGTH_TAKE THEN REWRITE_TAC[LENGTH_DROP] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `DROP (off + req) (TAKE off (buf:byte list)) = []` SUBST1_TAC THENL
     [REWRITE_TAC[DROP_NIL; LENGTH_TAKE_EQ_MIN] THEN ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `DROP req (TAKE (w - r) (DROP r (bcontent:byte list))) = []` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[DROP_NIL]; ALL_TAC] THEN
    ASM_REWRITE_TAC[APPEND; DROP_DROP_T] THEN AP_THM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC in
  (* rpt strip_tac \\ xcf_with_def TextIO_input_v_def \\                            *)
  (* fs[INSTREAM_BUFFERED_FD_def, REF_NUM_def] \\ xpull \\ xmatch \\                 *)
  (* xlet_auto >- xsimpl \\ xlet_auto >- xsimpl \\ fs[NUM_def] \\ xlet_auto >- xsimpl \\ *)
  (* xlet_auto >- xsimpl \\ xlet_auto >- (xsimpl \\ qexists_tac `buf` \\ xsimpl) \\    *)
  (* xlet_auto >- xsimpl \\ fs[GSYM NUM_def] \\ fs[instream_buffered_inv_def] \\       *)
  (* `INT (&(w-r)) iv` by rfs[INT_OF_NUM_SUBS_2] \\ rfs[GSYM NUM_def] \\ xif           *)
  REPEAT STRIP_TAC THEN xcf_with_def (ml_prog_fetch "TextIO_input_v_def") THEN
  RFS[ARITH_LIN_ss; TextIOProof_INSTREAM_BUFFERED_FD_def; REF_NUM_def] THEN xpull THEN xmatch THEN
  (xlet_auto THENL [xsimpl; ALL_TAC]) THEN (xlet_auto THENL [xsimpl; ALL_TAC]) THEN
  RFS[ARITH_LIN_ss; ml_NUM_def] THEN (xlet_auto THENL [xsimpl; ALL_TAC]) THEN
  (xlet_auto THENL [xsimpl; ALL_TAC]) THEN
  (xlet_auto THENL [xsimpl THEN QEXISTS_TAC "buf" THEN xsimpl; ALL_TAC]) THEN
  (xlet_auto THENL [xsimpl; ALL_TAC]) THEN RFS[ARITH_LIN_ss; GSYM ml_NUM_def] THEN
  RFS[ARITH_LIN_ss; instream_buffered_inv_def] THEN
  QBY "ml_INT (&(w - r)) iv" (FS[ARITH_LIN_ss; INT_OF_NUM_SUBS_2]) THEN
  FS[ARITH_LIN_ss; GSYM ml_NUM_def] THEN
  xif THENL
   [(* >-(xlet_auto >- (xcon >> xsimpl) \\ xraise \\ xsimpl \\                    *)
    (* map_every qexists_tac [`r`,`w`] \\ simp[IllegalArgument_exn_def])          *)
    (xlet_auto THENL [xcon THEN xsimpl; ALL_TAC]) THEN xraise THEN xsimpl THEN
    MAP_EVERY QEXISTS_TAC ["r"; "w"] THEN SIMP[ARITH_LIN_ss; IllegalArgument_exn_def];
    ALL_TAC] THEN
  (* \\ xlet_auto >- xsimpl \\ xlet_auto >- xsimpl \\ xlet_auto >- xsimpl \\ xif      *)
  (xlet_auto THENL [xsimpl; ALL_TAC]) THEN (xlet_auto THENL [xsimpl; ALL_TAC]) THEN
  (xlet_auto THENL [xsimpl; ALL_TAC]) THEN
  xif THENL
   [(* >-(`w-r <= LENGTH bactive` by fs[LENGTH_TAKE] \\                            *)
    (* `LENGTH bactive <= LENGTH bcontent - 4` by fs[LENGTH_TAKE] \\                 *)
    (* ` w <= r + LENGTH (TAKE (w - r) (DROP r bcontent))` by fs[LENGTH_TAKE] \\     *)
    (* `w-r <= LENGTH bcontent - 4` by fs[] \\ `LENGTH bcontent - 4 < req` by         *)
    (* (fs[INT_SUB_CALCULATE, INT_ADD_CALCULATE] \\ rfs[]) \\ `w-r <= req` by fs[] \\ *)
    (* `w-r + off <= LENGTH buf` by fs[]                                              *)
    QBY "w - r <= LENGTH (bactive:byte list)" (RFS[ARITH_LIN_ss; LENGTH_TAKE]) THEN
    QBY "LENGTH (bactive:byte list) <= LENGTH (bcontent:byte list) - 4"
      (RFS[ARITH_LIN_ss; LENGTH_TAKE]) THEN
    QBY "w <= r + LENGTH (TAKE (w - r) (DROP r (bcontent:byte list)))"
      (RFS[ARITH_LIN_ss; LENGTH_TAKE]) THEN
    QBY "w - r <= LENGTH (bcontent:byte list) - 4" (RFS[ARITH_LIN_ss]) THEN
    QBY "LENGTH (bcontent:byte list) - 4 < req"
      (RFS[ARITH_LIN_ss; INT_SUB; CFT3AUX_INT_ADD_CALCULATE] THEN FS[ARITH_LIN_ss]) THEN
    QBY "w - r <= req" (RFS[ARITH_LIN_ss]) THEN
    QBY "w - r + off <= LENGTH (buf:byte list)" (RFS[ARITH_LIN_ss]) THEN
    (* xlet `POSTv dc. W8ARRAY bufv (insert_atI (TAKE (w-r) bactive) off buf) STAR    *)
    (* INSTREAM_BUFFERED_FD (DROP (w-r) bactive) fd is STAR STDIO fs`                 *)
    (* >-(xapp \\ fs[INSTREAM_BUFFERED_def,INSTREAM_BUFFERED_FD_def,                  *)
    (* instream_buffered_inv_def] \\ xsimpl \\ fs[PULL_EXISTS] \\                     *)
    (* CONV_TAC(RESORT_EXISTS_CONV List.rev) \\                                       *)
    (* map_every qexists_tac [`w`,`r`,`fd`, `(w-r)`, `off`] \\ fs[REF_NUM_def] \\     *)
    (* xsimpl \\ fs[INSTREAM_BUFFERED_FD_def, REF_NUM_def, instream_buffered_inv_def] *)
    (* \\ rpt strip_tac \\ xsimpl \\ qexists_tac `x'3'` \\ `x'3' = x'` by fs[] \\    *)
    (* rveq \\ xsimpl \\ qexists_tac `x'` \\ xsimpl): HOL4's fs after the second      *)
    (* fs[REF_NUM_def] proves 4 <= w from 4 <= r and r <= w (ARITH_ss with the       *)
    (* context; the kit's ARITH_LIN_ss does not), here ASM_ARITH_TAC;                 *)
    (* HOL4's x'3' and x' (the pulled read and write positions) are x'' and x''''    *)
    (* (the CF tools' names do not reach HOL4's: the                                 *)
    (* kit's RFS[PULL_EXISTS] renames the spec's binders when it unwinds bactive')   *)
    xlet "POSTv dc. cf_W8ARRAY bufv (insert_atI (TAKE (w - r) bactive) off buf) STAR TextIOProof_INSTREAM_BUFFERED_FD (DROP (w - r) bactive) fd is STAR STDIO fs" THENL
     [xapp THEN
      RFS[ARITH_LIN_ss; TextIOProof_INSTREAM_BUFFERED_def; TextIOProof_INSTREAM_BUFFERED_FD_def;
          instream_buffered_inv_def] THEN xsimpl THEN
      RFS[ARITH_LIN_ss; PULL_EXISTS] THEN CONV_TAC (BAS6SAUX_RESORT_EXISTS_CONV rev) THEN
      MAP_EVERY QEXISTS_TAC ["w"; "r"; "fd"; "w - r"; "off"] THEN
      RFS[ARITH_LIN_ss; REF_NUM_def] THEN xsimpl THEN
      RFS[ARITH_LIN_ss; TextIOProof_INSTREAM_BUFFERED_FD_def; REF_NUM_def; instream_buffered_inv_def] THEN
      CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      REPEAT STRIP_TAC THEN xsimpl THEN QEXISTS_TAC "x''" THEN QBY "x'' = x''''" (RFS[ARITH_LIN_ss]) THEN
      RVEQ_TAC THEN xsimpl THEN QEXISTS_TAC "x''''" THEN xsimpl;
      ALL_TAC] THEN
    (* \\ xlet_auto >- xsimpl \\ xlet_auto >- xsimpl \\                                *)
    (* xlet_auto_spec (SOME raw_input_spec) \\ simp[insert_atI_def] \\ xsimpl \\         *)
    (* fs[INT_SUB_CALCULATE, INT_ADD_CALCULATE] \\                                       *)
    (* fs[INSTREAM_BUFFERED_FD_def, REF_NUM_def,instream_buffered_inv_def] \\ xpull \\  *)
    (* xapp \\ xsimpl \\ fs[NUM_def] \\ asm_exists_tac \\ qexists_tac `&(w-r)` \\ fs[]  *)
    (* \\ rpt strip_tac                                                                   *)
    (xlet_auto THENL [xsimpl; ALL_TAC]) THEN (xlet_auto THENL [xsimpl; ALL_TAC]) THEN
    xlet_auto_spec (Some raw_input_spec) THEN SIMP[ARITH_LIN_ss; insert_atI_def] THEN xsimpl THEN
    RFS[ARITH_LIN_ss; INT_SUB; CFT3AUX_INT_ADD_CALCULATE] THEN
    RFS[ARITH_LIN_ss; TextIOProof_INSTREAM_BUFFERED_FD_def; REF_NUM_def; instream_buffered_inv_def] THEN
    xpull THEN xapp THEN xsimpl THEN RFS[ARITH_LIN_ss; ml_NUM_def] THEN cfTacticsLib_asm_exists_tac THEN
    QEXISTS_TAC "&(w - r)" THEN RFS[ARITH_LIN_ss] THEN REPEAT STRIP_TAC THEN
    (* `INT (&MIN req (STRLEN content - pos + (w - r))) v'4'` by (pop_assum mp_tac \\  *)
    (* simp[INT_SUB_CALCULATE, INT_ADD_CALCULATE] \\ simp[MIN_DEF] \\ CASE_TAC          *)
    (* >-(simp[MIN_DEF]) >-(CASE_TAC >-(fs[]) >-(`w + (STRLEN content - pos) - r =      *)
    (* STRLEN content - pos + (w - r)` by decide_tac \\ fs[]))) \\ fs[]                  *)
    QBY "ml_INT (&(MIN req (LENGTH (content:char list) - pos + (w - r)))) v''''"
      (POP_ASSUM MP_TAC THEN SIMP[ARITH_LIN_ss; INT_SUB; CFT3AUX_INT_ADD_CALCULATE] THEN
       SIMP[ARITH_LIN_ss; MIN_DEF] THEN CASE_TAC THENL
        [SIMP[ARITH_LIN_ss; MIN_DEF];
         CASE_TAC THENL
          [RFS[ARITH_LIN_ss];
           QBY "(w + (LENGTH (content:char list) - pos)) - r = (LENGTH content - pos) + (w - r)"
             ASM_ARITH_TAC THEN RFS[ARITH_LIN_ss]]]) THEN
    RFS[ARITH_LIN_ss] THEN
    (* `r' = w'` by fs[] \\ fs[MIN_DEF,MAX_DEF] \\ map_every qexists_tac [`w'`,`r'`] \\  *)
    (* Cases_on `req < w - r + (STRLEN content - pos) /\ 0 < STRLEN content - pos`      *)
    QBY "r' = w'" (RFS[ARITH_LIN_ss]) THEN RFS[ARITH_LIN_ss; MIN_DEF; MAX_DEF] THEN
    MAP_EVERY QEXISTS_TAC ["w'"; "r'"] THEN
    QCASES_ON "req < w - r + (LENGTH (content:char list) - pos) /\\ 0 < LENGTH content - pos" THENL
     [(* >-(fs[] \\ Cases_on `req < STRLEN content - pos`                             *)
      RFS[ARITH_LIN_ss] THEN QCASES_ON "req < LENGTH (content:char list) - pos" THENL
       [(* >-(xsimpl \\ simp[TAKE_TAKE, insert_atI_def, LENGTH_TAKE, TAKE_APPEND2] \\   *)
        (* `pos < LENGTH (MAP (n2w o ORD) content)` by fs[] \\ `LENGTH bcontent - 4 <   *)
        (* req` by (fs[INT_SUB_CALCULATE, INT_ADD_CALCULATE] \\ rfs[]) \\ `w-r <= req`  *)
        (* by fs[] \\ `w-r <= LENGTH bcontent - 4` by fs[] \\                           *)
        (* fs[TAKE_TAKE_MIN, MIN_DEF] \\ fs[DROP_NIL,LENGTH_TAKE, LENGTH_DROP,           *)
        (* LENGTH_APPEND, TAKE_APPEND, TAKE_APPEND1, TAKE_APPEND2, DROP_APPEND,          *)
        (* DROP_APPEND1, DROP_APPEND2, DROP_DROP]): the kit's conditional rewriting      *)
        (* does not discharge the arithmetic side conditions from the context as HOL4's *)
        (* ARITH_ss does: the length of the TAKE of the content is given                 *)
        (* before the last fs, and the list equation it leaves is closed by hand         *)
        xsimpl THEN SIMP[ARITH_LIN_ss; TAKE_TAKE; insert_atI_def; LENGTH_TAKE; TAKE_APPEND2] THEN
        QBY "pos < LENGTH (MAP ((word:num->byte) o ORD) content)" (RFS[ARITH_LIN_ss]) THEN
        QBY "LENGTH (bcontent:byte list) - 4 < req"
          (RFS[ARITH_LIN_ss; INT_SUB; CFT3AUX_INT_ADD_CALCULATE] THEN FS[ARITH_LIN_ss]) THEN
        QBY "w - r <= req" (RFS[ARITH_LIN_ss]) THEN
        QBY "w - r <= LENGTH (bcontent:byte list) - 4" (RFS[ARITH_LIN_ss]) THEN
        RFS[ARITH_LIN_ss; BAS6TAUX_TAKE_TAKE_MIN; MIN_DEF] THEN
        QBY "LENGTH (TAKE ((r + req) - w) (DROP pos (MAP ((word:num->byte) o ORD) content))) = (r + req) - w"
          (MATCH_MP_TAC LENGTH_TAKE THEN REWRITE_TAC[LENGTH_DROP; LENGTH_MAP] THEN ASM_ARITH_TAC) THEN
        RFS[ARITH_LIN_ss; DROP_NIL; LENGTH_TAKE; LENGTH_DROP; LENGTH_APPEND; TAKE_APPEND; TAKE_APPEND1;
            TAKE_APPEND2; DROP_APPEND; DROP_APPEND1; DROP_APPEND2; DROP_DROP] THEN
        close_tac;
        ALL_TAC] THEN
       (* >-(fs[] \\ `LENGTH content - pos <= req` by fs[] \\ `LENGTH bcontent - 4 <    *)
       (* req` by (fs[INT_SUB_CALCULATE, INT_ADD_CALCULATE] \\ rfs[]) \\ `w-r <= req`   *)
       (* by fs[] \\ `w-r > 0` by fs[] \\ `w - r + (STRLEN content - pos) >= STRLEN     *)
       (* content - pos` by fs[] \\ `req - (w-r) < STRLEN content - pos` by             *)
       (* fs[LESS_ADD] \\ xsimpl \\ simp[TAKE_TAKE, insert_atI_def, LENGTH_TAKE,         *)
       (* TAKE_APPEND2] \\ fs[TAKE_TAKE_MIN, MIN_DEF] \\ fs[DROP_NIL, ..., DROP_DROP]):  *)
       (* w - r > 0 needs two assumptions (ASM_ARITH_TAC after the fs); the list         *)
       (* equation the last fs leaves is closed as in the case above                     *)
       RFS[ARITH_LIN_ss] THEN
       QBY "LENGTH (content:char list) - pos <= req" (RFS[ARITH_LIN_ss]) THEN
       QBY "LENGTH (bcontent:byte list) - 4 < req"
         (RFS[ARITH_LIN_ss; INT_SUB; CFT3AUX_INT_ADD_CALCULATE] THEN FS[ARITH_LIN_ss]) THEN
       QBY "w - r <= req" (RFS[ARITH_LIN_ss]) THEN
       QBY "w - r > 0" (RFS[ARITH_LIN_ss] THEN ASM_ARITH_TAC) THEN
       QBY "w - r + (LENGTH (content:char list) - pos) >= LENGTH content - pos" (RFS[ARITH_LIN_ss]) THEN
       QBY "req - (w - r) < LENGTH (content:char list) - pos" (RFS[ARITH_LIN_ss; LESS_ADD]) THEN
       xsimpl THEN SIMP[ARITH_LIN_ss; TAKE_TAKE; insert_atI_def; LENGTH_TAKE; TAKE_APPEND2] THEN
       RFS[ARITH_LIN_ss; BAS6TAUX_TAKE_TAKE_MIN; MIN_DEF] THEN
       RFS[ARITH_LIN_ss; DROP_NIL; LENGTH_TAKE; LENGTH_DROP; LENGTH_APPEND; TAKE_APPEND; TAKE_APPEND1;
           TAKE_APPEND2; DROP_APPEND; DROP_APPEND1; DROP_APPEND2; DROP_DROP] THEN
       close_tac;
       ALL_TAC] THEN
    (* >-(fs[] \\ `LENGTH content - pos <= req` by fs[] \\ `LENGTH bcontent - 4 < req` *)
    (* by (fs[INT_SUB_CALCULATE, INT_ADD_CALCULATE] \\ rfs[]) \\ `w-r <= req` by fs[]   *)
    (* \\ `w-r >= 0` by fs[] \\ `w - r + (STRLEN content - pos) >= STRLEN content -    *)
    (* pos` by fs[] \\ xsimpl \\ simp[TAKE_TAKE, insert_atI_def, LENGTH_TAKE,           *)
    (* TAKE_APPEND2] \\ fs[TAKE_TAKE_MIN, MIN_DEF] \\ fs[DROP_LENGTH_TOO_LONG,DROP_NIL, *)
    (* ..., DROP_DROP_T]): the lengths of the two TAKEs are given before the last fs,   *)
    (* and the list equation it leaves is closed by hand                                *)
    RFS[ARITH_LIN_ss] THEN
    QBY "LENGTH (content:char list) - pos <= req" (RFS[ARITH_LIN_ss]) THEN
    QBY "LENGTH (bcontent:byte list) - 4 < req"
      (RFS[ARITH_LIN_ss; INT_SUB; CFT3AUX_INT_ADD_CALCULATE] THEN FS[ARITH_LIN_ss]) THEN
    QBY "w - r <= req" (RFS[ARITH_LIN_ss]) THEN
    QBY "w - r >= 0" (RFS[ARITH_LIN_ss]) THEN
    QBY "w - r + (LENGTH (content:char list) - pos) >= LENGTH content - pos" (RFS[ARITH_LIN_ss]) THEN
    xsimpl THEN SIMP[ARITH_LIN_ss; TAKE_TAKE; insert_atI_def; LENGTH_TAKE; TAKE_APPEND2] THEN
    RFS[ARITH_LIN_ss; BAS6TAUX_TAKE_TAKE_MIN; MIN_DEF] THEN
    QBY "LENGTH (TAKE (w - r) (DROP r (bcontent:byte list))) = w - r"
      (MATCH_MP_TAC LENGTH_TAKE THEN REWRITE_TAC[LENGTH_DROP] THEN ASM_ARITH_TAC) THEN
    QBY "LENGTH (TAKE ((r + req) - w) (DROP pos (MAP ((word:num->byte) o ORD) content))) = LENGTH content - pos"
      (REWRITE_TAC[LENGTH_TAKE_EQ_MIN; LENGTH_DROP; LENGTH_MAP; MIN] THEN COND_CASES_TAC THEN
       ASM_ARITH_TAC) THEN
    RFS[ARITH_LIN_ss; DROP_LENGTH_TOO_LONG; DROP_NIL; LENGTH_TAKE; LENGTH_DROP; LENGTH_APPEND; TAKE_APPEND;
        TAKE_APPEND1; TAKE_APPEND2; DROP_APPEND; DROP_APPEND1; DROP_APPEND2; DROP_DROP_T] THEN
    REWRITE_TAC[BAS6TAUX_TAKE_TAKE_MIN] THEN
    SUBGOAL_THEN `MIN ((off + w) - r) off = off /\ MIN (w - r) (w - r) = w - r /\
                  LENGTH (content:char list) - pos + (off + w) - r = off + w - r + LENGTH content - pos`
      (fun th -> REWRITE_TAC[th]) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  (* \\ xlet_auto >- xsimpl \\ reverse xif \\ fs []                                   *)
  (* (HOL4's script has the next branch twice: its THEN1 sequence implies three goals *)
  (* after reverse xif \\ fs []; xif gives HOL4's two cases here, so the second copy *)
  (* is left out)                                                                     *)
  (xlet_auto THENL [xsimpl; ALL_TAC]) THEN
  (cfTacticsLib_REVERSE xif THEN RFS[ARITH_LIN_ss]) THENL
   [(* >-(xapp \\ CONV_TAC(RESORT_EXISTS_CONV List.rev) \\                            *)
    (* map_every qexists_tac [`bactive`,`fd`, `req`, `off`, `buf`] \\ simp[] \\         *)
    (* fs[INSTREAM_BUFFERED_FD_def, REF_NUM_def, instream_buffered_inv_def] \\ xsimpl   *)
    (* \\ fs[PULL_EXISTS] \\ CONV_TAC(RESORT_EXISTS_CONV List.rev) \\                    *)
    (* map_every qexists_tac [`w`, `r`] \\ xsimpl \\ rpt strip_tac \\                    *)
    (* `MIN req (STRLEN content - pos + (w - r)) = req` by simp[MIN_DEF, NOT_LESS] \\  *)
    (* simp[] \\ map_every qexists_tac [`x'`,`x'3'`] \\ simp[] \\ simp[TAKE_TAKE_T] \\  *)
    (* `r + req - w = 0` by fs[NOT_LESS] \\ simp[TAKE_0] \\                             *)
    (* `pos + (r + (req + x'3')) - (w + x') = pos` by fs[] \\ rw[] \\                  *)
    (* simp[MIN_DEF, MAX_DEF] \\ simp[fsupdate_unchanged] \\ xsimpl \\ fs [] \\         *)
    (* `r - w = 0` by fs [] \\ asm_rewrite_tac [TAKE_0]): the pos fact needs two        *)
    (* assumptions (ASM_ARITH_TAC after the fs); the steps after xsimpl have no goal    *)
    xapp THEN CONV_TAC (BAS6SAUX_RESORT_EXISTS_CONV rev) THEN
    MAP_EVERY QEXISTS_TAC ["bactive"; "fd"; "req"; "off"; "buf"] THEN SIMP[ARITH_LIN_ss] THEN
    RFS[ARITH_LIN_ss; TextIOProof_INSTREAM_BUFFERED_FD_def; REF_NUM_def; instream_buffered_inv_def] THEN
    xsimpl THEN RFS[ARITH_LIN_ss; PULL_EXISTS] THEN CONV_TAC (BAS6SAUX_RESORT_EXISTS_CONV rev) THEN
    MAP_EVERY QEXISTS_TAC ["w"; "r"] THEN xsimpl THEN REPEAT STRIP_TAC THEN
    QBY "MIN req (LENGTH (content:char list) - pos + (w - r)) = req" (SIMP[ARITH_LIN_ss; MIN_DEF; NOT_LESS]) THEN
    SIMP[ARITH_LIN_ss] THEN MAP_EVERY QEXISTS_TAC ["x'"; "x'''"] THEN SIMP[ARITH_LIN_ss] THEN
    SIMP[ARITH_LIN_ss; TAKE_TAKE_T] THEN QBY "(r + req) - w = 0" (RFS[ARITH_LIN_ss; NOT_LESS]) THEN
    SIMP[ARITH_LIN_ss; TAKE_0] THEN
    QBY "(pos + (r + (req + x'''))) - (w + x') = pos" (RFS[ARITH_LIN_ss] THEN ASM_ARITH_TAC) THEN
    RW[ARITH_LIN_ss] THEN SIMP[ARITH_LIN_ss; MIN_DEF; MAX_DEF] THEN SIMP[ARITH_LIN_ss; fsupdate_unchanged] THEN
    xsimpl THEN RFS[ARITH_LIN_ss] THEN QBY "r - w = 0" (RFS[ARITH_LIN_ss]) THEN ASM_REWRITE_TAC[TAKE_0];
    ALL_TAC] THEN
  (* \\ xlet `POSTv dc. W8ARRAY bufv (insert_atI (TAKE (w-r) bactive) off buf) STAR       *)
  (* INSTREAM_BUFFERED_BL_FD bcontent (DROP (w-r) bactive) fd is STAR STDIO fs`           *)
  (* >-(xapp_spec input_aux_w_content_spec \\ xsimpl \\                                    *)
  (* CONV_TAC(RESORT_EXISTS_CONV List.rev) \\                                              *)
  (* map_every qexists_tac [`bactive`,`bcontent`,`fd`, `(w-r)`, `off`] \\ xsimpl \\        *)
  (* fs[Once INSTREAM_BUFFERED_BL_FD_def, REF_NUM_def, instream_buffered_inv_def] \\      *)
  (* xsimpl \\ fs[PULL_EXISTS] \\ CONV_TAC(RESORT_EXISTS_CONV List.rev) \\                 *)
  (* map_every qexists_tac [`w`, `r`] \\ xsimpl \\ rpt strip_tac \\ xsimpl)                *)
  xlet "POSTv dc. cf_W8ARRAY bufv (insert_atI (TAKE (w - r) bactive) off buf) STAR TextIOProof_INSTREAM_BUFFERED_BL_FD bcontent (DROP (w - r) bactive) fd is STAR STDIO fs" THENL
   [xapp_spec input_aux_w_content_spec THEN xsimpl THEN CONV_TAC (BAS6SAUX_RESORT_EXISTS_CONV rev) THEN
    MAP_EVERY QEXISTS_TAC ["bactive"; "bcontent"; "fd"; "w - r"; "off"] THEN xsimpl THEN
    RFS[ARITH_LIN_ss; ONCE TextIOProof_INSTREAM_BUFFERED_BL_FD_def; REF_NUM_def; instream_buffered_inv_def] THEN
    xsimpl THEN RFS[ARITH_LIN_ss; PULL_EXISTS] THEN CONV_TAC (BAS6SAUX_RESORT_EXISTS_CONV rev) THEN
    MAP_EVERY QEXISTS_TAC ["w"; "r"] THEN xsimpl THEN REPEAT STRIP_TAC THEN xsimpl;
    ALL_TAC] THEN
  (* \\ fs[Once INSTREAM_BUFFERED_BL_FD_def, REF_NUM_def, instream_buffered_inv_def] \\  *)
  (* xpull \\ xlet_auto >- xsimpl \\ xlet_auto >- xsimpl \\ simp[] \\                    *)
  (* xlet_auto_spec (SOME raw_input_spec) >- xsimpl \\ xlet_auto >- xsimpl (five times) \\ *)
  (* qpat_x_assum`is = Conv _ [fdv; rr; wr; buff]` mp_tac \\ rveq \\ strip_tac \\        *)
  (* xlet_auto >- xsimpl (three times) \\ rfs[GSYM MIN_DEF]: three lets are left, as    *)
  (* in HOL4 (lines 5298-5300), before input_aux, with HOL4's names nv8 .. nv10;        *)
  (* the rfs does not fold the conditionals into MIN                                   *)
  (* (the kit's arithmetic normal form of the conditions differs)                      *)
  RFS[ARITH_LIN_ss; ONCE TextIOProof_INSTREAM_BUFFERED_BL_FD_def; REF_NUM_def; instream_buffered_inv_def] THEN
  xpull THEN (xlet_auto THENL [xsimpl; ALL_TAC]) THEN (xlet_auto THENL [xsimpl; ALL_TAC]) THEN
  SIMP[ARITH_LIN_ss] THEN (xlet_auto_spec (Some raw_input_spec) THENL [xsimpl; ALL_TAC]) THEN
  REPLICATE_TAC 5 (xlet_auto THENL [xsimpl; ALL_TAC]) THEN
  QPAT_X_ASSUM "is = Conv _ [fdv; rr; wr; buff]" MP_TAC THEN RVEQ_TAC THEN STRIP_TAC THEN
  REPLICATE_TAC 3 (xlet_auto THENL [xsimpl; ALL_TAC]) THEN FS[ARITH_LIN_ss; GSYM MIN_DEF] THEN
  (* \\ qabbrev_tac `take_n = (MIN (MIN (LENGTH bcontent - 4) (LENGTH content - pos))   *)
  (* (r + req - w))` \\ qabbrev_tac `bactive = TAKE (w - r) (DROP r bcontent)` \\        *)
  (* simp[TAKE_TAKE] \\ `0 <= req /\ 0 <= off` by fs[] \\ imp_res_tac INT_OF_NUM_LESS \\  *)
  (* imp_res_tac INT_OF_NUM_LE \\ `req <= LENGTH bcontent - 4` by                         *)
  (* fs[INT_OF_NUM_SUBS_2] \\ `r + req - w <= LENGTH bcontent - 4` by                    *)
  (* fs[INT_OF_NUM_SUBS_2] (imp_res_tac with an iff: BAS6TAUX_EQ_RES_CANON)              *)
  ABBREV_TAC `take_n = MIN (MIN (LENGTH (bcontent:byte list) - 4) (LENGTH (content:char list) - pos)) ((r + req) - w)` THEN
  ABBREV_TAC `bactive = TAKE (w - r) (DROP r (bcontent:byte list))` THEN SIMP[ARITH_LIN_ss; TAKE_TAKE] THEN
  QBY "0 <= req /\\ 0 <= off" (RFS[ARITH_LIN_ss]) THEN
  IMP_RES_TAC (BAS6TAUX_EQ_RES_CANON INT_OF_NUM_LESS) THEN IMP_RES_TAC (BAS6TAUX_EQ_RES_CANON cf_INT_OF_NUM_LE) THEN
  QBY "req <= LENGTH (bcontent:byte list) - 4" (RFS[ARITH_LIN_ss; INT_OF_NUM_SUBS_2]) THEN
  QBY "(r + req) - w <= LENGTH (bcontent:byte list) - 4" (RFS[ARITH_LIN_ss; INT_OF_NUM_SUBS_2]) THEN
  (* \\ xlet `POSTv rv. &(NUM take_n rv) STAR W8ARRAY bufv (insert_atI (TAKE take_n     *)
  (* (explode_fromI (LENGTH bcontent - 4) content pos)) (off+w-r) (insert_atI bactive    *)
  (* off buf)) STAR INSTREAM_BUFFERED_FD (DROP take_n (explode_fromI (LENGTH bcontent - 4) *)
  (* content pos)) fd is STAR STDIO (fsupdate fs fd 0 (MIN (LENGTH bcontent - 4 + pos)   *)
  (* (MAX pos (LENGTH content))) content)`                                               *)
  (* >-(xapp \\ xsimpl \\ CONV_TAC(RESORT_EXISTS_CONV List.rev) \\ rfs[GSYM MIN_DEF] \\  *)
  (* map_every qexists_tac [`(explode_fromI (LENGTH bcontent - 4) content pos)`, `fd`,   *)
  (* `take_n`, `off + w - r`] \\ xsimpl \\ simp[Abbr`take_n`] \\ `(if ..) = MIN ..` by    *)
  (* fs[MIN_DEF] \\ `NUM (MIN (MIN (LENGTH bcontent - 4) (STRLEN content - pos))          *)
  (* (r + req - w)) nv9` by (..) \\ fs[] \\ simp[Once INSTREAM_BUFFERED_FD_def,           *)
  (* REF_NUM_def, instream_buffered_inv_def] \\ xsimpl \\ fs[PULL_EXISTS] \\              *)
  (* CONV_TAC(RESORT_EXISTS_CONV List.rev) \\ qexists_tac `(MIN (LENGTH bcontent - 4)     *)
  (* (STRLEN content - pos) + 4)` \\ xsimpl \\ simp[LENGTH_explode_fromI,                *)
  (* LENGTH_insert_atI, Abbr`bactive`] \\ `off + (w + MIN (..) (r + req - w)) <= r +     *)
  (* LENGTH buf` by (..) \\ fs[] \\ conj_tac >- (..) \\ conj_tac >- (..) \\              *)
  (* fs[LENGTH_TAKE_EQ_MIN, TAKE_LENGTH_TOO_LONG,DROP_NIL] \\ rpt strip_tac \\ (..)):     *)
  (* HOL4's facts about nv9 are stated with the kit's form of the counts (the kit's      *)
  (* arithmetic normal form of conditions), one fact here; the conditional              *)
  (* rewrites LENGTH_explode_fromI and LENGTH_insert_atI need side conditions the kit's  *)
  (* simp does not discharge from the context, so the goal the simp leaves (a          *)
  (* conjunction of a different shape than HOL4's) is closed conjunct by conjunct with  *)
  (* HOL4's facts; the MIN/MAX case analysis of HOL4's last steps is not needed (both    *)
  (* STDIO terms are in the same normal form)                                            *)
  xlet "POSTv rv. set_sep_cond (ml_NUM take_n rv) STAR cf_W8ARRAY bufv (insert_atI (TAKE take_n (explode_fromI (LENGTH bcontent - 4) content pos)) ((off + w) - r) (insert_atI bactive off buf)) STAR TextIOProof_INSTREAM_BUFFERED_FD (DROP take_n (explode_fromI (LENGTH bcontent - 4) content pos)) fd is STAR STDIO (fsFFI_fsupdate fs fd 0 (MIN ((LENGTH bcontent - 4) + pos) (MAX pos (LENGTH content))) content)" THENL
   [xapp THEN xsimpl THEN CONV_TAC (BAS6SAUX_RESORT_EXISTS_CONV rev) THEN FS[ARITH_LIN_ss; GSYM MIN_DEF] THEN
    MAP_EVERY QEXISTS_TAC ["explode_fromI (LENGTH (bcontent:byte list) - 4) content pos"; "fd"; "take_n"; "(off + w) - r"] THEN
    xsimpl THEN BAS6SAUX_UNABBREV_TAC ["take_n"] THEN SIMP[ARITH_LIN_ss] THEN
    QBY "ml_NUM (MIN (MIN (LENGTH (bcontent:byte list) - 4) (LENGTH (content:char list) - pos)) ((r + req) - w)) nv9"
      (QPAT_X_ASSUM "ml_NUM _ nv9" MP_TAC THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
       REWRITE_TAC[MIN] THEN REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC) THEN
    RFS[ARITH_LIN_ss] THEN
    SIMP[ARITH_LIN_ss; ONCE TextIOProof_INSTREAM_BUFFERED_FD_def; REF_NUM_def; instream_buffered_inv_def] THEN
    xsimpl THEN RFS[ARITH_LIN_ss; PULL_EXISTS] THEN CONV_TAC (BAS6SAUX_RESORT_EXISTS_CONV rev) THEN
    QEXISTS_TAC "MIN (LENGTH (bcontent:byte list) - 4) (LENGTH (content:char list) - pos) + 4" THEN xsimpl THEN
    BAS6SAUX_UNABBREV_TAC ["bactive"] THEN SIMP[ARITH_LIN_ss; LENGTH_explode_fromI; LENGTH_insert_atI] THEN
    QBY "off + (w + MIN (MIN (LENGTH (bcontent:byte list) - 4) (LENGTH (content:char list) - pos)) ((r + req) - w)) <= r + LENGTH (buf:byte list)"
      (REWRITE_TAC[MIN] THEN REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC) THEN
    RFS[ARITH_LIN_ss] THEN
    QBY "LENGTH (explode_fromI (LENGTH (bcontent:byte list) - 4) content pos) = MIN (LENGTH bcontent - 4) (LENGTH (content:char list) - pos)"
      (REWRITE_TAC[MIN] THEN COND_CASES_TAC THENL
        [MATCH_MP_TAC (CONJUNCT1 LENGTH_explode_fromI) THEN FIRST_ASSUM ACCEPT_TAC;
         MATCH_MP_TAC (CONJUNCT2 LENGTH_explode_fromI) THEN POP_ASSUM MP_TAC THEN ARITH_TAC]) THEN
    QBY "LENGTH (insert_atI (TAKE (w - r) (TAKE (w - r) (DROP r (bcontent:byte list)))) off (buf:byte list)) = LENGTH buf"
      (MATCH_MP_TAC LENGTH_insert_atI THEN REWRITE_TAC[LENGTH_TAKE_EQ_MIN; LENGTH_DROP; MIN] THEN
       REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC) THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[] THEN REWRITE_TAC[MIN] THEN ARITH_TAC;
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[MIN] THEN REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      SUBGOAL_THEN `LENGTH (insert_atI (TAKE (LENGTH (bcontent:byte list) - 4) (DROP pos (MAP ((word:num->byte) o ORD) (content:char list)))) 4 bcontent) = LENGTH bcontent` SUBST1_TAC THENL
       [MATCH_MP_TAC LENGTH_insert_atI THEN REWRITE_TAC[LENGTH_TAKE_EQ_MIN; MIN] THEN
        COND_CASES_TAC THEN POP_ASSUM MP_TAC THEN UNDISCH_TAC `1028 <= LENGTH (bcontent:byte list)` THEN ARITH_TAC;
        ASM_REWRITE_TAC[] THEN REWRITE_TAC[MIN] THEN UNDISCH_TAC `1028 <= LENGTH (bcontent:byte list)` THEN ARITH_TAC];
      REWRITE_TAC[explode_fromI_def; take_fromI_def; insert_atI_def; GSYM APPEND_ASSOC] THEN
      SUBGOAL_THEN `4 = LENGTH (TAKE 4 (bcontent:byte list))`
        (fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o LAND_CONV) [th]) THENL
       [REWRITE_TAC[LENGTH_TAKE_EQ_MIN; MIN] THEN UNDISCH_TAC `1028 <= LENGTH (bcontent:byte list)` THEN ARITH_TAC;
        ALL_TAC] THEN
      REWRITE_TAC[DROP_LENGTH_APPEND] THEN
      SUBGOAL_THEN `MIN (LENGTH (bcontent:byte list) - 4) (LENGTH (content:char list) - pos) = LENGTH (TAKE (LENGTH bcontent - 4) (DROP pos (MAP ((word:num->byte) o ORD) content)))` SUBST1_TAC THENL
       [REWRITE_TAC[LENGTH_TAKE_EQ_MIN; LENGTH_DROP; LENGTH_MAP]; REWRITE_TAC[TAKE_LENGTH_APPEND]];
      QPAT_X_ASSUM "ml_NUM _ yv''" MP_TAC THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[MIN] THEN REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC;
      GEN_TAC THEN CONJ_TAC THENL [SIMP_TAC[TAKE_TAKE_T; LE_REFL]; DISCH_TAC THEN xsimpl]];
    ALL_TAC] THEN
  (* \\ fs[INSTREAM_BUFFERED_FD_def, REF_NUM_def, instream_buffered_inv_def] \\           *)
  (* fs[NUM_def] \\ xpull \\ xapp \\ CONV_TAC(RESORT_EXISTS_CONV List.rev) \\              *)
  (* fs[NUM_def] \\ asm_exists_tac \\ qexists_tac `&w - &r` \\ xsimpl \\ rpt strip_tac \\  *)
  (* map_every qexists_tac [`r''`,`w''`] \\ fs[] \\ fs[Abbr`take_n`]                        *)
  RFS[ARITH_LIN_ss; TextIOProof_INSTREAM_BUFFERED_FD_def; REF_NUM_def; instream_buffered_inv_def] THEN
  RFS[ARITH_LIN_ss; ml_NUM_def] THEN xpull THEN xapp THEN CONV_TAC (BAS6SAUX_RESORT_EXISTS_CONV rev) THEN
  RFS[ARITH_LIN_ss; ml_NUM_def] THEN cfTacticsLib_asm_exists_tac THEN QEXISTS_TAC "&w - &r" THEN xsimpl THEN
  REPEAT STRIP_TAC THEN MAP_EVERY QEXISTS_TAC ["r''"; "w''"] THEN RFS[ARITH_LIN_ss] THEN
  BAS6SAUX_UNABBREV_TAC ["take_n"] THEN RFS[ARITH_LIN_ss] THEN
  (* \\ rename [`INT _ v_6`] \\ `INT ((&MIN (STRLEN content - pos) (r + req - w)) +         *)
  (* (&w - &r)) v_6` by (..) \\ `INT (&MIN req (STRLEN content - pos + (w - r))) v_6` by   *)
  (* (..): HOL4's v_6 is v'''''' here (no rename needed), and its two facts are one fact,   *)
  (* from the kit's form of the count                                                       *)
  QBY "ml_INT (&(MIN req (LENGTH (content:char list) - pos + (w - r)))) v''''''"
    (QPAT_X_ASSUM "ml_INT _ v''''''" MP_TAC THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
     SUBGOAL_THEN `!a. &a + &w - &r:int = &(a + (w - r))` (fun th -> REWRITE_TAC[th]) THENL
      [GEN_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN UNDISCH_TAC `r <= w:num` THEN
       SIMP_TAC[GSYM INT_OF_NUM_SUB] THEN DISCH_TAC THEN INT_ARITH_TAC; ALL_TAC] THEN
     REWRITE_TAC[INT_OF_NUM_EQ; MIN] THEN REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC) THEN
  (* \\ simp[] \\ conj_tac >-(simp[explode_fromI_def, take_fromI_def] \\ `MIN (MIN ..)    *)
  (* (r + req - w) = MIN (STRLEN content - pos) (r + req - w)` by simp[MIN_DEF] \\ simp[] \\ *)
  (* simp[TAKE_TAKE_MIN] \\ `MIN (MIN (STRLEN content - pos) (r + req - w)) (LENGTH        *)
  (* bcontent - 4) = MIN (STRLEN content - pos) (r + req - w)` by simp[MIN_DEF] \\          *)
  (* asm_rewrite_tac [] \\ `LENGTH bactive = w-r` by simp[Abbr`bactive`, LENGTH_TAKE] \\    *)
  (* pop_assum mp_tac \\ ntac 2 (pop_assum kall_tac) \\ simp[insert_atI_insert_atI,        *)
  (* Abbr`bactive`] \\ simp[MIN_DEF, TAKE_LENGTH_TOO_LONG] \\ CASE_TAC >-(simp[            *)
  (* TAKE_LENGTH_TOO_LONG])): the MIN facts need the context (ASM_ARITH_TAC after the simp) *)
  SIMP[ARITH_LIN_ss] THEN CONJ_TAC THENL
   [SIMP[ARITH_LIN_ss; explode_fromI_def; take_fromI_def] THEN
    QBY "MIN (MIN (LENGTH (bcontent:byte list) - 4) (LENGTH (content:char list) - pos)) ((r + req) - w) = MIN (LENGTH content - pos) ((r + req) - w)"
      (SIMP[ARITH_LIN_ss; MIN_DEF] THEN REWRITE_TAC[MIN] THEN REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC) THEN
    SIMP[ARITH_LIN_ss] THEN SIMP[ARITH_LIN_ss; BAS6TAUX_TAKE_TAKE_MIN] THEN
    QBY "MIN (MIN (LENGTH (content:char list) - pos) ((r + req) - w)) (LENGTH (bcontent:byte list) - 4) = MIN (LENGTH content - pos) ((r + req) - w)"
      (SIMP[ARITH_LIN_ss; MIN_DEF] THEN REWRITE_TAC[MIN] THEN REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    QBY "LENGTH (bactive:byte list) = w - r"
      (BAS6SAUX_UNABBREV_TAC ["bactive"] THEN MATCH_MP_TAC LENGTH_TAKE THEN REWRITE_TAC[LENGTH_DROP] THEN
       ASM_ARITH_TAC) THEN
    POP_ASSUM MP_TAC THEN REPLICATE_TAC 2 (POP_ASSUM (K ALL_TAC)) THEN
    BAS6SAUX_UNABBREV_TAC ["bactive"] THEN SIMP[ARITH_LIN_ss; insert_atI_insert_atI] THEN
    SIMP[ARITH_LIN_ss; MIN_DEF; TAKE_LENGTH_TOO_LONG] THEN CASE_TAC THEN
    SIMP[ARITH_LIN_ss; TAKE_LENGTH_TOO_LONG];
    ALL_TAC] THEN
  (* \\ qpat_x_assum `r <= w` mp_tac \\ .. (seven facts) \\ rpt (pop_assum kall_tac) \\     *)
  (* rpt strip_tac \\ Cases_on `LENGTH bcontent - 4 <= LENGTH content - pos` (HOL4's four   *)
  (* cases, each equating the two file positions and xsimpl): here the same facts (HOL4's  *)
  (* r + req <= w + (LENGTH bcontent - 4) in the kit's form) and the length of the         *)
  (* explode_fromI, and the equation of the two positions by cases on MIN and MAX           *)
  SUBGOAL_THEN `MIN ((pos + LENGTH (bcontent:byte list)) - 4) (MAX pos (LENGTH (content:char list))) = MIN ((pos + r + req + w'') - (r'' + w)) (MAX pos (LENGTH content))` SUBST1_TAC THENL
   [SUBGOAL_THEN `LENGTH (explode_fromI (LENGTH (bcontent:byte list) - 4) content pos) = MIN (LENGTH bcontent - 4) (LENGTH (content:char list) - pos)` ASSUME_TAC THENL
     [REWRITE_TAC[MIN] THEN COND_CASES_TAC THENL
       [MATCH_MP_TAC (CONJUNCT1 LENGTH_explode_fromI) THEN FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC (CONJUNCT2 LENGTH_explode_fromI) THEN POP_ASSUM MP_TAC THEN ARITH_TAC];
      ALL_TAC] THEN
    QPAT_X_ASSUM "r <= w" MP_TAC THEN QPAT_X_ASSUM "r'' <= w''" MP_TAC THEN QPAT_X_ASSUM "req > w - r" MP_TAC THEN
    QPAT_X_ASSUM "(r + req) - w <= LENGTH bcontent - 4" MP_TAC THEN QPAT_X_ASSUM "req <= LENGTH bcontent - 4" MP_TAC THEN
    QPAT_X_ASSUM "1028 <= LENGTH bcontent" MP_TAC THEN QPAT_X_ASSUM "_ - _ = w'' - r''" MP_TAC THEN
    QPAT_X_ASSUM "LENGTH (explode_fromI _ _ _) = _" MP_TAC THEN REPEAT (POP_ASSUM (K ALL_TAC)) THEN
    REWRITE_TAC[MIN; MAX] THEN REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC;
    xsimpl]);;
let _ = cf_save_spec "TextIOProof" "input_spec" input_spec;;

(* print_list_spec (HOL4 lines 5474-5493) *)
(* HOL4's script step by step *)
let print_list_spec = prove
 (`!ls lv fs (out:A).
     LIST_TYPE STRING_TYPE ls lv ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       TextIO_print_list_v [lv]
       (STDIO fs)
       (POSTv v. set_sep_cond (UNIT_TYPE one v) STAR
                 STDIO (TextIOProof_add_stdo 1 "stdout" fs (mlstring_concat ls)))`,
  (* Induct \\ rw[LIST_TYPE_def] \\ xcf_with_def TextIO_print_list_v_def \\      *)
  (* (reverse(Cases_on`STD_streams fs`) >- (fs[STDIO_def] \\ xpull)) \\ xmatch    *)
  (* >- (xcon \\ fs[STD_streams_stdout,add_stdo_nil] \\ xsimpl) (HOL4's >- takes   *)
  (* the first goal of the whole chain, the [] case)                             *)
  (LIST_INDUCT_TAC THEN RW[ARITH_LIN_ss; LIST_TYPE_def] THEN
   xcf_with_def (ml_prog_fetch "TextIO_print_list_v_def") THEN
   (QCASES_ON "STD_streams fs" THENL [ALL_TAC; RFS[ARITH_LIN_ss; STDIO_def] THEN xpull]) THEN
   xmatch) THENL
   [xcon THEN RFS[ARITH_LIN_ss; STD_streams_stdout; add_stdo_nil] THEN xsimpl; ALL_TAC] THEN
  (* rename1`STRING_TYPE s sv` \\ xlet_auto >- xsimpl \\ xapp \\ xsimpl *)
  RENAME1 "STRING_TYPE s sv" THEN (xlet_auto THENL [xsimpl; ALL_TAC]) THEN xapp THEN xsimpl THEN
  (* imp_res_tac STD_streams_stdout \\ imp_res_tac add_stdo_o \\ simp[concat_cons] *)
  IMP_RES_TAC STD_streams_stdout THEN IMP_RES_TAC add_stdo_o THEN SIMP[ARITH_LIN_ss; concat_cons] THEN
  (* map_every qexists_tac [`emp`,`add_stdout fs s`] \\ xsimpl *)
  MAP_EVERY QEXISTS_TAC ["set_sep_emp"; "TextIOProof_add_stdo 1 \"stdout\" fs s"] THEN xsimpl);;
let _ = cf_save_spec "TextIOProof" "print_list_spec" print_list_spec;;
