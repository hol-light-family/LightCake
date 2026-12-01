(* ========================================================================= *)
(* TextIOProof_p3: port of HOL4 basis/TextIOProofScript.sml (CakeML v3479),  *)
(* part 3 of 6 (HOL4 lines 3049-4333): takeUntilIncl and                     *)
(* dropUntilIncl and the lemmas about takeUntil and dropUntil of mllist;    *)
(* lineForwardFD, takeLine, dropLine, inputLine, gen_inputLine; the SPLITP,  *)
(* FIELDS and splitlines lemmas.  No specification in this part.             *)
(*                                                                           *)
(* Plain layer, as in TextIOProof_p1.ml.  Notation: HOL4's                   *)
(* EVERY and EXISTS are ALL and EX, $~ o P is (~) o P, $= c is (=) c, the   *)
(* character #"\n" is CHR 10 and the string "\n" is [CHR 10], STRLEN is     *)
(* LENGTH, STRCAT is APPEND, isPREFIX is the infix <<=.  HOL4's lineForwardFD *)
(* of this theory is TextIOProof_lineForwardFD (fsFFIProps' is              *)
(* fsFFIProps_lineForwardFD).  Vacuous binders of HOL4 statements get type  *)
(* variables. The file uses HOL4's case names (cake_hol4_case_names ()).     *)
(* Proofs: HOL4's scripts, its completeInduct_on `LENGTH l` as               *)
(* COMPLETE_INDUCT_ON, rveq as HOL4_RVEQ_TAC, fs and simp as RFS and SIMP    *)
(* with ARITH_LIN_ss. Route differences, each with a comment at the proof:   *)
(* six lemmas that HOL4 proves by completeInduct_on are derived from other   *)
(* lemmas here (LENGTH_dropUntilIncl, exists_chr_isSuffix,                   *)
(* not_exists_chr_not_isSuffix, FIELDS_takeUntil, splitlines_append_exists_l *)
(* and _r), and take_drop_eq_hd_cons, chr_neq_ord_o_w8_neq,                  *)
(* isSuffix_char_implode_strcat and the splitlines lemmas (through           *)
(* BAS6PAUX_splitlines_EX) take other routes. Helpers that are not HOL4      *)
(* theorems have the prefix BAS6PAUX_.                                       *)
(* ========================================================================= *)

needs "basis/TextIOProof_p2.ml";;

type_invention_error := true;;
cake_hol4_case_names ();;

translation_extends "TextIOProg";;

let takeUntilIncl_def = cake_def
  `(takeUntilIncl (p:A->bool) [] = []) /\
   (takeUntilIncl p (CONS x xs) = if p x then [x] else CONS x (takeUntilIncl p xs))`;;

let dropUntilIncl_def = cake_def
  `dropUntilIncl (p:A->bool) l = DROP 1 (dropUntil p l)`;;

let dropUntil_drop_drop = prove
 (`!P (l:A list) x.
     ALL ((~) o P) (TAKE x l) ==> dropUntil P l = dropUntil P (DROP x l)`,
  GEN_TAC THEN HOL4_INDUCT_TAC THENL [SIMP[]; ALL_TAC] THEN
  GEN_TAC THEN QCASES_ON "x" THENL [SIMP[]; ALL_TAC] THEN
  SIMP[TAKE_DEF; DROP_DEF; ALL; o_THM; NOT_SUC; SUC_SUB1] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[dropUntil_def] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let dropUntilIncl_drop_drop = prove
 (`!P (l:A list) x.
     ALL ((~) o P) (TAKE x l) ==> dropUntilIncl P l = dropUntilIncl P (DROP x l)`,
  STRIP_TAC THEN COMPLETE_INDUCT_ON "LENGTH l" THEN
  REPEAT STRIP_TAC THEN HOL4_RVEQ_TAC THEN RFS[ARITH_LIN_ss; PULL_FORALL] THEN
  QCASES_ON "l" THENL
   [RFS[ARITH_LIN_ss; dropUntilIncl_def];
    QCASES_ON "0 < x" THENL
     [QBY "~(P:A->bool) h" (RFS[ARITH_LIN_ss; ALL; TAKE]) THEN
      SIMP[ARITH_LIN_ss; dropUntilIncl_def; dropUntil_def] THEN
      RFS[ARITH_LIN_ss; GSYM dropUntilIncl_def];
      RFS[ARITH_LIN_ss; DROP_0]]]);;

let takeUntil_length_cons = prove
 (`!P (l:B) (x:C).
     ((~) o P) (h:A) ==>
     LENGTH (takeUntil P (CONS h t)) = SUC (LENGTH (takeUntil P t))`,
  REPEAT STRIP_TAC THEN SIMP[takeUntil_def] THEN CASE_TAC THEN FS[o_THM]);;

let takeUntilIncl_length_cons = prove
 (`!P (l:B) (x:C).
     ((~) o P) (h:A) ==>
     LENGTH (takeUntilIncl P (CONS h t)) = SUC (LENGTH (takeUntilIncl P t))`,
  REPEAT STRIP_TAC THEN SIMP[takeUntilIncl_def] THEN CASE_TAC THEN FS[o_THM]);;

let takeUntil_cons = prove
 (`!P (l:B) (x:C).
     ((~) o P) (h:A) ==> takeUntil P (CONS h t) = CONS h (takeUntil P t)`,
  REPEAT STRIP_TAC THEN SIMP[takeUntil_def] THEN CASE_TAC THEN FS[o_THM]);;

let takeUntilIncl_cons = prove
 (`!P (l:B) (x:C).
     ((~) o P) (h:A) ==> takeUntilIncl P (CONS h t) = CONS h (takeUntilIncl P t)`,
  REPEAT STRIP_TAC THEN SIMP[takeUntilIncl_def] THEN CASE_TAC THEN FS[o_THM]);;

let takeUntil_length_drop = prove
 (`!P (l:A list) x.
     ALL ((~) o P) (TAKE x l) ==>
     LENGTH (takeUntil P l) = LENGTH (TAKE x l) + LENGTH (takeUntil P (DROP x l))`,
  STRIP_TAC THEN COMPLETE_INDUCT_ON "LENGTH l" THEN
  REPEAT STRIP_TAC THEN HOL4_RVEQ_TAC THEN RFS[ARITH_LIN_ss; PULL_FORALL] THEN
  QCASES_ON "l" THENL
   [SIMP[ARITH_LIN_ss; TAKE_0; DROP_0];
    QCASES_ON "0 < x" THENL
     [SIMP[ARITH_LIN_ss; TAKE_cons] THEN
      QBY "((~) o P) (h:A)" (RFS[ARITH_LIN_ss; ALL]) THEN
      SIMP[ARITH_LIN_ss; takeUntil_length_cons] THEN
      SIMP[ARITH_LIN_ss; GSYM ADD_SUC] THEN
      LAST_ASSUM (MP_TAC o SPECL [`t:A list`; `x - 1`]) THEN DISCH_TAC THEN RFS[ARITH_LIN_ss];
      RFS[ARITH_LIN_ss]]]);;

let takeUntilIncl_length_drop = prove
 (`!P (l:A list) x.
     ALL ((~) o P) (TAKE x l) ==>
     LENGTH (takeUntilIncl P l) = LENGTH (TAKE x l) + LENGTH (takeUntilIncl P (DROP x l))`,
  STRIP_TAC THEN COMPLETE_INDUCT_ON "LENGTH l" THEN
  REPEAT STRIP_TAC THEN HOL4_RVEQ_TAC THEN RFS[ARITH_LIN_ss; PULL_FORALL] THEN
  QCASES_ON "l" THENL
   [SIMP[ARITH_LIN_ss; TAKE_0; DROP_0];
    QCASES_ON "0 < x" THENL
     [SIMP[ARITH_LIN_ss; TAKE_cons] THEN
      QBY "((~) o P) (h:A)" (RFS[ARITH_LIN_ss; ALL]) THEN
      SIMP[ARITH_LIN_ss; takeUntilIncl_length_cons] THEN
      SIMP[ARITH_LIN_ss; GSYM ADD_SUC] THEN
      LAST_ASSUM (MP_TAC o SPECL [`t:A list`; `x - 1`]) THEN DISCH_TAC THEN RFS[ARITH_LIN_ss];
      RFS[ARITH_LIN_ss]]]);;

let takeUntil_drop = prove
 (`!P (l:A list) x.
     ALL ((~) o P) (TAKE x l) ==>
     takeUntil P l = APPEND (TAKE x l) (takeUntil P (DROP x l))`,
  STRIP_TAC THEN COMPLETE_INDUCT_ON "LENGTH l" THEN
  REPEAT STRIP_TAC THEN HOL4_RVEQ_TAC THEN RFS[ARITH_LIN_ss; PULL_FORALL] THEN
  QCASES_ON "l" THENL
   [SIMP[ARITH_LIN_ss; TAKE_0; DROP_0];
    QCASES_ON "0 < x" THENL
     [SIMP[ARITH_LIN_ss; TAKE_cons] THEN
      QBY "((~) o P) (h:A)" (RFS[ARITH_LIN_ss; ALL]) THEN
      SIMP[ARITH_LIN_ss; takeUntil_cons] THEN
      LAST_ASSUM (MP_TAC o SPECL [`t:A list`; `x - 1`]) THEN DISCH_TAC THEN RFS[ARITH_LIN_ss];
      RFS[ARITH_LIN_ss]]]);;

let takeUntilIncl_drop = prove
 (`!P (l:A list) x.
     ALL ((~) o P) (TAKE x l) ==>
     takeUntilIncl P l = APPEND (TAKE x l) (takeUntilIncl P (DROP x l))`,
  STRIP_TAC THEN COMPLETE_INDUCT_ON "LENGTH l" THEN
  REPEAT STRIP_TAC THEN HOL4_RVEQ_TAC THEN RFS[ARITH_LIN_ss; PULL_FORALL] THEN
  QCASES_ON "l" THENL
   [SIMP[ARITH_LIN_ss; TAKE_0; DROP_0];
    QCASES_ON "0 < x" THENL
     [SIMP[ARITH_LIN_ss; TAKE_cons] THEN
      QBY "((~) o P) (h:A)" (RFS[ARITH_LIN_ss; ALL]) THEN
      SIMP[ARITH_LIN_ss; takeUntilIncl_cons] THEN
      LAST_ASSUM (MP_TAC o SPECL [`t:A list`; `x - 1`]) THEN DISCH_TAC THEN RFS[ARITH_LIN_ss];
      RFS[ARITH_LIN_ss]]]);;

let takeUntil_exists_in_prefix = prove
 (`!P (l:A list) x.
     EX P (TAKE x l) ==> takeUntil P l = takeUntil P (TAKE x l)`,
  STRIP_TAC THEN COMPLETE_INDUCT_ON "LENGTH l" THEN
  REPEAT STRIP_TAC THEN HOL4_RVEQ_TAC THEN RFS[ARITH_LIN_ss; PULL_FORALL] THEN
  QCASES_ON "l" THENL
   [SIMP[ARITH_LIN_ss; TAKE_0; DROP_0];
    QCASES_ON "0 < x" THENL
     [SIMP[ARITH_LIN_ss; TAKE_cons] THEN
      QCASES_ON "(P:A->bool) h" THENL
       [SIMP[ARITH_LIN_ss; takeUntil_def];
        SIMP[ARITH_LIN_ss; takeUntil_cons] THEN
        LAST_ASSUM (MP_TAC o SPECL [`t:A list`; `x - 1`]) THEN DISCH_TAC THEN RFS[ARITH_LIN_ss]];
      RFS[ARITH_LIN_ss]]]);;

let takeUntilIncl_exists_in_prefix = prove
 (`!P (l:A list) x.
     EX P (TAKE x l) ==> takeUntilIncl P l = takeUntilIncl P (TAKE x l)`,
  STRIP_TAC THEN COMPLETE_INDUCT_ON "LENGTH l" THEN
  REPEAT STRIP_TAC THEN HOL4_RVEQ_TAC THEN RFS[ARITH_LIN_ss; PULL_FORALL] THEN
  QCASES_ON "l" THENL
   [SIMP[ARITH_LIN_ss; TAKE_0; DROP_0];
    QCASES_ON "0 < x" THENL
     [SIMP[ARITH_LIN_ss; TAKE_cons] THEN
      QCASES_ON "(P:A->bool) h" THENL
       [SIMP[ARITH_LIN_ss; takeUntilIncl_def];
        SIMP[ARITH_LIN_ss; takeUntilIncl_cons] THEN
        LAST_ASSUM (MP_TAC o SPECL [`t:A list`; `x - 1`]) THEN DISCH_TAC THEN RFS[ARITH_LIN_ss]];
      RFS[ARITH_LIN_ss]]]);;

let dropUntil_take_isPrefix = prove
 (`!P (l:A list) x. dropUntil P (TAKE x l) <<= dropUntil P l`,
  STRIP_TAC THEN COMPLETE_INDUCT_ON "LENGTH l" THEN
  REPEAT STRIP_TAC THEN HOL4_RVEQ_TAC THEN RFS[ARITH_LIN_ss; PULL_FORALL] THEN
  QCASES_ON "l" THENL
   [SIMP[ARITH_LIN_ss; TAKE_0; DROP_0];
    QCASES_ON "0 < x" THENL
     [SIMP[ARITH_LIN_ss; TAKE_cons] THEN
      QCASES_ON "(P:A->bool) h" THENL
       [SIMP[ARITH_LIN_ss; dropUntil_def; isPREFIX_TAKE];
        SIMP[ARITH_LIN_ss; dropUntil_def]];
      RFS[ARITH_LIN_ss; dropUntil_def]]]);;

let dropUntilIncl_take_isPrefix = prove
 (`!P (l:A list) x. dropUntilIncl P (TAKE x l) <<= dropUntilIncl P l`,
  SIMP[ARITH_LIN_ss; dropUntilIncl_def] THEN COMPLETE_INDUCT_ON "LENGTH l" THEN
  REPEAT STRIP_TAC THEN HOL4_RVEQ_TAC THEN RFS[ARITH_LIN_ss; PULL_FORALL] THEN
  QCASES_ON "l" THENL
   [SIMP[ARITH_LIN_ss; TAKE_0; DROP_0];
    QCASES_ON "0 < x" THENL
     [SIMP[ARITH_LIN_ss; TAKE_cons] THEN
      QCASES_ON "(P:A->bool) h" THENL
       [SIMP[ARITH_LIN_ss; dropUntil_def; isPREFIX_TAKE];
        SIMP[ARITH_LIN_ss; dropUntil_def]];
      RFS[ARITH_LIN_ss; dropUntil_def]]]);;

let dropUntil_length_gt_0 = prove
 (`!P (l:A list) (x:B). EX P l ==> 0 < LENGTH (dropUntil P l)`,
  STRIP_TAC THEN COMPLETE_INDUCT_ON "LENGTH l" THEN
  REPEAT STRIP_TAC THEN HOL4_RVEQ_TAC THEN RFS[ARITH_LIN_ss; PULL_FORALL] THEN
  QCASES_ON "l" THENL
   [RFS[ARITH_LIN_ss; EX];
    QCASES_ON "(P:A->bool) h" THENL
     [SIMP[ARITH_LIN_ss; dropUntil_def; NOT_NIL_EQ_LENGTH_NOT_0];
      SIMP[ARITH_LIN_ss; dropUntil_def] THEN
      LAST_ASSUM (MP_TAC o SPECL [`t:A list`]) THEN DISCH_TAC THEN RFS[ARITH_LIN_ss]]]);;

let LENGTH_dropUntil_takeUntil = prove
 (`!P (l:A list) (x:B).
     EX P l ==> LENGTH l = LENGTH (dropUntil P l) + LENGTH (takeUntil P l)`,
  STRIP_TAC THEN COMPLETE_INDUCT_ON "LENGTH l" THEN
  REPEAT STRIP_TAC THEN HOL4_RVEQ_TAC THEN RFS[ARITH_LIN_ss; PULL_FORALL] THEN
  QCASES_ON "l" THENL
   [SIMP[ARITH_LIN_ss; dropUntil_def; takeUntil_def];
    QCASES_ON "(P:A->bool) h" THENL
     [SIMP[ARITH_LIN_ss; dropUntil_def; takeUntil_def];
      SIMP[ARITH_LIN_ss; dropUntil_def; takeUntil_def] THEN
      RFS[ARITH_LIN_ss; GSYM SUC_ADD_SYM; SUC_ONE_ADD]]]);;

let LENGTH_takeUntil_takeUntilIncl = prove
 (`!P (l:A list).
     EX P l ==> SUC (LENGTH (takeUntil P l)) = LENGTH (takeUntilIncl P l)`,
  STRIP_TAC THEN COMPLETE_INDUCT_ON "LENGTH l" THEN
  REPEAT STRIP_TAC THEN HOL4_RVEQ_TAC THEN RFS[ARITH_LIN_ss; PULL_FORALL] THEN
  QCASES_ON "l" THENL
   [RFS[ARITH_LIN_ss; EX];
    QCASES_ON "(P:A->bool) h" THENL
     [SIMP[ARITH_LIN_ss; takeUntilIncl_def; takeUntil_def];
      SIMP[ARITH_LIN_ss; takeUntilIncl_def; takeUntil_def] THEN
      LAST_ASSUM (MP_TAC o SPECL [`t:A list`]) THEN RFS[ARITH_LIN_ss]]]);;

(* HOL4's LENGTH .. + LENGTH .. - 1 is (LENGTH .. + LENGTH ..) - 1 *)
let LENGTH_dropUntil_takeUntilIncl = prove
 (`!P (l:A list) (x:B).
     EX P l ==>
     LENGTH l = (LENGTH (dropUntil P l) + LENGTH (takeUntilIncl P l)) - 1`,
  STRIP_TAC THEN COMPLETE_INDUCT_ON "LENGTH l" THEN
  REPEAT STRIP_TAC THEN HOL4_RVEQ_TAC THEN RFS[ARITH_LIN_ss; PULL_FORALL] THEN
  QCASES_ON "l" THENL
   [SIMP[ARITH_LIN_ss; dropUntil_def; takeUntilIncl_def];
    QCASES_ON "(P:A->bool) h" THENL
     [SIMP[ARITH_LIN_ss; dropUntil_def; takeUntilIncl_def];
      SIMP[ARITH_LIN_ss; dropUntil_def; takeUntilIncl_def] THEN
      RFS[ARITH_LIN_ss; GSYM SUC_ADD_SYM; SUC_ONE_ADD; GSYM LENGTH_takeUntil_takeUntilIncl]]]);;

let LENGTH_dropUntil_leq = prove
 (`!P (l:A list). LENGTH (dropUntil P l) <= LENGTH l`,
  STRIP_TAC THEN COMPLETE_INDUCT_ON "LENGTH l" THEN
  REPEAT STRIP_TAC THEN HOL4_RVEQ_TAC THEN RFS[ARITH_LIN_ss; PULL_FORALL] THEN
  QCASES_ON "l" THENL
   [SIMP[ARITH_LIN_ss; dropUntil_def];
    QCASES_ON "(P:A->bool) h" THENL
     [SIMP[ARITH_LIN_ss; dropUntil_def];
      SIMP[ARITH_LIN_ss; dropUntil_def] THEN
      LAST_ASSUM (MP_TAC o SPECL [`t:A list`]) THEN STRIP_TAC THEN
      RFS[ARITH_LIN_ss; EX] THEN RES_TAC THEN SIMP[ARITH_LIN_ss]]]);;

let LENGTH_takeUntil_exists = prove
 (`!P (l:A list). EX P l <=> LENGTH (takeUntil P l) < LENGTH l`,
  STRIP_TAC THEN COMPLETE_INDUCT_ON "LENGTH l" THEN
  REPEAT STRIP_TAC THEN HOL4_RVEQ_TAC THEN RFS[ARITH_LIN_ss; PULL_FORALL] THEN
  QCASES_ON "l" THENL
   [RFS[ARITH_LIN_ss; EX];
    QCASES_ON "(P:A->bool) h" THENL
     [SIMP[ARITH_LIN_ss; takeUntil_def];
      SIMP[ARITH_LIN_ss; takeUntil_def] THEN
      LAST_ASSUM (MP_TAC o SPECL [`t:A list`]) THEN STRIP_TAC THEN
      RFS[ARITH_LIN_ss; EX] THEN RES_TAC]]);;

let takeUntil_not_exists = prove
 (`!P (l:A list). ~EX P l <=> takeUntil P l = l`,
  STRIP_TAC THEN COMPLETE_INDUCT_ON "LENGTH l" THEN
  REPEAT STRIP_TAC THEN HOL4_RVEQ_TAC THEN RFS[ARITH_LIN_ss; PULL_FORALL] THEN
  QCASES_ON "l" THENL
   [RFS[ARITH_LIN_ss; EX; takeUntil_def];
    QCASES_ON "(P:A->bool) h" THENL
     [SIMP[ARITH_LIN_ss; takeUntil_def];
      SIMP[ARITH_LIN_ss; takeUntil_def] THEN
      LAST_ASSUM (MP_TAC o SPECL [`t:A list`]) THEN STRIP_TAC THEN
      RFS[ARITH_LIN_ss; EX] THEN RES_TAC]]);;

let LENGTH_takeUntilIncl_exists_geq_1 = prove
 (`!P (l:A list). EX P l ==> 1 <= LENGTH (takeUntilIncl P l)`,
  STRIP_TAC THEN COMPLETE_INDUCT_ON "LENGTH l" THEN
  REPEAT STRIP_TAC THEN HOL4_RVEQ_TAC THEN RFS[ARITH_LIN_ss; PULL_FORALL] THEN
  QCASES_ON "l" THENL
   [RFS[ARITH_LIN_ss; EX];
    QCASES_ON "(P:A->bool) h" THENL
     [RFS[ARITH_LIN_ss; takeUntilIncl_def];
      RFS[ARITH_LIN_ss; takeUntilIncl_def]]]);;

let takeUntilIncl_not_exists = prove
 (`!P (l:A list). ~EX P l ==> takeUntilIncl P l = l`,
  STRIP_TAC THEN COMPLETE_INDUCT_ON "LENGTH l" THEN
  REPEAT STRIP_TAC THEN HOL4_RVEQ_TAC THEN RFS[ARITH_LIN_ss; PULL_FORALL] THEN
  QCASES_ON "l" THENL
   [RFS[ARITH_LIN_ss; ALL; takeUntilIncl_def];
    QCASES_ON "(P:A->bool) h" THENL
     [RFS[ARITH_LIN_ss; ALL];
      RFS[ARITH_LIN_ss; takeUntilIncl_def]]]);;

let dropUntilIncl_not_exists = prove
 (`!P (l:A list). ~EX P l ==> dropUntilIncl P l = []`,
  STRIP_TAC THEN COMPLETE_INDUCT_ON "LENGTH l" THEN
  REPEAT STRIP_TAC THEN HOL4_RVEQ_TAC THEN RFS[ARITH_LIN_ss; PULL_FORALL] THEN
  QCASES_ON "l" THENL
   [RFS[ARITH_LIN_ss; ALL; dropUntilIncl_def; dropUntil_def];
    QCASES_ON "(P:A->bool) h" THENL
     [RFS[ARITH_LIN_ss; ALL];
      RFS[ARITH_LIN_ss; dropUntilIncl_def; dropUntil_def]]]);;

let LENGTH_dropUntilIncl = prove
 (`!P (l:A list).
     (EX P l ==> LENGTH (dropUntilIncl P l) < LENGTH l) /\
     (~EX P l ==> LENGTH (dropUntilIncl P l) = 0) /\
     LENGTH (dropUntilIncl P l) <= LENGTH l`,
  (* Route difference: HOL4 proves the three conjuncts together by          *)
  (* completeInduct_on LENGTH l, case splits on l and P h and fs / metis_tac  *)
  (* steps; that script does not go through here (MESON, for metis_tac, goes  *)
  (* too deep on a goal that the kit's fs leaves in another form), so the     *)
  (* port derives the lemma from dropUntil's length lemmas and                *)
  (* dropUntilIncl_not_exists                                                 *)
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`P:A->bool`; `l:A list`] LENGTH_dropUntil_leq) THEN
  MP_TAC(ISPECL [`P:A->bool`; `l:A list`; `0`] dropUntil_length_gt_0) THEN
  MP_TAC(ISPECL [`P:A->bool`; `l:A list`] dropUntilIncl_not_exists) THEN
  ASM_CASES_TAC `EX (P:A->bool) l` THEN ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[dropUntilIncl_def; LENGTH_DROP] THEN ARITH_TAC;
    DISCH_THEN(fun th -> REWRITE_TAC[th; LENGTH; LE_0])]);;

let take_drop_eq_hd_cons = prove
 (`!(t:B) x y.
     y < LENGTH (l:A list) ==>
     CONS (HD (DROP y l)) (TAKE x (DROP (y + 1) l)) = TAKE (x + 1) (DROP y l)`,
  (* HOL4: cases on l and on DROP y l, DROP_EQ_CONS_IMP_DROP_SUC; here      *)
  (* DROP_CONS_EL                                                            *)
  REPEAT STRIP_TAC THEN FIRST_ASSUM(SUBST1_TAC o MATCH_MP DROP_CONS_EL) THEN
  REWRITE_TAC[HD; ADD1; TAKE_DEF; ADD_EQ_0; ARITH_EQ; ADD_SUB]);;

let chr_neq_ord_o_w8_neq = prove
 (`~(a = b) ==> ~(((word:num->byte) o ORD) a = ((word:num->byte) o ORD) b)`,
  (* HOL4: cases on the characters, fs[]; here val of the words *)
  REWRITE_TAC[o_THM] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `val:byte->num`) THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV THEN
  SIMP_TAC[MOD_LT; ORD_BOUND; ORD_11] THEN ASM_REWRITE_TAC[]);;

let chr_eq_ord_o_w8_eq = prove
 (`a = b ==> ((word:num->byte) o ORD) a = ((word:num->byte) o ORD) b`,
  SIMP_TAC[]);;

let takeUntilIncl_length_gt_0 = prove
 (`!P (l:A list) (x:B). EX P l ==> 0 < LENGTH (takeUntilIncl P l)`,
  STRIP_TAC THEN COMPLETE_INDUCT_ON "LENGTH l" THEN
  REPEAT STRIP_TAC THEN HOL4_RVEQ_TAC THEN RFS[ARITH_LIN_ss; PULL_FORALL] THEN
  QCASES_ON "l" THENL
   [RFS[ARITH_LIN_ss; EX];
    QCASES_ON "(P:A->bool) h" THENL
     [SIMP[ARITH_LIN_ss; takeUntilIncl_def; NOT_NIL_EQ_LENGTH_NOT_0];
      SIMP[ARITH_LIN_ss; takeUntilIncl_def] THEN
      LAST_ASSUM (MP_TAC o SPECL [`t:A list`]) THEN DISCH_TAC THEN RFS[ARITH_LIN_ss]]]);;

let takeUntilIncl_length_leq = prove
 (`!P (l:A list). LENGTH (takeUntilIncl P l) <= LENGTH l`,
  STRIP_TAC THEN COMPLETE_INDUCT_ON "LENGTH l" THEN
  REPEAT STRIP_TAC THEN HOL4_RVEQ_TAC THEN RFS[ARITH_LIN_ss; PULL_FORALL] THEN
  QCASES_ON "l" THENL
   [RFS[ARITH_LIN_ss; takeUntilIncl_def];
    QCASES_ON "(P:A->bool) h" THENL
     [SIMP[ARITH_LIN_ss; takeUntilIncl_def; NOT_NIL_EQ_LENGTH_NOT_0];
      SIMP[ARITH_LIN_ss; takeUntilIncl_def] THEN
      LAST_ASSUM (MP_TAC o SPECL [`t:A list`]) THEN DISCH_TAC THEN RFS[ARITH_LIN_ss]]]);;

let takeUntilIncl_exists_last = prove
 (`!P (l:A list) (x:B). EX P l ==> P (LAST (takeUntilIncl P l))`,
  STRIP_TAC THEN COMPLETE_INDUCT_ON "LENGTH l" THEN
  REPEAT STRIP_TAC THEN HOL4_RVEQ_TAC THEN RFS[ARITH_LIN_ss; PULL_FORALL] THEN
  QCASES_ON "l" THENL
   [RFS[ARITH_LIN_ss; EX];
    QCASES_ON "(P:A->bool) h" THENL
     [SIMP[ARITH_LIN_ss; takeUntilIncl_def; NOT_NIL_EQ_LENGTH_NOT_0; LAST_DEF];
      RFS[ARITH_LIN_ss; takeUntilIncl_def; LAST_DEF; EX] THEN
      QBY "~(t = [])" (IMP_RES_TAC EXISTS_MEM THEN IMP_RES_TAC NOT_NULL_MEM THEN RFS[ARITH_LIN_ss; NULL_EQ]) THEN
      CASE_TAC THENL
       [IMP_RES_TAC takeUntilIncl_length_gt_0 THEN FS[ARITH_LIN_ss; NOT_NIL_EQ_LENGTH_NOT_0];
        ALL_TAC] THEN
      LAST_ASSUM (MP_TAC o SPECL [`t:A list`]) THEN DISCH_TAC THEN RFS[ARITH_LIN_ss]]]);;

(* the suffix test of a one-character string is a test of the last          *)
(* character (HOL4 goes through isStringThere_SEG and SEG1 in each proof)    *)
let BAS6PAUX_isSuffix_chr = prove
 (`!c l. isSuffix (chr_to_str c) (implode l) <=> ~(l = []) /\ LAST l = c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[isSuffix_def; chr_to_str_def; strlen_implode; LENGTH] THEN
  ASM_CASES_TAC `l:char list = []` THEN ASM_REWRITE_TAC[LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  SUBGOAL_THEN `1 <= LENGTH (l:char list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LENGTH_EQ_NIL; ARITH_RULE `1 <= n <=> ~(n = 0)`]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`0`; `LENGTH (l:char list) - 1`]
    (INST [`[c:char]`,`s1:char list`; `l:char list`,`s2:char list`; `1`,`n:num`]
          isStringThere_SEG)) THEN
  ANTS_TAC THENL [REWRITE_TAC[LENGTH] THEN ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `LENGTH (l:char list) - 1 < LENGTH l` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[SEG1; LENGTH; ARITH_RULE `0 < SUC 0`; EL; HD; CONS_11; LAST_EL] THEN
  MESON_TAC[]);;

let exists_chr_isSuffix = prove
 (`!(P:B) l.
     EX ((=) c) l ==>
     (isSuffix (chr_to_str c) (implode (takeUntilIncl ((=) c) l)) <=>
      ((=) c) (LAST (takeUntilIncl ((=) c) l)))`,
  (* Route difference: HOL4 proves it by completeInduct_on LENGTH l through  *)
  (* isStringThere_SEG, SEG1 and the elements; the port by                    *)
  (* BAS6PAUX_isSuffix_chr                                                    *)
  REPEAT STRIP_TAC THEN REWRITE_TAC[BAS6PAUX_isSuffix_chr] THEN
  MP_TAC(ISPECL [`(=) (c:char)`; `l:char list`; `0`] takeUntilIncl_length_gt_0) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `takeUntilIncl ((=) (c:char)) l = []` THEN
  ASM_REWRITE_TAC[LENGTH; LT_REFL] THEN
  DISCH_THEN(K ALL_TAC) THEN MATCH_ACCEPT_TAC EQ_SYM_EQ);;

let not_exists_chr_not_isSuffix = prove
 (`!l. 0 < LENGTH l /\ ~EX ((=) c) l ==> ~isSuffix (chr_to_str c) (implode l)`,
  (* Route difference: HOL4 proves it by completeInduct_on LENGTH l with     *)
  (* SEG_CONS and SEG1; the port from the last character, a member of l       *)
  (* (BAS6PAUX_isSuffix_chr)                                                  *)
  REWRITE_TAC[BAS6PAUX_isSuffix_chr; GSYM LENGTH_EQ_NIL] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`c:char`; `l:char list`] MEM_LAST_NOT_NIL) THEN
  ASM_REWRITE_TAC[GSYM LENGTH_EQ_NIL] THEN
  UNDISCH_TAC `~EX ((=) (c:char)) l` THEN REWRITE_TAC[GSYM EX_MEM] THEN
  ASM_MESON_TAC[]);;

let isSuffix_char_strlen_gt_0 = prove
 (`!(P:B) l. isSuffix (chr_to_str (c:char)) (implode l) ==> 0 < LENGTH l`,
  STRIP_TAC THEN COMPLETE_INDUCT_ON "LENGTH (l:char list)" THEN
  REPEAT STRIP_TAC THEN HOL4_RVEQ_TAC THEN RFS[ARITH_LIN_ss; PULL_FORALL] THEN
  QCASES_ON "l" THENL
   [RFS[ARITH_LIN_ss; isSuffix_def; chr_to_str_def];
    QCASES_ON "((=) (c:char)) h" THENL
     [SIMP[ARITH_LIN_ss; takeUntilIncl_def; isSuffix_def; chr_to_str_def; NOT_NIL_EQ_LENGTH_NOT_0;
           isStringThere_SEG];
      SIMP[ARITH_LIN_ss; takeUntilIncl_def; isSuffix_def; chr_to_str_def; NOT_NIL_EQ_LENGTH_NOT_0;
           isStringThere_SEG]]]);;

let STRCAT_eq_MAP_n2w_o_ORD_append = prove
 (`APPEND l r =
   MAP (CHR o (val:byte->num)) (APPEND (MAP (word o ORD) l) (MAP (word o ORD) r))`,
  REWRITE_TAC[MAP_APPEND; MAP_MAP_o; GSYM o_ASSOC; CHR_w2n_n2w_ORD; MAP_I; I_THM]);;

let EL_STRCAT = prove
 (`!(l:char list). EL (LENGTH (r:char list) - 1) r = EL ((LENGTH r - 1) + LENGTH l) (APPEND l r)`,
  (* HOL4's STRLEN r - 1 + STRLEN l is (STRLEN r - 1) + STRLEN l *)
  SIMP[EL_APPEND_EQN; MAP_MAP_o; CHR_w2n_n2w_ORD] THEN ARITH_TAC);;

let isSuffix_char_implode_strcat = prove
 (`!l r (c:char).
     0 < LENGTH r ==>
     (isSuffix (chr_to_str c) (implode r) <=>
      isSuffix (chr_to_str c) (implode (APPEND l r)))`,
  (* HOL4: isSuffix_def, isStringThere_SEG, SEG1, EL_APPEND_EQN; here the   *)
  (* last character (BAS6PAUX_isSuffix_chr, LAST_APPEND)                     *)
  REPEAT STRIP_TAC THEN REWRITE_TAC[BAS6PAUX_isSuffix_chr; LAST_APPEND; APPEND_EQ_NIL] THEN
  SUBGOAL_THEN `~(r:char list = [])` (fun th -> REWRITE_TAC[th]) THEN
  ASM_MESON_TAC[LENGTH; LT_REFL]);;

(* a byte is the code of a character exactly when the character is CHR of   *)
(* the byte (HOL4's steps: chr_eq_ord_o_w8_eq, CHR_w2n_n2w_ORD_simp)         *)
let BAS6PAUX_word_ORD_eq = prove
 (`!x (h:byte). (word (ORD x) = h) <=> x = CHR (val h)`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[CHR_w2n_n2w_ORD_simp];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[LSTRAUX_ORD_CHR_MOD] THEN
  MP_TAC(ISPEC `h:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[MOD_LT; WORD_VAL]);;

let exists_eq_o_map = prove
 (`!(P:B) l.
     EX ((=) ((word o ORD) x)) l <=> EX ((=) x) (MAP (CHR o val) (l:byte list))`,
  STRIP_TAC THEN COMPLETE_INDUCT_ON "LENGTH (l:byte list)" THEN
  REPEAT STRIP_TAC THEN HOL4_RVEQ_TAC THEN RFS[ARITH_LIN_ss; PULL_FORALL] THEN
  QCASES_ON "l" THENL
   [RFS[ARITH_LIN_ss; EX];
    QCASES_ON "((=) (((word:num->byte) o ORD) x)) h" THENL
     [RFS[ARITH_LIN_ss; EX] THEN DISJ1_TAC THEN ASM_MESON_TAC[CHR_w2n_n2w_ORD_simp; o_THM];
      RFS[ARITH_LIN_ss; EX] THEN EQ_TAC THENL
       [STRIP_TAC THEN DISJ2_TAC THEN RFS[ARITH_LIN_ss];
        STRIP_TAC THEN IMP_RES_TAC chr_eq_ord_o_w8_eq THEN RFS[ARITH_LIN_ss; o_THM]]]]);;

let exists_eq_o_map2 = prove
 (`!(P:B) l.
     EX ((=) ((word o ORD) x)) (MAP ((word:num->byte) o ORD) l) <=> EX ((=) x) (l:char list)`,
  STRIP_TAC THEN COMPLETE_INDUCT_ON "LENGTH (l:char list)" THEN
  REPEAT STRIP_TAC THEN HOL4_RVEQ_TAC THEN RFS[ARITH_LIN_ss; PULL_FORALL] THEN
  QCASES_ON "l" THENL
   [RFS[ARITH_LIN_ss; EX];
    QCASES_ON "((=) (x:char)) h" THENL
     [RFS[ARITH_LIN_ss; EX] THEN DISJ1_TAC THEN ASM_MESON_TAC[CHR_w2n_n2w_ORD_simp; o_THM];
      RFS[ARITH_LIN_ss; EX] THEN EQ_TAC THENL
       [(* HOL4: Cases_on `x` \\ Cases_on `h` \\ fs [] (HOL4's characters are CHR n  *)
        (* with n < 256); here ORD_BOUND, MOD_LT and ORD_11                    *)
        STRIP_TAC THEN RFS[ARITH_LIN_ss; ORD_BOUND; MOD_LT; ORD_11];
        STRIP_TAC THEN DISJ2_TAC THEN RFS[ARITH_LIN_ss]]]]);;

let map_w82c_takeUntilIncl_eq_takeUntilIncl_map_c2w8 = prove
 (`!(P:B) l.
     takeUntilIncl ((=) c) (MAP (CHR o val) (l:byte list)) =
     MAP (CHR o (val:byte->num))
       (takeUntilIncl ((=) (((word:num->byte) o ORD) c)) (l:byte list))`,
  STRIP_TAC THEN COMPLETE_INDUCT_ON "LENGTH (l:byte list)" THEN
  REPEAT STRIP_TAC THEN HOL4_RVEQ_TAC THEN RFS[ARITH_LIN_ss; PULL_FORALL] THEN
  QCASES_ON "l" THENL
   [RFS[ARITH_LIN_ss; takeUntilIncl_def];
    QCASES_ON "c = CHR (val (h:byte))" THENL
     [RFS[ARITH_LIN_ss; takeUntilIncl_def];
      RFS[ARITH_LIN_ss; takeUntilIncl_def] THEN
      IMP_RES_TAC chr_neq_ord_o_w8_neq THEN RFS[ARITH_LIN_ss; o_THM]]]);;

let map_w82c_takeUntilIncl_eq_takeUntilIncl_map_c2w8_2 = prove
 (`!(P:B) l.
     takeUntilIncl ((=) c) (l:char list) =
     MAP (CHR o (val:byte->num))
       (takeUntilIncl ((=) (((word:num->byte) o ORD) c)) (MAP ((word:num->byte) o ORD) l))`,
  STRIP_TAC THEN COMPLETE_INDUCT_ON "LENGTH (l:char list)" THEN
  REPEAT STRIP_TAC THEN HOL4_RVEQ_TAC THEN RFS[ARITH_LIN_ss; PULL_FORALL] THEN
  QCASES_ON "l" THENL
   [RFS[ARITH_LIN_ss; takeUntilIncl_def];
    QCASES_ON "c = h" THENL
     [RFS[ARITH_LIN_ss; takeUntilIncl_def];
      RFS[ARITH_LIN_ss; takeUntilIncl_def] THEN
      IMP_RES_TAC chr_neq_ord_o_w8_neq THEN RFS[ARITH_LIN_ss; o_THM]]]);;

let map_w82c_dropUntilIncl_eq_dropUntilIncl_map_c2w8 = prove
 (`!(P:B) l.
     dropUntilIncl ((=) c) (MAP (CHR o val) (l:byte list)) =
     MAP (CHR o (val:byte->num))
       (dropUntilIncl ((=) (((word:num->byte) o ORD) c)) (l:byte list))`,
  STRIP_TAC THEN COMPLETE_INDUCT_ON "LENGTH (l:byte list)" THEN
  REPEAT STRIP_TAC THEN HOL4_RVEQ_TAC THEN RFS[ARITH_LIN_ss; PULL_FORALL] THEN
  QCASES_ON "l" THENL
   [RFS[ARITH_LIN_ss; dropUntilIncl_def; dropUntil_def];
    QCASES_ON "c = CHR (val (h:byte))" THENL
     [RFS[ARITH_LIN_ss; dropUntilIncl_def; dropUntil_def];
      RFS[ARITH_LIN_ss; dropUntilIncl_def; dropUntil_def] THEN
      IMP_RES_TAC chr_neq_ord_o_w8_neq THEN RFS[ARITH_LIN_ss; o_THM]]]);;

let map_w82c_dropUntilIncl_eq_dropUntilIncl_map_c2w8_2 = prove
 (`!(P:B) l.
     dropUntilIncl ((=) c) (l:char list) =
     MAP (CHR o (val:byte->num))
       (dropUntilIncl ((=) (((word:num->byte) o ORD) c)) (MAP ((word:num->byte) o ORD) l))`,
  STRIP_TAC THEN COMPLETE_INDUCT_ON "LENGTH (l:char list)" THEN
  REPEAT STRIP_TAC THEN HOL4_RVEQ_TAC THEN RFS[ARITH_LIN_ss; PULL_FORALL] THEN
  QCASES_ON "l" THENL
   [RFS[ARITH_LIN_ss; dropUntilIncl_def; dropUntil_def];
    QCASES_ON "c = h" THENL
     [RFS[ARITH_LIN_ss; dropUntilIncl_def; dropUntil_def] THEN
      RFS[ARITH_LIN_ss; MAP_MAP_o; CHR_w2n_n2w_ORD];
      RFS[ARITH_LIN_ss; dropUntilIncl_def; dropUntil_def] THEN
      IMP_RES_TAC chr_neq_ord_o_w8_neq THEN RFS[ARITH_LIN_ss; o_THM]]]);;

let takeUntilIncl_exists = prove
 (`!P (l:A list) (x:B). EX P l ==> EX P (takeUntilIncl P l)`,
  STRIP_TAC THEN COMPLETE_INDUCT_ON "LENGTH l" THEN
  REPEAT STRIP_TAC THEN HOL4_RVEQ_TAC THEN RFS[ARITH_LIN_ss; PULL_FORALL] THEN
  QCASES_ON "l" THENL
   [RFS[ARITH_LIN_ss; EX];
    QCASES_ON "(P:A->bool) h" THENL
     [SIMP[ARITH_LIN_ss; takeUntilIncl_def; NOT_NIL_EQ_LENGTH_NOT_0];
      RFS[ARITH_LIN_ss; takeUntilIncl_def; EX]]]);;

let takeUntilIncl_append_exists_l = prove
 (`!P (l:A list) (x:B). EX P l ==> takeUntilIncl P (APPEND l r) = takeUntilIncl P l`,
  STRIP_TAC THEN COMPLETE_INDUCT_ON "LENGTH l" THEN
  REPEAT STRIP_TAC THEN HOL4_RVEQ_TAC THEN RFS[ARITH_LIN_ss; PULL_FORALL] THEN
  QCASES_ON "l" THENL
   [RFS[ARITH_LIN_ss; EX];
    SIMP[ARITH_LIN_ss; APPEND_EQ_CONS] THEN
    QCASES_ON "(P:A->bool) h" THENL
     [SIMP[ARITH_LIN_ss; takeUntilIncl_def; NOT_NIL_EQ_LENGTH_NOT_0];
      RFS[ARITH_LIN_ss; takeUntilIncl_def; EX]]]);;

let takeUntil_append_exists_l = prove
 (`!P (l:A list) (x:B). EX P l ==> takeUntil P (APPEND l r) = takeUntil P l`,
  STRIP_TAC THEN COMPLETE_INDUCT_ON "LENGTH l" THEN
  REPEAT STRIP_TAC THEN HOL4_RVEQ_TAC THEN RFS[ARITH_LIN_ss; PULL_FORALL] THEN
  QCASES_ON "l" THENL
   [RFS[ARITH_LIN_ss; EX];
    SIMP[ARITH_LIN_ss; APPEND_EQ_CONS] THEN
    QCASES_ON "(P:A->bool) h" THENL
     [SIMP[ARITH_LIN_ss; takeUntil_def; NOT_NIL_EQ_LENGTH_NOT_0];
      SIMP[ARITH_LIN_ss; takeUntil_def; EX] THEN
      LAST_ASSUM (MP_TAC o SPECL [`t:A list`]) THEN DISCH_TAC THEN RFS[ARITH_LIN_ss]]]);;

let takeUntil_append_not_exists_l = prove
 (`!P (l:A list) (x:B). ~EX P l ==> takeUntil P (APPEND l r) = APPEND l (takeUntil P r)`,
  STRIP_TAC THEN COMPLETE_INDUCT_ON "LENGTH l" THEN
  REPEAT STRIP_TAC THEN HOL4_RVEQ_TAC THEN RFS[ARITH_LIN_ss; PULL_FORALL] THEN
  QCASES_ON "l" THENL
   [RFS[ARITH_LIN_ss; EX];
    QCASES_ON "(P:A->bool) h" THENL
     [RFS[ARITH_LIN_ss; ALL];
      SIMP[ARITH_LIN_ss; takeUntil_def] THEN
      LAST_ASSUM (MP_TAC o SPECL [`t:A list`]) THEN DISCH_TAC THEN RFS[ARITH_LIN_ss]]]);;

let takeUntilIncl_append_not_exists_l = prove
 (`!P (l:A list) (x:B).
     ~EX P l ==> takeUntilIncl P (APPEND l r) = APPEND l (takeUntilIncl P r)`,
  STRIP_TAC THEN COMPLETE_INDUCT_ON "LENGTH l" THEN
  REPEAT STRIP_TAC THEN HOL4_RVEQ_TAC THEN RFS[ARITH_LIN_ss; PULL_FORALL] THEN
  QCASES_ON "l" THENL
   [RFS[ARITH_LIN_ss; EX];
    QCASES_ON "(P:A->bool) h" THENL
     [RFS[ARITH_LIN_ss; ALL];
      SIMP[ARITH_LIN_ss; takeUntilIncl_def] THEN
      LAST_ASSUM (MP_TAC o SPECL [`t:A list`]) THEN DISCH_TAC THEN RFS[ARITH_LIN_ss]]]);;

let dropUntilIncl_append_exists_l = prove
 (`!P (l:A list) (x:B).
     EX P l ==> dropUntilIncl P (APPEND l r) = APPEND (dropUntilIncl P l) r`,
  STRIP_TAC THEN COMPLETE_INDUCT_ON "LENGTH l" THEN
  REPEAT STRIP_TAC THEN HOL4_RVEQ_TAC THEN RFS[ARITH_LIN_ss; PULL_FORALL] THEN
  QCASES_ON "l" THENL
   [RFS[ARITH_LIN_ss; EX];
    QCASES_ON "(P:A->bool) h" THENL
     [RFS[ARITH_LIN_ss; dropUntil_def; dropUntilIncl_def];
      RFS[ARITH_LIN_ss; dropUntilIncl_def; dropUntil_def]]]);;

let dropUntilIncl_append_not_exists_l = prove
 (`!P (l:A list) (x:B).
     ~EX P l ==> dropUntilIncl P (APPEND l r) = dropUntilIncl P r`,
  STRIP_TAC THEN COMPLETE_INDUCT_ON "LENGTH l" THEN
  REPEAT STRIP_TAC THEN HOL4_RVEQ_TAC THEN RFS[ARITH_LIN_ss; PULL_FORALL] THEN
  QCASES_ON "l" THENL
   [RFS[ARITH_LIN_ss; EX];
    QCASES_ON "(P:A->bool) h" THENL
     [RFS[ARITH_LIN_ss; dropUntil_def; dropUntilIncl_def];
      RFS[ARITH_LIN_ss; dropUntilIncl_def; dropUntil_def]]]);;

let LENGTH_dropUntil_takeUntilIncl2 = prove
 (`!P (l:A list) (x:B).
     EX P l ==> SUC (LENGTH l) = LENGTH (dropUntil P l) + LENGTH (takeUntilIncl P l)`,
  STRIP_TAC THEN COMPLETE_INDUCT_ON "LENGTH l" THEN
  REPEAT STRIP_TAC THEN HOL4_RVEQ_TAC THEN RFS[ARITH_LIN_ss; PULL_FORALL] THEN
  QCASES_ON "l" THENL
   [RFS[ARITH_LIN_ss; ALL];
    QCASES_ON "(P:A->bool) h" THENL
     [SIMP[ARITH_LIN_ss; dropUntil_def; takeUntilIncl_def];
      SIMP[ARITH_LIN_ss; dropUntil_def; takeUntilIncl_def] THEN
      RFS[ARITH_LIN_ss; GSYM SUC_ADD_SYM; SUC_ONE_ADD; GSYM LENGTH_takeUntil_takeUntilIncl]]]);;

let LENGTH_dropUntilIncl_takeUntilIncl = prove
 (`!P (l:A list). LENGTH l = LENGTH (dropUntilIncl P l) + LENGTH (takeUntilIncl P l)`,
  QBY "!P (l:A list). EX P l ==> LENGTH l = LENGTH (dropUntilIncl P l) + LENGTH (takeUntilIncl P l)"
    (STRIP_TAC THEN COMPLETE_INDUCT_ON "LENGTH l" THEN
     REPEAT STRIP_TAC THEN HOL4_RVEQ_TAC THEN RFS[ARITH_LIN_ss; PULL_FORALL] THEN
     QCASES_ON "l" THENL
      [SIMP[ARITH_LIN_ss; dropUntil_def; dropUntilIncl_def; takeUntilIncl_def];
       QCASES_ON "(P:A->bool) h" THENL
        [SIMP[ARITH_LIN_ss; dropUntil_def; dropUntilIncl_def; takeUntilIncl_def];
         SIMP[ARITH_LIN_ss; dropUntil_def; dropUntilIncl_def; takeUntilIncl_def] THEN
         RFS[ARITH_LIN_ss; GSYM SUC_ADD_SYM; SUC_ONE_ADD; GSYM LENGTH_takeUntil_takeUntilIncl] THEN
         RFS[ARITH_LIN_ss; dropUntilIncl_def]]]) THEN
  REPEAT STRIP_TAC THEN REVERSE_TAC (QCASES_ON "EX (P:A->bool) l") THENL
   [RFS[ARITH_LIN_ss; dropUntilIncl_not_exists; takeUntilIncl_not_exists]; ALL_TAC] THEN
  LAST_ASSUM (MP_TAC o SPECL [`P:A->bool`; `l:A list`]) THEN STRIP_TAC THEN RFS[ARITH_LIN_ss]);;

let LENGTH_dropUntilIncl_dropUntil = prove
 (`!P (ls:A list). LENGTH (dropUntilIncl P ls) = LENGTH (dropUntil P ls) - 1`,
  STRIP_TAC THEN COMPLETE_INDUCT_ON "LENGTH ls" THEN
  REPEAT STRIP_TAC THEN HOL4_RVEQ_TAC THEN RFS[ARITH_LIN_ss; PULL_FORALL] THEN
  QCASES_ON "ls" THENL [RFS[ARITH_LIN_ss; dropUntilIncl_def; dropUntil_def]; ALL_TAC] THEN
  QCASES_ON "(P:A->bool) h" THENL
   [RFS[ARITH_LIN_ss; dropUntilIncl_def; dropUntil_def];
    RFS[ARITH_LIN_ss; dropUntilIncl_def; dropUntil_def]]);;

(* HOL4: LENGTH extra + STRLEN l + (if NULL r then 0 else 1) is             *)
(* (LENGTH extra + STRLEN l) + ..; extra is polymorphic, as in HOL4         *)
let TextIOProof_lineForwardFD_def = cake_def
  `TextIOProof_lineForwardFD (buff:byte list) fs fd (extra:A list) =
     match fsFFI_get_file_content fs fd with
       NONE -> fs
     | SOME (content,pos') ->
         if EX ((=) (word 10:byte)) buff then fs
         else if pos' < LENGTH content then
           (let (l,r) = SPLITP ((=) (CHR 10)) (DROP pos' content) in
              forwardFD fs fd ((LENGTH extra + LENGTH l) + (if NULL r then 0 else 1)))
         else fs`;;

let takeLine_def = cake_def
  `takeLine s = takeUntilIncl ((=) (CHR 10)) s`;;

let dropLine_def = cake_def
  `dropLine s = dropUntilIncl ((=) (CHR 10)) s`;;

let inputLine_def = cake_def
  `inputLine s =
     implode (if EX ((=) (CHR 10)) s then takeLine s else APPEND s [CHR 10])`;;

let gen_inputLine_def = cake_def
  `gen_inputLine c s =
     implode (if EX ((=) c) s then takeUntilIncl ((=) c) s else APPEND s [c])`;;

let SPLITP_takeUntil_dropUntil = prove
 (`!P (ls:A list). SPLITP P ls = (takeUntil P ls, dropUntil P ls)`,
  STRIP_TAC THEN COMPLETE_INDUCT_ON "LENGTH ls" THEN
  REPEAT STRIP_TAC THEN HOL4_RVEQ_TAC THEN RFS[ARITH_LIN_ss; PULL_FORALL] THEN
  QCASES_ON "ls" THENL [RFS[ARITH_LIN_ss; SPLITP_DEF; takeUntil_def; dropUntil_def]; ALL_TAC] THEN
  QCASES_ON "(P:A->bool) h" THENL [RFS[ARITH_LIN_ss; SPLITP_DEF; takeUntil_def; dropUntil_def]; ALL_TAC] THEN
  RFS[ARITH_LIN_ss; SPLITP_DEF; takeUntil_def; dropUntil_def]);;

let LENGTH_dropUntil = prove
 (`!P (ls:A list).
     (EX P ls ==> 0 < LENGTH (dropUntil P ls)) /\
     (~EX P ls ==> LENGTH (dropUntil P ls) = 0) /\
     LENGTH (dropUntil P ls) <= LENGTH ls`,
  REPEAT STRIP_TAC THENL
   [ASM_MESON_TAC[dropUntil_length_gt_0];
    POP_ASSUM MP_TAC THEN SPEC_TAC(`ls:A list`,`ls:A list`) THEN
    LIST_INDUCT_TAC THEN FS[dropUntil_def; EX; LENGTH];
    REWRITE_TAC[LENGTH_dropUntil_leq]]);;

let LENGTH_takeUntilIncl_w8_takeUntilIncl_chr = prove
 (`!(ls:B).
     LENGTH (takeUntilIncl ((=) (word 10:byte)) (MAP (word o ORD) (DROP pos content))) =
     LENGTH (takeUntilIncl ((=) (CHR 10)) (DROP pos content))`,
  GEN_TAC THEN
  QBY "(word 10:byte) = (word o ORD) (CHR 10)" (SIMP[o_THM; ORD_CHR_RWT; ARITH]) THEN
  POP_ASSUM SUBST1_TAC THEN
  SIMP[map_w82c_takeUntilIncl_eq_takeUntilIncl_map_c2w8_2; LENGTH_MAP]);;

let takeLine_hd_not_newline = prove
 (`!h t. ~(h = CHR 10) ==> takeLine (CONS h t) = CONS h (takeLine t)`,
  FS[takeLine_def; takeUntilIncl_def]);;

let takeLine_hd_newline = prove
 (`!h t. h = CHR 10 ==> takeLine (CONS h t) = [CHR 10]`,
  FS[takeLine_def; takeUntilIncl_def]);;

let FIELDS_hd_newline = prove
 (`!t. FIELDS ((=) (CHR 10)) (CONS (CHR 10) t) = CONS [] (FIELDS ((=) (CHR 10)) t)`,
  REPEAT STRIP_TAC THEN SIMP[FIELDS_def; SPLITP_DEF; NULL; TL]);;

(* dropUntil as a DROP (used for HOL4's SPLITP_takeUntil steps) *)
let BAS6PAUX_dropUntil_DROP = prove
 (`!P (l:A list). dropUntil P l = DROP (LENGTH (takeUntil P l)) l`,
  GEN_TAC THEN HOL4_INDUCT_TAC THEN REPEAT GEN_TAC THEN
  SIMP[dropUntil_def; takeUntil_def; DROP_DEF] THEN
  COND_CASES_TAC THEN SIMP[LENGTH; DROP_DEF; NOT_SUC; SUC_SUB1]);;

let SPLITP_takeUntil = prove
 (`!l. SPLITP ((=) (CHR 10)) l =
       (takeUntil ((=) (CHR 10)) l, DROP (LENGTH (takeUntil ((=) (CHR 10)) l)) l)`,
  COMPLETE_INDUCT_ON "LENGTH (l:char list)" THEN
  REPEAT STRIP_TAC THEN HOL4_RVEQ_TAC THEN RFS[ARITH_LIN_ss; PULL_FORALL] THEN
  QCASES_ON "l" THENL
   [RFS[ARITH_LIN_ss; SPLITP_DEF; takeUntil_def];
    QCASES_ON "h = CHR 10" THENL
     [RFS[ARITH_LIN_ss; SPLITP_DEF; takeUntil_def];
      RFS[ARITH_LIN_ss; SPLITP_DEF; takeUntil_def]]]);;

let LENGTH_takeUntil = prove
 (`!P (l:A list). LENGTH (takeUntil P l) <= LENGTH l`,
  STRIP_TAC THEN COMPLETE_INDUCT_ON "LENGTH l" THEN
  REPEAT STRIP_TAC THEN HOL4_RVEQ_TAC THEN RFS[ARITH_LIN_ss; PULL_FORALL] THEN
  QCASES_ON "l" THENL
   [RFS[ARITH_LIN_ss; takeUntil_def];
    RFS[ARITH_LIN_ss; takeUntil_def] THEN
    CASE_TAC THENL [RFS[ARITH_LIN_ss]; ALL_TAC] THEN
    RFS[ARITH_LIN_ss; LENGTH]]);;

(* FIELDS by takeUntil and dropUntil: the first field and the rest         *)
let BAS6PAUX_FIELDS_EX = prove
 (`!P l. FIELDS P l =
         if EX P l then CONS (takeUntil P l) (FIELDS P (TL (dropUntil P l))) else [l]`,
  GEN_TAC THEN LIST_INDUCT_TAC THENL [REWRITE_TAC[FIELDS_def; EX]; ALL_TAC] THEN
  REWRITE_TAC[FIELDS_def; SPLITP_takeUntil_dropUntil; pair_CASE] THEN
  ASM_CASES_TAC `(P:char->bool) h` THEN
  ASM_REWRITE_TAC[takeUntil_def; dropUntil_def; EX; NULL; TL] THEN
  ASM_CASES_TAC `EX (P:char->bool) t` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `~NULL (dropUntil (P:char->bool) t)` (fun th -> REWRITE_TAC[th]) THEN
    ASM_MESON_TAC[LENGTH_dropUntil; NULL_EQ; LENGTH; LT_REFL];
    SUBGOAL_THEN `NULL (dropUntil (P:char->bool) t) /\ takeUntil P t = t`
      (fun th -> REWRITE_TAC[th]) THEN
    ASM_MESON_TAC[LENGTH_dropUntil; NULL_EQ; LENGTH_EQ_NIL; takeUntil_not_exists]]);;

let FIELDS_takeUntil = prove
 (`!l. LENGTH (takeUntil ((=) (CHR 10)) l) < LENGTH l ==>
       FIELDS ((=) (CHR 10)) l =
       CONS (takeUntil ((=) (CHR 10)) l)
            (FIELDS ((=) (CHR 10)) (TL (DROP (LENGTH (takeUntil ((=) (CHR 10)) l)) l)))`,
  (* Route difference: HOL4 proves it by completeInduct_on LENGTH l with     *)
  (* FIELDS_def and SPLITP_takeUntil; the port by BAS6PAUX_FIELDS_EX          *)
  REWRITE_TAC[GSYM LENGTH_takeUntil_exists; GSYM BAS6PAUX_dropUntil_DROP] THEN
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC LAND_CONV [BAS6PAUX_FIELDS_EX] THEN
  ASM_REWRITE_TAC[]);;

(* splitlines by the first line (the HOL4 proofs below unfold splitlines_def *)
(* and FIELDS case by case)                                                  *)
let BAS6PAUX_splitlines_EX = prove
 (`!l. EX ((=) (CHR 10)) l ==>
       splitlines l =
       CONS (takeUntil ((=) (CHR 10)) l) (splitlines (TL (dropUntil ((=) (CHR 10)) l)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[splitlines_def; LET_DEF; LET_END_DEF] THEN
  SUBGOAL_THEN
   `FIELDS ((=) (CHR 10)) l =
    CONS (takeUntil ((=) (CHR 10)) l) (FIELDS ((=) (CHR 10)) (TL (dropUntil ((=) (CHR 10)) l)))`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [BAS6PAUX_FIELDS_EX] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LAST; BUTLAST; FIELDS_NEQ_NIL] THEN
  COND_CASES_TAC THEN REWRITE_TAC[]);;

let splitlines_hd_newline = prove
 (`!t. splitlines (CONS (CHR 10) t) = CONS [] (splitlines t)`,
  GEN_TAC THEN MP_TAC(SPEC `CONS (CHR 10) t` BAS6PAUX_splitlines_EX) THEN
  REWRITE_TAC[EX; takeUntil_def; dropUntil_def; TL]);;

let splitlines_takeUntil_exists = prove
 (`!l. EX ((=) (CHR 10)) l ==>
       splitlines l =
       CONS (takeUntil ((=) (CHR 10)) l)
            (splitlines (TL (DROP (LENGTH (takeUntil ((=) (CHR 10)) l)) l)))`,
  REWRITE_TAC[GSYM BAS6PAUX_dropUntil_DROP; BAS6PAUX_splitlines_EX]);;

(* TL of a nonempty list is its DROP 1 *)
let BAS6PAUX_TL_DROP = prove
 (`!(l:A list) n. n < LENGTH l ==> TL (DROP n l) = DROP (SUC n) l`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(SUBST1_TAC o MATCH_MP DROP_CONS_EL) THEN
  REWRITE_TAC[TL]);;

let splitlines_takeUntil_exists2 = prove
 (`!l. EX ((=) (CHR 10)) l ==>
       splitlines l =
       CONS (takeUntil ((=) (CHR 10)) l)
            (splitlines (DROP (SUC (LENGTH (takeUntil ((=) (CHR 10)) l))) l))`,
  REPEAT STRIP_TAC THEN IMP_RES_TAC splitlines_takeUntil_exists THEN
  POP_ASSUM SUBST1_TAC THEN
  SUBGOAL_THEN `LENGTH (takeUntil ((=) (CHR 10)) l) < LENGTH l`
    (fun th -> REWRITE_TAC[MATCH_MP BAS6PAUX_TL_DROP th]) THEN
  ASM_MESON_TAC[LENGTH_takeUntil_exists]);;

let splitlines_not_exists = prove
 (`!l. ~EX ((=) (CHR 10)) l /\ ~NULL l ==> splitlines l = [l]`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[splitlines_def; LET_DEF; LET_END_DEF] THEN
  SUBGOAL_THEN `FIELDS ((=) (CHR 10)) l = [l]` SUBST1_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [BAS6PAUX_FIELDS_EX] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[LAST_CLAUSES]);;

let TL_APPEND = prove
 (`!(l:A list) r. 0 < LENGTH l ==> TL (APPEND l r) = APPEND (TL l) r`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; LT_REFL; APPEND; TL]);;

let splitlines_append_exists_l = prove
 (`!l. EX ((=) (CHR 10)) (l:char list) ==>
       splitlines (APPEND l r) =
       CONS (takeUntil ((=) (CHR 10)) l)
            (splitlines (APPEND (TL (DROP (LENGTH (takeUntil ((=) (CHR 10)) l)) l)) r))`,
  (* Route difference: HOL4 proves it by completeInduct_on                   *)
  (* LENGTH (splitlines (l ++ r)) and the cases of l; the port from the first *)
  (* line of l ++ r, the first line of l                                      *)
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `EX ((=) (CHR 10)) (APPEND l r)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[EXISTS_APPEND]; ALL_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP splitlines_takeUntil_exists) THEN
  REWRITE_TAC[MATCH_MP takeUntil_append_exists_l
                (ASSUME `EX ((=) (CHR 10)) (l:char list)`)] THEN
  SUBGOAL_THEN `LENGTH (takeUntil ((=) (CHR 10)) l) < LENGTH l` ASSUME_TAC THENL
   [ASM_MESON_TAC[LENGTH_takeUntil_exists]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP DROP_APPEND1 (MATCH_MP LT_IMP_LE th)]) THEN
  SUBGOAL_THEN `0 < LENGTH (DROP (LENGTH (takeUntil ((=) (CHR 10)) l)) (l:char list))`
    ASSUME_TAC THENL [REWRITE_TAC[LENGTH_DROP] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP TL_APPEND th]));;

let splitlines_append_exists_r = prove
 (`!l. ~EX ((=) (CHR 10)) (l:char list) /\ EX ((=) (CHR 10)) (r:char list) ==>
       splitlines (APPEND l r) =
       CONS (APPEND l (takeUntil ((=) (CHR 10)) r))
            (splitlines (TL (DROP (LENGTH (takeUntil ((=) (CHR 10)) r)) r)))`,
  (* Route difference: HOL4 proves it by completeInduct_on                   *)
  (* LENGTH (splitlines (l ++ r)) and the cases of r; the port from the first *)
  (* line of l ++ r, l followed by the first line of r                        *)
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `EX ((=) (CHR 10)) (APPEND l r)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[EXISTS_APPEND]; ALL_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP splitlines_takeUntil_exists) THEN
  REWRITE_TAC[MATCH_MP takeUntil_append_not_exists_l
                (ASSUME `~EX ((=) (CHR 10)) (l:char list)`)] THEN
  SIMP[LENGTH_APPEND; DROP_APPEND2; ARITH_RULE `LENGTH (l:char list) <= LENGTH l + n`;
       ARITH_RULE `(LENGTH (l:char list) + n) - LENGTH l = n`]);;

let splitlines_not_exists2 = prove
 (`!l. ~EX ((=) (CHR 10)) l ==> splitlines l = if l = [] then [] else [l]`,
  REPEAT STRIP_TAC THEN COND_CASES_TAC THENL
   [ASM_REWRITE_TAC[splitlines_eq_nil];
    MATCH_MP_TAC splitlines_not_exists THEN ASM_REWRITE_TAC[NULL_EQ]]);;

let splitlines_append_not_exists_l = prove
 (`!l. ~EX ((=) (CHR 10)) (l:char list) /\ ~NULL (APPEND l r) ==>
       splitlines (APPEND l r) =
       CONS (APPEND l (takeUntil ((=) (CHR 10)) r))
            (splitlines (DROP (SUC (LENGTH (takeUntil ((=) (CHR 10)) r))) r))`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `EX ((=) (CHR 10)) (r:char list)` THENL
   [MP_TAC(SPEC `l:char list` splitlines_append_exists_r) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `LENGTH (takeUntil ((=) (CHR 10)) r) < LENGTH (r:char list)`
      (fun th -> REWRITE_TAC[MATCH_MP BAS6PAUX_TL_DROP th]) THEN
    ASM_MESON_TAC[LENGTH_takeUntil_exists];
    ALL_TAC] THEN
  SUBGOAL_THEN `~EX ((=) (CHR 10)) (APPEND l r)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[EXISTS_APPEND]; ALL_TAC] THEN
  MP_TAC(SPEC `APPEND l r:char list` splitlines_not_exists) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `takeUntil ((=) (CHR 10)) (r:char list) = r` SUBST1_TAC THENL
   [ASM_MESON_TAC[takeUntil_not_exists]; ALL_TAC] THEN
  SIMP[DROP_LENGTH_TOO_LONG; ARITH_RULE `n <= SUC n`; splitlines_nil]);;

let LENGTH_splitlines = prove
 (`!ls. (NULL (LAST (FIELDS ((=) (CHR 10)) ls)) ==>
         LENGTH (splitlines ls) = LENGTH (FILTER ((=) (CHR 10)) ls)) /\
        (~NULL (LAST (FIELDS ((=) (CHR 10)) ls)) ==>
         LENGTH (splitlines ls) = LENGTH (FILTER ((=) (CHR 10)) ls) + 1)`,
  GEN_TAC THEN CONJ_TAC THEN STRIP_TAC THEN
  SIMP[splitlines_def; LET_DEF; LET_END_DEF; LENGTH_FIELDS; LENGTH_FRONT;
           FIELDS_NEQ_NIL] THEN
  ARITH_TAC);;
