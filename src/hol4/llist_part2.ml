(* ========================================================================= *)
(* llist_part2: the part of the HOL4 library theory llist,                   *)
(* src/coalgebras/llistScript.sml, that hol4/llist.ml left out (its header:  *)
(* "not ported") and that characteristic/cfDiv_part2_p2.ml needs:            *)
(* LGENLIST, the possibly infinite list of the values of a function, and     *)
(* LREPEAT, the infinite repetition of a list, with LFLATTEN_APPEND (HOL4's *)
(* [simp] rule for LFLATTEN, which hol4/libext.ml does not have).  HOL4's    *)
(* names and statements, in HOL4's order (llistScript.sml): LFLATTEN_APPEND  *)
(* (1979); LGENLIST_def, LHD_LGENLIST, LTL_LGENLIST, LGENLIST_EQ_LNIL,       *)
(* LFINITE_LGENLIST, LGENLIST_SOME, LNTH_LGENLIST, LLENGTH_LGENLIST,         *)
(* LGENLIST_EQ_CONS, LREPEAT_def, LGENLIST_CHUNK_GENLIST, LREPEAT_thm,       *)
(* LREPEAT_NIL, LREPEAT_EQ_LNIL, LHD_LREPEAT, LTL_LREPEAT (2902-3130); the   *)
(* HOL4 [simp] theorems among them are registered with cake_add_simps.       *)
(* Not ported (not used by the ported files; HOL4's examples/divScript.sml   *)
(* uses LLENGTH_LREPEAT): numopt_BISIMULATION, LTL_HD_LTL_LHD (LTL_HD is not *)
(* ported), LGENLIST_SOME_compute, LMAP_LGENLIST, LLENGTH_LREPEAT and the    *)
(* rest of the theory; LNTH_LMAP (line 3020) is in hol4/llist.ml; HOL4's     *)
(* llist LFLATTEN_fromList is not ported either: the name is cfDiv's theorem *)
(* of the same statement (characteristic/cfDiv_part2_p2.ml).                 *)
(* Vocabulary as in hol4/llist.ml: HOL4 [||] and h:::t are LNIL and LCONS h  *)
(* t, fromList is llist_fromList, GENLIST is list_of_seq.  The proofs are    *)
(* new (by LNTH_EQ from LNTH_LGENLIST); LLIST2AUX_ names are local helpers   *)
(* (not HOL4).                                                               *)
(* ========================================================================= *)

needs "hol4/vocab.ml";;
needs "hol4/llist.ml";;
needs "hol4/libext.ml";;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* LFLATTEN of a cons (HOL4 [simp])                                          *)
(* ------------------------------------------------------------------------- *)

let LFLATTEN_APPEND = prove
 (`!(h:A llist) t. LFLATTEN (LCONS h t) = LAPPEND h (LFLATTEN t)`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[LLIST_STRONG_BISIMULATION] THEN
  EXISTS_TAC `\ll1 ll2. ?h:A llist t. ll1 = LFLATTEN (LCONS h t) /\
                                     ll2 = LAPPEND h (LFLATTEN t)` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`l1:A llist`; `l2:A llist`] THEN
  DISCH_THEN(X_CHOOSE_THEN `h1:A llist` (X_CHOOSE_THEN `t1:(A llist)llist`
    STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN LLIST_CASE_TAC `h1:A llist` THEN
  REWRITE_TAC[LFLATTEN_THM; LAPPEND; LCONS_11] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* LGENLIST : (num -> A) -> num option -> A llist                            *)
(* ------------------------------------------------------------------------- *)

let LGENLIST_def = cake_def
  `(LGENLIST (f:num->A) NONE = LUNFOLD (\n. SOME (n + 1, f n)) 0) /\
   (LGENLIST f (SOME lim) = LUNFOLD (\n. if n < lim then SOME (n + 1, f n)
                                         else NONE) 0)`;;

let LLIST2AUX_LNTH_LUNFOLD_NONE = prove
 (`!n m (f:num->A).
     LNTH n (LUNFOLD (\n. SOME (n + 1, f n)) m) = SOME (f (n + m))`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[LNTH_LUNFOLD; OPTION_MAP_DEF; ADD_CLAUSES] THEN
  CAKE_REWRITE_TAC[] THEN ASM_REWRITE_TAC[ADD1; ADD_ASSOC]);;

let LLIST2AUX_LNTH_LUNFOLD_SOME = prove
 (`!n m lim (f:num->A).
     LNTH n (LUNFOLD (\n. if n < lim then SOME (n + 1, f n) else NONE) m) =
     if n + m < lim then SOME (f (n + m)) else NONE`,
  INDUCT_TAC THEN REWRITE_TAC[LNTH_LUNFOLD; ADD_CLAUSES] THEN REPEAT GEN_TAC THENL
   [COND_CASES_TAC THEN REWRITE_TAC[OPTION_MAP_DEF];
    COND_CASES_TAC THEN CAKE_REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THENL
     [REWRITE_TAC[ARITH_RULE `n + m + 1 = SUC (n + m)`];
      COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_ARITH_TAC]]);;

(* HOL4's LNTH_LGENLIST (below, in HOL4's place) is proved here first: the  *)
(* other lemmas follow from it by LNTH_EQ                                    *)
let LLIST2AUX_LNTH_LGENLIST = prove
 (CASE_TERM
  `!n (f:num->A) lim.
     LNTH n (LGENLIST f lim) =
       match lim with NONE -> SOME (f n)
                 | SOME lim0 -> if n < lim0 then SOME (f n) else NONE`,
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC option_INDUCT THEN
  REWRITE_TAC[LGENLIST_def; option_CASE; LLIST2AUX_LNTH_LUNFOLD_NONE;
              LLIST2AUX_LNTH_LUNFOLD_SOME; ADD_CLAUSES]);;

let LLIST2AUX_LGENLIST_LCONS = prove
 (`!(f:num->A) limopt.
     ~(limopt = SOME 0) ==>
     LGENLIST f limopt = LCONS (f 0) (LGENLIST (f o SUC) (OPTION_MAP PRE limopt))`,
  GEN_TAC THEN MATCH_MP_TAC option_INDUCT THEN
  REWRITE_TAC[option_INJ; OPTION_MAP_DEF; option_DISTINCT] THEN CONJ_TAC THENL
   [REWRITE_TAC[LNTH_EQ] THEN INDUCT_TAC THEN
    REWRITE_TAC[LNTH_THM; LLIST2AUX_LNTH_LGENLIST; option_CASE; o_THM];
    X_GEN_TAC `lim:num` THEN DISCH_TAC THEN REWRITE_TAC[LNTH_EQ] THEN
    INDUCT_TAC THEN
    REWRITE_TAC[LNTH_THM; LLIST2AUX_LNTH_LGENLIST; option_CASE; o_THM] THEN
    REPEAT COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

let LLIST2AUX_LGENLIST_SOME_0 = prove
 (`LGENLIST (f:num->A) (SOME 0) = LNIL`,
  REWRITE_TAC[LNTH_EQ; LLIST2AUX_LNTH_LGENLIST; LNTH_THM; option_CASE; LT]);;

let LHD_LGENLIST = prove
 (`LHD (LGENLIST (f:num->A) limopt) =
     if limopt = SOME 0 then NONE else SOME (f 0)`,
  COND_CASES_TAC THEN ASM_SIMP_TAC[LLIST2AUX_LGENLIST_LCONS; LHD_THM] THEN
  REWRITE_TAC[LLIST2AUX_LGENLIST_SOME_0; LHD_THM]);;

let LTL_LGENLIST = prove
 (`LTL (LGENLIST (f:num->A) limopt) =
     if limopt = SOME 0 then NONE
     else SOME (LGENLIST (f o SUC) (OPTION_MAP PRE limopt))`,
  COND_CASES_TAC THEN ASM_SIMP_TAC[LLIST2AUX_LGENLIST_LCONS; LTL_THM] THEN
  REWRITE_TAC[LLIST2AUX_LGENLIST_SOME_0; LTL_THM]);;

let LGENLIST_EQ_LNIL = prove
 (`((LGENLIST (f:num->A) n = LNIL) <=> (n = SOME 0)) /\
   ((LNIL = LGENLIST f n) <=> (n = SOME 0))`,
  CONJ_TAC THENL [ALL_TAC; GEN_REWRITE_TAC LAND_CONV [EQ_SYM_EQ]] THEN
  REWRITE_TAC[GSYM LHD_EQ_NONE; LHD_LGENLIST] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[option_DISTINCT]);;

let LFINITE_LGENLIST = prove
 (`LFINITE (LGENLIST (f:num->A) n) <=> ~(n = NONE)`,
  REWRITE_TAC[LFINITE_LNTH_NONE; LLIST2AUX_LNTH_LGENLIST] THEN
  STRUCT_CASES_TAC(ISPEC `n:num option` (cases "option")) THEN
  REWRITE_TAC[option_CASE; option_DISTINCT] THEN
  EXISTS_TAC `a:num` THEN REWRITE_TAC[LT_REFL]);;

let LGENLIST_SOME = prove
 (`(LGENLIST (f:num->A) (SOME 0) = LNIL) /\
   (!n. LGENLIST f (SOME (SUC n)) = LCONS (f 0) (LGENLIST (f o SUC) (SOME n)))`,
  REWRITE_TAC[LLIST2AUX_LGENLIST_SOME_0] THEN GEN_TAC THEN
  SIMP_TAC[LLIST2AUX_LGENLIST_LCONS; option_INJ; NOT_SUC; OPTION_MAP_DEF; PRE]);;

let LNTH_LGENLIST = LLIST2AUX_LNTH_LGENLIST;;

let LLENGTH_LGENLIST = prove
 (`!(f:num->A). LLENGTH (LGENLIST f limopt) = limopt`,
  STRUCT_CASES_TAC(ISPEC `limopt:num option` (cases "option")) THENL
   [MESON_TAC[NOT_LFINITE_NO_LENGTH; LFINITE_LGENLIST];
    SPEC_TAC(`a:num`,`n:num`) THEN INDUCT_TAC THEN
    ASM_REWRITE_TAC[LGENLIST_SOME; LLENGTH_THM; OPTION_MAP_DEF]]);;

let LGENLIST_EQ_CONS = prove
 (`(LGENLIST (f:num->A) NONE = LCONS h t) <=>
     (h = f 0) /\ (t = LGENLIST (f o (+) 1) NONE)`,
  MP_TAC(ISPECL [`f:num->A`; `NONE:num option`] LLIST2AUX_LGENLIST_LCONS) THEN
  REWRITE_TAC[option_DISTINCT; OPTION_MAP_DEF] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[LCONS_11] THEN
  SUBGOAL_THEN `(f:num->A) o SUC = f o (+) 1` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; ADD1] THEN REWRITE_TAC[ADD_SYM];
    MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* LREPEAT : A list -> A llist                                               *)
(* Infinite repetitions of the argument.  If it's [], then the result is     *)
(* LNIL.                                                                     *)
(* ------------------------------------------------------------------------- *)

let LREPEAT_def = cake_def
  `LREPEAT (l:A list) = if NULL l then LNIL
                        else LGENLIST (\n. EL (n MOD LENGTH l) l) NONE`;;

let LGENLIST_CHUNK_GENLIST = prove
 (`LGENLIST (f:num->A) NONE =
     LAPPEND (llist_fromList (list_of_seq f n)) (LGENLIST (f o (+) n) NONE)`,
  REWRITE_TAC[LNTH_EQ; LNTH_LAPPEND; LLENGTH_fromList; option_CASE;
              LNTH_fromList; LENGTH_LIST_OF_SEQ; LNTH_LGENLIST; o_THM] THEN
  X_GEN_TAC `k:num` THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[EL_LIST_OF_SEQ] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_ARITH_TAC);;

let LREPEAT_thm = prove
 (`LREPEAT (l:A list) = LAPPEND (llist_fromList l) (LREPEAT l)`,
  REWRITE_TAC[LREPEAT_def] THEN COND_CASES_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o REWRITE_RULE[NULL_EQ]) THEN
    REWRITE_TAC[llist_fromList_def; LAPPEND];
    ALL_TAC] THEN
  SUBGOAL_THEN `0 < LENGTH (l:A list)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[NULL_EQ]) THEN
    REWRITE_TAC[GSYM LENGTH_EQ_NIL] THEN ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `g = \n. EL (n MOD LENGTH (l:A list)) l` THEN
  SUBGOAL_THEN `list_of_seq g (LENGTH (l:A list)) = l /\
                (g:num->A) o (+) (LENGTH l) = g` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN
    REWRITE_TAC[LIST_EQ; LENGTH_LIST_OF_SEQ; FUN_EQ_THM; o_THM] THEN
    ASM_SIMP_TAC[EL_LIST_OF_SEQ; MOD_LT] THEN GEN_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(SPECL [`1`; `LENGTH (l:A list)`; `x:num`] (CONJUNCT1 MOD_MULT_ADD)) THEN
    REWRITE_TAC[MULT_CLAUSES];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV
    [ISPECL [`g:num->A`; `LENGTH (l:A list)`] (GEN_ALL LGENLIST_CHUNK_GENLIST)] THEN
  ASM_REWRITE_TAC[]);;

let LREPEAT_NIL = prove
 (`LREPEAT ([]:A list) = LNIL`,
  REWRITE_TAC[LREPEAT_def; NULL]);;

let LREPEAT_EQ_LNIL = prove
 (`((LREPEAT (l:A list) = LNIL) <=> (l = [])) /\
   ((LNIL = LREPEAT l) <=> (l = []))`,
  MATCH_MP_TAC(TAUT `(a <=> c) /\ (b <=> a) ==> (a <=> c) /\ (b <=> c)`) THEN
  CONJ_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
  ASM_CASES_TAC `l:A list = []` THEN ASM_REWRITE_TAC[LREPEAT_NIL] THEN
  ONCE_REWRITE_TAC[LREPEAT_thm] THEN
  ASM_REWRITE_TAC[LAPPEND_EQ_LNIL; fromList_EQ_LNIL]);;

let LHD_LREPEAT = prove
 (`LHD (LREPEAT (l:A list)) = LHD (llist_fromList l)`,
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [LREPEAT_thm] THEN
  REWRITE_TAC[LHD_LAPPEND] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o REWRITE_RULE[fromList_EQ_LNIL]) THEN
  REWRITE_TAC[LREPEAT_NIL; llist_fromList_def]);;

let LTL_LREPEAT = prove
 (`LTL (LREPEAT (l:A list)) =
     OPTION_MAP (\t. LAPPEND t (LREPEAT l)) (LTL (llist_fromList l))`,
  STRUCT_CASES_TAC(ISPEC `l:A list` list_CASES) THEN
  REWRITE_TAC[LREPEAT_NIL; llist_fromList_def; LTL_THM; OPTION_MAP_DEF] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [LREPEAT_thm] THEN
  REWRITE_TAC[llist_fromList_def; LAPPEND; LTL_THM]);;

(* ------------------------------------------------------------------------- *)
(* The HOL4 [simp] theorems of this file.                                    *)
(* ------------------------------------------------------------------------- *)

let _ = cake_add_simps
  [LFLATTEN_APPEND; LHD_LGENLIST; LTL_LGENLIST; LGENLIST_EQ_LNIL; LFINITE_LGENLIST;
   LGENLIST_SOME; LLENGTH_LGENLIST; LREPEAT_NIL; LREPEAT_EQ_LNIL; LHD_LREPEAT;
   LTL_LREPEAT];;
