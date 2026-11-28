(* ========================================================================= *)
(* binary_ieee_part2: the rest of the HOL4 library theory binary_ieee,      *)
(* src/floating-point/binary_ieeeScript.sml, that hol4/binary_ieee.ml left   *)
(* out ("not used by the closure") and that the theory binary_ieeeProps     *)
(* (hol4/binary_ieeeProps.ml) and the lemmas of CakeML's DoubleProg         *)
(* (basis/DoubleProg_part2.ml) need: closest floats and rounding of zero,   *)
(* and the properties of next_hi, next_lo and float_ulp.  HOL4's names and  *)
(* statements, in HOL4's order (HOL4 line numbers):                          *)
(* - is_closest_finite_AND, float_to_real_round0 (3325-3346);                *)
(* - zero_le_next_hi, next_lo_difference (4475-4575);                        *)
(* - next_lo_smaller, float_is_zero_next_hi, next_hi_larger (4693-4729);     *)
(* - float_is_finite_next_hi, abs_float_bounds (4785-4856);                  *)
(* - float_bounds, next_hi_difference (4871-4938);                           *)
(* - float_is_finite_next_lo, next_hi_float_abs (4982-5007).                 *)
(* Vocabulary as in hol4/binary_ieee.ml: (T,W)float, T the significand and  *)
(* W the exponent width; HOL4 round is binary_ieee_round; POS0 and NEG0     *)
(* (HOL4 overloads) are float_plus_zero(:T#W) and float_minus_zero(:T#W);   *)
(* ulp_f (HOL4's overload of float_ulp) is float_ulp; precision is dimindex. *)
(* The proofs are new: they compute with the integer N of                    *)
(* LIEEE_FLOAT_TO_REAL_N (float_to_real x is the sign times N divided by     *)
(* 2 pow (bias + p)) instead of HOL4's real-number normalisation.  BAS7AUX_  *)
(* names are local helpers (not HOL4).                                       *)
(* ========================================================================= *)

needs "hol4/vocab.ml";;
needs "hol4/binary_ieee.ml";;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Closest floats and rounding of zero                                       *)
(* ------------------------------------------------------------------------- *)

let is_closest_finite_AND = prove
 (`!r (f:(T,W)float) Q.
     is_closest float_is_finite r f /\ Q f
     ==> is_closest {a | float_is_finite a /\ Q a} r f`,
  REWRITE_TAC[is_closest_def; IN_ELIM_THM] THEN REWRITE_TAC[IN] THEN
  MESON_TAC[]);;

(* a closest float to 0 in a set with float_plus_zero is a zero; and         *)
(* float_plus_zero is one                                                    *)

let BAS7AUX_IS_CLOSEST_0 = prove
 (`!s (a:(T,W)float).
     is_closest s (&0) a ==> float_plus_zero(:T#W) IN s ==> float_to_real a = &0`,
  REWRITE_TAC[is_closest_def] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `float_plus_zero(:T#W)`) THEN
  ASM_REWRITE_TAC[zero_to_real] THEN REAL_ARITH_TAC);;

let BAS7AUX_IS_CLOSEST_POS0 = prove
 (`!s. float_plus_zero(:T#W) IN s ==> is_closest s (&0) (float_plus_zero(:T#W))`,
  SIMP_TAC[is_closest_def; zero_to_real; REAL_SUB_REFL; REAL_ABS_0; REAL_ABS_POS]);;

let float_to_real_round0 = prove
 (`!m. float_to_real (binary_ieee_round m (&0):(T,W)float) = &0`,
  GEN_TAC THEN MP_TAC threshold_is_positive THEN MP_TAC largest_is_positive THEN
  REPEAT DISCH_TAC THEN
  STRUCT_CASES_TAC(SPEC `m:rounding` rounding_nchotomy) THEN
  REWRITE_TAC[binary_ieee_round_def; rounding_CASE; LET_DEF; LET_END_DEF] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < t ==> ~(&0 <= --t) /\ ~(&0 >= t)`;
               REAL_ARITH `&0 <= t ==> ~(&0 < --t) /\ ~(&0 > t)`] THEN
  REWRITE_TAC[closest_def; closest_such_def] THEN
  HOL4_SELECT_ELIM_TAC THEN
  REWRITE_TAC[is_closestP_finite_float_exists; K_THM] THEN
  REPEAT STRIP_TAC THEN
  TRY(FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP BAS7AUX_IS_CLOSEST_0)) THEN
  TRY(EXISTS_TAC `float_plus_zero(:T#W)` THEN
      MATCH_MP_TAC BAS7AUX_IS_CLOSEST_POS0) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REWRITE_TAC[IN] THEN
  REWRITE_TAC[zeroes_are_finite_floats; zero_to_real] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* next_hi and next_lo                                                       *)
(* ------------------------------------------------------------------------- *)

(* Helpers.  With NN x the integer of LIEEE_FLOAT_TO_REAL_N (twice m for a   *)
(* zero exponent, 2 EXP e times (2 EXP p + m) otherwise) and float_ulp x =   *)
(* 2 EXP e' / 2 pow (bias + p) (e' = 1 for a zero exponent, else e), next_hi *)
(* of a finite float adds 2 EXP e' to NN, and next_lo of a non-zero float    *)
(* subtracts 2 EXP e' of the result: next_hi adds one ulp in the direction   *)
(* of the sign, and next_lo takes one ulp of its result off.                 *)

let BAS7AUX_VAL_ADD_1 = prove
 (`!x:N word. ~(x = word_UINT_MAX) ==> val (word_add x (word 1)) = val x + 1`,
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_UINT_MAX; VAL_WORD_ADD; VAL_WORD_1] THEN
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPEC `x:N word` VAL_BOUND) THEN ASM_ARITH_TAC);;

let BAS7AUX_VAL_SUB_1 = prove
 (`!x:N word. ~(x = word 0) ==> val (word_sub x (word 1)) = val x - 1`,
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_SUB_CASES; VAL_WORD_1; VAL_WORD_0] THEN
  GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN ASM_ARITH_TAC);;

let BAS7AUX_SIGN_CASES = prove
 (`!x:(T,W)float.
     float_Sign x = word 0 /\ --(&1) pow val (float_Sign x) = &1 \/
     float_Sign x = word 1 /\ --(&1) pow val (float_Sign x) = --(&1)`,
  GEN_TAC THEN MP_TAC(ISPEC `float_Sign (x:(T,W)float)` LIEEEAUX_WORD1_CASES) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[VAL_WORD_0; VAL_WORD_1; real_pow; REAL_POW_1] THEN
  REWRITE_TAC[WORD_NE_10; GSYM WORD_NE_10]);;

let BAS7AUX_FLOAT_TO_REAL_SIGN_ABS = prove
 (`!x:(T,W)float.
     float_to_real x = --(&1) pow val (float_Sign x) * abs (float_to_real x)`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `&0 <= &(if float_Exponent (x:(T,W)float) = word 0
            then 2 * val (float_Significand x)
            else 2 EXP val (float_Exponent x) *
                 (2 EXP dimindex(:T) + val (float_Significand x))) /
         &2 pow ((2 EXP (dimindex(:W) - 1) - 1) + dimindex(:T))`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_POS] THEN
    MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[LIEEE_FLOAT_TO_REAL_N] THEN
  MP_TAC(ISPEC `x:(T,W)float` BAS7AUX_SIGN_CASES) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[real_div; REAL_MUL_LID; REAL_MUL_LNEG; REAL_ABS_NEG] THEN
  REWRITE_TAC[GSYM real_div] THEN REAL_ARITH_TAC);;

let BAS7AUX_NN_CARRY = prove
 (`!a P. 1 <= P ==> (a * 2) * P = a * (P + P - 1) + a`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(CHOOSE_THEN SUBST1_TAC o REWRITE_RULE[LE_EXISTS]) THEN
  REWRITE_TAC[ARITH_RULE `(1 + d) + (1 + d) - 1 = 1 + 2 * d`] THEN
  CONV_TAC NUM_RING);;

let BAS7AUX_NEXT_HI_NN = prove
 (`!f:(T,W)float.
     float_is_finite f
     ==> (if float_Exponent (next_hi f) = word 0
          then 2 * val (float_Significand (next_hi f))
          else 2 EXP val (float_Exponent (next_hi f)) *
               (2 EXP dimindex(:T) + val (float_Significand (next_hi f)))) =
         (if float_Exponent f = word 0 then 2 * val (float_Significand f)
          else 2 EXP val (float_Exponent f) *
               (2 EXP dimindex(:T) + val (float_Significand f))) +
         2 EXP (if float_Exponent f = word 0 then 1 else val (float_Exponent f))`,
  GEN_TAC THEN REWRITE_TAC[float_is_finite_Exponent] THEN DISCH_TAC THEN
  REWRITE_TAC[next_hi_def; LIEEEAUX_WORD_ULT_UINT_MAX] THEN
  ASM_CASES_TAC `float_Significand (f:(T,W)float) = word_UINT_MAX` THEN
  ASM_REWRITE_TAC[float_accessors; float_accfupds; K_THM] THENL
   [ALL_TAC;
    ASM_SIMP_TAC[BAS7AUX_VAL_ADD_1] THEN COND_CASES_TAC THEN
    REWRITE_TAC[EXP_1] THEN ARITH_TAC] THEN
  SUBGOAL_THEN `~(word_add (float_Exponent (f:(T,W)float)) (word 1) = word 0)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_0] THEN ASM_SIMP_TAC[BAS7AUX_VAL_ADD_1] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[BAS7AUX_VAL_ADD_1; VAL_WORD_0; VAL_WORD_UINT_MAX] THEN
  SUBGOAL_THEN `1 <= 2 EXP dimindex(:T)` MP_TAC THENL
   [REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`; EXP_EQ_0; ARITH_EQ];
    ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[VAL_WORD_0; EXP_ADD; EXP_1; ADD_CLAUSES] THEN
  TRY ARITH_TAC THEN MATCH_ACCEPT_TAC BAS7AUX_NN_CARRY);;

let BAS7AUX_NEXT_HI_REAL = prove
 (`!f:(T,W)float.
     float_is_finite f
     ==> float_to_real (next_hi f) =
         float_to_real f + --(&1) pow val (float_Sign f) * float_ulp f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIEEE_FLOAT_TO_REAL_N] THEN
  ASM_SIMP_TAC[BAS7AUX_NEXT_HI_NN; next_hi_Sign] THEN
  REWRITE_TAC[float_ulp_def; ULP_def; GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_POW] THEN
  REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

let BAS7AUX_NN_BORROW = prove
 (`!a P m. 1 <= m ==> a * (P + m - 1) + a = a * (P + m)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(CHOOSE_THEN SUBST1_TAC o REWRITE_RULE[LE_EXISTS]) THEN
  REWRITE_TAC[ARITH_RULE `P + (1 + d) - 1 = P + d`] THEN
  CONV_TAC NUM_RING);;

let BAS7AUX_NEXT_LO_NN = prove
 (`!f:(T,W)float.
     ~float_is_zero f
     ==> (if float_Exponent (next_lo f) = word 0
          then 2 * val (float_Significand (next_lo f))
          else 2 EXP val (float_Exponent (next_lo f)) *
               (2 EXP dimindex(:T) + val (float_Significand (next_lo f)))) +
         2 EXP (if float_Exponent (next_lo f) = word 0 then 1
                else val (float_Exponent (next_lo f))) =
         (if float_Exponent f = word 0 then 2 * val (float_Significand f)
          else 2 EXP val (float_Exponent f) *
               (2 EXP dimindex(:T) + val (float_Significand f)))`,
  GEN_TAC THEN REWRITE_TAC[float_is_zero; DE_MORGAN_THM] THEN DISCH_TAC THEN
  REWRITE_TAC[next_lo_def; LIEEEAUX_WORD_ULT_0] THEN
  ASM_CASES_TAC `float_Significand (f:(T,W)float) = word 0` THEN
  ASM_REWRITE_TAC[float_accessors; float_accfupds; K_THM] THENL
   [ALL_TAC;
    SUBGOAL_THEN `1 <= val (float_Significand (f:(T,W)float))` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`; VAL_EQ_0]; ALL_TAC] THEN
    ASM_SIMP_TAC[BAS7AUX_VAL_SUB_1] THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[EXP_1; BAS7AUX_NN_BORROW] THEN ASM_ARITH_TAC] THEN
  SUBGOAL_THEN `~(float_Exponent (f:(T,W)float) = word 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `?d. val (float_Exponent (f:(T,W)float)) = d + 1` STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `val (float_Exponent (f:(T,W)float)) - 1` THEN
    UNDISCH_TAC `~(float_Exponent (f:(T,W)float) = word 0)` THEN
    REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_0] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `word_sub (float_Exponent (f:(T,W)float)) (word 1) = word 0 <=> d = 0`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_0] THEN ASM_SIMP_TAC[BAS7AUX_VAL_SUB_1] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[BAS7AUX_VAL_SUB_1; VAL_WORD_UINT_MAX; VAL_WORD_0] THEN
  REWRITE_TAC[ADD_SUB; EXP_ADD; EXP_1; ADD_CLAUSES] THEN
  SUBGOAL_THEN `1 <= 2 EXP dimindex(:T)` ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`; EXP_EQ_0; ARITH_EQ];
    ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[EXP; EXP_1] THEN
  TRY ASM_ARITH_TAC THEN ASM_SIMP_TAC[GSYM BAS7AUX_NN_CARRY]);;

let BAS7AUX_NEXT_LO_REAL = prove
 (`!f:(T,W)float.
     ~float_is_zero f
     ==> float_to_real f =
         float_to_real (next_lo f) +
         --(&1) pow val (float_Sign f) * float_ulp (next_lo f)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BAS7AUX_NEXT_LO_NN) THEN
  REWRITE_TAC[LIEEE_FLOAT_TO_REAL_N; next_lo_Sign] THEN
  FIRST_X_ASSUM(fun th -> REWRITE_TAC[SYM th]) THEN
  REWRITE_TAC[float_ulp_def; ULP_def; GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_POW] THEN
  REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

let BAS7AUX_NEG0_SIGN = prove
 (`!f:(T,W)float.
     (float_Sign f = word 0 ==> ~(f = float_minus_zero(:T#W))) /\
     (float_Sign f = word 1
      ==> (f = float_minus_zero(:T#W) <=> float_to_real f = &0))`,
  GEN_TAC THEN REWRITE_TAC[float_to_real_EQ0] THEN CONJ_TAC THEN
  DISCH_TAC THEN REWRITE_TAC[float_component_equality; float_components] THEN
  ASM_REWRITE_TAC[WORD_NE_10; GSYM WORD_NE_10]);;

let BAS7AUX_ABS_SIGN_MUL = prove
 (`!x:(T,W)float y. abs (--(&1) pow val (float_Sign x) * y) = abs y`,
  REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_POW; REAL_ABS_NEG; REAL_ABS_NUM;
              REAL_POW_ONE; REAL_MUL_LID]);;

let BAS7AUX_ABS_ADD_SIGN = prove
 (`!x:(T,W)float y.
     &0 <= y
     ==> abs (float_to_real x + --(&1) pow val (float_Sign x) * y) =
         abs (float_to_real x) + y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `x:(T,W)float` BAS7AUX_FLOAT_TO_REAL_SIGN_ABS) THEN
  MP_TAC(ISPEC `x:(T,W)float` BAS7AUX_SIGN_CASES) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

let zero_le_next_hi = prove
 (`!f:(T,W)float.
     float_is_finite f
     ==> (&0 <= float_to_real (next_hi f) <=>
          &0 <= float_to_real f /\ ~(f = float_minus_zero(:T#W)))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BAS7AUX_NEXT_HI_REAL] THEN
  MP_TAC(ISPEC `f:(T,W)float` BAS7AUX_FLOAT_TO_REAL_SIGN_ABS) THEN
  MP_TAC(ISPEC `f:(T,W)float` float_ulp_GT0) THEN
  MP_TAC(ISPEC `f:(T,W)float` BAS7AUX_NEG0_SIGN) THEN
  MP_TAC(ISPEC `f:(T,W)float` BAS7AUX_SIGN_CASES) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[WORD_NE_10; GSYM WORD_NE_10] THEN
  DISCH_TAC THEN DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

let next_lo_difference = prove
 (`!f:(T,W)float.
     ~float_is_zero f /\ float_is_finite f
     ==> abs (float_to_real f - float_to_real (next_lo f)) =
         float_ulp (next_lo f)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP BAS7AUX_NEXT_LO_REAL th]) THEN
  REWRITE_TAC[REAL_ADD_SUB; BAS7AUX_ABS_SIGN_MUL; abs_float_ulp]);;

let next_lo_smaller = prove
 (`!f:(T,W)float.
     ~float_is_zero f
     ==> abs (float_to_real (next_lo f)) < abs (float_to_real f)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP BAS7AUX_NEXT_LO_REAL th]) THEN
  ONCE_REWRITE_TAC[GSYM next_lo_Sign] THEN
  SIMP_TAC[BAS7AUX_ABS_ADD_SIGN; REAL_LT_IMP_LE; float_ulp_GT0] THEN
  MP_TAC(ISPEC `next_lo (f:(T,W)float)` float_ulp_GT0) THEN REAL_ARITH_TAC);;

let float_is_zero_next_hi = prove
 (`!a:(T,W)float. float_is_finite a ==> ~float_is_zero (next_hi a)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[float_is_zero_to_real]) THEN
  ASM_SIMP_TAC[BAS7AUX_NEXT_HI_REAL] THEN
  DISCH_THEN(MP_TAC o AP_TERM `abs:real->real`) THEN
  SIMP_TAC[BAS7AUX_ABS_ADD_SIGN; REAL_LT_IMP_LE; float_ulp_GT0] THEN
  MP_TAC(ISPEC `a:(T,W)float` float_ulp_GT0) THEN REAL_ARITH_TAC);;

let next_hi_larger = prove
 (`!f:(T,W)float.
     float_is_finite f
     ==> abs (float_to_real f) < abs (float_to_real (next_hi f))`,
  SIMP_TAC[BAS7AUX_NEXT_HI_REAL; BAS7AUX_ABS_ADD_SIGN; REAL_LT_IMP_LE;
           float_ulp_GT0] THEN
  MESON_TAC[float_ulp_GT0; REAL_ARITH `&0 < u ==> x < x + u`]);;

let BAS7AUX_ABS_FLOAT_TO_REAL_N = prove
 (`!x:(T,W)float.
     abs (float_to_real x) =
     &(if float_Exponent x = word 0 then 2 * val (float_Significand x)
       else 2 EXP val (float_Exponent x) *
            (2 EXP dimindex(:T) + val (float_Significand x))) /
     &2 pow ((2 EXP (dimindex(:W) - 1) - 1) + dimindex(:T))`,
  GEN_TAC THEN REWRITE_TAC[LIEEE_FLOAT_TO_REAL_N; real_div; GSYM REAL_MUL_ASSOC] THEN
  REWRITE_TAC[BAS7AUX_ABS_SIGN_MUL; REAL_ABS_MUL; REAL_ABS_NUM; REAL_ABS_INV;
              REAL_ABS_POW]);;

let float_is_finite_next_hi = prove
 (`!f:(T,W)float.
     2 <= dimindex(:W) /\ float_is_finite f /\
     abs (float_to_real f) < largest(:T#W)
     ==> float_is_finite (next_hi f)`,
  GEN_TAC THEN REWRITE_TAC[float_is_finite_Exponent] THEN STRIP_TAC THEN
  REWRITE_TAC[next_hi_def; LIEEEAUX_WORD_ULT_UINT_MAX] THEN
  ASM_CASES_TAC `float_Significand (f:(T,W)float) = word_UINT_MAX` THEN
  ASM_REWRITE_TAC[float_accessors; float_accfupds] THEN DISCH_TAC THEN
  SUBGOAL_THEN `val (float_Exponent (f:(T,W)float)) = 2 EXP dimindex(:W) - 2`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o AP_TERM `val:W word->num`) THEN
    ASM_SIMP_TAC[BAS7AUX_VAL_ADD_1; VAL_WORD_UINT_MAX] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `4 <= 2 EXP dimindex(:W)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`2`; `2`; `dimindex(:W)`] LE_EXP) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(float_Exponent (f:(T,W)float) = word 0)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_0] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `abs (float_to_real (f:(T,W)float)) < largest(:T#W)` THEN
  ASM_REWRITE_TAC[BAS7AUX_ABS_FLOAT_TO_REAL_N; LIEEE_LARGEST_N; REAL_LT_REFL;
                  VAL_WORD_UINT_MAX] THEN
  REWRITE_TAC[ARITH_RULE `(n - 1) - 1 = n - 2`; EXP_ADD; EXP_1] THEN
  REWRITE_TAC[ARITH_RULE `P + P - 1 = P * 2 - 1`; REAL_LT_REFL]);;

let abs_float_bounds = prove
 (`!f:(T,W)float.
     2 <= dimindex(:W) /\ float_is_finite f
     ==> float_to_real (float_abs f) <= largest(:T#W)`,
  SIMP_TAC[float_to_real_float_abs; LIEEE_ABS_FLOAT_LE_LARGEST]);;

let float_bounds = prove
 (`!a:(T,W)float r.
     2 <= dimindex(:W) /\ float_value a = Float r
     ==> --largest(:T#W) <= r /\ r <= largest(:T#W)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `float_is_finite (a:(T,W)float)` ASSUME_TAC THENL
   [ASM_MESON_TAC[float_is_finite_thm]; ALL_TAC] THEN
  MP_TAC(ISPEC `a:(T,W)float` float_is_finite_float_value) THEN
  ASM_REWRITE_TAC[float_value_11] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPEC `a:(T,W)float` LIEEE_ABS_FLOAT_LE_LARGEST) THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let next_hi_difference = prove
 (`!f:(T,W)float.
     float_is_finite f
     ==> abs (float_to_real (next_hi f) - float_to_real f) = float_ulp f`,
  SIMP_TAC[BAS7AUX_NEXT_HI_REAL; REAL_ADD_SUB; BAS7AUX_ABS_SIGN_MUL;
           abs_float_ulp]);;

let float_is_finite_next_lo = prove
 (`!f:(T,W)float.
     float_is_finite f /\ ~float_is_zero f ==> float_is_finite (next_lo f)`,
  GEN_TAC THEN REWRITE_TAC[float_is_finite_Exponent; float_is_zero; DE_MORGAN_THM] THEN
  STRIP_TAC THEN REWRITE_TAC[next_lo_def; LIEEEAUX_WORD_ULT_0] THEN
  ASM_REWRITE_TAC[float_accessors; float_accfupds] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[float_accessors; float_accfupds] THEN
  SUBGOAL_THEN `~(float_Exponent (f:(T,W)float) = word 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GSYM VAL_EQ] THEN ASM_SIMP_TAC[BAS7AUX_VAL_SUB_1] THEN
  REWRITE_TAC[VAL_WORD_UINT_MAX] THEN
  MP_TAC(ISPEC `float_Exponent (f:(T,W)float)` VAL_BOUND) THEN
  UNDISCH_TAC `~(float_Exponent (f:(T,W)float) = word 0)` THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_0] THEN ARITH_TAC);;

let next_hi_float_abs = prove
 (`!f:(T,W)float. next_hi (float_abs f) = float_abs (next_hi f)`,
  GEN_TAC THEN REWRITE_TAC[next_hi_def; float_abs_Significand] THEN
  COND_CASES_TAC THEN
  REWRITE_TAC[float_component_equality; float_abs_def; float_accessors;
              float_accfupds; K_THM]);;

(* HOL4 [simp] theorems                                                      *)

let _ = cake_add_simps
  [float_to_real_round0; zero_le_next_hi; float_is_zero_next_hi];;
