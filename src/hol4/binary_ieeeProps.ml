(* ========================================================================= *)
(* binary_ieeeProps: port of HOL4 src/floating-point/                        *)
(* binary_ieeePropsScript.sml.  Properties of IEEE-754 floats: the mantissa *)
(* and float_ulp form of float_to_real, the representable reals (multiples  *)
(* of a float's ulp), and rounding of representable reals.                  *)
(*                                                                           *)
(* Vocabulary as in hol4/binary_ieee.ml: (T,W)float with T the significand  *)
(* and W the exponent width (HOL4's (tau,chi)float); x.Sign = float_Sign x  *)
(* ...; <| Sign := s; Exponent := e; Significand := m |> = float_REC s e m;  *)
(* precision = dimindex; bias (:'w) = 2 EXP (dimindex(:W) - 1) - 1;          *)
(* f2r = float_to_real; ulp_f (float_ulp) = float_ulp; HOL4's sign f        *)
(* (fsign) = --(&1) pow val (float_Sign f); POS0 = float_plus_zero(:T#W),   *)
(* NEG0 = float_minus_zero(:T#W); round = binary_ieee_round; LOG is the     *)
(* logroot LOG of hol4/words4.ml.  Names from doc/names.tsv:                *)
(* mantissa is binary_ieeeProps_mantissa, Sign_cases is                     *)
(* binary_ieeeProps_Sign_cases, the local ABS_REFL' is                       *)
(* binary_ieeeProps_ABS_REFL'.  The binary_ieee theorems these proofs need  *)
(* that hol4/binary_ieee.ml lacks are in hol4/binary_ieee_part2.ml.          *)
(* BAS7AUX_ names are local helpers (not HOL4).                              *)
(* ========================================================================= *)

needs "hol4/vocab.ml";;
needs "hol4/binary_ieee.ml";;
needs "hol4/binary_ieee_part2.ml";;
needs "hol4/words4.ml";;

type_invention_error := true;;

let binary_ieeeProps_Sign_cases = prove
 (`!f:(T,W)float. float_Sign f = word 0 \/ float_Sign f = word 1`,
  REWRITE_TAC[LIEEEAUX_WORD1_CASES]);;

let float_value_eq_float_to_real = prove
 (`!f:(T,W)float. float_is_finite f ==> float_value f = Float (float_to_real f)`,
  REWRITE_TAC[float_is_finite_float_value]);;

let float_value_float_to_real = prove
 (`!f:(T,W)float r. float_value f = Float r ==> float_to_real f = r`,
  MESON_TAC[float_is_finite_thm; float_value_eq_float_to_real; float_value_11]);;

let binary_ieeeProps_mantissa_def = new_definition
  `binary_ieeeProps_mantissa (x:(T,W)float) =
     if float_Exponent x = word 0 then val (float_Significand x)
     else 2 EXP dimindex(:T) + val (float_Significand x)`;;

let abs_next_hi_EQN = prove
 (`!f:(T,W)float.
     float_is_finite f
     ==> abs (float_to_real (next_hi f)) = abs (float_to_real f) + float_ulp f`,
  SIMP_TAC[BAS7AUX_NEXT_HI_REAL; BAS7AUX_ABS_ADD_SIGN; REAL_LT_IMP_LE;
           float_ulp_GT0]);;

let float_to_real_ulp = prove
 (`!f:(T,W)float.
     float_to_real f =
     (--(&1) pow val (float_Sign f) * &(binary_ieeeProps_mantissa f)) * float_ulp f`,
  GEN_TAC THEN
  REWRITE_TAC[LIEEE_FLOAT_TO_REAL_N; binary_ieeeProps_mantissa_def; float_ulp_def;
              ULP_def] THEN
  COND_CASES_TAC THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW; GSYM REAL_OF_NUM_ADD;
              REAL_POW_1; real_div] THEN
  REAL_ARITH_TAC);;

let realsub_lemma = prove
 (`!x y. x <= y ==> &(y - x):real = &y - &x`,
  SIMP_TAC[REAL_OF_NUM_SUB]);;

let binary_ieeeProps_ABS_REFL' = prove
 (`!x:real. &0 <= x ==> abs x = x`,
  REWRITE_TAC[REAL_ABS_REFL]);;

(* ------------------------------------------------------------------------- *)
(* Representable reals                                                       *)
(* ------------------------------------------------------------------------- *)

(* helpers: a pair (e,m) with e < UINT_MAX and m < 2 EXP p is the exponent  *)
(* and significand of a finite float with the integer NN of                 *)
(* LIEEE_FLOAT_TO_REAL_N; and (as HOL4's proof of positive_representable    *)
(* does with LOG 2 x) every 2 EXP k times x with 0 < k < UINT_MAX and        *)
(* x < 2 EXP (p + 1) is such an NN                                          *)

let BAS7AUX_REPRESENTABLE = prove
 (`!e m. e < 2 EXP dimindex(:W) - 1 /\ m < 2 EXP dimindex(:T)
         ==> ?f:(T,W)float.
               float_value f =
               Float (&(if e = 0 then 2 * m
                        else 2 EXP e * (2 EXP dimindex(:T) + m)) /
                      &2 pow ((2 EXP (dimindex(:W) - 1) - 1) + dimindex(:T)))`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `float_REC (word 0) (word e:W word) (word m:T word)` THEN
  SUBGOAL_THEN `val (word e:W word) = e /\ val (word m:T word) = m`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD] THEN CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `float_is_finite (float_REC (word 0) (word e:W word) (word m:T word))`
  ASSUME_TAC THENL
   [REWRITE_TAC[float_is_finite_Exponent; float_accessors; GSYM VAL_EQ;
                VAL_WORD_UINT_MAX] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[float_is_finite_float_value; float_value_11] THEN
  REWRITE_TAC[LIEEE_FLOAT_TO_REAL_N; float_accessors; VAL_WORD_0; real_pow;
              REAL_MUL_LID] THEN
  ASM_REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_0]);;

let BAS7AUX_POS_REPR_NUM = prove
 (`!p U k x.
     0 < k /\ k < U /\ x < 2 EXP (p + 1)
     ==> ?e m. e < U /\ m < 2 EXP p /\
               (if e = 0 then 2 * m else 2 EXP e * (2 EXP p + m)) = 2 EXP k * x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(2 EXP p = 0)` ASSUME_TAC THENL
   [REWRITE_TAC[EXP_EQ_0; ARITH_EQ]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[EXP_ADD; EXP_1]) THEN
  ASM_CASES_TAC `x = 0` THENL
   [MAP_EVERY EXISTS_TAC [`0`; `0`] THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `2 EXP p <= x` THENL
   [MAP_EVERY EXISTS_TAC [`k:num`; `x - 2 EXP p`] THEN
    ASM_SIMP_TAC[ARITH_RULE `0 < k ==> ~(k = 0)`;
                 ARITH_RULE `P <= x ==> P + x - P = x`] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`2`; `x:num`] LOG) THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `l = LOG 2 x` THEN REWRITE_TAC[EXP] THEN STRIP_TAC THEN
  SUBGOAL_THEN `l <= p` MP_TAC THENL
   [SUBGOAL_THEN `2 EXP l < 2 EXP p` MP_TAC THENL
     [ASM_ARITH_TAC; REWRITE_TAC[LT_EXP] THEN ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num` SUBST_ALL_TAC o REWRITE_RULE[LE_EXISTS]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[EXP_ADD]) THEN REWRITE_TAC[EXP_ADD] THEN
  SUBGOAL_THEN `2 EXP l * 2 EXP r <= x * 2 EXP r /\
                x * 2 EXP r < (2 * 2 EXP l) * 2 EXP r`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LE_MULT_RCANCEL; LT_MULT_RCANCEL; EXP_EQ_0; ARITH_EQ];
    ALL_TAC] THEN
  ASM_CASES_TAC `r < k` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `d:num` SUBST_ALL_TAC o REWRITE_RULE[LT_EXISTS]) THEN
    MAP_EVERY EXISTS_TAC [`SUC d`; `x * 2 EXP r - 2 EXP l * 2 EXP r`] THEN
    ASM_SIMP_TAC[NOT_SUC; ARITH_RULE `a <= b ==> a + b - a = b`] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[EXP_ADD] THEN CONV_TAC NUM_RING;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`0`; `x * 2 EXP (k - 1)`] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `k = SUC (k - 1)`
   (fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o LAND_CONV o RAND_CONV) [th])
  THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[EXP] THEN CONJ_TAC THENL [ALL_TAC; ARITH_TAC] THEN
  TRANS_TAC LTE_TRANS `2 EXP (SUC l) * 2 EXP (k - 1)` THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[LT_MULT_RCANCEL; EXP_EQ_0; ARITH_EQ; EXP];
    REWRITE_TAC[GSYM EXP_ADD; LE_EXP; ARITH_EQ] THEN ASM_ARITH_TAC]);;

let positive_representable = prove
 (`!r k x.
     r = (&2 pow k * &x) /
         &2 pow ((2 EXP (dimindex(:W) - 1) - 1) + dimindex(:T)) /\
     0 < k /\ k < 2 EXP dimindex(:W) - 1 /\ x < 2 EXP (dimindex(:T) + 1)
     ==> ?f:(T,W)float. float_value f = Float r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`dimindex(:T)`; `2 EXP dimindex(:W) - 1`; `k:num`; `x:num`]
               BAS7AUX_POS_REPR_NUM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num` (X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`e:num`; `m:num`] BAS7AUX_REPRESENTABLE) THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_MUL]);;

let negative_representable = prove
 (`!r k x.
     r = --(&2 pow k * &x) /
         &2 pow ((2 EXP (dimindex(:W) - 1) - 1) + dimindex(:T)) /\
     0 < k /\ k < 2 EXP dimindex(:W) - 1 /\ x < 2 EXP (dimindex(:T) + 1)
     ==> ?f:(T,W)float. float_value f = Float r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`--r:real`; `k:num`; `x:num`]
    positive_representable) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[real_div; REAL_MUL_LNEG; REAL_NEG_NEG]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `f:(T,W)float`) THEN
  EXISTS_TAC `float_negate (f:(T,W)float)` THEN
  ASM_REWRITE_TAC[float_negate]);;

let representables = prove
 (`!r k x.
     abs r = (&2 pow k * &x) /
             &2 pow ((2 EXP (dimindex(:W) - 1) - 1) + dimindex(:T)) /\
     0 < k /\ k < 2 EXP dimindex(:W) - 1 /\ x < 2 EXP (dimindex(:T) + 1)
     ==> ?f:(T,W)float. float_value f = Float r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `&0 <= r` THENL
   [MATCH_MP_TAC positive_representable;
    MATCH_MP_TAC negative_representable] THEN
  MAP_EVERY EXISTS_TAC [`k:num`; `x:num`] THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SYM) THEN
  REWRITE_TAC[real_div; REAL_MUL_LNEG] THEN ASM_REAL_ARITH_TAC);;

let mantissa_UB = prove
 (`!f:(T,W)float. binary_ieeeProps_mantissa f < 2 * 2 EXP dimindex(:T)`,
  GEN_TAC THEN REWRITE_TAC[binary_ieeeProps_mantissa_def] THEN
  MP_TAC(ISPEC `float_Significand (f:(T,W)float)` VAL_BOUND) THEN
  COND_CASES_TAC THEN ARITH_TAC);;

(* helper: a multiple n times ulp of a finite float, n < 2 EXP (p + 1), is   *)
(* representable (both lemmas below are instances)                          *)

let BAS7AUX_ULP_MULT_REPRESENTABLE = prove
 (`!f:(T,W)float r n.
     float_is_finite f /\ 2 <= dimindex(:W) /\ abs r = &n * float_ulp f /\
     n < 2 EXP (dimindex(:T) + 1)
     ==> ?f':(T,W)float. float_value f' = Float r`,
  REPEAT GEN_TAC THEN REWRITE_TAC[float_is_finite_Exponent] THEN STRIP_TAC THEN
  MATCH_MP_TAC representables THEN
  MAP_EVERY EXISTS_TAC
   [`if float_Exponent (f:(T,W)float) = word 0 then 1
     else val (float_Exponent f)`; `n:num`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `4 <= 2 EXP dimindex(:W)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`2`; `2`; `dimindex(:W)`] LE_EXP) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[float_ulp_def; ULP_def; real_div] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPEC `float_Exponent (f:(T,W)float)` VAL_BOUND) THEN
  UNDISCH_TAC `~(float_Exponent (f:(T,W)float) = word_UINT_MAX)` THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_UINT_MAX; VAL_WORD_0] THEN
  COND_CASES_TAC THEN ASM_ARITH_TAC);;

let smaller_floats_representable_lemma = prove
 (`!b:(T,W)float rb rr i.
     2 <= dimindex(:W) /\ float_value b = Float rb /\
     rr = real_of_int i * float_ulp b /\ abs rr <= abs rb
     ==> ?r:(T,W)float. float_value r = Float rr`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `float_is_finite (b:(T,W)float)` ASSUME_TAC THENL
   [ASM_MESON_TAC[float_is_finite_thm]; ALL_TAC] THEN
  SUBGOAL_THEN `abs rr = &(num_of_int (abs i)) * float_ulp (b:(T,W)float)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_ABS_MUL; abs_float_ulp; GSYM int_abs_th] THEN
    SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS; GSYM int_of_num_th];
    ALL_TAC] THEN
  MATCH_MP_TAC BAS7AUX_ULP_MULT_REPRESENTABLE THEN
  MAP_EVERY EXISTS_TAC [`b:(T,W)float`; `num_of_int (abs i)`] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `binary_ieeeProps_mantissa (b:(T,W)float)` THEN
  REWRITE_TAC[EXP_ADD; EXP_1; ONCE_REWRITE_RULE[MULT_SYM] mantissa_UB] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN
  MATCH_MP_TAC REAL_LE_RCANCEL_IMP THEN EXISTS_TAC `float_ulp (b:(T,W)float)` THEN
  REWRITE_TAC[float_ulp_GT0] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  TRANS_TAC REAL_LE_TRANS `abs rb` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`b:(T,W)float`; `rb:real`] float_value_float_to_real) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[float_to_real_ulp; GSYM REAL_MUL_ASSOC; BAS7AUX_ABS_SIGN_MUL] THEN
  REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NUM; abs_float_ulp; REAL_LE_REFL]);;

let ulp_multiples_representable = prove
 (`!f:(T,W)float r n.
     float_is_finite f /\ 2 <= dimindex(:W) /\ abs r = &n * float_ulp f /\
     n <= 2 EXP dimindex(:T)
     ==> ?f':(T,W)float. float_value f' = Float r`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BAS7AUX_ULP_MULT_REPRESENTABLE THEN
  MAP_EVERY EXISTS_TAC [`f:(T,W)float`; `n:num`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `2 EXP dimindex(:T)` THEN
  ASM_REWRITE_TAC[LT_EXP] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* largest, threshold and rounding representable values                      *)
(* ------------------------------------------------------------------------- *)

let largest_props = prove
 (`~(largest(:T#W) < &0) /\ ~(largest(:T#W) = &0) /\ &0 < largest(:T#W) /\
   &0 <= largest(:T#W) /\ ~(largest(:T#W) <= &0)`,
  SUBGOAL_THEN `&0 < largest(:T#W)` MP_TAC THENL
   [REWRITE_TAC[largest_def] THEN MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN REWRITE_TAC[REAL_LT_POW2];
      MATCH_MP_TAC(REAL_ARITH `x <= &1 ==> &0 < &2 - x`) THEN
      MATCH_MP_TAC REAL_INV_LE_1 THEN
      MATCH_MP_TAC REAL_POW_LE_1 THEN REAL_ARITH_TAC];
    REAL_ARITH_TAC]);;

let threshold_props = prove
 (`~(threshold(:T#W) < &0) /\ ~(threshold(:T#W) = &0) /\ &0 < threshold(:T#W) /\
   &0 <= threshold(:T#W) /\ ~(threshold(:T#W) <= &0)`,
  MP_TAC threshold_is_positive THEN
  REAL_ARITH_TAC);;

(* HOL4 [simp] *)
let _ = cake_add_simps [largest_props; threshold_props];;

let is_closest_0_float_to_real = prove
 (`!b:(T,W)float. is_closest float_is_finite (&0) b <=> float_to_real b = &0`,
  REWRITE_TAC[is_closest_float_is_finite_0; float_to_real_EQ0]);;

(* helpers: a float other than a zero is the only closest float to its own  *)
(* value, so rounding it (any mode, any preference) gives it back           *)

let BAS7AUX_CLOSEST_SUCH_SELF = prove
 (`!P s (f:(T,W)float).
     f IN s /\ ~(float_to_real f = &0)
     ==> closest_such P s (float_to_real f) = f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[closest_such_def] THEN
  MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `a:(T,W)float` THEN
  SUBGOAL_THEN `!a. is_closest s (float_to_real f) a <=> a = (f:(T,W)float)`
  (fun th -> REWRITE_TAC[th]) THENL
   [X_GEN_TAC `b:(T,W)float` THEN REWRITE_TAC[is_closest_def] THEN EQ_TAC THENL
     [DISCH_THEN(MP_TAC o SPEC `f:(T,W)float` o CONJUNCT2) THEN
      ASM_REWRITE_TAC[REAL_SUB_REFL; REAL_ABS_0] THEN
      REWRITE_TAC[REAL_ARITH `abs (x - y) <= &0 <=> x = y`; float_to_real_eq] THEN
      ASM_MESON_TAC[float_is_zero_to_real];
      DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[REAL_SUB_REFL; REAL_ABS_0; REAL_ABS_POS]];
    MESON_TAC[]]);;

let BAS7AUX_ROUND_SELF = prove
 (`!m (f:(T,W)float).
     float_is_finite f /\ ~(float_to_real f = &0)
     ==> binary_ieee_round m (float_to_real f) = f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `f:(T,W)float` LIEEE_ABS_FLOAT_LE_LARGEST) THEN
  MP_TAC largest_lt_threshold THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  STRUCT_CASES_TAC(SPEC `m:rounding` rounding_nchotomy) THEN
  REWRITE_TAC[binary_ieee_round_def; rounding_CASE; LET_DEF; LET_END_DEF] THEN
  ASM_SIMP_TAC[REAL_ARITH `abs x <= l /\ l < t ==> ~(x <= --t) /\ ~(x >= t)`;
               REAL_ARITH `abs x <= l ==> ~(x < --l) /\ ~(x > l)`] THEN
  REWRITE_TAC[closest_def] THEN MATCH_MP_TAC BAS7AUX_CLOSEST_SUCH_SELF THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[IN] THEN REAL_ARITH_TAC);;

let round_representable = prove
 (`!f:(T,W)float m.
     2 <= dimindex(:W) /\ float_is_finite f
     ==> ?f':(T,W)float.
           float_is_finite f' /\ binary_ieee_round m (float_to_real f) = f' /\
           float_to_real f' = float_to_real f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `float_to_real (f:(T,W)float) = &0` THENL
   [ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `binary_ieee_round m (&0):(T,W)float` THEN
    REWRITE_TAC[float_to_real_round0] THEN
    MP_TAC(ISPEC `binary_ieee_round m (&0):(T,W)float` float_to_real_EQ0) THEN
    REWRITE_TAC[float_to_real_round0] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[zeroes_are_finite_floats];
    EXISTS_TAC `f:(T,W)float` THEN ASM_SIMP_TAC[BAS7AUX_ROUND_SELF]]);;

let round_representable_nonzero = prove
 (`!f:(T,W)float m.
     2 <= dimindex(:W) /\ float_is_finite f /\ ~(float_to_real f = &0)
     ==> binary_ieee_round m (float_to_real f) = f`,
  SIMP_TAC[BAS7AUX_ROUND_SELF]);;

let float_to_real_EQ0_cases = prove
 (`!f:(T,W)float.
     float_to_real f = &0 <=>
     f = float_plus_zero(:T#W) \/ f = float_minus_zero(:T#W)`,
  REWRITE_TAC[float_to_real_EQ0]);;

let round_representable_zero = prove
 (`!m. 2 <= dimindex(:W)
       ==> binary_ieee_round m (&0) = float_plus_zero(:T#W) \/
           binary_ieee_round m (&0) = float_minus_zero(:T#W)`,
  REWRITE_TAC[GSYM float_to_real_EQ0_cases; float_to_real_round0]);;
