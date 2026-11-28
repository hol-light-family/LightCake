(* ========================================================================= *)
(* DoubleProg_part2: port of HOL4 basis/DoubleProgScript.sml (CakeML         *)
(* v3479), the lemma part (decision D2): the theorems about the translated  *)
(* float64 helpers that basis/DoubleProg.ml (the code part) left out:        *)
(* taking floats apart and putting them together (significand_correct',     *)
(* exponent_correct', sign_correct, sign_correct', w2w'_11/52/01,            *)
(* w2w_range_11/52/01, construct_correct, construct_correct'), flt_max,      *)
(* the 64-bit word view of next_hi and next_lo (word_addR_concat,            *)
(* fp64_word_concat_assoc, next_hi_fnext_hi, next_lo_fnext_lo) and the ulp  *)
(* computed by ffloat_ulp (maxulp_correct, ABS_REFL', abs_sub_lemma,         *)
(* ffloat_ulp_correct), in HOL4's order.  No code: the declarations are all *)
(* in DoubleProg.ml.                                                         *)
(*                                                                           *)
(* Vocabulary as in DoubleProg.ml and hol4/words4.ml: w2w = word_zx, @@ =    *)
(* word_join (at the result type), (h -- l) = word_bits h l, n2w = word,     *)
(* w2n = val, + and - on words = word_add and word_sub, && = word_and;       *)
(* HOL4's FINITE univ(:'a) = FINITE(:A); unit word = 1 word;                *)
(* f.Sign = float_Sign f, <| Sign := s; ... |> = float_REC s e m;            *)
(* ulp_f = float_ulp; f2r = float_to_real; (:52 # 11) = (:52#11).            *)
(* Names from doc/names.tsv (DoubleProg_sign is HOL4's sign, the             *)
(* local ABS_REFL' is DoubleProg_ABS_REFL', ...).                            *)
(* ========================================================================= *)

needs "hol4/words4.ml";;
needs "hol4/binary_ieee.ml";;
needs "hol4/machine_ieee.ml";;
needs "hol4/binary_ieee_part2.ml";;
needs "hol4/binary_ieeeProps.ml";;
needs "translator/ml_translator.ml";;
needs "basis/DoubleProg.ml";;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Taking floats apart                                                       *)
(* ------------------------------------------------------------------------- *)

let significand_correct' = prove
 (`!f:float64. float_Significand f = word_zx (DoubleProg_significand f)`,
  GEN_TAC THEN REWRITE_TAC[DoubleProg_significand_def; float_to_fp64_def] THEN
  CONV_TAC WORD_BLAST);;

let exponent_correct' = prove
 (`!f:float64. float_Exponent f = word_zx (DoubleProg_exponent f)`,
  GEN_TAC THEN REWRITE_TAC[DoubleProg_exponent_def; float_to_fp64_def] THEN
  CONV_TAC WORD_BLAST);;

let sign_correct = prove
 (`!f:float64. DoubleProg_sign f = word_zx (float_Sign f)`,
  GEN_TAC THEN REWRITE_TAC[DoubleProg_sign_def; float_to_fp64_def] THEN
  CONV_TAC WORD_BLAST);;

let sign_correct' = prove
 (`!f:float64. float_Sign f = word_zx (DoubleProg_sign f)`,
  GEN_TAC THEN REWRITE_TAC[DoubleProg_sign_def; float_to_fp64_def] THEN
  CONV_TAC WORD_BLAST);;

(* ------------------------------------------------------------------------- *)
(* Putting a float together from its constituent parts (layout order)        *)
(* ------------------------------------------------------------------------- *)

(* HOL4: w2w_w2w |> GSYM |> INST_TYPE [beta |-> :11] |> SRULE[] (and 52, 1) *)

let w2w'_11 = prove
 (`!w:A word. word_zx (word_bits 10 0 w):C word = word_zx (word_zx w:11 word)`,
  REWRITE_TAC[w2w_w2w] THEN CONV_TAC(ONCE_DEPTH_CONV DIMINDEX_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV);;

let w2w'_52 = prove
 (`!w:A word. word_zx (word_bits 51 0 w):C word = word_zx (word_zx w:52 word)`,
  REWRITE_TAC[w2w_w2w] THEN CONV_TAC(ONCE_DEPTH_CONV DIMINDEX_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV);;

let w2w'_01 = prove
 (`!w:A word. word_zx (word_bits 0 0 w):C word = word_zx (word_zx w:1 word)`,
  REWRITE_TAC[w2w_w2w] THEN CONV_TAC(ONCE_DEPTH_CONV DIMINDEX_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* HOL4: word_bits_w2w at :64 and :11 with h = 10, l = 0, SRULE[WORD_ALL_BITS] *)
(* and SYM (and 52, 1)                                                       *)

let w2w_range_11 = prove
 (`!w:int64. word_zx (word_bits 10 0 w):11 word = word_zx w`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`w:int64`; `10`; `0`] (INST_TYPE [`:11`,`:N`] word_bits_w2w)) THEN
  CONV_TAC(ONCE_DEPTH_CONV DIMINDEX_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[MIN; LE_REFL] THEN
  SIMP_TAC[WORD_ALL_BITS; DIMINDEX_CONV `dimindex(:11)`; ARITH_RULE `11 - 1 <= 10`] THEN
  MESON_TAC[]);;

let w2w_range_52 = prove
 (`!w:int64. word_zx (word_bits 51 0 w):52 word = word_zx w`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`w:int64`; `51`; `0`] (INST_TYPE [`:52`,`:N`] word_bits_w2w)) THEN
  CONV_TAC(ONCE_DEPTH_CONV DIMINDEX_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[MIN; LE_REFL] THEN
  SIMP_TAC[WORD_ALL_BITS; DIMINDEX_CONV `dimindex(:52)`; ARITH_RULE `52 - 1 <= 51`] THEN
  MESON_TAC[]);;

let w2w_range_01 = prove
 (`!w:int64. word_zx (word_bits 0 0 w):1 word = word_zx w`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`w:int64`; `0`; `0`] (INST_TYPE [`:1`,`:N`] word_bits_w2w)) THEN
  CONV_TAC(ONCE_DEPTH_CONV DIMINDEX_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[MIN; LE_REFL] THEN
  SIMP_TAC[WORD_ALL_BITS; DIMINDEX_CONV `dimindex(:1)`; ARITH_RULE `1 - 1 <= 0`] THEN
  MESON_TAC[]);;

let construct_correct = prove
 (`!sig exp sgf.
     DoubleProg_construct sig exp sgf =
     float_REC (word_zx sig) (word_zx exp) (word_zx sgf)`,
  REWRITE_TAC[DoubleProg_construct_def; fp64_to_float_def; float_11] THEN
  REPEAT GEN_TAC THEN REPEAT CONJ_TAC THEN CONV_TAC WORD_BLAST);;

let construct_correct' = prove
 (`!(sig:1 word) (exp:11 word) (sgf:52 word).
     float_REC sig exp sgf =
     DoubleProg_construct (word_zx sig) (word_zx exp) (word_zx sgf)`,
  REWRITE_TAC[DoubleProg_construct_def; fp64_to_float_def; float_11] THEN
  REPEAT GEN_TAC THEN REPEAT CONJ_TAC THEN CONV_TAC WORD_BLAST);;

(* ------------------------------------------------------------------------- *)
(* flt_max                                                                   *)
(* ------------------------------------------------------------------------- *)

let flt_max_correct = prove
 (`flt_max = float_top(:52#11)`,
  REWRITE_TAC[flt_max_def; float_top_def; word_UINT_MAX; float_11] THEN
  CONV_TAC(ONCE_DEPTH_CONV DIMINDEX_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC WORD_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* next_hi and next_lo on the 64-bit encoding                                *)
(* ------------------------------------------------------------------------- *)

let word_addR_concat = prove
 (`!(w1:A word) (w2:B word) y.
     FINITE(:A) /\ FINITE(:B) /\ val w2 + y < 2 EXP dimindex(:B)
     ==> word_add (word_join w1 w2:C word) (word y) =
         word_join w1 (word_add w2 (word y)):C word`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ADD; VAL_WORD_JOIN; VAL_WORD] THEN
  SUBGOAL_THEN `y MOD 2 EXP dimindex(:B) = y /\
                (val (w2:B word) + y) MOD 2 EXP dimindex(:B) = val w2 + y`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[MOD_ADD_MOD; ADD_ASSOC]);;

let fp64_word_concat_assoc = prove
 (`!(w1:1 word) (w2:11 word) (w3:52 word).
     word_join w1 (word_join w2 w3:63 word):int64 =
     word_join (word_join w1 w2:12 word) w3:int64`,
  CONV_TAC WORD_BLAST);;

(* helpers: the encoding of a float record, the value of an exponent and    *)
(* significand pair, and the carry from an all-ones significand              *)

let BAS7AUX_FP64_TO_FLOAT_JOIN = prove
 (`!(s:1 word) (e:11 word) (m:52 word).
     fp64_to_float (word_join s (word_join e m:63 word)) = float_REC s e m`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `float_REC s e m:float64` fp64_to_float_float_to_fp64) THEN
  REWRITE_TAC[float_to_fp64_def; float_accessors]);;

let BAS7AUX_VAL_JOIN_EM = prove
 (`!(e:11 word) (m:52 word).
     val (word_join e m:63 word) = 4503599627370496 * val e + val m`,
  REPEAT GEN_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VAL_WORD_JOIN_SIMPLE o lhand o snd) THEN
  CONV_TAC(ONCE_DEPTH_CONV DIMINDEX_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[]);;

let BAS7AUX_JOIN_EM_CARRY = prove
 (`!(e:11 word).
     ~(e = word_UINT_MAX)
     ==> word_add (word_join e (word_UINT_MAX:52 word):63 word) (word 1) =
         word_join (word_add e (word 1)) (word 0:52 word)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ADD; BAS7AUX_VAL_JOIN_EM; VAL_WORD_1] THEN
  REWRITE_TAC[VAL_WORD_UINT_MAX; VAL_WORD_0] THEN
  MP_TAC(ISPEC `e:11 word` VAL_BOUND) THEN
  UNDISCH_TAC `~(e:11 word = word_UINT_MAX)` THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_UINT_MAX] THEN
  CONV_TAC(ONCE_DEPTH_CONV DIMINDEX_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE `v < 2048 /\ ~(v = 2047) ==> v + 1 < 2048`] THEN
  REWRITE_TAC[ARITH_RULE `(4503599627370496 * v + 4503599627370495) + 1 =
                          4503599627370496 * (v + 1) + 0`] THEN
  MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let next_hi_fnext_hi = prove
 (`!f:float64. float_is_finite f ==> next_hi f = fnext_hi f`,
  GEN_TAC THEN MP_TAC(ISPEC `f:float64` float_nchotomy) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`s:1 word`; `e:11 word`; `m:52 word`] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[float_is_finite_Exponent; next_hi_def; fnext_hi_def;
              float_to_fp64_def; float_accessors; float_fn_updates; K_THM;
              LIEEEAUX_WORD_ULT_UINT_MAX] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`s:1 word`; `word_join (e:11 word) (m:52 word):63 word`; `1`]
    (INST_TYPE [`:64`,`:C`] word_addR_concat)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_CLAUSES; BAS7AUX_VAL_JOIN_EM] THEN
    MP_TAC(ISPEC `e:11 word` VAL_BOUND) THEN MP_TAC(ISPEC `m:52 word` VAL_BOUND) THEN
    UNDISCH_TAC `~(e:11 word = word_UINT_MAX)` THEN
    REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_UINT_MAX] THEN
    CONV_TAC(ONCE_DEPTH_CONV DIMINDEX_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
    ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  ASM_CASES_TAC `m:52 word = word_UINT_MAX` THEN ASM_REWRITE_TAC[] THENL
   [ASM_SIMP_TAC[BAS7AUX_JOIN_EM_CARRY; BAS7AUX_FP64_TO_FLOAT_JOIN]; ALL_TAC] THEN
  MP_TAC(ISPECL [`e:11 word`; `m:52 word`; `1`]
    (INST_TYPE [`:63`,`:C`] word_addR_concat)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_CLAUSES] THEN
    MP_TAC(ISPEC `m:52 word` VAL_BOUND) THEN
    UNDISCH_TAC `~(m:52 word = word_UINT_MAX)` THEN
    REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_UINT_MAX] THEN ARITH_TAC;
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[BAS7AUX_FP64_TO_FLOAT_JOIN]]);;

let next_lo_fnext_lo = prove
 (`!f:float64. float_is_finite f /\ ~float_is_zero f ==> next_lo f = fnext_lo f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[fnext_lo_def] THEN
  SUBGOAL_THEN `float_is_finite (next_lo f:float64)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[float_is_finite_next_lo]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP next_hi_fnext_hi) THEN
  REWRITE_TAC[next_hilo; fnext_hi_def] THEN
  DISCH_THEN(MP_TAC o AP_TERM `float_to_fp64`) THEN
  REWRITE_TAC[float_to_fp64_fp64_to_float] THEN
  DISCH_THEN(MP_TAC o BETA_RULE o AP_TERM `\w:int64. word_sub w (word 1)`) THEN
  REWRITE_TAC[WORD_ADD_SUB] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[fp64_to_float_float_to_fp64]);;

(* ------------------------------------------------------------------------- *)
(* The ulp of a float as computed by ffloat_ulp                              *)
(* ------------------------------------------------------------------------- *)

let maxulp_correct = prove
 (`float_to_real maxulp = float_ulp (float_top(:52#11))`,
  REWRITE_TAC[float_to_real_def; maxulp_def; float_ulp_def; float_top_def; ULP_def;
              float_accessors; word_UINT_MAX] THEN
  CONV_TAC(ONCE_DEPTH_CONV DIMINDEX_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC REAL_RAT_REDUCE_CONV);;

let DoubleProg_ABS_REFL' = prove
 (`!x:real. &0 <= x ==> abs x = x`,
  REWRITE_TAC[REAL_ABS_REFL]);;

let abs_sub_lemma = prove
 (`!x y:real. (&0 <= x <=> &0 <= y) /\ abs y < abs x
              ==> abs (x - y) = abs x - abs y`,
  REAL_ARITH_TAC);;

let ffloat_ulp_correct = prove
 (`!f:float64. float_is_finite f ==> float_to_real (ffloat_ulp f) = float_ulp f`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ffloat_ulp_def; float64_abs_thm; LET_DEF; LET_END_DEF;
              float_is_finite_float_abs] THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THENL
   [REWRITE_TAC[maxulp_correct; GSYM flt_max_correct] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[float_ulp_abs];
    ALL_TAC] THEN
  ABBREV_TAC `g = float_abs (f:float64)` THEN
  SUBGOAL_THEN `float_is_finite (g:float64)` ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN ASM_REWRITE_TAC[float_is_finite_float_abs]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM next_hi_fnext_hi; float64_sub_thm] THEN
  SUBGOAL_THEN `float_is_finite (next_hi g:float64)` ASSUME_TAC THENL
   [MATCH_MP_TAC float_is_finite_next_hi THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(ONCE_DEPTH_CONV DIMINDEX_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
    MATCH_MP_TAC(REAL_ARITH `x:real <= l /\ ~(x = l) ==> x < l`) THEN
    ASM_SIMP_TAC[LIEEE_ABS_FLOAT_LE_LARGEST] THEN
    SUBGOAL_THEN `largest(:52#11) = float_to_real (float_top(:52#11))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC largest_is_top THEN
      CONV_TAC(ONCE_DEPTH_CONV DIMINDEX_CONV) THEN CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    EXPAND_TAC "g" THEN REWRITE_TAC[float_to_real_float_abs; REAL_ABS_ABS] THEN
    REWRITE_TAC[GSYM float_to_real_float_abs; float_to_real_eq; top_properties] THEN
    ASM_REWRITE_TAC[GSYM flt_max_correct];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`roundTiesToEven`; `next_hi g:float64`; `g:float64`;
                 `float_to_real (next_hi g:float64)`; `float_to_real (g:float64)`]
                float_sub_finite) THEN
  ASM_SIMP_TAC[float_is_finite_float_value] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[LIEEE_SND_FLOAT_ROUND_WITH_FLAGS] THEN
  SUBGOAL_THEN `float_to_real (next_hi g:float64) - float_to_real g = float_ulp (f:float64)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[BAS7AUX_NEXT_HI_REAL] THEN EXPAND_TAC "g" THEN
    REWRITE_TAC[sign_float_abs; float_ulp_abs] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:float64`; `float_ulp (f:float64)`; `1`]
                ulp_multiples_representable) THEN
  ASM_REWRITE_TAC[abs_float_ulp; REAL_MUL_LID] THEN
  CONV_TAC(ONCE_DEPTH_CONV DIMINDEX_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_THEN(X_CHOOSE_TAC `uf:float64`) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP float_value_float_to_real) THEN
  SUBGOAL_THEN `float_is_finite (uf:float64)` ASSUME_TAC THENL
   [ASM_MESON_TAC[float_is_finite_thm]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `~(float_to_real (uf:float64) = &0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[float_value_float_to_real; float_ulp_EQ0]; ALL_TAC] THEN
  REWRITE_TAC[float_round_def; LET_DEF; LET_END_DEF] THEN
  MP_TAC(ISPECL [`uf:float64`; `roundTiesToEven`] round_representable_nonzero) THEN
  ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV DIMINDEX_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[float_is_zero_to_real]);;
