(* ========================================================================= *)
(* Word8ArrayProof: port of HOL4 basis/Word8ArrayProofScript.sml (CakeML    *)
(* v3479).  Proof about the code in the byte-array module Word8Array: the   *)
(* specifications of array, sub, length, update, copy, copyVec, substring,  *)
(* findi_aux and findi.                                                      *)
(*                                                                           *)
(* HOL4's proofs with the CF tactics, step by step (characteristic/          *)
(* cfTacticsLib.ml, cfLetAutoLib.ml).  HOL4's ^(fetch_v "Word8Array.sub"    *)
(* (basis_st())) is the closure constant Word8Array_sub_v; its definition   *)
(* is ml_prog_fetch "Word8Array_sub_v_def".  HOL4's findi is                *)
(* Word8ArrayProof_findi (HOL Light has a findi).  Notation: STAR for HOL4's *)
(* star, set_sep_cond for its ampersand and cond, cf_W8ARRAY, ml_NUM,       *)
(* ml_WORD, ml_BOOL, HOL4's ++ is APPEND, n2w is word, w2n val, () one.     *)
(* Each specification is registered for xapp (cf_save_spec, HOL4's theory   *)
(* and name); Word8Prog's xlet_auto_match theorems are registered by        *)
(* basis/Word8Prog_part2.ml, loaded here (HOL4: Word8Prog is an ancestor).  *)
(* - HOL4's fs is RFS[ARITH_ss; ..] (HOL4's fs takes the newest assumption  *)
(*   first, the kit's RFS; ARITH_ss as in HOL4's boss_ss); HOL4's            *)
(*   simp_tac (arith_ss ++ INT_ARITH_ss) [] is INT_ARITH_TAC on what is      *)
(*   left (pure integer arithmetic); HOL4's w2w_def step is WORD_ZX_TRIVIAL.  *)
(* - The plain lemmas on findi are proved by their own HOL Light proofs (the *)
(*   same statements).                                                       *)
(* ========================================================================= *)

needs "translator/ml_translator.ml";;
needs "basis/Word8ArrayProg.ml";;
needs "translator/ml_translatorLib.ml";;
needs "translator/ml_progLib.ml";;
needs "characteristic/cfHeapsBase.ml";;
needs "characteristic/cfHeaps.ml";;
needs "characteristic/cfTacticsBaseLib.ml";;
needs "characteristic/cfTacticsLib.ml";;
needs "characteristic/cfLetAutoLib.ml";;
needs "basis/Word8Prog_part2.ml";;

type_invention_error := true;;

translation_extends "Word8ArrayProg";;

(* HOL4: val basis_st = get_ml_prog_state *)
let CFT2AUX_basis_st () = get_ml_prog_state ();;

(* HOL4 prove_array_spec op_name *)
let CFT2AUX_prove_array_spec (op_name:string) : tactic =
  REPEAT STRIP_TAC THEN
  xcf op_name (CFT2AUX_basis_st()) THEN TRY xpull THEN
  RFS[ARITH_ss; cf_aw8alloc_def; cf_aw8sub_def; cf_aw8length_def; cf_aw8update_def;
      cf_copyaw8aw8_def; cf_aalloc_def; cf_asub_def; cf_alength_def;
      cf_aupdate_def; cf_copystraw8_def; cf_copyaw8str_def] THEN
  IRULE local_elim THEN reduce_tac THEN
  RFS[ARITH_ss; app_aw8alloc_def; app_aw8sub_def; app_aw8length_def; app_aw8update_def;
      app_aalloc_def; app_asub_def; app_alength_def; app_aupdate_def;
      app_copyaw8aw8_def; app_copystraw8_def; app_copyaw8str_def] THEN
  xsimpl THEN RFS[ARITH_ss; ml_INT_def; ml_NUM_def; ml_WORD_def; WORD_ZX_TRIVIAL; UNIT_TYPE_def] THEN
  TRY INT_ARITH_TAC THEN
  TRY (RENAME_TAC ["STRING_TYPE s sv"] THEN
       QCASES_ON "s" THEN RFS[ARITH_ss; STRING_TYPE_def] THEN
       RFS[ARITH_ss; substring_def; SEG_TAKE_DROP]);;

let w8array_alloc_spec = prove
 (`!n nv w wv.
     ml_NUM n nv /\ ml_WORD (w:byte) wv ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) Word8Array_array_v
       [nv; wv] set_sep_emp (POSTv v. cf_W8ARRAY v (REPLICATE n w))`,
  CFT2AUX_prove_array_spec "Word8Array.array");;
let _ = cf_save_spec "Word8ArrayProof" "w8array_alloc_spec" w8array_alloc_spec;;

let w8array_sub_spec = prove
 (`!a av n nv.
     ml_NUM n nv /\ n < LENGTH a ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) Word8Array_sub_v
       [av; nv]
       (cf_W8ARRAY av a) (POSTv v. set_sep_cond (ml_WORD (EL n a:byte) v) STAR cf_W8ARRAY av a)`,
  CFT2AUX_prove_array_spec "Word8Array.sub");;
let _ = cf_save_spec "Word8ArrayProof" "w8array_sub_spec" w8array_sub_spec;;

let w8array_length_spec = prove
 (`!a av.
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) Word8Array_length_v
       [av]
       (cf_W8ARRAY av a) (POSTv v. set_sep_cond (ml_NUM (LENGTH a) v) STAR cf_W8ARRAY av a)`,
  CFT2AUX_prove_array_spec "Word8Array.length");;
let _ = cf_save_spec "Word8ArrayProof" "w8array_length_spec" w8array_length_spec;;

let w8array_update_spec = prove
 (`!a av n nv w wv.
     ml_NUM n nv /\ n < LENGTH a /\ ml_WORD (w:byte) wv ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) Word8Array_update_v
       [av; nv; wv]
       (cf_W8ARRAY av a)
       (POSTv v. set_sep_cond (UNIT_TYPE one v) STAR cf_W8ARRAY av (LUPDATE w n a))`,
  CFT2AUX_prove_array_spec "Word8Array.update");;
let _ = cf_save_spec "Word8ArrayProof" "w8array_update_spec" w8array_update_spec;;

let w8array_copy_spec = prove
 (`!src srcv srcoff srcoffv len lenv dst dstv dstoff dstoffv.
     ml_NUM srcoff srcoffv /\ ml_NUM dstoff dstoffv /\ ml_NUM len lenv /\
     srcoff + len <= LENGTH (src:byte list) /\
     dstoff + len <= LENGTH (dst:byte list) ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) Word8Array_copy_v
       [srcv; srcoffv; lenv; dstv; dstoffv]
       (cf_W8ARRAY srcv src STAR cf_W8ARRAY dstv dst)
       (POSTv v. set_sep_cond (UNIT_TYPE one v) STAR cf_W8ARRAY srcv src STAR
                 cf_W8ARRAY dstv (APPEND (APPEND (TAKE dstoff dst)
                                    (TAKE len (DROP srcoff src)))
                                    (DROP (dstoff + len) dst)))`,
  CFT2AUX_prove_array_spec "Word8Array.copy");;
let _ = cf_save_spec "Word8ArrayProof" "w8array_copy_spec" w8array_copy_spec;;

let w8array_copyVec_spec = prove
 (`!src srcv srcoff srcoffv len lenv dst dstv dstoff dstoffv.
     ml_NUM srcoff srcoffv /\ ml_NUM dstoff dstoffv /\ ml_NUM len lenv /\
     STRING_TYPE src srcv /\
     srcoff + len <= strlen src /\
     dstoff + len <= LENGTH (dst:byte list) ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) Word8Array_copyVec_v
       [srcv; srcoffv; lenv; dstv; dstoffv]
       (cf_W8ARRAY dstv dst)
       (POSTv v. set_sep_cond (UNIT_TYPE one v) STAR
                 cf_W8ARRAY dstv (APPEND (APPEND (TAKE dstoff dst)
                     (MAP (word o ORD) (explode (substring src srcoff len))))
                     (DROP (dstoff + len) dst)))`,
  CFT2AUX_prove_array_spec "Word8Array.copyVec");;
let _ = cf_save_spec "Word8ArrayProof" "w8array_copyVec_spec" w8array_copyVec_spec;;

let w8array_substring_spec = prove
 (`!src srcv srcoff srcoffv len lenv.
     ml_NUM srcoff srcoffv /\ ml_NUM len lenv /\
     srcoff + len <= LENGTH (src:byte list) ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       Word8Array_substring_v
       [srcv; srcoffv; lenv]
       (cf_W8ARRAY srcv src)
       (POSTv v. set_sep_cond (STRING_TYPE (implode (MAP (CHR o val)
                                (TAKE len (DROP srcoff src)))) v) STAR
                 cf_W8ARRAY srcv src)`,
  CFT2AUX_prove_array_spec "Word8Array.substring");;
let _ = cf_save_spec "Word8ArrayProof" "w8array_substring_spec" w8array_substring_spec;;

(* HOL4: findi_def *)
let Word8ArrayProof_findi_def = cake_def
  `(Word8ArrayProof_findi (f:A->bool) [] = NONE) /\
   (Word8ArrayProof_findi f (CONS x xs) =
      if f x then SOME (0,x) else
      match Word8ArrayProof_findi f xs with
        NONE -> NONE
      | SOME (n,x) -> SOME (n + 1, x))`;;

let CFT2AUX_NOT_LT_0 = ARITH_RULE `!n. n < 0 <=> F`;;

let findi_spec_SOME = prove
 (`!(f:A->bool) arr i.
  Word8ArrayProof_findi f arr = SOME (i, x) ==>
    EL i arr = x /\
    f (EL i arr) /\ (!m. m < i ==> ~ f (EL m arr)) /\ i < LENGTH arr`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[Word8ArrayProof_findi_def; option_DISTINCT] THEN GEN_TAC THEN
  COND_CASES_TAC THENL
   [REWRITE_TAC[option_INJ; PAIR_EQ] THEN
    DISCH_THEN (CONJUNCTS_THEN (SUBST_ALL_TAC o SYM)) THEN
    ASM_REWRITE_TAC[EL; HD; LENGTH; LT; LT_SUC_LE; LE_0];
    ALL_TAC] THEN
  TOP_CASE_TAC THEN REWRITE_TAC[option_DISTINCT] THEN
  PAIR_CASES_ON `a:num#A` THEN REWRITE_TAC[case_def "prod"; option_INJ; PAIR_EQ] THEN
  DISCH_THEN (CONJUNCTS_THEN (SUBST_ALL_TAC o SYM)) THEN
  FIRST_X_ASSUM (MP_TAC o SPEC `a0:num`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[GSYM ADD1; EL; TL; LENGTH; LT_SUC] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; INDUCT_TAC THEN ASM_SIMP_TAC[EL; HD; TL; LT_SUC; LT_0]]);;

let findi_spec_SOME_rev = prove
 (`!i arr (f:A->bool).
    EL i arr = x /\
    i < LENGTH arr /\ f (EL i arr) /\ (!m. m < i ==> ~ f (EL m arr)) ==>
    Word8ArrayProof_findi f arr = SOME (i, x)`,
  INDUCT_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[LENGTH; CFT2AUX_NOT_LT_0; LT_SUC; EL; HD; TL; Word8ArrayProof_findi_def] THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM (SUBST_ALL_TAC o SYM) THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(f:A->bool) h` ASSUME_TAC THENL
     [FIRST_X_ASSUM (MP_TAC o SPEC `0`) THEN REWRITE_TAC[LT_0; EL; HD]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM (MP_TAC o SPECL [`t:A list`; `f:A->bool`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM (MP_TAC o SPEC `SUC m`) THEN ASM_REWRITE_TAC[LT_SUC; EL; TL];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[case_def "option"; case_def "prod"; ADD1]]]);;

(* the outer i is vacuous in HOL4's statement (HOL4 gives it a type variable) *)
let findi_spec_NONE = prove
 (`!(f:A->bool) arr (i:B).
  Word8ArrayProof_findi f arr = NONE ==>
    (!i. i < LENGTH arr ==> ~ f (EL i arr))`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN GEN_TAC THEN
  REWRITE_TAC[Word8ArrayProof_findi_def; LENGTH; CFT2AUX_NOT_LT_0] THEN
  COND_CASES_TAC THEN REWRITE_TAC[option_DISTINCT] THEN TOP_CASE_TAC THENL
   [FIRST_X_ASSUM (MP_TAC o SPEC `i:B`) THEN REWRITE_TAC[] THEN DISCH_TAC THEN
    INDUCT_TAC THEN ASM_SIMP_TAC[EL; HD; TL; LT_SUC];
    PAIR_CASES_ON `a:num#A` THEN REWRITE_TAC[case_def "prod"; option_DISTINCT]]);;

let findi_spec_NONE_rev = prove
 (`!(f:A->bool) arr (i:B).
    (!i. i < LENGTH arr ==> ~ f (EL i arr)) ==>
    Word8ArrayProof_findi f arr = NONE`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN GEN_TAC THEN
  REWRITE_TAC[Word8ArrayProof_findi_def; LENGTH] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(f:A->bool) h` ASSUME_TAC THENL
   [FIRST_X_ASSUM (MP_TAC o SPEC `0`) THEN REWRITE_TAC[LT_0; EL; HD]; ALL_TAC] THEN
  SUBGOAL_THEN `Word8ArrayProof_findi (f:A->bool) t = NONE` SUBST1_TAC THENL
   [FIRST_X_ASSUM (MATCH_MP_TAC o SPEC `i:B`) THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPEC `SUC j`) THEN ASM_REWRITE_TAC[LT_SUC; EL; TL];
    ASM_REWRITE_TAC[case_def "option"]]);;

(* HOL4's Induct_on, >- and the plain steps of its proof: HOL4_INDUCT_ON,     *)
(* THENL [..; ALL_TAC], and plain HOL Light steps for the arithmetic and list *)
(* facts (HOL4's fs normalises SUC (LENGTH arr) + LENGTH old as                *)
(* LENGTH old + SUC (LENGTH arr), the kit's simpset as                       *)
(* SUC (LENGTH arr + LENGTH old): the final suffices_by uses the latter)      *)
let w8array_find_aux_spec = prove
 (`!arr arrv (f:byte->bool) fv av (n:A) nv old
     (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)).
    Word8ArrayProof_findi f old = NONE /\
    (ml_WORD --> ml_BOOL) f fv /\ ml_NUM (LENGTH arr + LENGTH old) av /\
    ml_NUM (LENGTH old) nv ==>
    cfApp_app p Word8Array_findi_aux_v
      [fv; arrv; av; nv]
      (cf_W8ARRAY arrv (APPEND old arr))
      (POSTv v. cf_W8ARRAY arrv (APPEND old arr) STAR
          set_sep_cond (OPTION_TYPE (PAIR_TYPE ml_NUM ml_WORD)
                          (Word8ArrayProof_findi f (APPEND old arr)) v))`,
  (HOL4_INDUCT_ON "arr" THEN REPEAT STRIP_TAC THEN
   xcf_with_def (ml_prog_fetch "Word8Array_findi_aux_v_def")) THENL
  [(* base case *)
   xlet_auto THENL [xsimpl THEN RFS[ARITH_ss; ml_NUM_def; ml_INT_def]; ALL_TAC] THEN
   xif THEN QEXISTS_TAC "T" THEN CONJ_TAC THEN RFS[ARITH_ss] THEN
   xcon THEN xsimpl THEN RFS[ARITH_ss; tr_fetch "OPTION_TYPE_def"];
   ALL_TAC] THEN
  xlet_auto THENL [xsimpl; ALL_TAC] THEN
  xif THEN QEXISTS_TAC "F" THEN CONJ_TAC THEN RFS[ARITH_ss] THEN
  xlet_auto THENL [xsimpl; ALL_TAC] THEN
  xlet_auto THENL [xsimpl; ALL_TAC] THEN
  xif THENL
   [xlet_auto THENL [xsimpl; ALL_TAC] THEN
    xlet_auto THENL [xcon THEN xsimpl; ALL_TAC] THEN
    xcon THEN xsimpl THEN
    QBY "Word8ArrayProof_findi f (APPEND old (CONS h arr)) = SOME (LENGTH old, h)"
      (IRULE findi_spec_SOME_rev THEN
       REWRITE_TAC[EL_APPEND; LT_REFL; SUB_REFL; EL; HD; LENGTH_APPEND; LENGTH] THEN
       REPEAT CONJ_TAC THENL
        [ARITH_TAC;
         FIRST_X_ASSUM (MP_TAC o check (fun th -> is_comb (concl th) && is_var (rator (concl th)))) THEN
         REWRITE_TAC[EL_APPEND; LT_REFL; SUB_REFL; EL; HD];
         X_GEN_TAC `m:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
         MP_TAC (ISPECL [`f:byte->bool`; `old:byte list`; `m:num`] findi_spec_NONE) THEN
         ASM_MESON_TAC[]]) THEN
    ASM_REWRITE_TAC[tr_fetch "OPTION_TYPE_def"; PAIR_TYPE_def] THEN
    RFS[ARITH_ss; EL_APPEND; LT_REFL; SUB_REFL; EL; HD];
    ALL_TAC] THEN
  xlet_auto THENL [xsimpl; ALL_TAC] THEN
  QBY "APPEND old (CONS h arr) = APPEND (APPEND old [h]) arr"
    (REWRITE_TAC[GSYM APPEND_ASSOC; APPEND]) THEN
  POP_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THEN
  SUBGOAL_THEN `Word8ArrayProof_findi (f:byte->bool) (APPEND old [h]) = NONE` ASSUME_TAC THENL
   [MATCH_MP_TAC (ISPECL [`f:byte->bool`; `APPEND old [h:byte]`; `0`] findi_spec_NONE_rev) THEN
    X_GEN_TAC `i:num` THEN REWRITE_TAC[LENGTH_APPEND; LENGTH] THEN DISCH_TAC THEN
    REWRITE_TAC[EL_APPEND] THEN COND_CASES_TAC THENL
     [MP_TAC (ISPECL [`f:byte->bool`; `old:byte list`; `0`] findi_spec_NONE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN `i = LENGTH (old:byte list)` SUBST_ALL_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[SUB_REFL; EL; HD] THEN
      FIRST_X_ASSUM (MP_TAC o check (fun th -> is_neg (concl th) && is_comb (rand (concl th)) &&
                                                is_var (rator (rand (concl th))))) THEN
      REWRITE_TAC[EL_APPEND; LENGTH_APPEND; LENGTH; LT_REFL; SUB_REFL; EL; HD;
                  ARITH_RULE `n < n + SUC 0`]];
    ALL_TAC] THEN
  QPAT_X_ASSUM "Word8ArrayProof_findi _ old = NONE" (K ALL_TAC) THEN
  FIRST_X_ASSUM DRULE THEN DISCH_THEN DRULE THEN RFS[ARITH_ss] THEN
  DISCH_THEN (QSPECL_THEN ["arrv"; "av"; "nv1"; "p"] ASSUME_TAC) THEN
  xapp THEN
  CONJ_TAC THEN RFS[ARITH_ss] THEN
  QSUFFICES_BY "LENGTH arr + (LENGTH old + 1) = SUC (LENGTH arr + LENGTH old)"
    (ASM_MESON_TAC[]) THEN
  ARITH_TAC);;
let _ = cf_save_spec "Word8ArrayProof" "w8array_find_aux_spec" w8array_find_aux_spec;;

let w8array_find_spec = prove
 (`!(f:byte->bool) fv arr arrv.
    (ml_WORD --> ml_BOOL) f fv ==>
    cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) Word8Array_findi_v
      [fv; arrv]
      (cf_W8ARRAY arrv arr)
      (POSTv v. cf_W8ARRAY arrv arr STAR
          set_sep_cond (OPTION_TYPE (PAIR_TYPE ml_NUM ml_WORD) (Word8ArrayProof_findi f arr) v))`,
  REPEAT STRIP_TAC THEN
  xcf_with_def (ml_prog_fetch "Word8Array_findi_v_def") THEN
  xlet_auto THENL [xsimpl; ALL_TAC] THEN
  xapp THEN xsimpl THEN RFS[ARITH_ss; Word8ArrayProof_findi_def] THEN
  ASM_EXISTS_TAC THEN RFS[ARITH_ss]);;
let _ = cf_save_spec "Word8ArrayProof" "w8array_find_spec" w8array_find_spec;;
