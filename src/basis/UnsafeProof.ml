(* ========================================================================= *)
(* UnsafeProof: port of HOL4 basis/UnsafeProofScript.sml (CakeML v3479).    *)
(* Proofs about the Unsafe module (basis/UnsafeProg.ml): the specifications  *)
(* of Unsafe.sub, update, w8sub, w8update and w8xor_str.                     *)
(*                                                                           *)
(* HOL4's tactic scripts step by step with the CF tools (xcf_lib.ml,         *)
(* cfTacticsLib.ml): HOL4's two local prove_array_spec tactics are           *)
(* ARR1AUX_unsafe_prove_array_spec and ARR1AUX_unsafe_prove_w8array_spec;   *)
(* HOL4's fs (bossLib: srw_ss with ARITH_ss, the newest assumption first)   *)
(* is RFS with the ARITH_LIN_ss marker, irule IRULE, qmatch_assum_rename_tac *)
(* MATCH_ASSUM_RENAME_TAC; simp_tac (arith_ss ++ intSimps.INT_ARITH_ss) []  *)
(* is INT_ARITH_TAC (the kit has no INT_ARITH_ss).  HOL4's Unsafe_sub_v_def  *)
(* .. are ml_prog_fetch "Unsafe_sub_v_def" .. (OCaml cannot bind them).      *)
(* Names (doc/names.tsv): HOL4's w8array_sub_spec and w8array_update_spec    *)
(* are UnsafeProof_w8array_sub_spec and UnsafeProof_w8array_update_spec     *)
(* (Word8ArrayProof has the names).  Notation: HOL4's app is cfApp_app,      *)
(* ARRAY, W8ARRAY are cf_ARRAY, cf_W8ARRAY, its star STAR, cond             *)
(* set_sep_cond, NUM ml_NUM, WORD ml_WORD, () one, n2w word; the type        *)
(* 'ffi ffi_proj is written out as                                           *)
(* (FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list).               *)
(* Each specification is registered for xapp (cf_save_spec, HOL4's theory    *)
(* and names).                                                               *)
(* ========================================================================= *)

needs "misc/misc.ml";;
needs "translator/ml_translator.ml";;
needs "basis/mlbasicsProg.ml";;
needs "basis/mlbasicsProg_part2.ml";;
needs "basis/UnsafeProg.ml";;
needs "translator/ml_translatorLib.ml";;
needs "translator/ml_progLib.ml";;
needs "characteristic/cfHeapsBase.ml";;
needs "characteristic/cfHeaps.ml";;
needs "characteristic/cfTacticsBaseLib.ml";;
needs "characteristic/cfHeapsBaseLib.ml";;
needs "characteristic/cfTacticsLib.ml";;
needs "characteristic/xcf_lib.ml";;
needs "characteristic/cfLetAuto.ml";;
needs "characteristic/cfLetAutoLib.ml";;
needs "characteristic/cfMain.ml";;

type_invention_error := true;;

cake_hol4_case_names ();;

(* HOL4: val _ = translation_extends "UnsafeProg" *)
translation_extends "UnsafeProg";;

(* Unsafe.Array *)

(* HOL4 prove_array_spec v_def (the first of the two) *)
let ARR1AUX_unsafe_prove_array_spec (v_def:thm) : tactic =
  REPEAT STRIP_TAC THEN
  xcf_with_def v_def THEN TRY xpull THEN
  RFS[ARITH_LIN_ss; cf_aw8alloc_def; cf_aw8sub_def; cf_aw8length_def; cf_aw8update_def;
      cf_aalloc_empty_def; cf_aalloc_def; cf_asub_def; cf_alength_def; cf_aupdate_def] THEN
  IRULE local_elim THEN reduce_tac THEN
  RFS[ARITH_LIN_ss; app_aw8alloc_def; app_aw8sub_def; app_aw8length_def; app_aw8update_def;
      app_aalloc_def; app_asub_def; app_alength_def; app_aupdate_def] THEN
  xsimpl THEN
  RFS[ARITH_LIN_ss; ml_INT_def; ml_NUM_def; ml_WORD_def; w2w_def; UNIT_TYPE_def; REPLICATE] THEN
  (* HOL4: TRY (simp_tac (arith_ss ++ intSimps.INT_ARITH_ss) []) (the kit has *)
  (* no INT_ARITH_ss: INT_ARITH_TAC, doc/CONVENTIONS.md, Proofs)               *)
  TRY INT_ARITH_TAC;;

let unsafe_array_sub_spec = prove
 (`!a av n nv.
     ml_NUM n nv /\ n < LENGTH a ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) Unsafe_sub_v [av; nv]
       (cf_ARRAY av a) (POSTv v. set_sep_cond (v = EL n a) STAR cf_ARRAY av a)`,
  ARR1AUX_unsafe_prove_array_spec (ml_prog_fetch "Unsafe_sub_v_def"));;
let _ = cf_save_spec "UnsafeProof" "unsafe_array_sub_spec" unsafe_array_sub_spec;;

let unsafe_array_update_spec = prove
 (`!a av n nv v.
     ml_NUM n nv /\ n < LENGTH a ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) Unsafe_update_v
       [av; nv; v]
       (cf_ARRAY av a)
       (POSTv uv. set_sep_cond (UNIT_TYPE one uv) STAR cf_ARRAY av (LUPDATE v n a))`,
  ARR1AUX_unsafe_prove_array_spec (ml_prog_fetch "Unsafe_update_v_def"));;
let _ = cf_save_spec "UnsafeProof" "unsafe_array_update_spec" unsafe_array_update_spec;;

(* Unsafe.Word8Array *)

(* HOL4 prove_array_spec v_def (the second of the two) *)
let ARR1AUX_unsafe_prove_w8array_spec (v_def:thm) : tactic =
  REPEAT STRIP_TAC THEN
  xcf_with_def v_def THEN TRY xpull THEN
  RFS[ARITH_LIN_ss; cf_aw8alloc_def; cf_aw8sub_def; cf_aw8length_def; cf_aw8update_def;
      cf_copyaw8aw8_def; cf_aalloc_def; cf_asub_def; cf_alength_def;
      cf_aupdate_def; cf_copystraw8_def; cf_copyaw8str_def;
      cf_xoraw8str_def] THEN
  IRULE local_elim THEN reduce_tac THEN
  RFS[ARITH_LIN_ss; app_aw8alloc_def; app_aw8sub_def; app_aw8length_def; app_aw8update_def;
      app_aalloc_def; app_asub_def; app_alength_def; app_aupdate_def;
      app_copyaw8aw8_def; app_copystraw8_def; app_copyaw8str_def;
      app_xoraw8str_def] THEN
  xsimpl THEN
  RFS[ARITH_LIN_ss; ml_INT_def; ml_NUM_def; ml_WORD_def; w2w_def; UNIT_TYPE_def;
      STRING_TYPE_def] THEN
  (* HOL4: TRY (simp_tac (arith_ss ++ intSimps.INT_ARITH_ss) []), as above *)
  TRY INT_ARITH_TAC THEN
  TRY (
    MATCH_ASSUM_RENAME_TAC "STRING_TYPE s sv" THEN
    QCASES_ON "s" THEN RFS[ARITH_LIN_ss; STRING_TYPE_def] THEN
    RFS[ARITH_LIN_ss; substring_def; SEG_TAKE_DROP]);;

(* HOL4's w8array_sub_spec (doc/names.tsv: Word8ArrayProof has the name) *)
let UnsafeProof_w8array_sub_spec = prove
 (`!a av n nv.
     ml_NUM n nv /\ n < LENGTH a ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) Unsafe_w8sub_v [av; nv]
       (cf_W8ARRAY av a) (POSTv v. set_sep_cond (ml_WORD (EL n a:byte) v) STAR cf_W8ARRAY av a)`,
  ARR1AUX_unsafe_prove_w8array_spec (ml_prog_fetch "Unsafe_w8sub_v_def"));;
let _ = cf_save_spec "UnsafeProof" "w8array_sub_spec" UnsafeProof_w8array_sub_spec;;

(* HOL4's w8array_update_spec (doc/names.tsv: Word8ArrayProof has the name) *)
let UnsafeProof_w8array_update_spec = prove
 (`!a av n nv w wv.
     ml_NUM n nv /\ n < LENGTH a /\ ml_WORD (w:byte) wv ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) Unsafe_w8update_v
       [av; nv; wv]
       (cf_W8ARRAY av a)
       (POSTv v. set_sep_cond (UNIT_TYPE one v) STAR cf_W8ARRAY av (LUPDATE w n a))`,
  ARR1AUX_unsafe_prove_w8array_spec (ml_prog_fetch "Unsafe_w8update_v_def"));;
let _ = cf_save_spec "UnsafeProof" "w8array_update_spec" UnsafeProof_w8array_update_spec;;

(* HOL4's vacuous binders n, nv and xor_res get the type variables A, B, C; *)
(* HOL4's Cases (on the leading variable s) is GEN_TAC THEN QCASES_ON "s"   *)
let w8xor_str_spec = prove
 (`!s sv (n:A) (nv:B) (xor_res:C) a.
     STRING_TYPE s sv /\ LENGTH (explode s) <= LENGTH a ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) Unsafe_w8xor_str_v
       [av; sv]
       (cf_W8ARRAY av a)
       (POSTv v. set_sep_cond (UNIT_TYPE one v) STAR
         cf_W8ARRAY av (THE (xor_bytes (MAP (word o ORD) (explode s)) a)))`,
  GEN_TAC THEN QCASES_ON "s" THEN SIMP[ARITH_LIN_ss] THEN
  ARR1AUX_unsafe_prove_w8array_spec (ml_prog_fetch "Unsafe_w8xor_str_v_def"));;
let _ = cf_save_spec "UnsafeProof" "w8xor_str_spec" w8xor_str_spec;;
