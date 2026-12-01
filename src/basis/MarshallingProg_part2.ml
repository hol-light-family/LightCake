(* ========================================================================= *)
(* MarshallingProg_part2: the specification part of HOL4                     *)
(* basis/MarshallingProgScript.sml (CakeML v3479), decision D2: the          *)
(* attribute [xlet_auto_match] of its four unicity theorems (proved in       *)
(* basis/MarshallingProg.ml, the code part; registered here, one call each) *)
(* and the CF specifications n2w2_spec and w22n_spec, in HOL4's order, with *)
(* HOL4's statements and steps (the CF tactics of                            *)
(* characteristic/cfTacticsLib.ml and cfLetAutoLib.ml).                      *)
(*                                                                           *)
(* HOL4's ^(fetch_v "Marshalling.n2w2" (get_ml_prog_state())) is the closure *)
(* constant Marshalling_n2w2_v.  HOL4's ntac is HOL Light's REPLICATE_TAC,   *)
(* its >- THENL [t; ALL_TAC], its fs RFS[ARITH_LIN_ss; ..]                 *)
(* (HOL4's fs takes the newest assumption first, as the kit's RFS, and has  *)
(* ARITH_ss, which normalises linear arithmetic: the kit's ARITH_LIN_ss),   *)
(* its Cases_on `b` QCASES_ON "b", integerTheory.INT_ADD is INT_ADD          *)
(* (hol4/words4.ml). The file uses HOL4's case names (cake_hol4_case_names   *)
(* () after the needs lines: h and t for a list, as in HOL4). Notation: STAR *)
(* for HOL4's star, set_sep_cond for its ampersand, cf_W8ARRAY, ml_NUM,      *)
(* ml_INT, () one, HOL4's power of numbers EXP.                              *)
(* Each specification is registered for xapp and xlet_auto (cf_save_spec,  *)
(* HOL4's theory and name).                                                  *)
(* HOL4's ancestors DoubleProg, Marshalling and Word8ArrayProof are loaded   *)
(* (the Word8Array specifications are what xlet_auto uses here).             *)
(* ========================================================================= *)

needs "misc/misc.ml";;
needs "basis/Marshalling.ml";;
needs "basis/MarshallingProg.ml";;
needs "translator/ml_translator.ml";;
needs "characteristic/cfTacticsLib.ml";;
needs "characteristic/cfLetAutoLib.ml";;
needs "basis/Word8Prog_part2.ml";;
needs "basis/Word8ArrayProof.ml";;

type_invention_error := true;;
cake_hol4_case_names ();;

(* the program state of MarshallingProg, which the CF tactics read (HOL4:   *)
(* the theory's own state, after its close_module)                           *)
translation_extends "MarshallingProg";;

(* HOL4: Theorem n2w2_UNICITY_R[xlet_auto_match], WORD_n2w2_UNICITY_L[...],  *)
(* n2w8_UNICITY_R[...] (HOL4 comment: needed?), WORD_n2w8_UNICITY_L[...]     *)
let _ = export_match_thms [n2w2_UNICITY_R];;
let _ = export_match_thms [WORD_n2w2_UNICITY_L];;
let _ = export_match_thms [n2w8_UNICITY_R];;
let _ = export_match_thms [WORD_n2w8_UNICITY_L];;

let n2w2_spec = prove
 (`!n off b nv offv bl.
     ml_NUM n nv /\ ml_NUM off offv /\ off + 2 <= LENGTH (b:byte list) ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       Marshalling_n2w2_v [nv; bl; offv]
       (cf_W8ARRAY bl b)
       (POSTv u. set_sep_cond (UNIT_TYPE one u) STAR
                 cf_W8ARRAY bl (insert_atI (n2w2 n) off b))`,
  REPEAT STRIP_TAC THEN
  xcf "Marshalling.n2w2" (get_ml_prog_state()) THEN
  REPLICATE_TAC 6 (xlet_auto THENL [xsimpl; ALL_TAC]) THEN
  xcon THEN xsimpl THEN
  RFS[ARITH_LIN_ss; n2w2_def] THEN
  QCASES_ON "b" THENL [RFS[ARITH_LIN_ss]; ALL_TAC] THEN
  QCASES_ON "t" THEN
  RFS[ARITH_LIN_ss; insert_atI_CONS; insert_atI_def; LUPDATE_commutes]);;
let _ = cf_save_spec "MarshallingProg" "n2w2_spec" n2w2_spec;;

let w22n_spec = prove
 (`!off b offv bl.
     ml_NUM off offv /\ off + 2 <= LENGTH (b:byte list) ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       Marshalling_w22n_v [bl; offv]
       (cf_W8ARRAY bl b)
       (POSTv nv. set_sep_cond (ml_NUM (w22n [EL off b; EL (off + 1) b]) nv) STAR
                  cf_W8ARRAY bl b)`,
  REPEAT STRIP_TAC THEN
  xcf "Marshalling.w22n" (get_ml_prog_state()) THEN
  REPLICATE_TAC 6 (xlet_auto THENL [xsimpl; ALL_TAC]) THEN
  xapp THEN xsimpl THEN RFS[ARITH_LIN_ss; w22n_def; ml_NUM_def; ml_INT_def; INT_ADD]);;
let _ = cf_save_spec "MarshallingProg" "w22n_spec" w22n_spec;;
