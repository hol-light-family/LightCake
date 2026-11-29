(* ========================================================================= *)
(* RuntimeProof: port of HOL4 basis/RuntimeProofScript.sml (CakeML v3479).  *)
(* Proof about the exit function in the Runtime module.                     *)
(*                                                                           *)
(* Every definition and theorem of the script; the two                     *)
(* specifications with the CF tools (cfTacticsLib, xcf_lib, cfLetAutoLib)  *)
(* step by step as in HOL4; the kit steps that differ have a comment at     *)
(* their place.  The statements are HOL4's.                                 *)
(*                                                                           *)
(*                                                                           *)
(* Notation (as in cfHeapsBase.ml and runtimeFFI.ml): HOL4's star on heap   *)
(* predicates is STAR, its ampersand and cond are set_sep_cond, emp is      *)
(* set_sep_emp; IO and IOx are cf_IO and cf_IOx; HOL4's () is one.          *)
(* - HOL4's option_monadsyntax.temp_add_option_monadsyntax () has no        *)
(*   counterpart (no monad syntax is used here).                             *)
(* - The [hprop_inj] registration of xlet_auto is export_frame_thms after   *)
(*   the theorem.                                                            *)
(* - Names (doc/names.tsv): Runtime_exit_spec and Runtime_abort_spec          *)
(*   are RuntimeProof_Runtime_exit_spec and RuntimeProof_Runtime_abort_spec.  *)
(* - RUNTIME_HPROP_INJ: HOL4's vacuous binders cl1, cl2 get the type        *)
(*   variables A and B; its proof (HOL4 unfolds STAR and SPLIT) here         *)
(*   rewrites the condition T away with SEP_CLAUSES.                         *)
(* ========================================================================= *)

needs "misc/misc.ml";;
needs "characteristic/cfLetAuto.ml";;
needs "translator/ml_translator.ml";;
needs "basis/pure/mlstring.ml";;
needs "basis/runtimeFFI.ml";;
needs "basis/RuntimeProg.ml";;
needs "translator/ml_translatorLib.ml";;
needs "translator/ml_progLib.ml";;
needs "basis/basisFunctionsLib.ml";;
needs "characteristic/cfMain.ml";;
needs "characteristic/cfTacticsLib.ml";;
needs "characteristic/xcf_lib.ml";;
needs "characteristic/cfLetAutoLib.ml";;

type_invention_error := true;;

(* HOL4: val _ = translation_extends "RuntimeProg" (the CF tactics of the  *)
(* specifications read the program state of RuntimeProg)                    *)
translation_extends "RuntimeProg";;

(* heap predicate for the (trivial) runtime state *)

let RUNTIME_def = cake_def
  `RUNTIME = cf_IOx runtime_ffi_part one`;;

let RUNTIME_FFI_part_hprop = prove
 (`FFI_part_hprop RUNTIME`,
  RW[RUNTIME_def; cf_IO_def; FFI_part_hprop_def; cf_IOx_def; runtime_ffi_part_def;
     SEP_CLAUSES; SEP_EXISTS_THM; cond_STAR] THEN
  FS[set_sep_one_def]);;

(* HOL4: val st = get_ml_prog_state () (for the CF tactics of the specs);   *)
(* here get_ml_prog_state () at each use (as in MarshallingProg_part2.ml)   *)

(* HOL4 lines 32-76, step by step.  HOL4's EVAL_TAC (the kit has none) is    *)
(* INT_ARITH_TAC and REWRITE_TAC [ONE; REPLICATE] after app_aw8alloc_def     *)
(* (0 <= &1 and REPLICATE 1 x), and eval_tac for the two conjuncts after the *)
(* witnesses; reverse conj_tac >- t is CONJ_TAC THENL [ALL_TAC; t].          *)
let RuntimeProof_Runtime_exit_spec = prove
 (`ml_INT i iv ==>
   cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
     Runtime_exit_v [iv]
     RUNTIME
     (POSTf n. \c b. RUNTIME STAR
                     set_sep_cond (n = implode "exit" /\ c = [] /\ b = [iword i]))`,
  QPAT_ABBREV_TAC "Q = (POSTf) _" THEN
  SIMP[RUNTIME_def; runtime_ffi_part_def; cf_IOx_def; cf_IO_def] THEN
  xpull THEN QPAT_ABBREV_TAC "H = set_sep_one _" THEN
  xcf "Runtime.exit" (get_ml_prog_state ()) THEN
  xlet "POSTv wv. set_sep_cond (ml_WORD ((iword i):byte) wv) STAR H" THENL
   [SIMP[ARITH_ss; cf_wordFromInt_W8_def; app_wordFromInt_W8_def] THEN
    IRULE local_elim THEN reduce_tac THEN RFS[ARITH_ss; ml_INT_def] THEN xsimpl;
    ALL_TAC] THEN
  xlet "POSTv loc. H STAR cf_W8ARRAY loc [iword i]" THENL
   [SIMP[ARITH_ss; cf_aw8alloc_def] THEN IRULE local_elim THEN reduce_tac THEN
    RFS[ARITH_ss; ml_WORD_def] THEN SIMP[ARITH_ss; app_aw8alloc_def] THEN xsimpl THEN
    CONJ_TAC THENL [INT_ARITH_TAC; REWRITE_TAC[ONE; REPLICATE]];
    ALL_TAC] THEN
  SIMP[ARITH_ss; cf_ffi_def; cf_local_def] THEN RW[ARITH_ss] THEN
  QEXISTS_TAC "H STAR cf_W8ARRAY loc [iword i]" THEN
  QEXISTS_TAC "set_sep_emp" THEN SIMP[ARITH_ss; app_ffi_def] THEN
  SIMP[ARITH_ss; GSYM PULL_EXISTS] THEN
  CONJ_TAC THENL
   [RFS[ARITH_ss; STAR_def; set_sep_emp_def; SPLIT_emp2] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  QEXISTS_TAC "POSTf n. (\\c b. RUNTIME STAR
                 set_sep_cond (n = implode \"exit\" /\\ c = [] /\\ b = [iword i]) STAR
                 (SEP_EXISTS loc. cf_W8ARRAY loc [iword i]))" THEN
  CONJ_TAC THENL [ALL_TAC; UNABBREV_ALL_TAC THEN xsimpl] THEN
  RFS[ARITH_ss; RUNTIME_def; runtime_ffi_part_def; cf_IOx_def; cf_IO_def] THEN
  xsimpl THEN
  MATCH_GOALSUB_ABBREV_TAC "cf_FFI_part s u ns" THEN
  MAP_EVERY QEXISTS_TAC ["loc"; "[]"; "[iword i]"; "set_sep_emp"; "s"; "u"; "ns"; "events"] THEN
  CONJ_TAC THENL [eval_tac; ALL_TAC] THEN
  CONJ_TAC THENL [eval_tac; ALL_TAC] THEN
  UNABBREV_ALL_TAC THEN
  RFS[ARITH_ss; mk_ffi_next_def; runtimeFFI_encode_def; runtimeFFI_decode_def; ffi_exit_def] THEN
  xsimpl THEN
  MAP_EVERY QEXISTS_TAC ["events"; "loc"] THEN
  xsimpl);;
let _ = cf_save_spec "RuntimeProof" "Runtime_exit_spec" RuntimeProof_Runtime_exit_spec;;

(* HOL4 lines 78-90; HOL4 writes the closure as ^(fetch_v "Runtime.abort"  *)
(* st), which is Runtime_abort_v; its EVAL_TAC (iword (&1) = word 1) is    *)
(* WORD_REDUCE_CONV                                                          *)
let RuntimeProof_Runtime_abort_spec = prove
 (`UNIT_TYPE u uv ==>
   cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
     Runtime_abort_v [uv]
     RUNTIME
     (POSTf n. \c b. RUNTIME STAR
                     set_sep_cond (n = implode "exit" /\ c = [] /\ b = [word 1]))`,
  REPEAT STRIP_TAC THEN
  xcf "Runtime.abort" (get_ml_prog_state ()) THEN
  RFS[ARITH_ss; UNIT_TYPE_def] THEN
  xmatch THEN
  xapp THEN
  xsimpl THEN CONV_TAC WORD_REDUCE_CONV);;
let _ = cf_save_spec "RuntimeProof" "Runtime_abort_spec" RuntimeProof_Runtime_abort_spec;;

let RUNTIME_HPROP_INJ = prove
 (`!(cl1:A) (cl2:B). HPROP_INJ RUNTIME RUNTIME T`,
  REWRITE_TAC[HPROP_INJ_def; SEP_CLAUSES]);;
(* HOL4 [hprop_inj] *)
let _ = export_frame_thms [RUNTIME_HPROP_INJ];;
