(* ========================================================================= *)
(* cfTactics: port of HOL4 characteristic/cfTacticsScript.sml (CakeML        *)
(* v3479).  Lemmas that aid the tactics for reasoning about CF-based goals   *)
(* in HOL.                                                                   *)
(*                                                                           *)
(* Notation as in characteristic/cfHeapsBase.ml (STAR for HOL4's star,       *)
(* set_sep_cond for its ampersand and cond, ==>> for SEP_IMP); HOL4's local  *)
(* and GC are cf_local and cf_GC, the translator's INT, NUM, CHAR, WORD and  *)
(* BOOL are ml_INT, ml_NUM, ml_CHAR, ml_WORD and ml_BOOL, HOL4's K is        *)
(* combin_K, () is one, the mlstring literal of True is implode "True".      *)
(* The proofs follow HOL4's steps with the CF tool tactics: hchanges         *)
(* (characteristic/cfHeapsLib.ml), hinst and hsimpl (cfHeapsBaseLib.ml),     *)
(* cf_instantiate (HOL4's instantiate) and progress (cfTacticsBaseLib.ml).   *)
(* HOL4's w2w is word_zx: its w2w_def step is WORD_ZX_TRIVIAL; the shift by  *)
(* 0 is simplified by the kit's default simpset (WORD_SHL_ZERO), as by       *)
(* HOL4's srw_ss (SHIFT_ZERO).                                               *)
(* BOOL_T and BOOL_F are HOL4's EVAL theorems, proved by rewriting.          *)
(* ========================================================================= *)

needs "hol4/set_sep.ml";;
needs "translator/ml_translator.ml";;
needs "characteristic/cfHeapsBase.ml";;
needs "characteristic/cfHeaps.ml";;
needs "characteristic/cfStore.ml";;
needs "characteristic/cfNormalise.ml";;
needs "characteristic/cfApp.ml";;
needs "characteristic/cf.ml";;
needs "hol4/ConseqConv.ml";;
needs "characteristic/cfHeapsBaseLib.ml";;
needs "characteristic/cfTacticsBaseLib.ml";;
needs "characteristic/cfHeapsLib.ml";;

type_invention_error := true;;

(* HOL4 keeps an older xret_lemma (without R) in a comment (not ported). *)

let xret_lemma = prove
 (`!H Q (R:(res->hprop)->bool).
     H ==>> Q v STAR cf_GC /\ R Q ==>
     cf_local (\H' Q'. H' ==>> Q' v /\ R Q') H Q`,
  REPEAT STRIP_TAC THEN IRULE (ISPEC `cf_GC` local_gc_pre_on) THEN
  FS[local_is_local] THEN FIRST_ASSUM hchanges THEN hinst THEN
  IRULE local_elim THEN FS[] THEN hsimpl);;

let xret_lemma1 =
  GENL [`H:hprop`; `Q:res->hprop`]
    (CAKE_SIMP_RULE[]
      (ISPECL [`H:hprop`; `Q:res->hprop`; `combin_K T:(res->hprop)->bool`] xret_lemma));;

(* todo: does it even happen? *)
let xret_lemma_unify = prove
 (`!v H. cf_local (\H' Q'. H' ==>> Q' v) H (\x. set_sep_cond (x = v) STAR H)`,
  REPEAT STRIP_TAC THEN IRULE local_elim THEN FS[] THEN hsimpl);;

(* HOL4 keeps an older xret_no_gc_lemma (without R) in a comment (not ported). *)

let xret_no_gc_lemma = prove
 (`!v H Q (R:(res->hprop)->bool).
     H ==>> Q v /\ R Q ==>
     cf_local (\H' Q'. H' ==>> Q' v /\ R Q') H Q`,
  FS[local_elim]);;

(* ------------------------------------------------------------------------- *)
(* Automatic rewrites                                                        *)
(* ------------------------------------------------------------------------- *)

let INT_Litv = prove
 (`ml_INT i (Litv (IntLit k)) <=> (i = k)`,
  FS[ml_INT_def] THEN EQ_TAC THEN FS[]);;
let _ = cake_add_simps [INT_Litv];;

let NUM_Litv = prove
 (`ml_NUM n (Litv (IntLit k)) <=> (k = &n)`,
  FS[ml_NUM_def] THEN EQ_TAC THEN FS[]);;
let _ = cake_add_simps [NUM_Litv];;

let CHAR_Litv = prove
 (`ml_CHAR c (Litv (Char c')) <=> (c = c')`,
  FS[ml_CHAR_def] THEN EQ_TAC THEN FS[]);;
let _ = cake_add_simps [CHAR_Litv];;

let STRING_Litv = prove
 (`STRING_TYPE s (Litv (StrLit s')) <=> (s = s')`,
  CASES_ON `s:mlstring` THEN FS[STRING_TYPE_def] THEN EQ_TAC THEN FS[]);;
let _ = cake_add_simps [STRING_Litv];;

let WORD8_Litv = prove
 (`ml_WORD w (Litv (Word8 w')) <=> (w = w')`,
  FS[ml_WORD_def; WORD_ZX_TRIVIAL] THEN EQ_TAC THEN FS[]);;
let _ = cake_add_simps [WORD8_Litv];;

let WORD64_Litv = prove
 (`ml_WORD w (Litv (Word64 w')) <=> (w = w')`,
  FS[ml_WORD_def; WORD_ZX_TRIVIAL] THEN EQ_TAC THEN FS[]);;
let _ = cake_add_simps [WORD64_Litv];;

let UNIT_Conv = prove
 (`UNIT_TYPE one (Conv NONE []) <=> T`,
  FS[UNIT_TYPE_def]);;
let _ = cake_add_simps [UNIT_Conv];;

let BOOL_T_Conv = prove
 (`ml_BOOL T (Conv (SOME (TypeStamp (implode "True") bool_type_num)) []) <=> T`,
  FS[ml_BOOL_def; semanticPrimitives_Boolv_def]);;
let _ = cake_add_simps [BOOL_T_Conv];;

let BOOL_F_Conv = prove
 (`ml_BOOL F (Conv (SOME (TypeStamp (implode "False") bool_type_num)) []) <=> T`,
  FS[ml_BOOL_def; semanticPrimitives_Boolv_def]);;
let _ = cake_add_simps [BOOL_F_Conv];;

let BOOL_Boolv = prove
 (`ml_BOOL b (Boolv bv) <=> (b = bv)`,
  FS[ml_BOOL_def; semanticPrimitives_Boolv_def] THEN
  EVERY_CASE_TAC THEN FS[]);;
let _ = cake_add_simps [BOOL_Boolv];;

(* ------------------------------------------------------------------------- *)
(* Used for cleaning up after unfolding [build_cases] (in cf_match)          *)
(* ------------------------------------------------------------------------- *)

let exists_v_of_pat_norest_length = prove
 (`!envC pat (insts:v list) v.
     (?insts wildcards. v_of_pat_norest envC pat insts wildcards = SOME v) <=>
     (?insts wildcards. LENGTH insts = LENGTH (pat_bindings pat) /\
                        LENGTH wildcards = pat_wildcards pat /\
                        v_of_pat_norest envC pat insts wildcards = SOME v)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN FS[] THEN REPEAT STRIP_TAC THEN cf_instantiate THEN
  progress v_of_pat_norest_insts_length THEN
  progress v_of_pat_norest_wildcards_count THEN FS[]);;

let forall_v_of_pat_norest_length = prove
 (`!envC pat (insts:v list) v P.
     (!insts wildcards. v_of_pat_norest envC pat insts wildcards = SOME v ==> P insts) <=>
     (!insts wildcards. LENGTH insts = LENGTH (pat_bindings pat) ==>
                        LENGTH wildcards = pat_wildcards pat ==>
                        v_of_pat_norest envC pat insts wildcards = SOME v ==>
                        P insts)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN FS[] THEN REPEAT STRIP_TAC THEN
  progress v_of_pat_norest_insts_length THEN
  progress v_of_pat_norest_wildcards_count THEN
  FIRST_ASSUM progress);;

(* HOL4: EVAL of BOOL T (Conv (SOME (TypeStamp True 0)) []) and of its False twin *)

let BOOL_T = prove
 (`ml_BOOL T (Conv (SOME (TypeStamp (implode "True") 0)) []) <=> T`,
  REWRITE_TAC[ml_BOOL_def; semanticPrimitives_Boolv_def; bool_type_num_def]);;

let BOOL_F = prove
 (`ml_BOOL F (Conv (SOME (TypeStamp (implode "False") 0)) []) <=> T`,
  REWRITE_TAC[ml_BOOL_def; semanticPrimitives_Boolv_def; bool_type_num_def]);;
