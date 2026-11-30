(* ========================================================================= *)
(* ArrayProof: port of HOL4 basis/ArrayProofScript.sml (CakeML v3479).      *)
(* Proofs about the Array module (basis/ArrayProg.ml): the specifications   *)
(* of array, arrayEmpty, sub, length, update, fromList, tabulate, copy,     *)
(* app, appi, modify, modifyi, foldr, lookup, updateResize, exists and all, *)
(* with their auxiliary functions, in HOL4's order (the foldli, foldl and   *)
(* foldri specifications are commented out in HOL4 and not ported).         *)
(*                                                                           *)
(* HOL4's tactic scripts step by step with the CF tools (xcf_lib.ml,         *)
(* cfTacticsLib.ml, cfLetAutoLib.ml) and the kit's HOL4 tactics: HOL4's fs   *)
(* (bossLib: srw_ss with ARITH_ss, the newest assumption first) is RFS with *)
(* the ARITH_LIN_ss marker, rfs FS, simp SIMP, rw RW, gvs GVS, gs GS, >- is  *)
(* THENL [t; ALL_TAC], reverse REVERSE_TAC, ntac REPLICATE_TAC, Induct_on a  *)
(* variable HOL4_INDUCT_ON, Induct_on a term QINDUCT_ON_TERM,                *)
(* completeInduct_on COMPLETE_INDUCT_ON, instantiate cf_instantiate, irule   *)
(* IRULE, irule_at IRULE_AT, metis_tac ASM_METIS_TAC (HOL4's metis_tac uses *)
(* the assumptions), intLib.ARITH_TAC COOPER_TAC, and simp_tac (arith_ss ++ *)
(* intSimps.INT_ARITH_ss) [] INT_ARITH_TAC (the kit has no INT_ARITH_ss).    *)
(* HOL4's EVAL_TAC and EVAL (the kit has none) are evaluations with the     *)
(* definitions involved, at each place.  The local helpers have the prefix  *)
(* ARR1AUX_: ARR1AUX_prove_array_spec and ARR1AUX_eval_nsLookup_tac are     *)
(* HOL4's prove_array_spec and eval_nsLookup_tac.                            *)
(*                                                                           *)
(* Notation: HOL4's app is cfApp_app, emp set_sep_emp, ARRAY cf_ARRAY, cell *)
(* cf_cell, its star STAR, its ampersand and cond set_sep_cond, NUM ml_NUM, *)
(* INT ml_INT, BOOL ml_BOOL, () one, ++ APPEND, LIST_REL and EVERY2 ALL2,    *)
(* EVERY ALL, EXISTS EX, GENLIST f n list_of_seq f n, FOLDR f e l           *)
(* ITLIST f l e, Num num_of_int, 0i (&0:int), Exn cf_Exn, Mem cf_Mem,       *)
(* r.refs and r.ffi state_refs r and state_ffi r, v1 with v := t             *)
(* sem_env_v_fupd (combin_K t) v1; ^(fetch_v "Array.f" array_st) is the     *)
(* closure constant Array_f_v, Array_f_v_def is ml_prog_fetch              *)
(* "Array_f_v_def" (OCaml cannot bind it); the type 'ffi ffi_proj is        *)
(* written out as (FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list).*)
(* HOL4's variables max, div and val (constants of HOL Light) are max',     *)
(* div' and val'; HOL4's vacuous binder A' (modify, modifyi) gets the type  *)
(* variable B.  Names (doc/names.tsv): HOL4's local num_eq_thm and          *)
(* less_than_length_thm are ArrayProof_num_eq_thm and                       *)
(* ArrayProof_less_than_length_thm.  HOL4's vals eq_v_thm and eq_num_v_thm  *)
(* are ARR1AUX_eq_v_thm and ARR1AUX_eq_num_v_thm.  Each                     *)
(* specification is registered for xapp and xlet_auto (cf_save_spec, HOL4's *)
(* theory and name; the local array_update_any_spec with                    *)
(* cf_save_local_spec).  POSTv_eq is cfDiv's (cfDiv_part2_p1.ml).            *)
(*                                                                           *)
(* Local steps that differ from HOL4's, each with a comment at its place:   *)
(* - documented differences of the kit (doc/CONVENTIONS.md, Proofs):        *)
(*   no NORMEQ_ss (array_fromList_spec), LIST_EQ_ss opt-in (tabulate,       *)
(*   copy_aux, the markers), no INT_ARITH_ss, no cases theorem for int      *)
(*   (ARR1AUX_INT_NUM_CASES, HOL4's INT_NUM_CASES, in array_update_any_spec),*)
(*   the arithmetic normal form (array_updateResize_spec);                  *)
(* - kit and CF tool differences from HOL4, worked around:                  *)
(*   QBY when the new fact closes the goal                                  *)
(*   (ARR1AUX_QBY, HOL4's by), RW leaving an assumption ~T                  *)
(*   (ARR1AUX_NOT_T_TAC), the CF compset without list_type_num_def          *)
(*   (array_fromList_spec) and with EL unfolded for a variable index        *)
(*   (array_exists_aux_spec, array_all_aux_spec);                           *)
(* - METIS: the needed conjunct of EqualityType_NUM_BOOL (num_eq_thm), the  *)
(*   eta-redex removed first (array_modifyi_spec).                          *)
(* ========================================================================= *)

needs "misc/misc.ml";;
needs "translator/ml_translator.ml";;
needs "basis/mlbasicsProg.ml";;
needs "basis/mlbasicsProg_part2.ml";;
needs "basis/ArrayProg.ml";;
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
needs "characteristic/cfDiv_part2_p1.ml";;

type_invention_error := true;;

cake_hol4_case_names ();;

(* HOL4: val _ = translation_extends "ArrayProg" *)
translation_extends "ArrayProg";;

(* HOL4: val array_st = get_ml_prog_state () *)

(* HOL4's `t` by tac where the new fact closes the goal (HOL4's            *)
(* STRIP_ASSUME_TAC with CHECK_ASSUME): the kit's QBY uses THENL with two   *)
(* goals and fails there ("seqapply: Length mismatch"); this is              *)
(* HOL4's by, THEN1 on the subgoal                                           *)
let ARR1AUX_QBY (s:string) (tac:tactic) : tactic =
  cfTacticsLib_THEN1 (QSUBGOAL s) (tac THEN NO_TAC);;

(* A goal F with an assumption ~T, which HOL4's rw closes (its strip       *)
(* simplifies the assumption to F); the kit's RW leaves it                  *)
let ARR1AUX_NOT_T_TAC : tactic =
  FIRST_ASSUM (fun th -> if concl th = mk_neg `T` then CONTR_TAC (REWRITE_RULE [] th)
                         else failwith "ARR1AUX_NOT_T_TAC");;

(* HOL4 prove_array_spec op_name *)
let ARR1AUX_prove_array_spec (op_name:string) : tactic =
  REPEAT STRIP_TAC THEN
  xcf op_name (get_ml_prog_state ()) THEN TRY xpull THEN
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


let array_alloc_spec = prove
 (`!n nv v.
     ml_NUM n nv ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       Array_array_v [nv; v]
       set_sep_emp (POSTv av. cf_ARRAY av (REPLICATE n v))`,
  ARR1AUX_prove_array_spec "Array.array");;
let _ = cf_save_spec "ArrayProof" "array_alloc_spec" array_alloc_spec;;

let array_alloc_empty_spec = prove
 (`!v.
     UNIT_TYPE one v ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       Array_arrayEmpty_v [v]
       set_sep_emp (POSTv av. cf_ARRAY av [])`,
  ARR1AUX_prove_array_spec "Array.arrayEmpty");;
let _ = cf_save_spec "ArrayProof" "array_alloc_empty_spec" array_alloc_empty_spec;;

let array_sub_spec = prove
 (`!a av n nv.
     ml_NUM n nv /\ n < LENGTH a ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       Array_sub_v [av; nv]
       (cf_ARRAY av a) (POSTv v. set_sep_cond (v = EL n a) STAR cf_ARRAY av a)`,
  ARR1AUX_prove_array_spec "Array.sub");;
let _ = cf_save_spec "ArrayProof" "array_sub_spec" array_sub_spec;;

let array_length_spec = prove
 (`!a av.
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       Array_length_v [av]
       (cf_ARRAY av a)
       (POSTv v. set_sep_cond (ml_NUM (LENGTH a) v) STAR cf_ARRAY av a)`,
  ARR1AUX_prove_array_spec "Array.length");;
let _ = cf_save_spec "ArrayProof" "array_length_spec" array_length_spec;;

let array_update_spec = prove
 (`!a av n nv v.
     ml_NUM n nv /\ n < LENGTH a ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       Array_update_v
       [av; nv; v]
       (cf_ARRAY av a)
       (POSTv uv. set_sep_cond (UNIT_TYPE one uv) STAR cf_ARRAY av (LUPDATE v n a))`,
  ARR1AUX_prove_array_spec "Array.update");;
let _ = cf_save_spec "ArrayProof" "array_update_spec" array_update_spec;;

let array_fromList_spec = prove
 (`!l lv a (A:A->v->bool).
    LIST_TYPE A l lv /\ v_to_list lv = SOME a ==>
    cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
      Array_fromList_v [lv]
      set_sep_emp (POSTv av. cf_ARRAY av a)`,
  REPEAT STRIP_TAC THEN
  xcf "Array.fromList" (get_ml_prog_state ()) THEN
  xfun_spec "f"
    "!ls lsv i iv a l_pre rest ar.
      ml_NUM i iv /\\ LENGTH l_pre = i /\\
      LIST_TYPE A ls lsv /\\ v_to_list lsv = SOME a /\\ LENGTH ls = LENGTH rest
    ==>
    cfApp_app p f [ar; lsv; iv]
    (cf_ARRAY ar (APPEND l_pre rest))
    (POSTv ret. set_sep_cond (ret = ar) STAR cf_ARRAY ar (APPEND l_pre a))" THENL
   [HOL4_INDUCT_TAC THENL
     [RW[ARITH_LIN_ss; LIST_TYPE_def] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      xmatch THEN xret THEN
      RFS[ARITH_LIN_ss; LENGTH_NIL_SYM] THEN
      RFS[ARITH_LIN_ss; v_to_list_def] THEN
      (* HOL4's NORMEQ_ss turns [] = a into a = [] (not in the kit's simpset: *)
      (* doc/CONVENTIONS.md, Proofs)                                           *)
      QPAT_X_ASSUM "[] = _" (SUBST_ALL_TAC o SYM) THEN
      xsimpl;
      ALL_TAC] THEN
    RW[ARITH_LIN_ss; LIST_TYPE_def] THEN
    (* HOL4's fs [v_to_list_def] leaves 1 = list_type_num, and its xmatch     *)
    (* evaluates list_type_num (HOL4's cs is the_compset with every           *)
    (* definition; the port's CF compset has no list_type_num_def): the      *)
    (* definition is given here, so that no assumption 1 = list_type_num      *)
    (* rewrites the type stamps of the goal before xmatch                    *)
    RFS[ARITH_LIN_ss; v_to_list_def; list_type_num_def] THEN
    QPAT_X_ASSUM "_ = SOME _" MP_TAC THEN CASE_TAC THEN RW[ARITH_LIN_ss] THEN
    LAST_X_ASSUM MATCH_MP_TAC THEN
    xmatch THEN
    QCASES_ON "rest" THEN RFS[ARITH_LIN_ss] THEN
    MATCH_ASSUM_RENAME_TAC "A h hv" THEN
    xlet "POSTv u. cf_ARRAY ar (APPEND l_pre (CONS hv t))" THENL
     [xapp THEN
      cf_instantiate THEN
      xsimpl;
      ALL_TAC] THEN
    xlet "POSTv iv. cf_ARRAY ar (APPEND l_pre (CONS hv t)) STAR
                    set_sep_cond (ml_NUM (LENGTH l_pre + 1) iv)" THENL
     [xapp THEN
      xsimpl THEN
      QEXISTS_TAC "&(LENGTH l_pre)" THEN
      RFS[ARITH_LIN_ss; ml_NUM_def; mlbasicsProg_plus_def; INT_ADD];
      ALL_TAC] THEN
    ONCE_REWRITE_TAC[CONS_APPEND] THEN
    REWRITE_TAC[APPEND_ASSOC] THEN
    xapp THEN xsimpl THEN GVS[ARITH_LIN_ss];
    ALL_TAC] THEN
  (QCASES_ON "l" THEN
   RFS[ARITH_LIN_ss; LIST_TYPE_def] THEN
   FS[ARITH_LIN_ss] THEN
   xmatch) THENL
   [RFS[ARITH_LIN_ss; v_to_list_def] THEN
    RW[ARITH_LIN_ss] THEN
    xlet "POSTv uv. set_sep_cond (UNIT_TYPE one uv)" THENL
     [xret THEN
      xsimpl;
      ALL_TAC] THEN
    xapp THEN
    SIMP[ARITH_LIN_ss];
    ALL_TAC] THEN
  RW[ARITH_LIN_ss] THEN
  xlet "POSTv lv. set_sep_cond (ml_NUM (LENGTH t + 1) lv)" THENL
   [xapp THEN
    xsimpl THEN
    QEXISTS_TAC "CONS h t" THEN
    QEXISTS_TAC "A" THEN
    SIMP[ARITH_LIN_ss; LIST_TYPE_def; ADD1];
    ALL_TAC] THEN
  xlet "POSTv av. cf_ARRAY av (REPLICATE (LENGTH t + 1) v2_1)" THENL
   [xapp THEN
    SIMP[ARITH_LIN_ss];
    ALL_TAC] THEN
  RFS[ARITH_LIN_ss; v_to_list_def] THEN
  EVERY_CASE_TAC THEN
  RFS[ARITH_LIN_ss] THEN
  RW[ARITH_LIN_ss] THEN
  FIRST_X_ASSUM (QSPECL_THEN ["t"; "v2_2"; "Litv (IntLit (&1))"; "x"; "[v2_1]";
                              "REPLICATE (LENGTH t) v2_1"] MP_TAC) THEN
  SIMP[ARITH_LIN_ss; LENGTH_REPLICATE] THEN
  QPAT_X_ASSUM "_ = list_type_num" (ASSUME_TAC o SYM) THEN RFS[ARITH_LIN_ss; GSYM ADD1] THEN
  DISCH_THEN xapp_spec THEN
  xsimpl THEN
  RW[ARITH_LIN_ss; REPLICATE; GSYM ADD1]);;
let _ = cf_save_spec "ArrayProof" "array_fromList_spec" array_fromList_spec;;

(* HOL4: val eq_v_thm = fetch "mlbasicsProg" "eq_v_thm"; val eq_num_v_thm *)
(* (TextIOProof_p2.ml binds the same theorems under HOL4's names)          *)
let ARR1AUX_eq_v_thm = tr_fetch_thy "mlbasicsProg" "eq_v_thm";;
let ARR1AUX_eq_num_v_thm = MATCH_MP (DISCH_ALL ARR1AUX_eq_v_thm) (CONJUNCT1 EqualityType_NUM_BOOL);;

(* HOL4: Theorem num_eq_thm[local], by metis_tac[EqualityType_NUM_BOOL,     *)
(* EqualityType_def]; the kit's METIS runs away with the ten conjuncts of    *)
(* EqualityType_NUM_BOOL (21 GB, stopped after 4 min): the first conjunct,   *)
(* the one used, in 2 s                                                       *)
let ArrayProof_num_eq_thm = prove
 (`!n nv x xv. ml_NUM n nv /\ ml_NUM x xv ==> (n = x <=> nv = xv)`,
  METIS_TAC[CONJUNCT1 EqualityType_NUM_BOOL; EqualityType_def]);;

let array_tabulate_spec = prove
 (`!n nv f fv (A:A->v->bool).
    ml_NUM n nv /\ (ml_NUM --> A) f fv ==>
    cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
      Array_tabulate_v [nv; fv]
      set_sep_emp
      (POSTv av. SEP_EXISTS vs. cf_ARRAY av vs STAR
                 set_sep_cond (ALL2 A (list_of_seq f n) vs))`,
  REPEAT STRIP_TAC THEN
  xcf "Array.tabulate" (get_ml_prog_state ()) THEN
  xfun_spec "u"
    "!x xv l_pre rest av.
      ml_NUM x xv /\\ LENGTH l_pre = x /\\ LENGTH l_pre + LENGTH rest = n ==>
        cfApp_app p u [av; xv]
      (cf_ARRAY av (APPEND l_pre rest))
      (POSTv ret. SEP_EXISTS vs. set_sep_cond (ret = av) STAR cf_ARRAY av (APPEND l_pre vs) STAR
         set_sep_cond (ALL2 A (list_of_seq (\\i. f (x + i)) (n - x)) vs))" THENL
   [QINDUCT_ON_TERM "n - x" THENL
     [RW[ARITH_LIN_ss] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      xlet "POSTv bv. set_sep_cond (ml_BOOL (xv = nv) bv) STAR cf_ARRAY av l_pre" THENL
       [xapp_spec ARR1AUX_eq_num_v_thm THEN RW[ARITH_LIN_ss; ml_BOOL_def] THEN xsimpl THEN
        QBY "LENGTH rest = 0" DECIDE_TAC THEN
        QBY "xv = nv" (RFS[ARITH_LIN_ss; ml_NUM_def; ml_INT_def]) THEN
        cf_instantiate THEN RFS[ARITH_LIN_ss];
        ALL_TAC] THEN
      xif THENL
       [xret THEN xsimpl THEN QBY "LENGTH rest = 0" DECIDE_TAC THEN RFS[ARITH_LIN_ss];
        ALL_TAC] THEN
      GVS[ARITH_LIN_ss; ml_NUM_def; ml_INT_def] THEN QCASES_ON "rest" THEN GVS[ARITH_LIN_ss];
      ALL_TAC] THEN
    RW[ARITH_LIN_ss] THEN FIRST_ASSUM MATCH_MP_TAC THEN
    xlet "POSTv bv. set_sep_cond (ml_BOOL (xv = nv) bv) STAR cf_ARRAY av (APPEND l_pre rest)" THENL
     [xapp_spec ARR1AUX_eq_num_v_thm THEN xsimpl THEN cf_instantiate THEN
      RFS[ARITH_LIN_ss; ml_BOOL_def; ml_NUM_def; ml_INT_def];
      ALL_TAC] THEN
    xif THENL
     [xret THEN xsimpl THEN QBY "LENGTH rest = 0" (RFS[ARITH_LIN_ss; ml_NUM_def; ml_INT_def]) THEN
      RFS[ARITH_LIN_ss; GENLIST; LENGTH_NIL];
      ALL_TAC] THEN
    xlet "POSTv val'. cf_ARRAY av (APPEND l_pre rest) STAR set_sep_cond (A (f (LENGTH l_pre)) val')" THENL
     [xapp THEN xsimpl THEN cf_instantiate;
      ALL_TAC] THEN
    xlet "POSTv u. cf_ARRAY av (LUPDATE val' (LENGTH l_pre) (APPEND l_pre rest))" THENL
     [xapp THEN xsimpl THEN cf_instantiate THEN
      QBY "~(LENGTH l_pre + LENGTH rest = LENGTH l_pre)" (METIS_TAC[ArrayProof_num_eq_thm]) THEN
      RFS[ARITH_LIN_ss];
      ALL_TAC] THEN
    (xlet_auto THEN
     RFS[ARITH_LIN_ss; mlbasicsProg_plus_def]) THENL
     [xsimpl;
      ALL_TAC] THEN
    xapp THEN xsimpl THEN QCASES_ON "rest" THENL
     [(* HOL4: `xv = nv` by fs [..], which here closes the goal (the kit's   *)
      (* QBY then fails: ARR1AUX_QBY, below the kit's tactics)                *)
      ARR1AUX_QBY "xv = nv" (RFS[ARITH_LIN_ss; ml_NUM_def; ml_INT_def]);
      ALL_TAC] THEN
    QEXISTS_TAC "t" THEN QEXISTS_TAC "APPEND l_pre [val']" THEN
    (* HOL4's srw_ss has LIST_EQ_ss (opt-in in the kit: doc/CONVENTIONS.md,   *)
    (* Proofs)                                                                *)
    RFS[ARITH_LIN_ss; LIST_EQ_ss; LENGTH; ADD1; GSYM CONS_APPEND; lupdate_append2] THEN
    RW[ARITH_LIN_ss; GENLIST_CONS; GSYM ADD1; o_DEF] THEN
    RFS[ARITH_LIN_ss; ADD1; ml_NUM_def; GSYM INT_ADD];
    ALL_TAC] THEN
  (QCASES_ON "n" THEN
   RFS[ARITH_LIN_ss; ml_NUM_def; ml_INT_def] THEN
   FS[ARITH_LIN_ss]) THENL
   [xlet "POSTv bv. set_sep_cond (ml_BOOL T bv)" THENL
     [xapp_spec ARR1AUX_eq_num_v_thm THEN
      xsimpl;
      ALL_TAC] THEN
    xif THEN
    QEXISTS_TAC "T" THEN
    SIMP[ARITH_LIN_ss] THEN
    xlet "POSTv uv. set_sep_cond (UNIT_TYPE one uv)" THENL
     [xret THEN
      xsimpl;
      ALL_TAC] THEN
    xapp THEN
    xsimpl;
    ALL_TAC] THEN
  xlet "POSTv bv. set_sep_cond (ml_BOOL F bv)" THENL
   [xapp_spec ARR1AUX_eq_num_v_thm THEN
    xsimpl;
    ALL_TAC] THEN
  xif THEN
  QEXISTS_TAC "F" THEN
  SIMP[ARITH_LIN_ss] THEN
  xlet "POSTv xv. set_sep_cond (A (f 0) xv)" THENL
   [xapp THEN
    SIMP[ARITH_LIN_ss];
    ALL_TAC] THEN
  xlet "POSTv av. cf_ARRAY av (REPLICATE (SUC n') xv)" THENL
   [xapp THEN
    SIMP[ARITH_LIN_ss; ml_NUM_def] THEN
    xsimpl;
    ALL_TAC] THEN
  FIRST_X_ASSUM (QSPECL_THEN ["[xv]"; "REPLICATE n' xv"; "av"] MP_TAC) THEN
  SIMP[ARITH_LIN_ss; LENGTH_REPLICATE] THEN
  DISCH_THEN xapp_spec THEN
  xsimpl THEN
  RW[ARITH_LIN_ss; REPLICATE; GENLIST_CONS] THEN
  SIMP[ARITH_LIN_ss; o_DEF; ADD1]);;
let _ = cf_save_spec "ArrayProof" "array_tabulate_spec" array_tabulate_spec;;

(* HOL4: Theorem less_than_length_thm[local] *)
let ArrayProof_less_than_length_thm = prove
 (`!(xs:A list) n.
     n < LENGTH xs ==> (?ys z zs. xs = APPEND ys (CONS z zs) /\ LENGTH ys = n)`,
  RW[ARITH_LIN_ss] THEN
  QEXISTS_TAC "TAKE n xs" THEN
  RW[ARITH_LIN_ss] THEN
  QEXISTS_TAC "HD (DROP n xs)" THEN
  QEXISTS_TAC "TL (DROP n xs)" THEN
  QCASES_ON "DROP n xs" THEN RFS[ARITH_LIN_ss] THEN
  (* HOL4's metis_tac uses the assumptions: ASM_METIS_TAC *)
  ASM_METIS_TAC[TAKE_DROP; APPEND_ASSOC; CONS_APPEND]);;

(* HOL4: Theorem lupdate_breakdown_thm[local] *)
let lupdate_breakdown_thm = prove
 (`!(l:A list) val' n. n < LENGTH l
     ==> LUPDATE val' n l = APPEND (APPEND (TAKE n l) [val']) (DROP (n + 1) l)`,
  RW[ARITH_LIN_ss] THEN DRULE ArrayProof_less_than_length_thm THEN
  RW[ARITH_LIN_ss] THEN SIMP_TAC_SS std_ss [TAKE_LENGTH_APPEND; GSYM APPEND_ASSOC; GSYM CONS_APPEND] THEN
  SIMP_TAC_SS std_ss [DROP_APPEND2] THEN
  SIMP_TAC_SS std_ss [GSYM CONS_APPEND] THEN
  (* HOL4's EVAL_TAC (the kit has none): DROP_DEF and numeral arithmetic *)
  REWRITE_TAC[DROP_DEF] THEN CONV_TAC NUM_REDUCE_CONV THEN RW[ARITH_LIN_ss; lupdate_append2]);;

let array_copy_aux_spec = prove
 (`!src n srcv dstv di div' nv max' maxv bfr mid afr.
     ml_NUM di div' /\ ml_NUM n nv /\ ml_NUM max' maxv /\
     di = LENGTH bfr /\ LENGTH mid = max' - n /\ n <= max' /\
     max' <= LENGTH src
     ==> cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
           Array_copy_aux_v [srcv; dstv; div'; maxv; nv]
           (cf_ARRAY srcv src STAR cf_ARRAY dstv (APPEND (APPEND bfr mid) afr))
           (POSTv uv. cf_ARRAY srcv src STAR
                      cf_ARRAY dstv (APPEND (APPEND bfr (TAKE (max' - n) (DROP n src))) afr))`,
  (GEN_TAC THEN GEN_TAC THEN QINDUCT_ON_TERM "max' - n" THEN
   REPEAT STRIP_TAC THEN xcf_with_def (ml_prog_fetch "Array_copy_aux_v_def")) THENL
   [xlet_auto THEN (xsimpl THEN xif) THEN
    cf_instantiate THEN xcon THEN xsimpl THEN
    (* HOL4's metis_tac uses the assumptions: ASM_METIS_TAC *)
    ASM_METIS_TAC[TAKE_0; LENGTH_NIL];
    ALL_TAC] THEN
  xlet_auto THENL [xsimpl; ALL_TAC] THEN
  xif THEN cf_instantiate THEN
  REPLICATE_TAC 4 (xlet_auto THENL [xsimpl; ALL_TAC]) THEN
  xapp THEN xsimpl THEN
  QCASES_ON "mid" THEN RFS[ARITH_LIN_ss] THEN
  QEXISTS_TAC "1 + n" THEN QEXISTS_TAC "t" THEN
  QEXISTS_TAC "max'" THEN QEXISTS_TAC "APPEND bfr [EL n src]" THEN RFS[ARITH_LIN_ss] THEN
  QEXISTS_TAC "afr" THEN RW[ARITH_LIN_ss] THENL
   [QBY "LENGTH bfr <= LENGTH bfr" (RFS[ARITH_LIN_ss]) THEN
    IMP_RES_TAC LUPDATE_APPEND2 THEN
    FIRST_X_ASSUM (QSPECL_THEN ["EL n src"; "APPEND (APPEND [h] t) afr"] ASSUME_TAC) THEN
    (* HOL4's srw_ss has LIST_EQ_ss (opt-in in the kit) *)
    RFS[ARITH_LIN_ss; LIST_EQ_ss; LUPDATE_def];
    ALL_TAC] THEN
  QCASES_ON "DROP n src" THENL [RFS[ARITH_LIN_ss; DROP_NIL]; ALL_TAC] THEN
  QBY "EL (0 + n) src = EL 0 (DROP n src)" (RFS[ARITH_LIN_ss; EL_DROP]) THEN RFS[ARITH_LIN_ss] THEN
  QBY "DROP 1 (DROP n src) = t'" (RFS[ARITH_LIN_ss; GSYM DROP_DROP_T]) THEN
  (* HOL4's srw_ss has LIST_EQ_ss (opt-in in the kit) *)
  RFS[ARITH_LIN_ss; LIST_EQ_ss; DROP_DROP_T]);;
let _ = cf_save_spec "ArrayProof" "array_copy_aux_spec" array_copy_aux_spec;;

let array_copy_spec = prove
 (`!src srcv bfr mid afr dstv di div'.
     ml_NUM di div' /\ LENGTH src = LENGTH mid /\ di = LENGTH bfr
     ==> cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
           Array_copy_v [srcv; dstv; div']
           (cf_ARRAY srcv src STAR cf_ARRAY dstv (APPEND (APPEND bfr mid) afr))
           (POSTv uv. cf_ARRAY srcv src STAR cf_ARRAY dstv (APPEND (APPEND bfr src) afr))`,
  REPEAT STRIP_TAC THEN
  xcf "Array.copy" (get_ml_prog_state ()) THEN
  xlet_auto THENL [xsimpl; ALL_TAC] THEN xapp THEN xsimpl THEN cf_instantiate THEN
  RFS[ARITH_LIN_ss] THEN cf_instantiate THEN
  (* HOL4's metis_tac uses the assumptions: ASM_METIS_TAC *)
  ASM_METIS_TAC[TAKE_LENGTH_ID]);;
let _ = cf_save_spec "ArrayProof" "array_copy_spec" array_copy_spec;;

let array_app_aux_spec = prove
 (`!l idx len_v idx_v a_v f_v eff.
     ml_NUM (LENGTH l) len_v /\
     ml_NUM idx idx_v /\
     idx <= LENGTH l /\
     (!n.
       n < LENGTH l ==>
       cfApp_app p f_v [EL n l] (eff l n)
         (POSTv v. set_sep_cond (UNIT_TYPE one v) STAR (eff l (n+1))))
     ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       Array_app_aux_v [f_v; a_v; len_v; idx_v]
       (eff l idx STAR cf_ARRAY a_v l)
       (POSTv v. set_sep_cond (UNIT_TYPE one v) STAR (eff l (LENGTH l)) STAR cf_ARRAY a_v l)`,
  REPLICATE_TAC 2 GEN_TAC THEN
  COMPLETE_INDUCT_ON "LENGTH l - idx" THEN
  REPEAT STRIP_TAC THEN
  xcf_with_def (ml_prog_fetch "Array_app_aux_v_def") THEN
  RW[ARITH_LIN_ss] THEN
  xlet "POSTv env_v. eff l idx STAR cf_ARRAY a_v l STAR set_sep_cond (ml_BOOL (idx = LENGTH l) env_v)" THENL
   [xapp_spec ARR1AUX_eq_num_v_thm THEN
    xsimpl THEN
    RFS[ARITH_LIN_ss; ml_NUM_def; ml_BOOL_def; ml_INT_def];
    ALL_TAC] THEN
  xif THENL
   [xret THEN
    xsimpl;
    ALL_TAC] THEN
  xlet "POSTv x_v. eff l idx STAR cf_ARRAY a_v l STAR set_sep_cond (EL idx l = x_v)" THENL
   [xapp THEN
    xsimpl THEN
    QEXISTS_TAC "idx" THEN
    RW[ARITH_LIN_ss];
    ALL_TAC] THEN
  xlet "POSTv u_v. eff l (idx + 1) STAR cf_ARRAY a_v l" THENL
   [FIRST_X_ASSUM (QSPEC_THEN "idx" MP_TAC) THEN
    SIMP[ARITH_LIN_ss] THEN
    DISCH_THEN xapp_spec THEN
    xsimpl;
    ALL_TAC] THEN
  xlet "POSTv next_idx_v. eff l (idx + 1) STAR cf_ARRAY a_v l STAR
                          set_sep_cond (ml_NUM (idx + 1) next_idx_v)" THENL
   [xapp THEN
    xsimpl THEN
    RFS[ARITH_LIN_ss; ml_NUM_def; ml_INT_def] THEN
    (* HOL4's intLib.ARITH_TAC *)
    COOPER_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM xapp_spec THEN
  SIMP[ARITH_LIN_ss]);;
let _ = cf_save_spec "ArrayProof" "array_app_aux_spec" array_app_aux_spec;;

(* eff is the effect of executing the function on the first n elements    *)
(* of l (HOL4)                                                               *)
let array_app_spec = prove
 (`!l a_v f_v eff.
     (!n.
       n < LENGTH l ==>
       cfApp_app p f_v [EL n l] (eff l n)
         (POSTv v. set_sep_cond (UNIT_TYPE one v) STAR (eff l (n+1))))
     ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       Array_app_v [f_v; a_v] (eff l 0 STAR cf_ARRAY a_v l)
       (POSTv v. set_sep_cond (UNIT_TYPE one v) STAR (eff l (LENGTH l)) STAR cf_ARRAY a_v l)`,
  RW[ARITH_LIN_ss] THEN
  xcf "Array.app" (get_ml_prog_state ()) THEN
  xlet "POSTv len_v. eff l 0 STAR cf_ARRAY a_v l STAR set_sep_cond (ml_NUM (LENGTH l) len_v)" THENL
   [xapp THEN
    xsimpl;
    ALL_TAC] THEN
  xapp THEN
  RW[ARITH_LIN_ss; ml_NUM_def]);;
let _ = cf_save_spec "ArrayProof" "array_app_spec" array_app_spec;;

let array_appi_aux_spec = prove
 (`!l idx len_v idx_v a_v f_v eff.
     ml_NUM (LENGTH l) len_v /\
     ml_NUM idx idx_v /\
     idx <= LENGTH l /\
     (!n n_v.
        n < LENGTH l /\
        ml_NUM n n_v ==>
        cfApp_app p f_v [n_v; EL n l] (eff l n)
          (POSTv v. set_sep_cond (UNIT_TYPE one v) STAR (eff l (n+1))))
     ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       Array_appi_aux_v [f_v; a_v; len_v; idx_v]
       (eff l idx STAR cf_ARRAY a_v l)
       (POSTv v. set_sep_cond (UNIT_TYPE one v) STAR (eff l (LENGTH l)) STAR cf_ARRAY a_v l)`,
  REPLICATE_TAC 2 GEN_TAC THEN
  COMPLETE_INDUCT_ON "LENGTH l - idx" THEN
  REPEAT STRIP_TAC THEN
  xcf_with_def (ml_prog_fetch "Array_appi_aux_v_def") THEN
  RW[ARITH_LIN_ss] THEN
  xlet "POSTv env_v. eff l idx STAR cf_ARRAY a_v l STAR set_sep_cond (ml_BOOL (idx = LENGTH l) env_v)" THENL
   [xapp_spec ARR1AUX_eq_num_v_thm THEN
    xsimpl THEN
    RFS[ARITH_LIN_ss; ml_NUM_def; ml_BOOL_def; ml_INT_def];
    ALL_TAC] THEN
  xif THENL
   [xret THEN
    xsimpl;
    ALL_TAC] THEN
  xlet "POSTv x_v. eff l idx STAR cf_ARRAY a_v l STAR set_sep_cond (EL idx l = x_v)" THENL
   [xapp THEN
    xsimpl THEN
    QEXISTS_TAC "idx" THEN
    RW[ARITH_LIN_ss];
    ALL_TAC] THEN
  xlet "POSTv u_v. eff l (idx + 1) STAR cf_ARRAY a_v l" THENL
   [FIRST_X_ASSUM (QSPEC_THEN "idx" MP_TAC) THEN
    SIMP[ARITH_LIN_ss] THEN
    DISCH_THEN xapp_spec THEN
    xsimpl;
    ALL_TAC] THEN
  xlet "POSTv next_idx_v. eff l (idx + 1) STAR cf_ARRAY a_v l STAR
                          set_sep_cond (ml_NUM (idx + 1) next_idx_v)" THENL
   [xapp THEN
    xsimpl THEN
    RFS[ARITH_LIN_ss; ml_NUM_def; ml_INT_def] THEN
    (* HOL4's intLib.ARITH_TAC *)
    COOPER_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM xapp_spec THEN
  SIMP[ARITH_LIN_ss]);;
let _ = cf_save_spec "ArrayProof" "array_appi_aux_spec" array_appi_aux_spec;;

(* eff is the effect of executing the function on the first n elements    *)
(* of l (HOL4)                                                               *)
let array_appi_spec = prove
 (`!l a_v f_v eff.
     (!n n_v.
       n < LENGTH l /\
       ml_NUM n n_v ==>
       cfApp_app p f_v [n_v; EL n l] (eff l n)
         (POSTv v. set_sep_cond (UNIT_TYPE one v) STAR (eff l (n+1))))
     ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       Array_appi_v [f_v; a_v]
       (eff l 0 STAR cf_ARRAY a_v l)
       (POSTv v. set_sep_cond (UNIT_TYPE one v) STAR (eff l (LENGTH l)) STAR cf_ARRAY a_v l)`,
  RW[ARITH_LIN_ss] THEN
  xcf "Array.appi" (get_ml_prog_state ()) THEN
  xlet "POSTv len_v. eff l 0 STAR cf_ARRAY a_v l STAR set_sep_cond (ml_NUM (LENGTH l) len_v)" THENL
   [xapp THEN
    xsimpl;
    ALL_TAC] THEN
  xapp THEN
  RW[ARITH_LIN_ss; ml_NUM_def]);;
let _ = cf_save_spec "ArrayProof" "array_appi_spec" array_appi_spec;;

(* HOL4: Theorem list_rel_take_thm[local] *)
let list_rel_take_thm = prove
 (`!(A:A->B->bool) xs ys n.
     ALL2 A xs ys ==> ALL2 A (TAKE n xs) (TAKE n ys)`,
  HOL4_INDUCT_ON "xs" THEN HOL4_INDUCT_ON "ys" THEN RW[ARITH_LIN_ss; LIST_REL_def; TAKE_def] THEN
  (* the kit's RW leaves goals F with an assumption ~T, which HOL4's rw      *)
  (* closes: ARR1AUX_NOT_T_TAC                                              *)
  TRY ARR1AUX_NOT_T_TAC);;

(* HOL4: Theorem drop_pre_length_thm[local] *)
let drop_pre_length_thm = prove
 (`!(l:A list). ~(l = []) ==> (DROP (LENGTH l - 1) l) = [(EL (LENGTH l - 1) l)]`,
  RW[ARITH_LIN_ss] THEN HOL4_INDUCT_ON "l" THEN RW[ARITH_LIN_ss; DROP; LENGTH; DROP_EL_CONS; DROP_LENGTH_NIL]);;

let array_modify_aux_spec = prove
 (`!a n f fv vs av max' maxv nv (A:A->v->bool).
     ml_NUM max' maxv /\ LENGTH a = max' /\ ml_NUM n nv /\ (A --> A) f fv /\ n <= max' /\
     ALL2 A a vs
     ==> cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
           Array_modify_aux_v [fv; av; maxv; nv]
           (cf_ARRAY av vs)
           (POSTv uv. SEP_EXISTS vs1 vs2. cf_ARRAY av (APPEND vs1 vs2) STAR
                      set_sep_cond (ALL2 A (TAKE n a) vs1) STAR
                      set_sep_cond (ALL2 A (MAP f (DROP n a)) vs2))`,
  GEN_TAC THEN GEN_TAC THEN QINDUCT_ON_TERM "LENGTH a - n" THEN REPEAT STRIP_TAC THENL
   [xcf_with_def (ml_prog_fetch "Array_modify_aux_v_def") THEN
    RW[ARITH_LIN_ss] THEN
    xlet "POSTv bool. set_sep_cond (ml_BOOL (nv = maxv) bool) STAR cf_ARRAY av vs" THENL
     [xapp_spec ARR1AUX_eq_num_v_thm THEN xsimpl THEN cf_instantiate THEN
      RFS[ARITH_LIN_ss; ml_NUM_def; ml_INT_def; ml_BOOL_def];
      ALL_TAC] THEN
    xif THENL
     [xcon THEN xsimpl THEN RFS[ARITH_LIN_ss; ml_NUM_def; ml_INT_def; ml_BOOL_def] THEN
      RW[ARITH_LIN_ss; DROP_LENGTH_NIL];
      ALL_TAC] THEN
    QBY "LENGTH a = n" DECIDE_TAC THEN RFS[ARITH_LIN_ss; ml_NUM_def; ml_INT_def] THEN FS[ARITH_LIN_ss];
    ALL_TAC] THEN
  xcf_with_def (ml_prog_fetch "Array_modify_aux_v_def") THEN
  xlet "POSTv bool. set_sep_cond (ml_BOOL (nv = maxv) bool) STAR cf_ARRAY av vs" THENL
   [xapp_spec ARR1AUX_eq_num_v_thm THEN xsimpl THEN cf_instantiate THEN
    RFS[ARITH_LIN_ss; ml_NUM_def; ml_INT_def; ml_BOOL_def];
    ALL_TAC] THEN
  xif THENL
   [xcon THEN xsimpl THEN QEXISTS_TAC "vs" THEN RFS[ARITH_LIN_ss; ml_NUM_def; ml_INT_def; ml_BOOL_def] THEN
    RW[ARITH_LIN_ss; DROP_LENGTH_NIL];
    ALL_TAC] THEN
  xlet "POSTv vsub. set_sep_cond (vsub = EL n vs) STAR cf_ARRAY av vs" THENL
   [xapp THEN RFS[ARITH_LIN_ss; ml_NUM_def; ml_INT_def] THEN IMP_RES_TAC LIST_REL_LENGTH THEN
    RFS[ARITH_LIN_ss];
    ALL_TAC] THEN
  xlet "POSTv res. set_sep_cond (A (f (EL n a)) res) STAR cf_ARRAY av vs" THENL
   [xapp THEN xsimpl THEN cf_instantiate THEN QEXISTS_TAC "EL n a" THEN
    RFS[ARITH_LIN_ss; LIST_REL_EL_EQN];
    ALL_TAC] THEN
  xlet "POSTv u. cf_ARRAY av (LUPDATE res n vs)" THENL
   [xapp THEN xsimpl THEN cf_instantiate THEN IMP_RES_TAC LIST_REL_LENGTH THEN
    RFS[ARITH_LIN_ss; ml_NUM_def; ml_INT_def] THEN FS[ARITH_LIN_ss];
    ALL_TAC] THEN
  xlet "POSTv n1. set_sep_cond (ml_NUM (n + 1) n1) STAR cf_ARRAY av (LUPDATE res n vs)" THENL
   [xapp THEN xsimpl THEN QEXISTS_TAC "&n" THEN RFS[ARITH_LIN_ss; ml_NUM_def; ml_INT_def; INT_ADD];
    ALL_TAC] THEN
  FIRST_X_ASSUM (QSPECL_THEN ["LUPDATE (f (EL n a)) n a"; "n + 1"] MP_TAC) THEN RW[ARITH_LIN_ss] THEN
  xapp THEN xsimpl THEN cf_instantiate THEN RFS[ARITH_LIN_ss; ml_NUM_def; ml_INT_def] THEN
  RW[ARITH_LIN_ss; EVERY2_LUPDATE_same] THEN
  QEXISTS_TAC "TAKE n x" THEN
  SIMP[ARITH_LIN_ss; RIGHT_EXISTS_AND_THM] THEN
  CONJ_TAC THENL
   [QBY "TAKE n (TAKE (n + 1) (LUPDATE (f (EL n a)) n a)) = TAKE n a"
      (RFS[ARITH_LIN_ss; lupdate_breakdown_thm; TAKE_APPEND1; TAKE_TAKE]) THEN
    (* HOL4's metis_tac uses the assumptions: ASM_METIS_TAC *)
    ASM_METIS_TAC[list_rel_take_thm];
    ALL_TAC] THEN
  FIRST_X_ASSUM (QSPEC_THEN "ARB" (K ALL_TAC)) THEN
  QEXISTS_TAC "APPEND [EL n x] x'" THEN
  REVERSE_TAC CONJ_TAC THENL
   [IMP_RES_TAC LIST_REL_LENGTH THEN
    FS[ARITH_LIN_ss; LENGTH_LUPDATE; LENGTH_TAKE] THEN
    RFS[ARITH_LIN_ss; LIST_EQ_REWRITE] THEN
    X_GEN_TAC `z:num` THEN
    QCASES_ON "z < n" THEN SIMP[ARITH_LIN_ss; EL_APPEND1; EL_APPEND2; EL_TAKE] THEN
    RW[ARITH_LIN_ss] THEN QBY "z = n" DECIDE_TAC THEN SIMP[ARITH_LIN_ss];
    ALL_TAC] THEN
  FS[ARITH_LIN_ss; LIST_REL_EL_EQN; EL_MAP; EL_DROP; EL_LUPDATE; EL_TAKE] THEN
  (* HOL4's Cases (on the leading variable): GEN_TAC THEN QCASES_ON *)
  (GEN_TAC THEN QCASES_ON "n'" THEN RFS[ARITH_LIN_ss]) THENL
   [REPEAT (FIRST_X_ASSUM (QSPEC_THEN "n" MP_TAC) THEN SIMP[ARITH_LIN_ss]);
    ALL_TAC] THEN
  MATCH_GOALSUB_RENAME_TAC "A _ (EL z l2)" THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM (QSPEC_THEN "z" MP_TAC) THEN
  SIMP[ARITH_LIN_ss] THEN
  RFS[ARITH_LIN_ss; ADD1] THEN
  QPAT_X_ASSUM "_ = LENGTH x" (SUBST_ALL_TAC o SYM) THEN
  RFS[ARITH_LIN_ss]);;
let _ = cf_save_spec "ArrayProof" "array_modify_aux_spec" array_modify_aux_spec;;

let array_modify_spec = prove
 (`!f fv a vs av (A:A->v->bool) (A':B).
     (A --> A) f fv /\ ALL2 A a vs
     ==> cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
           Array_modify_v [fv; av]
           (cf_ARRAY av vs)
           (POSTv uv. SEP_EXISTS vs1. cf_ARRAY av vs1 STAR
                      set_sep_cond (ALL2 A (MAP f a) vs1))`,
  REPEAT STRIP_TAC THEN
  xcf "Array.modify" (get_ml_prog_state ()) THEN
  xlet "POSTv len. set_sep_cond (ml_NUM (LENGTH a) len) STAR cf_ARRAY av vs" THENL
   [xapp THEN xsimpl THEN IMP_RES_TAC LIST_REL_LENGTH THEN RFS[ARITH_LIN_ss; ml_INT_def; ml_NUM_def];
    ALL_TAC] THEN
  xapp THEN xsimpl THEN cf_instantiate);;
let _ = cf_save_spec "ArrayProof" "array_modify_spec" array_modify_spec;;

let array_modifyi_aux_spec = prove
 (`!a n f fv vs av max' maxv nv (A:A->v->bool).
     ml_NUM max' maxv /\ max' = LENGTH a /\ ml_NUM n nv /\ (ml_NUM --> A --> A) f fv /\
     n <= max' /\ ALL2 A a vs
     ==> cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
           Array_modifyi_aux_v [fv; av; maxv; nv]
           (cf_ARRAY av vs)
           (POSTv uv. SEP_EXISTS vs1 vs2. cf_ARRAY av (APPEND vs1 vs2) STAR
                      set_sep_cond (ALL2 A (TAKE n a) vs1) STAR
                      set_sep_cond (ALL2 A (MAPi (\i. f (n + i)) (DROP n a)) vs2))`,
  GEN_TAC THEN GEN_TAC THEN QINDUCT_ON_TERM "LENGTH a - n" THEN REPEAT STRIP_TAC THENL
   [xcf_with_def (ml_prog_fetch "Array_modifyi_aux_v_def") THEN
    xlet "POSTv bool. set_sep_cond (ml_BOOL (nv = maxv) bool) STAR cf_ARRAY av vs" THENL
     [xapp_spec ARR1AUX_eq_num_v_thm THEN xsimpl THEN cf_instantiate THEN
      RFS[ARITH_LIN_ss; ml_INT_def; ml_NUM_def; ml_BOOL_def];
      ALL_TAC] THEN
    xif THENL
     [xcon THEN xsimpl THEN RFS[ARITH_LIN_ss; ml_NUM_def; ml_INT_def] THEN
      RW[ARITH_LIN_ss; DROP_LENGTH_NIL];
      ALL_TAC] THEN
    QBY "LENGTH a = n" DECIDE_TAC THEN RFS[ARITH_LIN_ss; ml_NUM_def; ml_INT_def] THEN FS[ARITH_LIN_ss];
    ALL_TAC] THEN
  xcf_with_def (ml_prog_fetch "Array_modifyi_aux_v_def") THEN
  xlet "POSTv bool. set_sep_cond (ml_BOOL (nv = maxv) bool) STAR cf_ARRAY av vs" THENL
   [xapp_spec ARR1AUX_eq_num_v_thm THEN xsimpl THEN cf_instantiate THEN
    RFS[ARITH_LIN_ss; ml_INT_def; ml_NUM_def; ml_BOOL_def];
    ALL_TAC] THEN
  xif THENL
   [xcon THEN xsimpl THEN QEXISTS_TAC "vs" THEN RFS[ARITH_LIN_ss; ml_NUM_def; ml_INT_def] THEN
    RW[ARITH_LIN_ss; DROP_LENGTH_NIL];
    ALL_TAC] THEN
  xlet "POSTv val'. set_sep_cond (val' = EL n vs) STAR cf_ARRAY av vs" THENL
   [xapp THEN RFS[ARITH_LIN_ss; ml_NUM_def; ml_INT_def] THEN IMP_RES_TAC LIST_REL_LENGTH THEN
    RFS[ARITH_LIN_ss];
    ALL_TAC] THEN
  xlet "POSTv res. set_sep_cond (A (f n (EL n a)) res) STAR cf_ARRAY av vs" THENL
   [xapp THEN xsimpl THEN cf_instantiate THEN QEXISTS_TAC "EL n a" THEN
    RFS[ARITH_LIN_ss; LIST_REL_EL_EQN];
    ALL_TAC] THEN
  xlet "POSTv u. cf_ARRAY av (LUPDATE res n vs)" THENL
   [xapp THEN xsimpl THEN IMP_RES_TAC LIST_REL_LENGTH THEN
    RFS[ARITH_LIN_ss; ml_NUM_def; ml_INT_def] THEN FS[ARITH_LIN_ss];
    ALL_TAC] THEN
  xlet "POSTv n1. set_sep_cond (ml_NUM (n + 1) n1) STAR cf_ARRAY av (LUPDATE res n vs)" THENL
   [xapp THEN xsimpl THEN QEXISTS_TAC "&n" THEN RFS[ARITH_LIN_ss; ml_NUM_def; INT_ADD];
    ALL_TAC] THEN
  FIRST_X_ASSUM (QSPECL_THEN ["LUPDATE (f n (EL n a)) n a"; "n + 1"] MP_TAC) THEN RW[ARITH_LIN_ss] THEN
  xapp THEN xsimpl THEN cf_instantiate THEN RFS[ARITH_LIN_ss; ml_NUM_def; ml_INT_def] THEN
  RW[ARITH_LIN_ss; EVERY2_LUPDATE_same] THEN
  QEXISTS_TAC "TAKE n x" THEN
  SIMP[ARITH_LIN_ss; RIGHT_EXISTS_AND_THM] THEN
  CONJ_TAC THENL
   [QBY "TAKE n (TAKE (n + 1) (LUPDATE (f n (EL n a)) n a)) = TAKE n a"
      (RFS[ARITH_LIN_ss; lupdate_breakdown_thm; TAKE_APPEND1; TAKE_TAKE]) THEN
    (* HOL4's metis_tac uses the assumptions: ASM_METIS_TAC *)
    ASM_METIS_TAC[list_rel_take_thm];
    ALL_TAC] THEN
  FIRST_X_ASSUM (QSPEC_THEN "ARB" (K ALL_TAC)) THEN
  QEXISTS_TAC "APPEND [EL n x] x'" THEN
  REVERSE_TAC CONJ_TAC THENL
   [IMP_RES_TAC LIST_REL_LENGTH THEN
    FS[ARITH_LIN_ss; LENGTH_LUPDATE; LENGTH_TAKE] THEN
    RFS[ARITH_LIN_ss; LIST_EQ_REWRITE] THEN
    X_GEN_TAC `z:num` THEN
    QCASES_ON "z < n" THEN SIMP[ARITH_LIN_ss; EL_APPEND1; EL_APPEND2; EL_TAKE] THEN
    RW[ARITH_LIN_ss] THEN QBY "z = n" DECIDE_TAC THEN SIMP[ARITH_LIN_ss];
    ALL_TAC] THEN
  FS[ARITH_LIN_ss; LIST_REL_EL_EQN; EL_MAP; EL_DROP; EL_LUPDATE; EL_TAKE] THEN
  (* HOL4's Cases (on the leading variable): GEN_TAC THEN QCASES_ON *)
  (GEN_TAC THEN QCASES_ON "n'" THEN RFS[ARITH_LIN_ss]) THENL
   [REPEAT (FIRST_X_ASSUM (QSPEC_THEN "n" MP_TAC) THEN SIMP[ARITH_LIN_ss]);
    ALL_TAC] THEN
  MATCH_GOALSUB_RENAME_TAC "A _ (EL z l2)" THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM (QSPEC_THEN "z" MP_TAC) THEN
  SIMP[ARITH_LIN_ss] THEN RFS[ARITH_LIN_ss; ADD1] THEN
  QPAT_X_ASSUM "_ = LENGTH x" (SUBST_ALL_TAC o SYM) THEN
  RFS[ARITH_LIN_ss]);;
let _ = cf_save_spec "ArrayProof" "array_modifyi_aux_spec" array_modifyi_aux_spec;;

let array_modifyi_spec = prove
 (`!f fv a vs av (A:A->v->bool) (A':B).
     (ml_NUM --> A --> A) f fv /\ ALL2 A a vs
     ==> cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
           Array_modifyi_v [fv; av]
           (cf_ARRAY av vs)
           (POSTv uv. SEP_EXISTS vs1. cf_ARRAY av vs1 STAR
                      set_sep_cond (ALL2 A (MAPi f a) vs1))`,
  REPEAT STRIP_TAC THEN
  xcf "Array.modifyi" (get_ml_prog_state ()) THEN
  xlet "POSTv len. set_sep_cond (ml_NUM (LENGTH a) len) STAR cf_ARRAY av vs" THENL
   [xapp THEN xsimpl THEN IMP_RES_TAC LIST_REL_LENGTH THEN RFS[ARITH_LIN_ss; ml_INT_def; ml_NUM_def];
    ALL_TAC] THEN
  xapp THEN xsimpl THEN
  (* HOL4: metis_tac [BETA_THM]; the goal has the eta-redex \i. f' i, which  *)
  (* HOL Light's METIS does not unify with f: ETA_AX first, then            *)
  (* ASM_METIS_TAC (HOL4's metis_tac uses the assumptions)                  *)
  REWRITE_TAC[ETA_AX] THEN ASM_METIS_TAC[BETA_THM]);;
let _ = cf_save_spec "ArrayProof" "array_modifyi_spec" array_modifyi_spec;;

let array_foldr_aux_spec = prove
 (`!n f fv init initv a vs av nv (A:A->v->bool) (B:B->v->bool).
     (B --> A --> A) f fv /\ ALL2 B a vs /\ A init initv /\
     ml_NUM n nv /\ n <= LENGTH a
     ==> cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
           Array_foldr_aux_v [fv; initv; av; nv]
           (cf_ARRAY av vs)
           (POSTv val'. set_sep_cond (A (ITLIST f (TAKE n a) init) val') STAR cf_ARRAY av vs)`,
  GEN_TAC THEN HOL4_INDUCT_ON "n" THEN REPEAT STRIP_TAC THENL
   [xcf_with_def (ml_prog_fetch "Array_foldr_aux_v_def") THEN
    xlet "POSTv bool. SEP_EXISTS ov. set_sep_cond (ml_BOOL (nv = ov) bool) STAR cf_ARRAY av vs STAR
                      set_sep_cond (ml_NUM 0 ov)" THENL
     [xapp_spec ARR1AUX_eq_num_v_thm THEN xsimpl THEN cf_instantiate THEN RFS[ARITH_LIN_ss; ml_NUM_def; ml_INT_def];
      ALL_TAC] THEN
    xif THENL
     [xvar THEN xsimpl;
      ALL_TAC] THEN
    RFS[ARITH_LIN_ss; ml_NUM_def; ml_INT_def] THEN FS[ARITH_LIN_ss];
    ALL_TAC] THEN
  xcf_with_def (ml_prog_fetch "Array_foldr_aux_v_def") THEN
  xlet "POSTv bool. SEP_EXISTS ov. set_sep_cond (ml_BOOL (nv = ov) bool) STAR cf_ARRAY av vs STAR
                    set_sep_cond (ml_NUM 0 ov)" THENL
   [xapp_spec ARR1AUX_eq_num_v_thm THEN xsimpl THEN cf_instantiate THEN RFS[ARITH_LIN_ss; ml_NUM_def; ml_INT_def];
    ALL_TAC] THEN
  xif THENL
   [RFS[ARITH_LIN_ss; ml_NUM_def; ml_INT_def; NOT_SUC];
    ALL_TAC] THEN
  xlet "POSTv n1. set_sep_cond (ml_NUM (SUC n - 1) n1) STAR cf_ARRAY av vs" THENL
   [xapp THEN xsimpl THEN QEXISTS_TAC "&(SUC n)" THEN
    RFS[ARITH_LIN_ss; ml_NUM_def; ml_INT_def; ADD1; integer_INT_SUB];
    ALL_TAC] THEN
  xlet "POSTv n2. set_sep_cond (ml_NUM (SUC n - 1) n2) STAR cf_ARRAY av vs" THENL
   [xapp THEN xsimpl THEN QEXISTS_TAC "&(SUC n)" THEN
    RFS[ARITH_LIN_ss; ml_NUM_def; ml_INT_def; ADD1; integer_INT_SUB];
    ALL_TAC] THEN
  xlet "POSTv val'. set_sep_cond (val' = EL n vs) STAR cf_ARRAY av vs" THENL
   [xapp THEN IMP_RES_TAC LIST_REL_LENGTH THEN RFS[ARITH_LIN_ss; ml_NUM_def; ml_INT_def];
    ALL_TAC] THEN
  xlet "POSTv res. set_sep_cond (A (f (EL n a) init) res) STAR cf_ARRAY av vs" THENL
   [xapp THEN xsimpl THEN cf_instantiate THEN QEXISTS_TAC "EL n a" THEN RFS[ARITH_LIN_ss; LIST_REL_EL_EQN];
    ALL_TAC] THEN
  xapp THEN xsimpl THEN cf_instantiate THEN RFS[ARITH_LIN_ss; TAKE_EL_SNOC; ADD1; FOLDR_SNOC]);;
let _ = cf_save_spec "ArrayProof" "array_foldr_aux_spec" array_foldr_aux_spec;;

let array_foldr_spec = prove
 (`!f fv init initv a av vs (A:A->v->bool) (B:B->v->bool).
     (B --> A --> A) f fv /\ ALL2 B a vs /\ A init initv
     ==> cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
           Array_foldr_v [fv; initv; av]
           (cf_ARRAY av vs)
           (POSTv val'. set_sep_cond (A (ITLIST f a init) val') STAR cf_ARRAY av vs)`,
  REPEAT STRIP_TAC THEN
  xcf "Array.foldr" (get_ml_prog_state ()) THEN
  xlet "POSTv len. set_sep_cond (ml_NUM (LENGTH vs) len) STAR cf_ARRAY av vs" THENL
   [xapp THEN xsimpl;
    ALL_TAC] THEN
  xapp THEN xsimpl THEN cf_instantiate THEN IMP_RES_TAC LIST_REL_LENGTH THEN
  RFS[ARITH_LIN_ss] THEN
  (* HOL4's metis_tac uses the assumptions: ASM_METIS_TAC *)
  ASM_METIS_TAC[TAKE_LENGTH_ID]);;
let _ = cf_save_spec "ArrayProof" "array_foldr_spec" array_foldr_spec;;

(* HOL4: Theorem IMP_app[local]; HOL4's v1 with v := t is                    *)
(* sem_env_v_fupd (combin_K t) v1, v1.v is sem_env_v v1                      *)
let IMP_app = prove
 (`f = Closure v1 env (Fun v2 x) /\
   cfApp_app p (Closure (sem_env_v_fupd (combin_K (nsBind env x1 (sem_env_v v1))) v1) v2 x)
     (CONS x2 xs) H Q ==>
   cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) f
     (CONS x1 (CONS x2 xs)) H Q`,
  SIMP[ARITH_LIN_ss; cfApp_app_def] THEN
  RW[ARITH_LIN_ss; cfApp_app_basic_def] THEN
  RFS[ARITH_LIN_ss; do_opapp_def; POSTv_eq; PULL_EXISTS] THEN
  QBY "SPLIT3 (st2heap p st) (h_i,h_k,{})" (RFS[ARITH_LIN_ss; SPLIT_def; SPLIT3_def]) THEN
  FIRST_X_ASSUM (IRULE_AT Any) THEN
  RW[ARITH_LIN_ss; evaluate_to_heap_def; evaluate_ck_def; evaluate_def; PULL_EXISTS] THEN
  RFS[ARITH_LIN_ss; st2heap_def; SEP_EXISTS_THM; cond_STAR] THEN
  FIRST_X_ASSUM (IRULE_AT Any) THEN RFS[ARITH_LIN_ss]);;

(* HOL4: val eval_nsLookup_tac *)
let ARR1AUX_eval_nsLookup_tac : tactic =
  REWRITE_TAC[nsLookup_merge_env] THEN CONV_TAC (DEPTH_CONV nsLookup_conv);;

let array_lookup_spec = prove
 (`ml_NUM n nv ==>
   cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
     Array_lookup_v
     [arrv; defaultv; nv]
     (cf_ARRAY arrv arrlsv)
     (POSTv v.
       cf_ARRAY arrv arrlsv STAR
       set_sep_cond (v = any_el n arrlsv defaultv))`,
  (* this can unfortunately not be proved using CF since CF rules for      *)
  (* Asub don't allow reasoning about out of bounds indexing (HOL4)        *)
  RW[ARITH_LIN_ss] THEN REPEAT (IRULE_AT Any IMP_app) THEN RFS[ARITH_LIN_ss] THEN
  RFS[ARITH_LIN_ss; cfApp_app_def; cfApp_app_basic_def; POSTv_eq; PULL_EXISTS; SEP_EXISTS_THM] THEN
  RFS[ARITH_LIN_ss; ml_prog_fetch "Array_lookup_v_def"] THEN
  RW[ARITH_LIN_ss; do_opapp_def; cond_STAR] THEN
  FIRST_ASSUM (IRULE_AT Any) THEN RFS[ARITH_LIN_ss] THEN
  QBY "SPLIT3 (st2heap p st) (h_i,h_k,{})" (RFS[ARITH_LIN_ss; SPLIT_def; SPLIT3_def]) THEN
  FIRST_ASSUM (IRULE_AT Any) THEN RFS[ARITH_LIN_ss] THEN
  RW[ARITH_LIN_ss; evaluate_to_heap_def; evaluate_ck_def] THEN
  QEXISTS_TAC "100" THEN
  RFS[ARITH_LIN_ss; evaluate_def] THEN
  ARR1AUX_eval_nsLookup_tac THEN RFS[ARITH_LIN_ss; dec_clock_def] THEN
  RW[ARITH_LIN_ss; do_opapp_def; ml_prog_fetch "Array_sub_v_def"] THEN
  RFS[ARITH_LIN_ss; evaluate_def] THEN
  RW[ARITH_LIN_ss; do_app_def] THEN
  GVS[ARITH_LIN_ss; cf_ARRAY_def; SEP_EXISTS_THM; cond_STAR; ml_NUM_def; ml_INT_def] THEN
  (* HOL4's EVAL ``pat_bindings Pany``: the CF compset's eval *)
  GVS[ARITH_LIN_ss; cf_cell_def; set_sep_one_def; eval `pat_bindings Pany`] THEN
  QBY "store_lookup loc (state_refs st) = SOME (Varray arrlsv)"
   (RFS[ARITH_LIN_ss; store_lookup_def] THEN
    QBY "cf_Mem loc (Varray arrlsv) IN st2heap p st"
      (RFS[ARITH_LIN_ss; SPLIT_def; EXTENSION] THEN
       (* HOL4's metis_tac uses the assumptions: ASM_METIS_TAC *)
       ASM_METIS_TAC[]) THEN
    RFS[ARITH_LIN_ss; st2heap_def] THEN
    IMP_RES_TAC store2heap_IN_LENGTH THEN RFS[ARITH_LIN_ss] THEN
    IMP_RES_TAC store2heap_IN_EL THEN RFS[ARITH_LIN_ss] THEN
    RFS[ARITH_LIN_ss; Mem_NOT_IN_ffi2heap]) THEN
  RFS[ARITH_LIN_ss; GREATER_EQ] THEN
  QCASES_ON "n < LENGTH arrlsv" THEN RFS[ARITH_LIN_ss; any_el_ALT] THENL
   [RFS[ARITH_LIN_ss; st2heap_def];
    ALL_TAC] THEN
  RFS[ARITH_LIN_ss; can_pmatch_all_def] THEN
  RFS[ARITH_LIN_ss; pmatch_def] THEN
  ARR1AUX_eval_nsLookup_tac THEN RFS[ARITH_LIN_ss; dec_clock_def] THEN
  (* HOL4's EVAL ``nsLookup_Short nsEmpty n``: the definitions *)
  RFS[ARITH_LIN_ss; REWRITE_CONV[nsLookup_Short_def; nsLookup_def; nsEmpty_def; ALOOKUP_def]
                      `nsLookup_Short (nsEmpty:(mlstring,mlstring,v)namespace) (n:mlstring)`] THEN
  ARR1AUX_eval_nsLookup_tac THEN RFS[ARITH_LIN_ss; dec_clock_def] THEN
  RFS[ARITH_LIN_ss; st2heap_def]);;
let _ = cf_save_spec "ArrayProof" "array_lookup_spec" array_lookup_spec;;

(* HOL4's cases of an integer (integerTheory INT_NUM_CASES, which HOL4's  *)
(* Cases_on uses for int; the kit's QCASES_ON has no cases theorem for int) *)
let ARR1AUX_INT_NUM_CASES = prove
 (`!p:int. (?n. p = &n /\ ~(n = 0)) \/ (?n. p = -- &n /\ ~(n = 0)) \/ p = &0`,
  GEN_TAC THEN ASM_CASES_TAC `p:int = &0` THEN ASM_REWRITE_TAC[] THEN
  DISJ_CASES_THEN (X_CHOOSE_TAC `n:num`) (SPEC `p:int` INT_IMAGE) THENL
   [DISJ1_TAC; DISJ2_TAC] THEN EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~(p:int = &0)` THEN ASM_REWRITE_TAC[INT_NEG_EQ_0; INT_OF_NUM_EQ]);;

(* HOL4: Theorem array_update_any_spec[local] *)
let array_update_any_spec = prove
 (`!a av i iv v.
     ml_INT i iv ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       Array_update_v
       [av; iv; v]
       (cf_ARRAY av a)
       (POSTve (\uv. set_sep_cond (UNIT_TYPE one uv /\ &0 <= i /\ num_of_int i < LENGTH a) STAR
                     cf_ARRAY av (LUPDATE v (num_of_int i) a))
               (\ev. set_sep_cond (ev = sub_exn_v /\ (&0 <= i ==> LENGTH a <= num_of_int i)) STAR
                     cf_ARRAY av a))`,
  RW[ARITH_LIN_ss] THEN
  QCASES_ON "&0 <= i ==> LENGTH a <= num_of_int i" THEN RFS[ARITH_LIN_ss] THENL
   [(* this can unfortunately not be proved using CF since CF rules for    *)
    (* arrays don't allow reasoning about out of bounds indexing (HOL4)    *)
    RW[ARITH_LIN_ss] THEN REPEAT (IRULE_AT Any IMP_app) THEN RFS[ARITH_LIN_ss] THEN
    RFS[ARITH_LIN_ss; cfApp_app_def; cfApp_app_basic_def; PULL_EXISTS; SEP_EXISTS_THM] THEN
    RW[ARITH_LIN_ss; do_opapp_def; cond_STAR; update_resize_def] THEN
    RFS[ARITH_LIN_ss; ml_prog_fetch "Array_update_v_def"] THEN RW[ARITH_LIN_ss] THEN
    QEXISTS_TAC "cf_Exn sub_exn_v" THEN
    QBY "SPLIT3 (st2heap p st) (h_i,h_k,{})" (RFS[ARITH_LIN_ss; SPLIT_def; SPLIT3_def]) THEN
    FIRST_ASSUM (IRULE_AT Any) THEN RFS[ARITH_LIN_ss] THEN
    RW[ARITH_LIN_ss; evaluate_to_heap_def; evaluate_ck_def; SEP_CLAUSES] THEN
    RFS[ARITH_LIN_ss; evaluate_def; do_app_def] THEN
    GVS[ARITH_LIN_ss; cf_ARRAY_def; SEP_CLAUSES; cond_STAR; SEP_EXISTS_THM; cf_cell_def;
        set_sep_one_def] THEN
    QBY "store_lookup loc (state_refs st) = SOME (Varray a)"
     (RFS[ARITH_LIN_ss; store_lookup_def] THEN
      QBY "cf_Mem loc (Varray a) IN st2heap p st"
        (RFS[ARITH_LIN_ss; SPLIT_def; EXTENSION] THEN
         (* HOL4's metis_tac uses the assumptions: ASM_METIS_TAC *)
         ASM_METIS_TAC[]) THEN
      RFS[ARITH_LIN_ss; st2heap_def] THEN
      IMP_RES_TAC store2heap_IN_LENGTH THEN RFS[ARITH_LIN_ss] THEN
      IMP_RES_TAC store2heap_IN_EL THEN RFS[ARITH_LIN_ss] THEN
      RFS[ARITH_LIN_ss; Mem_NOT_IN_ffi2heap]) THEN
    GVS([ARITH_LIN_ss; ml_INT_def] @ all_case_eqs () @ [PULL_EXISTS]) THEN
    QEXISTS_TAC "0" THEN QEXISTS_TAC "state_refs st" THEN RFS[ARITH_LIN_ss] THEN
    QEXISTS_TAC "state_ffi st" THEN RFS[ARITH_LIN_ss; st2heap_def] THEN
    (* HOL4's Cases_on `i` (int: INT_NUM_CASES; the kit's QCASES_ON has no *)
    (* cases theorem for int): ARR1AUX_INT_NUM_CASES                       *)
    REPEAT_TCL DISJ_CASES_THEN STRIP_ASSUME_TAC (SPEC `i:int` ARR1AUX_INT_NUM_CASES) THEN
    RFS[ARITH_LIN_ss] THEN
    (* HOL4's fs decides -&n < 0 (its integer srw_ss fragment, not in the  *)
    (* kit's simpset: doc/CONVENTIONS.md, Proofs): COOPER_TAC              *)
    COOPER_TAC;
    ALL_TAC] THEN
  IMP_RES_TAC NUM_POSINT_EXISTS THEN GVS[ARITH_LIN_ss] THEN
  RFS[ARITH_LIN_ss; GSYM ml_NUM_def; GSYM NOT_LESS] THEN
  RFS[ARITH_LIN_ss; SEP_CLAUSES] THEN
  RENAME_TAC ["ml_NUM n nv"] THEN
  MP_TAC (SPEC_ALL array_update_spec) THEN
  RFS[ARITH_LIN_ss] THEN
  MATCH_MP_TAC (METIS [] `!(x:A) y (f:A->bool). x = y ==> f x ==> f y`) THEN
  RFS[ARITH_LIN_ss; FUN_EQ_THM] THEN
  (* HOL4's Cases (on the leading variable): GEN_TAC THEN QCASES_ON *)
  GEN_TAC THEN QCASES_ON "x" THEN RFS[ARITH_LIN_ss; set_sep_cond_def; SEP_F_def]);;
let _ = cf_save_local_spec "ArrayProof" "array_update_any_spec" array_update_any_spec;;

let array_updateResize_spec = prove
 (`ml_NUM n nv ==>
   cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
     Array_updateResize_v
     [arrv; defaultv; nv; xv]
     (cf_ARRAY arrv arrlsv)
     (POSTv v. cf_ARRAY v (update_resize arrlsv defaultv xv n))`,
  RW[ARITH_LIN_ss] THEN
  xcf_with_def (ml_prog_fetch "Array_updateResize_v_def") THEN
  QCASES_ON "n < LENGTH arrlsv" THENL
   [xhandle "(POSTv v. cf_ARRAY v (update_resize arrlsv defaultv xv n))" THEN
    xsimpl THEN
    xlet "(POSTv v. cf_ARRAY arrv (LUPDATE xv n arrlsv))" THENL
     [xapp_spec array_update_spec THEN
      REPEAT (FIRST_X_ASSUM (IRULE_AT Any)) THEN
      xsimpl;
      xvar THEN xsimpl THEN RFS[ARITH_LIN_ss; update_resize_def]];
    ALL_TAC] THEN
  xhandle "(POSTe ev. set_sep_cond (ev = sub_exn_v) STAR cf_ARRAY arrv arrlsv)" THENL
   [xlet "(POSTe ev. set_sep_cond (ev = sub_exn_v) STAR cf_ARRAY arrv arrlsv)" THEN
    xsimpl THEN
    xapp_spec array_update_any_spec THEN
    GVS[ARITH_LIN_ss; ml_NUM_def] THEN
    FIRST_X_ASSUM (IRULE_AT Any) THEN
    xsimpl;
    ALL_TAC] THEN
  xcases THEN
  xlet_auto THENL [xsimpl; ALL_TAC] THEN
  xlet_auto THENL [xsimpl; ALL_TAC] THEN
  xlet "POSTv av. cf_ARRAY av (REPLICATE (2*n+1) defaultv) STAR cf_ARRAY arrv arrlsv" THENL
   [xapp_spec array_alloc_spec THEN
    FIRST_X_ASSUM (IRULE_AT Any) THEN
    xsimpl;
    ALL_TAC] THEN
  RFS[ARITH_LIN_ss; update_resize_def] THEN
  (* HOL4's k = (2 * n + 1 - LENGTH arrlsv) in the form the goal has here: *)
  (* HOL4's arithmetic normalises update_resize_def's n * 2 + 1 to         *)
  (* 2 * n + 1, the kit's ARITH_LIN_ss keeps n * 2 + 1                     *)
  QABBREV_TAC "k = (n * 2 + 1) - LENGTH arrlsv" THEN
  QBY "?ts. REPLICATE (2 * n + 1) defaultv = APPEND ts (REPLICATE k defaultv) /\\
            LENGTH ts = LENGTH arrlsv"
   (QEXISTS_TAC "REPLICATE (LENGTH arrlsv) defaultv" THEN
    RFS[ARITH_LIN_ss; REPLICATE_APPEND; ABBR "k"] THEN
    (* HOL4's ARITH_ss normalises 2 * n and n * 2 alike, the kit's does not *)
    RFS[ARITH_LIN_ss; ISPECL [`2`; `n:num`] MULT_SYM]) THEN
  RFS[ARITH_LIN_ss] THEN
  xlet "POSTv v. cf_ARRAY av (APPEND arrlsv (REPLICATE k defaultv))" THENL
   [xapp_spec array_copy_spec THEN RFS[ARITH_LIN_ss; PULL_EXISTS] THEN xsimpl;
    ALL_TAC] THEN
  xlet "(POSTv v. cf_ARRAY av (LUPDATE xv n (APPEND arrlsv (REPLICATE k defaultv))))" THENL
   [xapp_spec array_update_spec THEN
    FIRST_X_ASSUM (IRULE_AT Any) THEN
    xsimpl THEN UNABBREV_ALL_TAC THEN RFS[ARITH_LIN_ss];
    ALL_TAC] THEN
  xvar THEN RFS[ARITH_LIN_ss] THEN xsimpl);;
let _ = cf_save_spec "ArrayProof" "array_updateResize_spec" array_updateResize_spec;;

let array_exists_aux_spec = prove
 (`!n nv.
     ml_NUM max' maxv /\
     ml_NUM n nv /\
     ALL2 (R:A->v->bool) ls arr /\
     (R --> ml_BOOL) f fv /\
     n <= max' /\
     max' = LENGTH ls
     ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       Array_exists_aux_v [fv; arrv; maxv; nv]
       (cf_ARRAY arrv arr)
       (POSTv v. cf_ARRAY arrv arr STAR set_sep_cond (ml_BOOL (EX f (DROP n ls)) v))`,
  (QINDUCT_ON_TERM "max' - n" THEN RW[ARITH_LIN_ss] THEN
   xcf_with_def (ml_prog_fetch "Array_exists_aux_v_def")) THENL
   [xlet_auto THEN xsimpl THEN
    xif THEN cf_instantiate THEN
    xcon THEN xsimpl THEN
    DEP_REWRITE_TAC[DROP_LENGTH_NIL_rwt] THEN
    SIMP[ARITH_LIN_ss] THEN
    (* HOL4's EVAL_TAC (the kit has none): the definitions of ml_BOOL and  *)
    (* Boolv                                                               *)
    REWRITE_TAC[ml_BOOL_def; semanticPrimitives_Boolv_def; bool_type_num_def];
    ALL_TAC] THEN
  xlet_auto THENL [xsimpl; ALL_TAC] THEN
  xif THEN cf_instantiate THEN
  GVS[ARITH_LIN_ss; LIST_REL_EL_EQN] THEN
  xlet_auto THENL [xsimpl; ALL_TAC] THEN
  RENAME1 "EL n arr" THEN
  QBY "DROP n ls = CONS (EL n ls) (DROP (n+1) ls)"
    (IRULE DROP_EL_CONS THEN
     GVS[ARITH_LIN_ss]) THEN
  (* HOL4: first_x_assum (qspec_then `n` assume_tac) >> gvs[], which puts   *)
  (* EL n arr into the environment; the port's CF compset evaluates EL n l   *)
  (* for a variable n into if n = 0 then HD l else EL (n - 1) (TL l) (HOL4's *)
  (* has EL_restricted only), and xlet_auto then finds no instance of the   *)
  (* invariant: the result variable of sub is kept                          *)
  QPAT_X_ASSUM "v' = EL n arr" (ASSUME_TAC o SYM) THEN
  FIRST_X_ASSUM (QSPEC_THEN "n" ASSUME_TAC) THEN GS[ARITH_LIN_ss] THEN
  xlet_auto THENL [xsimpl; ALL_TAC] THEN
  xif THENL
   [xcon THEN xsimpl;
    ALL_TAC] THEN
  xlet_auto THENL [xsimpl; ALL_TAC] THEN
  xapp THEN
  xsimpl);;
let _ = cf_save_spec "ArrayProof" "array_exists_aux_spec" array_exists_aux_spec;;

let array_exists_spec = prove
 (`ALL2 (R:A->v->bool) ls arr /\
   (R --> ml_BOOL) f fv
   ==>
   cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
     Array_exists_v [fv; arrv]
     (cf_ARRAY arrv arr)
     (POSTv v. cf_ARRAY arrv arr STAR set_sep_cond (ml_BOOL (EX f ls) v))`,
  RW[ARITH_LIN_ss] THEN xcf_with_def (ml_prog_fetch "Array_exists_v_def") THEN
  xlet_auto THENL [xsimpl; ALL_TAC] THEN
  IMP_RES_TAC LIST_REL_LENGTH THEN
  xapp THEN xsimpl THEN
  FIRST_X_ASSUM (IRULE_AT Any) THEN
  FIRST_X_ASSUM (IRULE_AT Any) THEN
  SIMP[ARITH_LIN_ss]);;
let _ = cf_save_spec "ArrayProof" "array_exists_spec" array_exists_spec;;

let array_all_aux_spec = prove
 (`!n nv.
     ml_NUM max' maxv /\
     ml_NUM n nv /\
     ALL2 (R:A->v->bool) ls arr /\
     (R --> ml_BOOL) f fv /\
     n <= max' /\
     max' = LENGTH ls
     ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       Array_all_aux_v [fv; arrv; maxv; nv]
       (cf_ARRAY arrv arr)
       (POSTv v. cf_ARRAY arrv arr STAR set_sep_cond (ml_BOOL (ALL f (DROP n ls)) v))`,
  (QINDUCT_ON_TERM "max' - n" THEN RW[ARITH_LIN_ss] THEN
   xcf_with_def (ml_prog_fetch "Array_all_aux_v_def")) THENL
   [xlet_auto THEN xsimpl THEN
    xif THEN cf_instantiate THEN
    xcon THEN xsimpl THEN
    DEP_REWRITE_TAC[DROP_LENGTH_NIL_rwt] THEN
    SIMP[ARITH_LIN_ss] THEN
    (* HOL4's EVAL_TAC (the kit has none): the definitions of ml_BOOL and  *)
    (* Boolv                                                               *)
    REWRITE_TAC[ml_BOOL_def; semanticPrimitives_Boolv_def; bool_type_num_def];
    ALL_TAC] THEN
  xlet_auto THENL [xsimpl; ALL_TAC] THEN
  xif THEN cf_instantiate THEN
  GVS[ARITH_LIN_ss; LIST_REL_EL_EQN] THEN
  xlet_auto THENL [xsimpl; ALL_TAC] THEN
  RENAME1 "EL n arr" THEN
  QBY "DROP n ls = CONS (EL n ls) (DROP (n+1) ls)"
    (IRULE DROP_EL_CONS THEN
     GVS[ARITH_LIN_ss]) THEN
  (* HOL4: first_x_assum (qspec_then `n` assume_tac) >> gvs[], which puts   *)
  (* EL n arr into the environment; the port's CF compset evaluates EL n l   *)
  (* for a variable n into if n = 0 then HD l else EL (n - 1) (TL l) (HOL4's *)
  (* has EL_restricted only), and xlet_auto then finds no instance of the   *)
  (* invariant: the result variable of sub is kept                          *)
  QPAT_X_ASSUM "v' = EL n arr" (ASSUME_TAC o SYM) THEN
  FIRST_X_ASSUM (QSPEC_THEN "n" ASSUME_TAC) THEN GS[ARITH_LIN_ss] THEN
  xlet_auto THENL [xsimpl; ALL_TAC] THEN
  xif THENL
   [xlet_auto THENL [xsimpl; ALL_TAC] THEN
    xapp THEN
    xsimpl;
    ALL_TAC] THEN
  xcon THEN xsimpl);;
let _ = cf_save_spec "ArrayProof" "array_all_aux_spec" array_all_aux_spec;;

let array_all_spec = prove
 (`ALL2 (R:A->v->bool) ls arr /\
   (R --> ml_BOOL) f fv
   ==>
   cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
     Array_all_v [fv; arrv]
     (cf_ARRAY arrv arr)
     (POSTv v. cf_ARRAY arrv arr STAR set_sep_cond (ml_BOOL (ALL f ls) v))`,
  RW[ARITH_LIN_ss] THEN xcf_with_def (ml_prog_fetch "Array_all_v_def") THEN
  xlet_auto THENL [xsimpl; ALL_TAC] THEN
  IMP_RES_TAC LIST_REL_LENGTH THEN
  xapp THEN xsimpl THEN
  FIRST_X_ASSUM (IRULE_AT Any) THEN
  FIRST_X_ASSUM (IRULE_AT Any) THEN
  SIMP[ARITH_LIN_ss]);;
let _ = cf_save_spec "ArrayProof" "array_all_spec" array_all_spec;;

