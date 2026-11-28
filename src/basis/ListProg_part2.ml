(* ========================================================================= *)
(* ListProg_part2: the specification part of HOL4 basis/ListProgScript.sml  *)
(* (CakeML v3479), decision D2: tabulate_aux_inv_spec and tabulate_inv_spec, *)
(* HOL4's CF proofs step by step (the code is in basis/ListProg.ml).          *)
(*                                                                           *)
(* HOL4's ^(fetch_v "tabulate" st), with st the state right after each of   *)
(* the two translations named tabulate, is tabulate_aux_v and tabulate_1_v; *)
(* HOL4's xcf "tabulate" st is xcf_with_def with their definitions.         *)
(* Vocabulary: GENLIST is list_of_seq, FUNPOW f n is ITER n f, ++ APPEND,    *)
(* NUM ml_NUM, BOOL ml_BOOL, & and cond set_sep_cond, * STAR.                *)
(* HOL Light steps where HOL4's have no kit counterpart (commented):         *)
(* - Induct_on `m - n` (a term): CFT2AUX_INDUCT_ON_TERM, HOL4's primInduct  *)
(*   for a term (v = m - n chosen, m and n generalised, induction on v);     *)
(* - intLib.COOPER_TAC on &n >= &m and on the ml_INT facts: the casts        *)
(*   rewritten to num (INT_OF_NUM_ADD, _GE, _LE, _LT, _GT, _EQ), then         *)
(*   ASM_ARITH_TAC;                                                          *)
(* - HOL4's simp reduces GENLIST f 0, the kit's simpset does not reduce      *)
(*   list_of_seq f 0: list_of_seq is given;                                  *)
(* - before rename1: CFT2AUX_CLEAN_ASM_TAC (the kit's RENAME treats the      *)
(*   variables of the assumptions' hidden hypotheses as fixed, and Cases_on *)
(*   m leaves m = SUC n there).                                              *)
(* Both specifications are registered for xapp (cf_save_spec, HOL4's theory *)
(* and names).                                                               *)
(* ========================================================================= *)

needs "basis/ListProg.ml";;
needs "characteristic/cfTacticsLib.ml";;

type_invention_error := true;;

translation_extends "ListProg";;

(* HOL4 Induct_on for a term M that is free in the goal and not a variable  *)
(* (BasicProvers.primInduct, ind_non_var): ?v. v = M chosen, the            *)
(* assumptions with M's variables undischarged, M's variables (HOL4's       *)
(* free_vars order) and v generalised, then induction on v                  *)
let CFT2AUX_INDUCT_ON_TERM (m:term) : tactic = fun (asl,c as g) ->
  let mfrees = evarsConseqConvLib_free_vars m in
  let tms = filter (fun (_,th) -> exists (fun v -> vfree_in v (concl th)) mfrees) asl in
  let newvar = variant (freesl (c :: map (concl o snd) asl)) (mk_var("v", type_of m)) in
  let th = EXISTS (mk_exists(newvar, mk_eq(newvar, m)), m) (REFL m) in
  (MAP_EVERY (fun (_,th) -> UNDISCH_TAC (concl th)) tms THEN
   CHOOSE_THEN MP_TAC th THEN
   MAP_EVERY (fun v -> SPEC_TAC (v,v)) mfrees THEN
   SPEC_TAC (newvar, newvar) THEN
   INDUCT_TAC) g;;

(* the assumptions as plain ASSUMEs (their theorems put back by PROVE_HYP in *)
(* the justification), so that the kit's RENAME sees HOL4's free variables  *)
let CFT2AUX_CLEAN_ASM_TAC : tactic = fun (asl,w) ->
  let asl' = map (fun (l,th) -> (l, ASSUME (concl th))) asl in
  (null_meta, [asl',w],
   fun i ths -> itlist (fun (_,a) th -> PROVE_HYP (INSTANTIATE_ALL i a) th) asl (hd ths));;

(* HOL4 intLib.COOPER_TAC on the goals of the integer comparisons here *)
let CFT2AUX_COOPER_TAC : tactic =
  REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_GE; INT_OF_NUM_LE; INT_OF_NUM_LT;
              INT_OF_NUM_GT; INT_OF_NUM_EQ] THEN ASM_ARITH_TAC;;

let tabulate_aux_inv_spec = prove
 (`!(f:num->A) fv (A:A->v->bool) heap_inv n m nv mv acc accv ls.
     ml_NUM n nv /\ ml_NUM m mv /\ LIST_TYPE A acc accv /\
     ls = APPEND (REVERSE acc) (list_of_seq (f o ITER n SUC) (m - n)) /\
     (!i iv. ml_NUM i iv /\ n <= i /\ i < m ==>
             cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) fv [iv] heap_inv
               (POSTv v. set_sep_cond (A (f i) v) STAR heap_inv))
     ==>
     cfApp_app p tabulate_aux_v [nv;mv;fv;accv] heap_inv
       (POSTv lv. set_sep_cond (LIST_TYPE A ls lv) STAR heap_inv)`,
  (* ntac 6 gen_tac \\ Induct_on `m-n` *)
  REPLICATE_TAC 6 GEN_TAC THEN CFT2AUX_INDUCT_ON_TERM `m - n:num` THENL
   [(* rw[] \\ xcf "tabulate" st \\ simp [] *)
    RW[] THEN xcf_with_def (ml_prog_fetch "tabulate_aux_v_def") THEN SIMP[ARITH_LIN_ss] THEN
    (* xlet `POSTv boolv. &BOOL (n >= m) boolv * heap_inv` >- (xint_cmp \\ xsimpl \\ *)
    (* fs[NUM_def, INT_def] \\ intLib.COOPER_TAC)                                   *)
    xlet "POSTv boolv. set_sep_cond (ml_BOOL (n >= m) boolv) STAR heap_inv" THENL
     [xint_cmp THEN xsimpl THEN RFS[ARITH_LIN_ss; ml_NUM_def; ml_INT_def] THEN CFT2AUX_COOPER_TAC;
      ALL_TAC] THEN
    (* xif \\ gvs[] \\ xapp \\ instantiate \\ xsimpl \\ `m - n = 0` by simp[] \\ simp[] *)
    xif THEN GVS[ARITH_LIN_ss] THEN xapp THEN cf_instantiate THEN xsimpl THEN
    QBY "m - n = 0" (SIMP[ARITH_LIN_ss]) THEN SIMP[ARITH_LIN_ss; list_of_seq];
    ALL_TAC] THEN
  (* rw[] \\ xcf "tabulate" st \\ simp [] *)
  RW[] THEN xcf_with_def (ml_prog_fetch "tabulate_aux_v_def") THEN SIMP[ARITH_LIN_ss] THEN
  xlet "POSTv boolv. set_sep_cond (ml_BOOL (n >= m) boolv) STAR heap_inv" THENL
   [xint_cmp THEN xsimpl THEN RFS[ARITH_LIN_ss; ml_NUM_def; ml_INT_def] THEN CFT2AUX_COOPER_TAC;
    ALL_TAC] THEN
  (* xif \\ gvs [] \\ Cases_on`m` \\ fs[] \\ rename1`SUC v = SUC m - n` \\        *)
  (* `v = m - n` by decide_tac \\ qpat_x_assum`SUC v = _`(assume_tac o SYM) \\    *)
  (* rw[] \\ fs[GENLIST_CONS,FUNPOW_SUC_PLUS]                                     *)
  xif THEN GVS[ARITH_LIN_ss] THEN QCASES_ON "m" THEN RFS[ARITH_LIN_ss] THEN
  CFT2AUX_CLEAN_ASM_TAC THEN RENAME1 "SUC v = SUC m - n" THEN
  QBY "v = m - n" DECIDE_TAC THEN
  QPAT_X_ASSUM "SUC v = _" (ASSUME_TAC o SYM) THEN
  RW[] THEN RFS[ARITH_LIN_ss; GENLIST_CONS; FUNPOW_SUC_PLUS] THEN
  (* xlet `POSTv v. &(A (f n) v) * heap_inv` >- ( xapp \\ xsimpl ) *)
  xlet "POSTv v. set_sep_cond (A (f n) v) STAR heap_inv" THENL [xapp THEN xsimpl; ALL_TAC] THEN
  (* xlet `POSTv nv. &NUM (n+1) nv * heap_inv` >-( xarith \\  xsimpl \\           *)
  (* fs[NUM_def,INT_def] \\ intLib.COOPER_TAC)                                    *)
  xlet "POSTv nv. set_sep_cond (ml_NUM (n+1) nv) STAR heap_inv" THENL
   [xarith THEN xsimpl THEN RFS[ARITH_LIN_ss; ml_NUM_def; ml_INT_def] THEN CFT2AUX_COOPER_TAC;
    ALL_TAC] THEN
  (* xlet `POSTv av. &LIST_TYPE A (f n::acc) av * heap_inv` >-( xcon \\ xsimpl \\  *)
  (* fs[LIST_TYPE_def] )                                                          *)
  xlet "POSTv av. set_sep_cond (LIST_TYPE A (CONS (f n) acc) av) STAR heap_inv" THENL
   [xcon THEN xsimpl THEN RFS[ARITH_LIN_ss; LIST_TYPE_def]; ALL_TAC] THEN
  (* xapp \\ xsimpl \\ map_every qexists_tac[`n+1`,`SUC m`] \\ instantiate \\     *)
  (* simp[o_DEF,ADD1] \\ once_rewrite_tac[CONS_APPEND] \\ simp[]                  *)
  xapp THEN xsimpl THEN MAP_EVERY QEXISTS_TAC ["n+1"; "SUC m"] THEN cf_instantiate THEN
  SIMP[ARITH_LIN_ss; o_DEF; ADD1] THEN ONCE_REWRITE_TAC[CONS_APPEND] THEN SIMP[ARITH_LIN_ss]);;
let _ = cf_save_spec "ListProg" "tabulate_aux_inv_spec" tabulate_aux_inv_spec;;

let tabulate_inv_spec = prove
 (`!(f:num->A) fv (A:A->v->bool) heap_inv n nv ls.
     ml_NUM n nv /\ ls = list_of_seq f n /\
     (!i iv. ml_NUM i iv /\ i < n ==>
        cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) fv [iv] heap_inv
          (POSTv v. set_sep_cond (A (f i) v) STAR heap_inv))
     ==>
     cfApp_app p tabulate_1_v [nv; fv] heap_inv
       (POSTv lv. set_sep_cond (LIST_TYPE A ls lv) STAR heap_inv)`,
  (* rpt strip_tac \\ xcf "tabulate" st \\                                       *)
  (* xlet`POSTv v. &LIST_TYPE A [] v * heap_inv` >- (xcon \\ xsimpl \\           *)
  (* fs[LIST_TYPE_def] ) \\ xapp_spec tabulate_aux_inv_spec \\ xsimpl \\         *)
  (* instantiate \\ simp[FUNPOW_SUC_PLUS,o_DEF,ETA_AX]                            *)
  REPEAT STRIP_TAC THEN xcf_with_def (ml_prog_fetch "tabulate_1_v_def") THEN
  xlet "POSTv v. set_sep_cond (LIST_TYPE A [] v) STAR heap_inv" THENL
   [xcon THEN xsimpl THEN RFS[ARITH_LIN_ss; LIST_TYPE_def]; ALL_TAC] THEN
  xapp_spec tabulate_aux_inv_spec THEN xsimpl THEN cf_instantiate THEN
  SIMP[ARITH_LIN_ss; FUNPOW_SUC_PLUS; o_DEF; ETA_AX]);;
let _ = cf_save_spec "ListProg" "tabulate_inv_spec" tabulate_inv_spec;;
