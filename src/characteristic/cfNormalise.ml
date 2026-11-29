(* ========================================================================= *)
(* cfNormalise: port of HOL4 characteristic/cfNormaliseScript.sml (CakeML    *)
(* v3479).  Defines the normalise_prog function which puts an arbitrary      *)
(* program in A-normal form.                                                 *)
(*                                                                           *)
(* The cf function assumes that programs are in normal form (which is close *)
(* to ANF); these lemmas exploit the fact that some program is in normal    *)
(* form.  The normalisation itself is cfNormaliseLib's normalise_prog (an    *)
(* ML function).  Everything of the HOL4 script after dest_opapp is inside   *)
(* a comment there (the old HOL implementation of the normalisation pass:   *)
(* mk_opapp, get_name, Lets, strip_annot_exp, norm, full_normalise,         *)
(* norm_rel, ...), so it is not part of the theory and is not ported.       *)
(* HOL4's Ancestors set_sep, ml_translator, cfHeaps, cfStore and             *)
(* ASCIInumbers are not used by the theory: they are not loaded here.        *)
(* Helpers that are not HOL4 theorems are CF2AAUX_.                          *)
(* ========================================================================= *)

needs "semantics/evaluate.ml";;
needs "semantics/proofs/evaluateProps.ml";;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The [cf] function assumes that programs are in "normal form" (which is   *)
(* close to ANF).  These lemmas exploit the fact that some program is in     *)
(* normal form.                                                              *)
(* ------------------------------------------------------------------------- *)

let exp2v_def = cake_def
  `(exp2v (_:v sem_env) (Lit l) = SOME (Litv l)) /\
   (exp2v env (Var name) = nsLookup (sem_env_v env) name) /\
   (exp2v _ _ = NONE)`;;

let exp2v_evaluate = prove
 (`!e env (st:(FFI)state) v. exp2v env e = SOME v ==>
     evaluate st env [e] = (st, Rval [v])`,
  GEN_TAC THEN QCASES_ON "e" THEN SIMP[exp2v_def; evaluate_def]);;

let exp2v_list_def = cake_def
  `(exp2v_list (env:v sem_env) [] = SOME []) /\
   (exp2v_list env (CONS x xs) =
      match exp2v env x with
        NONE -> NONE
      | SOME v ->
          (match exp2v_list env xs with
             NONE -> NONE
           | SOME vs -> SOME (CONS v vs)))`;;

let exp2v_list_evaluate = prove
 (`!l lv env (st:(FFI)state). exp2v_list env l = SOME lv ==>
     evaluate st env l = (st, Rval lv)`,
  HOL4_INDUCT_TAC THENL
   [SIMP[exp2v_list_def; evaluate_def];
    REPEAT STRIP_TAC THEN FS[exp2v_list_def] THEN
    EVERY_CASE_TAC THEN FS[] THEN RW[] THEN
    RES_TAC THEN IMP_RES_TAC exp2v_evaluate THEN
    QCASES_ON "l" THEN RFS[evaluate_def]]);;

let evaluate_rcons = prove
 (`!env (st:(FFI)state) st' st'' l x lv v.
     evaluate st env l = (st', Rval lv) /\
     evaluate st' env [x] = (st'', Rval [v]) ==>
     evaluate st env (APPEND l [x]) = (st'', Rval (APPEND lv [v]))`,
  HOL4_INDUCT_ON "l" THENL
   [REPEAT STRIP_TAC THEN GVS[evaluate_def];
    REPEAT STRIP_TAC THEN QCASES_ON "l" THENL
     [IMP_RES_TAC(CONJUNCT1 evaluate_length) THEN
      FS[LENGTH_EQ_NUM_compute; LENGTH] THEN RW[] THEN FS[evaluate_def; APPEND];
      QPAT_X_ASSUM "evaluate _ _ (CONS _ (CONS _ _)) = _"
        (ASSUME_TAC o REWRITE_RULE[evaluate_def]) THEN
      EVERY_CASE_TAC THEN FS[] THEN RW[] THEN
      FIRST_X_ASSUM DRULE_ALL THEN SIMP[evaluate_def; APPEND]]]);;

let exp2v_list_REVERSE = prove
 (`!l (st:(FFI)state) lv env. exp2v_list env l = SOME lv ==>
     evaluate st env (REVERSE l) = (st, Rval (REVERSE lv))`,
  HOL4_INDUCT_TAC THEN REPEAT GEN_TAC THEN DISCH_THEN(ASSUME_TAC o GSYM) THEN
  FS[exp2v_list_def; evaluate_def; REVERSE] THEN
  EVERY_CASE_TAC THEN FS[] THEN RW[] THEN IRULE evaluate_rcons THEN
  ASM_MESON_TAC[exp2v_evaluate]);;

let exp2v_list_rcons = prove
 (`!xs x l env.
     exp2v_list env (APPEND xs [x]) = SOME l ==>
     ?xvs xv.
       l = APPEND xvs [xv] /\
       exp2v_list env xs = SOME xvs /\
       exp2v env x = SOME xv`,
  HOL4_INDUCT_ON "xs" THEN FS[exp2v_list_def; APPEND] THEN REPEAT STRIP_TAC THEN
  EVERY_CASE_TAC THEN FS[] THEN
  FIRST_ASSUM(fun th -> DRULE th THEN STRIP_TAC) THEN FS[] THEN RW[]);;

let exp2v_list_LENGTH = prove
 (`!l lv env. exp2v_list env l = SOME lv ==> LENGTH l = LENGTH lv`,
  HOL4_INDUCT_ON "l" THEN FS[exp2v_list_def] THEN REPEAT STRIP_TAC THEN
  EVERY_CASE_TAC THEN RES_TAC THEN FS[] THEN RW[]);;

(* ------------------------------------------------------------------------- *)
(* [dest_opapp]: destruct an n-ary application.                              *)
(* ------------------------------------------------------------------------- *)

(* HOL4's catch-all clause dest_opapp _ = NONE completes into one clause per *)
(* other constructor of exp and of op (56 clauses in all), which the         *)
(* recursion package takes about 100 s to process.  The function is defined *)
(* by one match instead (7 s); HOL4's completed clauses (the kit's           *)
(* complete_all_clauses, the completion cake_def makes) and HOL4's           *)
(* induction theorem are then proved from it: the same theorems as cake_def  *)
(* gives for HOL4's clauses (checked), in well under a second.               *)

let CF2AAUX_dest_opapp_match = cake_def
  `dest_opapp e =
     match e with
       App Opapp [f; x] ->
         (match dest_opapp f with
            SOME (f',args) -> SOME (f', APPEND args [x])
          | NONE -> SOME (f,[x]))
     | _ -> NONE`;;

let CF2AAUX_dest_opapp_match_ind = cake_ind "dest_opapp";;

let dest_opapp_def =
  let tm = complete_all_clauses (rename_wildcards (cases_of_matches
    `(dest_opapp (App Opapp l) =
        match l with
          [f; x] ->
            (match dest_opapp f with
               SOME (f',args) -> SOME (f', APPEND args [x])
             | NONE -> SOME (f,[x]))
        | _ -> NONE) /\
     (dest_opapp _ = NONE)`)) in
  prove
   (list_mk_conj (map (fun c -> list_mk_forall(frees_in_order c,c)) (conjuncts tm)),
    REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
    GEN_REWRITE_TAC LAND_CONV [CF2AAUX_dest_opapp_match] THEN CAKE_REWRITE_TAC[]);;

(* HOL4's dest_opapp_ind: one case per clause of dest_opapp_def *)
let dest_opapp_ind =
  let pv = `P:exp->bool` in
  let case c =
    let vs,eq = strip_forall c in
    let a = rand(lhs eq) in
    if a = `App Opapp l` then
      `!l. (!x f. l = [f; x] ==> P f) ==> P (App Opapp l)`
    else list_mk_forall(vs,mk_comb(pv,a)) in
  prove
   (mk_forall(pv,mk_imp(list_mk_conj(map case (conjuncts(concl dest_opapp_def))),
                        `!x1. (P:exp->bool) x1`)),
    GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC CF2AAUX_dest_opapp_match_ind THEN
    X_GEN_TAC `e:exp` THEN QCASES_ON "e" THEN ASM_REWRITE_TAC[] THEN
    RENAME1 "App opr l" THEN QCASES_ON "opr" THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[injectivity "exp"] THEN ASM_MESON_TAC[]);;

let () = cake_ind_store := ("dest_opapp",dest_opapp_ind) :: !cake_ind_store;;
