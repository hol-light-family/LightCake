(* ========================================================================= *)
(* fromSexp_alt: the translator-friendly versions sexptype_alt, sexppat_alt, *)
(* sexpexp_alt, sexpdec_alt of HOL4 compiler/parsing/fromSexpScript.sml      *)
(* (CakeML v3479) and their _intro theorems, part 2 of 3, on their own       *)
(* because bin/lightcake does not use them (make.ml loads this file).        *)
(* ========================================================================= *)

needs "compiler/parsing/fromSexp_p1.ml";;

type_invention_error := true;;

(* translator friendly version for bootstrapping *)

let sexptype_alt_def = cake_def_wf
  `inv_image (MEASURE simpleSexp_sexp_size)
     (\x:simpleSexp_sexp+simpleSexp_sexp. match x with INL y -> y | INR y -> y)`
  FSEXPAUX_TC_TAC
  `(sexptype_alt s =
      match dstrip_sexp s with
        NONE -> NONE
      | SOME (nm,args) ->
          if nm = "Atvar" /\ LENGTH args = 1 then
            OPTION_MAP Atvar (odestSEXSTR (EL 0 args))
          else if nm = "Atfun" /\ LENGTH args = 2 then
            OPTION_MAP2 Atfun (sexptype_alt (EL 0 args))
                              (sexptype_alt (EL 1 args))
          else if nm = "Attup" /\ LENGTH args = 1 then
            OPTION_MAP Attup (sexptype_list (EL 0 args))
          else if nm = "Atapp" /\ LENGTH args = 2 then
            OPTION_MAP2 Atapp (sexptype_list (EL 0 args))
                              (sexpid odestSEXSTR (EL 1 args))
          else NONE) /\
   (sexptype_list s =
      match s with
        SX_SYM nm -> if nm = "nil" then SOME [] else NONE
      | SX_CONS a d ->
          (match sexptype_alt a with
             NONE -> NONE
           | SOME h ->
               (match sexptype_list d with
                  NONE -> NONE
                | SOME t -> SOME (CONS h t)))
      | _ -> NONE)`;;

let sexptype_alt_ind = cake_ind "sexptype_alt";;

(* the guards of a parser after dstrip_sexp s = SOME (nm,args): a case     *)
(* split on the symbol nm (one of the names lits, or none of them)        *)

let rec FSEXPAUX_NAME_CASES_TAC (x:term) (lits:term list) : tactic =
  match lits with
    [] -> FS[]
  | l::ls -> ASM_CASES_TAC (mk_eq(x,l)) THENL
               [FS[] THEN REPEAT COND_CASES_TAC THEN FS[];
                FSEXPAUX_NAME_CASES_TAC x ls];;

let FSEXPAUX_DSTRIP_CASES_TAC (lits:term list) : tactic = fun (asl,w as g) ->
  let is_dstrip th =
    try let l,r = dest_eq(concl th) in
        fst(dest_const(rator l)) = "dstrip_sexp" && is_var(fst(dest_pair(rand r)))
    with Failure _ -> false in
  let th = find is_dstrip (map snd asl) in
  let v = fst(dest_pair(rand(rhs(concl th)))) in
  FSEXPAUX_NAME_CASES_TAC v lits g;;

let sexptype_alt_intro = prove
 (`(!s. sexptype s = sexptype_alt s) /\
   (!s. sexptype_list s = sexplist sexptype s)`,
  MATCH_MP_TAC sexptype_alt_ind THEN CONJ_TAC THEN GEN_TAC THEN STRIP_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [sexptype_def] THEN
    GEN_REWRITE_TAC RAND_CONV [CONJUNCT1 sexptype_alt_def] THEN
    TOP_CASE_TAC THEN SIMP[] THEN TOP_CASE_TAC THEN
    FS[monad_unitbind_assert] THEN
    FSEXPAUX_DSTRIP_CASES_TAC [`"Atvar"`; `"Atfun"`; `"Attup"`; `"Atapp"`];
    GEN_REWRITE_TAC LAND_CONV [CONJUNCT2 sexptype_alt_def] THEN
    CASES_ON `s:simpleSexp_sexp` THEN FS[] THEN
    TOP_CASE_TAC THEN SIMP[] THEN TOP_CASE_TAC THEN SIMP[]]);;

let sexptype_alt_intro1 = prove
 (`sexptype = sexptype_alt /\ sexplist sexptype = sexptype_list`,
  REWRITE_TAC[FUN_EQ_THM; sexptype_alt_intro]);;

(* HOL4 & (num to int) is int_of_num, written (&); n2w is word *)

(* translator friendly version for bootstrapping *)

let sexppat_alt_def = cake_def_wf
  `inv_image (MEASURE simpleSexp_sexp_size)
     (\x:simpleSexp_sexp+simpleSexp_sexp. match x with INL y -> y | INR y -> y)`
  FSEXPAUX_TC_TAC
  `(sexppat_alt s =
      OPTION_CHOICE (OPTION_MAP Pvar (odestSEXSTR s))
        (match dstrip_sexp s with
           NONE -> NONE
         | SOME (nm,args) ->
             if nm = "Pany" /\ LENGTH args = 0 then SOME Pany
             else if nm = "Plit" /\ LENGTH args = 1 then
               OPTION_MAP Plit (sexplit (EL 0 args))
             else if nm = "Pcon" /\ LENGTH args = 2 then
               OPTION_MAP2 Pcon (sexpopt (sexpid odestSEXSTR) (EL 0 args))
                 (sexppat_list (EL 1 args))
             else if nm = "Pas" /\ LENGTH args = 2 then
               OPTION_MAP2 Pas (sexppat_alt (EL 0 args))
                               (odestSEXSTR (EL 1 args))
             else if nm = "Pref" /\ LENGTH args = 1 then
               OPTION_MAP Pref (sexppat_alt (EL 0 args))
             else if nm = "Ptannot" /\ LENGTH args = 2 then
               OPTION_MAP2 Ptannot (sexppat_alt (EL 0 args))
                                   (sexptype_alt (EL 1 args))
             else NONE)) /\
   (sexppat_list s =
      match s with
        SX_SYM nm -> if nm = "nil" then SOME [] else NONE
      | SX_CONS a d ->
          (match sexppat_alt a with
             NONE -> NONE
           | SOME h ->
               (match sexppat_list d with
                  NONE -> NONE
                | SOME t -> SOME (CONS h t)))
      | _ -> NONE)`;;

let sexppat_alt_ind = cake_ind "sexppat_alt";;

let sexppat_alt_intro = prove
 (`(!s. sexppat s = sexppat_alt s) /\
   (!s. sexppat_list s = sexplist sexppat s)`,
  MATCH_MP_TAC sexppat_alt_ind THEN CONJ_TAC THEN GEN_TAC THEN STRIP_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [sexppat_def] THEN
    GEN_REWRITE_TAC RAND_CONV [CONJUNCT1 sexppat_alt_def] THEN
    AP_TERM_TAC THEN
    TOP_CASE_TAC THEN SIMP[] THEN TOP_CASE_TAC THEN
    FS[monad_unitbind_assert; sexptype_alt_intro1] THEN
    FSEXPAUX_DSTRIP_CASES_TAC [`"Pany"`; `"Plit"`; `"Pcon"`; `"Pas"`; `"Pref"`;
                               `"Ptannot"`];
    GEN_REWRITE_TAC LAND_CONV [CONJUNCT2 sexppat_alt_def] THEN
    CASES_ON `s:simpleSexp_sexp` THEN FS[] THEN
    TOP_CASE_TAC THEN SIMP[] THEN TOP_CASE_TAC THEN SIMP[]]);;

let sexppat_alt_intro1 = prove
 (`sexppat = sexppat_alt /\ sexplist sexppat = sexppat_list`,
  REWRITE_TAC[FUN_EQ_THM; sexppat_alt_intro]);;

(* translator friendly version for bootstrapping *)

let sexpexp_alt_def = cake_def_wf
  `inv_image (MEASURE simpleSexp_sexp_size)
     (\x:simpleSexp_sexp+simpleSexp_sexp+simpleSexp_sexp+simpleSexp_sexp+
         simpleSexp_sexp+simpleSexp_sexp.
        match x with
          INL y -> y
        | INR (INL y) -> y
        | INR (INR (INL y)) -> y
        | INR (INR (INR (INL y))) -> y
        | INR (INR (INR (INR (INL y)))) -> y
        | INR (INR (INR (INR (INR y)))) -> y)`
  FSEXPAUX_TC_TAC
  `(sexpexp_alt s =
      match dstrip_sexp s with
        NONE -> NONE
      | SOME (nm,args) ->
          if nm = "Raise" /\ LENGTH args = 1 then
            OPTION_MAP Raise (sexpexp_alt (EL 0 args)) else
          if nm = "Handle" /\ LENGTH args = 2 then
            OPTION_MAP2 Handle (sexpexp_alt (EL 0 args)) (sexppes (EL 1 args))
          else
          if nm = "Lit" /\ LENGTH args = 1 then
            OPTION_MAP Lit (sexplit (EL 0 args))
          else
          if nm = "Con" /\ LENGTH args = 2 then
            OPTION_MAP2 Con (sexpopt (sexpid odestSEXSTR) (EL 0 args))
              (sexpexp_list (EL 1 args))
          else
          if nm = "Var" /\ LENGTH args = 1 then
            OPTION_MAP Var (sexpid odestSEXSTR (EL 0 args))
          else
          if nm = "Fun" /\ LENGTH args = 2 then
            OPTION_MAP2 Fun (odestSEXSTR (EL 0 args)) (sexpexp_alt (EL 1 args))
          else
          if nm = "App" /\ LENGTH args = 2 then
            OPTION_MAP2 App (sexpop (EL 0 args)) (sexpexp_list (EL 1 args))
          else
          if nm = "Log" /\ LENGTH args = 3 then
            OPTION_APPLY (OPTION_APPLY (OPTION_MAP Log (sexplog (EL 0 args)))
              (sexpexp_alt (EL 1 args))) (sexpexp_alt (EL 2 args))
          else
          if nm = "If" /\ LENGTH args = 3 then
            OPTION_APPLY (OPTION_APPLY (OPTION_MAP If (sexpexp_alt (EL 0 args)))
              (sexpexp_alt (EL 1 args))) (sexpexp_alt (EL 2 args))
          else
          if nm = "Mat" /\ LENGTH args = 2 then
            OPTION_MAP2 Mat (sexpexp_alt (EL 0 args)) (sexppes (EL 1 args))
          else
          if nm = "Let" /\ LENGTH args = 3 then
            OPTION_APPLY (OPTION_APPLY
              (OPTION_MAP Let (sexpopt odestSEXSTR (EL 0 args)))
              (sexpexp_alt (EL 1 args))) (sexpexp_alt (EL 2 args))
          else
          if nm = "Letrec" /\ LENGTH args = 2 then
            OPTION_MAP2 Letrec (sexpfuns (EL 0 args)) (sexpexp_alt (EL 1 args))
          else
          if nm = "Tannot" /\ LENGTH args = 2 then
            OPTION_MAP2 Tannot (sexpexp_alt (EL 0 args)) (sexptype_alt (EL 1 args))
          else
          if nm = "Lannot" /\ LENGTH args = 2 then
            OPTION_MAP2 Lannot (sexpexp_alt (EL 0 args)) (sexplocn (EL 1 args))
          else NONE) /\
   (sexpexp_list s =
      match s with
        SX_SYM nm -> if nm = "nil" then SOME [] else NONE
      | SX_CONS a d ->
          (match sexpexp_alt a with
             NONE -> NONE
           | SOME h ->
               (match sexpexp_list d with
                  NONE -> NONE
                | SOME t -> SOME (CONS h t)))
      | _ -> NONE) /\
   (sexppes s =
      match s with
        SX_SYM nm -> if nm = "nil" then SOME [] else NONE
      | SX_CONS a d ->
          (match sexppatexp a with
             NONE -> NONE
           | SOME h ->
               (match sexppes d with
                  NONE -> NONE
                | SOME t -> SOME (CONS h t)))
      | _ -> NONE) /\
   (sexpfuns s =
      match s with
        SX_SYM nm -> if nm = "nil" then SOME [] else NONE
      | SX_CONS a d ->
          (match sexpfun a with
             NONE -> NONE
           | SOME h ->
               (match sexpfuns d with
                  NONE -> NONE
                | SOME t -> SOME (CONS h t)))
      | _ -> NONE) /\
   (sexppatexp s =
      match s with
        SX_CONS a d ->
          (match (sexppat_alt a, sexpexp_alt d) with
             (SOME p, SOME e) -> SOME (p,e)
           | _ -> NONE)
      | _ -> NONE) /\
   (sexpfun s =
      match s with
        SX_CONS a d ->
          (match d with
             SX_CONS b d ->
               (match (odestSEXSTR a, odestSEXSTR b, sexpexp_alt d) with
                  (SOME x, SOME y, SOME z) -> SOME (x,y,z)
                | _ -> NONE)
           | _ -> NONE)
      | _ -> NONE)`;;

(* KIT ISSUE workaround: for three or more mutually recursive functions    *)
(* the kit makes the definition but not the induction theorem (its        *)
(* split_conv does not beta-reduce after each SUM_CASE_FORALL step); this   *)
(* is the kit's derivation (define.ml, cake_def_mutual) with that step      *)
(* fixed, for unary functions; it stores the theorem for cake_ind.  A bound *)
(* variable that the kit names like the combined function is renamed.      *)

let FSEXPAUX_MUTUAL_IND (names:string list) =
  let fname = end_itlist (fun a b -> a^"_"^b) names ^ "_MUTREC" in
  let ind = cake_ind fname in
  let consts = map (fun n -> mk_const(n,[])) names in
  let fdefs = map (fun c ->
      let th = find (fun th ->
          try lhs(concl th) = c with Failure _ -> false) (definitions()) in
      CONV_RULE (ONCE_DEPTH_CONV BETA_CONV) (REWRITE_RULE[FUN_EQ_THM] th))
    consts in
  let fold_conv = PURE_REWRITE_CONV (map GSYM fdefs) in
  let argtys = map (fun c -> fst(dest_fun_ty(type_of c))) consts in
  let ps = map2 (fun n ty -> mk_var("P"^n,mk_fun_ty ty bool_ty)) names argtys in
  let rec qterm l = match l with
      [p] -> p
    | p::rest ->
        let sty = mk_sum_ty (map (fun p -> fst(dest_fun_ty(type_of p))) l) in
        let s = mk_var("s_mr",sty) in
        mk_abs(s,list_mk_icomb "sum_CASE" [s;p;qterm rest])
    | [] -> failwith "qterm" in
  let th1 = ISPEC (qterm ps) ind in
  let red = REPEATC (CHANGED_CONV (TOP_DEPTH_CONV BETA_CONV THENC
                                   PURE_REWRITE_CONV[sum_CASE])) in
  let th2 = CONV_RULE (red THENC fold_conv) th1 in
  let rec split_conv l = match l with
      [_] -> ALL_CONV
    | _::rest -> GEN_REWRITE_CONV I [SUM_CASE_FORALL] THENC
                 RAND_CONV (BINDER_CONV (TRY_CONV BETA_CONV) THENC
                            split_conv rest)
    | [] -> ALL_CONV in
  let th3 = CONV_RULE (RAND_CONV (split_conv ps THENC
                                  TOP_DEPTH_CONV BETA_CONV)) th2 in
  let th4 = GENL ps th3 in
  let rec fix tm = match tm with
      Abs(v,b) ->
        let n,ty = dest_var v in
        if n = fname then
          let v' = variant (frees tm @ variables b) (mk_var("b",ty)) in
          mk_abs(v',fix (vsubst [v',v] b))
        else mk_abs(v,fix b)
    | Comb(f,x) -> mk_comb(fix f,fix x)
    | _ -> tm in
  let th5 = EQ_MP (ALPHA (concl th4) (fix (concl th4))) th4 in
  do_list (fun n -> cake_ind_store := (n,th5) :: !cake_ind_store) names;
  th5;;

let sexpexp_alt_ind = FSEXPAUX_MUTUAL_IND
  ["sexpexp_alt"; "sexpexp_list"; "sexppes"; "sexpfuns"; "sexppatexp";
   "sexpfun"];;

(* the guards of a long parser after dstrip_sexp s = SOME (nm,args): a     *)
(* case split on nm (string literal comparison by conversion, as the       *)
(* simplifier is slow on the long chain of conditionals), then fin         *)

let FSEXPAUX_STRING_EQ_TAC =
  CONV_TAC (DEPTH_CONV STRING_EQ_CONV) THEN
  REWRITE_TAC[COND_CLAUSES; AND_CLAUSES; OPTION_CHOICE_DEF; OPTION_CHOICE_NONE];;

let rec FSEXPAUX_NAME_CASES2_TAC (x:term) (lits:term list) (fin:tactic) =
  match lits with
    [] -> ASM_REWRITE_TAC[COND_CLAUSES; AND_CLAUSES; OPTION_CHOICE_DEF;
                          OPTION_CHOICE_NONE]
  | l::ls -> ASM_CASES_TAC (mk_eq(x,l)) THENL
       [FIRST_X_ASSUM SUBST_ALL_TAC THEN FSEXPAUX_STRING_EQ_TAC THEN
        COND_CASES_TAC THEN REWRITE_TAC[] THEN fin;
        FSEXPAUX_NAME_CASES2_TAC x ls fin];;

let FSEXPAUX_DSTRIP_CASES2_TAC (lits:term list) (fin:tactic) : tactic =
  fun (asl,w as g) ->
    let is_dstrip th =
      try let l,r = dest_eq(concl th) in
          fst(dest_const(rator l)) = "dstrip_sexp" &&
          is_var(fst(dest_pair(rand r)))
      with Failure _ -> false in
    let th = find is_dstrip (map snd asl) in
    let v = fst(dest_pair(rand(rhs(concl th)))) in
    FSEXPAUX_NAME_CASES2_TAC v lits fin g;;

(* the induction hypotheses !args. dstrip_sexp s = SOME (l,args) /\ c ==>   *)
(* e in the case dstrip_sexp s = SOME (l,y): instantiated with y, the       *)
(* antecedent decided by rewriting with the assumptions and string literal  *)
(* comparison, then used to rewrite the goal                                *)

let FSEXPAUX_IH_TAC : tactic = fun (asl,w as g) ->
  let ths = map snd asl in
  let simple = filter (fun th -> not (is_forall (concl th)) &&
                                 not (is_imp (concl th))) ths in
  let decide tm =
    (REWRITE_CONV simple THENC DEPTH_CONV STRING_EQ_CONV THENC
     REWRITE_CONV[PAIR_EQ; option_INJ]) tm in
  let dst = find (fun t -> is_eq (concl t) &&
                   (try fst(dest_const(rator(lhs(concl t)))) = "dstrip_sexp"
                    with Failure _ -> false)) simple in
  let y = snd(dest_pair(rand(rhs(concl dst)))) in
  let use th =
    let c = concl th in
    if not (is_forall c) then failwith "use" else
    let th1 = SPEC y th in
    let ath = decide (lhand(concl th1)) in
    if rhs(concl ath) = `T` then MP th1 (EQT_ELIM ath) else failwith "use" in
  let eqs = mapfilter use ths in
  REWRITE_TAC eqs g;;

let sexpexp_alt_intro = prove
 (`(!s. sexpexp s = sexpexp_alt s) /\
   (!s. sexplist sexpexp s = sexpexp_list s) /\
   (!s. sexplist (sexppair sexppat sexpexp) s = sexppes s) /\
   (!s. sexplist (sexppair odestSEXSTR (sexppair odestSEXSTR sexpexp)) s =
        sexpfuns s) /\
   (!s. sexppair sexppat sexpexp s = sexppatexp s) /\
   (!s. sexppair odestSEXSTR (sexppair odestSEXSTR sexpexp) s = sexpfun s)`,
  MATCH_MP_TAC sexpexp_alt_ind THEN REPEAT CONJ_TAC THEN GEN_TAC THEN
  STRIP_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [sexpexp_def] THEN
    GEN_REWRITE_TAC RAND_CONV [CONJUNCT1 sexpexp_alt_def] THEN
    TOP_CASE_TAC THEN REWRITE_TAC[OPTION_BIND_DEF] THEN TOP_CASE_TAC THEN
    REWRITE_TAC[monad_unitbind_assert; sexptype_alt_intro1] THEN
    FSEXPAUX_DSTRIP_CASES2_TAC
      [`"Raise"`; `"Handle"`; `"Lit"`; `"Con"`; `"Var"`; `"Fun"`; `"App"`;
       `"Log"`; `"If"`; `"Mat"`; `"Let"`; `"Letrec"`; `"Tannot"`; `"Lannot"`]
      FSEXPAUX_IH_TAC;
    GEN_REWRITE_TAC RAND_CONV [CONJUNCT1 (CONJUNCT2 sexpexp_alt_def)] THEN
    CASES_ON `s:simpleSexp_sexp` THEN FS[] THEN
    TOP_CASE_TAC THEN SIMP[] THEN TOP_CASE_TAC THEN SIMP[];
    GEN_REWRITE_TAC RAND_CONV [CONJUNCT1 (funpow 2 CONJUNCT2 sexpexp_alt_def)] THEN
    CASES_ON `s:simpleSexp_sexp` THEN FS[] THEN
    TOP_CASE_TAC THEN SIMP[] THEN TOP_CASE_TAC THEN SIMP[];
    GEN_REWRITE_TAC RAND_CONV [CONJUNCT1 (funpow 3 CONJUNCT2 sexpexp_alt_def)] THEN
    CASES_ON `s:simpleSexp_sexp` THEN FS[] THEN
    TOP_CASE_TAC THEN SIMP[] THEN TOP_CASE_TAC THEN SIMP[];
    GEN_REWRITE_TAC RAND_CONV [CONJUNCT1 (funpow 4 CONJUNCT2 sexpexp_alt_def)] THEN
    REWRITE_TAC[sexppair_def] THEN
    CASES_ON `s:simpleSexp_sexp` THEN FS[sexppat_alt_intro1] THEN
    TOP_CASE_TAC THEN SIMP[] THEN TOP_CASE_TAC THEN SIMP[];
    GEN_REWRITE_TAC RAND_CONV [funpow 5 CONJUNCT2 sexpexp_alt_def] THEN
    REWRITE_TAC[sexppair_def] THEN
    CASES_ON `s:simpleSexp_sexp` THEN FS[] THEN
    CASES_ON `a1:simpleSexp_sexp` THEN FS[] THEN
    TOP_CASE_TAC THEN SIMP[] THEN TOP_CASE_TAC THEN SIMP[] THEN
    TOP_CASE_TAC THEN SIMP[]]);;

let sexpexp_alt_intro1 = prove
 (`sexpexp = sexpexp_alt /\
   sexplist (sexppair odestSEXSTR (sexppair odestSEXSTR sexpexp)) = sexpfuns`,
  REWRITE_TAC[FUN_EQ_THM; sexpexp_alt_intro]);;

(* translator friendly version for bootstrapping *)

let sexpdec_alt_def = cake_def_wf
  `inv_image (MEASURE simpleSexp_sexp_size)
     (\x:simpleSexp_sexp+simpleSexp_sexp. match x with INL y -> y | INR y -> y)`
  FSEXPAUX_TC_TAC
  `(sexpdec_alt s =
      match dstrip_sexp s with
        NONE -> NONE
      | SOME (nm,args) ->
          if nm = "Dlet" /\ LENGTH args = 3 then
            OPTION_APPLY (OPTION_APPLY (OPTION_MAP Dlet (sexplocn (HD args)))
              (sexppat_alt (EL 1 args))) (sexpexp_alt (EL 2 args)) else
          if nm = "Dletrec" /\ LENGTH args = 2 then
            OPTION_MAP2 Dletrec (sexplocn (HD args)) (sexpfuns (EL 1 args)) else
          if nm = "Dtype" /\ LENGTH args = 2 then
            OPTION_MAP2 Dtype (sexplocn (HD args)) (sexptype_def (EL 1 args)) else
          if nm = "Dtabbrev" /\ LENGTH args = 4 then
            OPTION_APPLY (OPTION_APPLY (OPTION_APPLY
              (OPTION_MAP Dtabbrev (sexplocn (EL 0 args)))
              (sexplist odestSEXSTR (EL 1 args))) (odestSEXSTR (EL 2 args)))
              (sexptype_alt (EL 3 args)) else
          if nm = "Denv" /\ LENGTH args = 1 then
            OPTION_MAP Denv (odestSEXSTR (EL 0 args)) else
          if nm = "Dexn" /\ LENGTH args = 3 then
            OPTION_APPLY (OPTION_APPLY (OPTION_MAP Dexn (sexplocn (EL 0 args)))
              (odestSEXSTR (EL 1 args))) (sexptype_list (EL 2 args)) else
          if nm = "Dmod" /\ LENGTH args = 2 then
            OPTION_MAP2 Dmod (odestSEXSTR (EL 0 args)) (sexpdec_list (EL 1 args))
          else
          if nm = "Dlocal" /\ LENGTH args = 2 then
            OPTION_MAP2 Dlocal (sexpdec_list (EL 0 args))
              (sexpdec_list (EL 1 args))
          else NONE) /\
   (sexpdec_list s =
      match s with
        SX_SYM nm -> if nm = "nil" then SOME [] else NONE
      | SX_CONS a d ->
          (match sexpdec_alt a with
             NONE -> NONE
           | SOME h ->
               (match sexpdec_list d with
                  NONE -> NONE
                | SOME t -> SOME (CONS h t)))
      | _ -> NONE)`;;

let sexpdec_alt_ind = cake_ind "sexpdec_alt";;

let sexpdec_alt_intro = prove
 (`(!s. sexpdec s = sexpdec_alt s) /\
   (!s. sexplist sexpdec s = sexpdec_list s)`,
  MATCH_MP_TAC sexpdec_alt_ind THEN CONJ_TAC THEN GEN_TAC THEN STRIP_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [sexpdec_def] THEN
    GEN_REWRITE_TAC RAND_CONV [CONJUNCT1 sexpdec_alt_def] THEN
    TOP_CASE_TAC THEN REWRITE_TAC[OPTION_BIND_DEF] THEN TOP_CASE_TAC THEN
    REWRITE_TAC[monad_unitbind_assert; sexppat_alt_intro1; sexpexp_alt_intro1;
                sexptype_alt_intro1] THEN
    FSEXPAUX_DSTRIP_CASES2_TAC
      [`"Dlet"`; `"Dletrec"`; `"Dtype"`; `"Dtabbrev"`; `"Denv"`; `"Dexn"`;
       `"Dmod"`; `"Dlocal"`]
      FSEXPAUX_IH_TAC;
    GEN_REWRITE_TAC RAND_CONV [CONJUNCT2 sexpdec_alt_def] THEN
    CASES_ON `s:simpleSexp_sexp` THEN FS[] THEN
    TOP_CASE_TAC THEN SIMP[] THEN TOP_CASE_TAC THEN SIMP[]]);;

let sexpdec_alt_intro1 = prove
 (`sexpdec = sexpdec_alt /\ sexplist sexpdec = sexpdec_list`,
  REWRITE_TAC[FUN_EQ_THM; sexpdec_alt_intro]);;

