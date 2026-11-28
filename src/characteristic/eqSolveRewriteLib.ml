(* ========================================================================= *)
(* eqSolveRewriteLib: port of HOL4 characteristic/eqSolveRewriteLib.sml      *)
(* (CakeML v3479), the conversion ELIM_UNKWN_CONV used by xlet_auto          *)
(* (cfLetAutoLib.ml): in a conjunction, an equation between a term made of   *)
(* known variables and one with unknown ones is moved to the front, turned  *)
(* round so that the unknown side is on the left, and used to rewrite the   *)
(* other conjuncts; repeated while one applies.                              *)
(*                                                                           *)
(* HOL4's algorithm step by step.  Differences:                              *)
(* - the known variables are a list (HOL4: a HOLset); only membership is     *)
(*   used.                                                                   *)
(* - HOL4's AC_CONV (CONJ_ASSOC, CONJ_SYM) is HOL Light's CONJ_ACI_RULE;     *)
(*   the two terms always have the same conjuncts (a permutation), except   *)
(*   eq /\ T for a single conjunct, where both fail.                         *)
(* - HOL4's handle _ (every exception) is a handler of every exception but  *)
(*   Sys.Break (an interrupt still stops the tool).                         *)
(* ========================================================================= *)

needs "characteristic/cfHeapsBaseSyntax.ml";;

type_invention_error := true;;

let xor x y = (x || y) && not (x && y);;

(* [is_knwn]: true if every variable of the term is known (bound variables  *)
(* count as known)                                                          *)
let rec is_knwn (knwn_vars:term list) tm =
  match tm with
    Var(_,_) -> mem tm knwn_vars
  | Const(_,_) -> true
  | Comb(tm1,tm2) -> is_knwn knwn_vars tm1 && is_knwn knwn_vars tm2
  | Abs(v,tm') -> is_knwn (v::knwn_vars) tm';;

(* [find_possible_rws]: the conjuncts that are equations between a known   *)
(* and an unknown term, and the others (both in order)                      *)
let find_possible_rws knwn_vars tm =
  let clauses = list_dest dest_conj tm in
  let unkwn_def_eq e =
    if is_eq e then
      let t1,t2 = dest_eq e in
      xor (is_knwn knwn_vars t1) (is_knwn knwn_vars t2)
    else false in
  partition unkwn_def_eq clauses;;

(* [reconstruct_conj]: |- tm <=> eq /\ (the other clauses), the equation    *)
(* turned round when its known side is on the left                          *)
let reconstruct_conj knwn_vars tm eq clauses =
  let rec list_mk_conj_T l =
    match l with
      [] -> cake_true_tm
    | [x] -> x
    | x::rest -> mk_conj(x,list_mk_conj_T rest) in
  let recon_tm = mk_conj(eq,list_mk_conj_T clauses) in
  let conv_th = CONJ_ACI_RULE (mk_eq(tm,recon_tm)) in
  let must_inverse =
    let x,y = dest_eq eq in
    is_knwn knwn_vars x && not (is_knwn knwn_vars y) in
  if must_inverse then CONV_RULE (PATH_CONV "rlr" SYM_CONV) conv_th else conv_th;;

(* [rewrite_with_first]: |- eq /\ rest <=> eq /\ rest', rest rewritten with *)
(* eq (fails if nothing changes)                                           *)
let rewrite_with_first t =
  let eq_clause = fst (dest_conj t) in
  let eq_thm = ASSUME eq_clause in
  let conv_equiv = CHANGED_CONV (RAND_CONV (PURE_REWRITE_CONV [eq_thm])) t in
  let imp,recip = EQ_IMP_RULE conv_equiv in
  let prove_imp imp =
    let t = fst (dest_imp (concl imp)) in
    let t_imp_eq = CONJUNCT1 (ASSUME t) in
    let t_imp = MP (DISCH_ALL imp) t_imp_eq in
    DISCH_ALL (UNDISCH_ALL t_imp) in
  let imp',recip' = prove_imp imp,prove_imp recip in
  IMP_ANTISYM_RULE imp' recip';;

(* [ELIM_UNKWN_ONCE] *)
let ELIM_UNKWN_ONCE knwn_vars t =
  try
    let eq_clauses,other_clauses = find_possible_rws knwn_vars t in
    let try_elim eq clauses =
      let conv1 = reconstruct_conj knwn_vars t eq clauses in
      let t' = snd (dest_eq (concl conv1)) in
      let conv2 = rewrite_with_first t' in
      TRANS conv1 conv2 in
    let rec try_all_elim eqs clauses =
      match eqs with
        eq::eqs' ->
          (try try_elim eq (List.rev_append eqs' clauses) with
             Sys.Break -> raise Sys.Break
           | _ -> try_all_elim eqs' (eq::clauses))
      | [] -> failwith "" in
    try_all_elim eq_clauses other_clauses
  with Sys.Break -> raise Sys.Break
     | _ -> failwith "ELIM_UNKWN_ONCE";;

(* [ELIM_UNKWN_CONV] *)
let rec ELIM_UNKWN_CONV knwn_vars t =
  try
    let conv_t = ELIM_UNKWN_ONCE knwn_vars t in
    (try
       let conv_t' = ELIM_UNKWN_CONV knwn_vars (snd (dest_eq (concl conv_t))) in
       TRANS conv_t conv_t'
     with Sys.Break -> raise Sys.Break
        | _ -> conv_t)
  with Sys.Break -> raise Sys.Break
     | _ -> REFL t;;
