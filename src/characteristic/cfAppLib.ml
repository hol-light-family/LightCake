(* ========================================================================= *)
(* cfAppLib: port of HOL4 characteristic/cfAppLib.sml (CakeML v3479):        *)
(* app_of_Arrow_rule, which turns a translator certificate                   *)
(*   |- hyps ==> (A1 --> .. --> An --> B) f f_v                              *)
(* into the CF specification                                                 *)
(*   |- !x0 .. v0 ... A1 x0 v0 /\ .. /\ An xn vn /\ hyps ==>                  *)
(*        app p f_v [v0; ..] emp (POSTv v. &(B (f x0 ..) v))                 *)
(* (HOL4's statement, built by mk_app_of_Arrow_goal with HOL4's names:      *)
(* x0, x1, .., v0, v1, .., p and the result v, primed away from the free    *)
(* variables of the certificate), then simplified with PRECONDITION_def and  *)
(* Eq_def as HOL4's SIMP_RULE std_ss.  mk_Arrow_of_app_goal is the converse  *)
(* statement (unused by the CF tactics, ported as HOL4 has it).             *)
(*                                                                           *)
(* Differences: the general rule is proved once per arity, from the lemmas  *)
(* CFT2AUX_ARROW_APP_ONE and CFT2AUX_ARROW_APP_STEP (HOL4 proves each       *)
(* instance by a tactic, auto_prove; the statements are the same);           *)
(* HOL4's std_ss is HOL Light's basic simpset (CAKE_SIMPLIFY_CONV basic_ss); *)
(* HOL4's variant (by name) is cfAppLib_variant.  Names: HOL4's;            *)
(* PRECONDITION_def, Eq_def, cond and emp are ml_PRECONDITION_def,          *)
(* ml_Eq_def, set_sep_cond and set_sep_emp; auto_prove is the translator's.  *)
(* ========================================================================= *)

needs "characteristic/cfApp.ml";;
needs "characteristic/cfAppSyntax.ml";;
needs "characteristic/cfHeapsBaseSyntax.ml";;
needs "translator/ml_translatorSyntax.ml";;
needs "translator/ml_translatorLib.ml";;
needs "characteristic/cfHeapsBaseLib.ml";;
needs "characteristic/cfHol4TermOrder.ml";;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The rule's lemmas                                                         *)
(* ------------------------------------------------------------------------- *)

let CFT2AUX_ARROW_APP_ONE = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
    (A:A->v->bool) (B:B->v->bool) f fv x v.
     ml_Arrow A B f fv /\ A x v ==>
     cfApp_app p fv [v] set_sep_emp (POSTv r. set_sep_cond (B (f x) r))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cfApp_app_def] THEN
  FIRST_ASSUM(MP_TAC o
    INST [`p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)`,
          `p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)`] o
    MATCH_MP Arrow_IMP_app_basic) THEN
  DISCH_THEN(MP_TAC o SPECL [`x:A`; `v:v`]) THEN ASM_REWRITE_TAC[]);;

let CFT2AUX_ARROW_APP_STEP = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
    (A:A->v->bool) (B:B->v->bool) f fv x v w ws Q.
     ml_Arrow A B f fv /\ A x v /\
     (!g. B (f x) g ==> cfApp_app p g (CONS w ws) set_sep_emp Q) ==>
     cfApp_app p fv (CONS v (CONS w ws)) set_sep_emp Q`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cfApp_app_def] THEN
  FIRST_ASSUM(MP_TAC o
    INST [`p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)`,
          `p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)`] o
    MATCH_MP Arrow_IMP_app_basic) THEN
  DISCH_THEN(MP_TAC o SPECL [`x:A`; `v:v`]) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC app_basic_weaken THEN
  REWRITE_TAC[POSTv_def; POST_def] THEN X_GEN_TAC `r:res` THEN CASES_ON `r:res` THEN
  REWRITE_TAC[case_def "res"; set_sep_cond_def; SEP_EXISTS_THM] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `set_sep_emp:hprop` THEN ASM_SIMP_TAC[SEP_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* HOL4 mk_app_of_Arrow_goal and mk_Arrow_of_app_goal                        *)
(* ------------------------------------------------------------------------- *)

(* HOL4 variant: cfHol4TermOrder's cf_hol4_variant (names only, constants  *)
(* avoided)                                                                  *)
let cfAppLib_variant = cf_hol4_variant;;

(* HOL4 ml_translatorSyntax.strip_Arrow: (A1 --> .. --> An --> B) as        *)
(* ([A1; ..; An], B)                                                         *)
let rec cfAppLib_strip_Arrow (tm:term) =
  try let a,b = dest_Arrow tm in
      let args,ret = cfAppLib_strip_Arrow b in (a::args, ret)
  with Failure _ -> ([], tm);;

let cfAppLib_v_ty = `:v`;;

let mk_app_of_Arrow_goal (ffi_ty:hol_type) (t:term) =
  let t_hyps,t_concl = splitlist dest_imp t in
  let args_pred,ret_pred = cfAppLib_strip_Arrow (rator (rator t_concl)) in
  let f = rand (rator t_concl) and f_v = rand t_concl in
  let fvs = frees t_concl in
  let pred_ty pred = hd (snd (dest_type (type_of pred))) in
  let xs = map2 (fun i pred -> cfAppLib_variant fvs (mk_var ("x" ^ string_of_int i, pred_ty pred)))
             (0 -- (length args_pred - 1)) args_pred in
  let vs = map2 (fun i pred -> cfAppLib_variant fvs (mk_var ("v" ^ string_of_int i, cfAppLib_v_ty)))
             (0 -- (length args_pred - 1)) args_pred in
  let args_hyps = map2 (fun pred (x,v) -> list_mk_comb (pred, [x; v])) args_pred (zip xs vs) in
  let hyps = args_hyps @ flat (map conjuncts t_hyps) in
  let proj_tm = cfAppLib_variant fvs (mk_var ("p", mk_ffi_proj_ty ffi_ty)) in
  let post_v = cfAppLib_variant fvs (mk_var ("v", cfAppLib_v_ty)) in
  let post_body = cf_mk_cond (list_mk_comb (ret_pred, [list_mk_comb (f, xs); post_v])) in
  let post_tm = mk_postv (post_v, post_body) in
  let app_spec_tm = mk_app (proj_tm, f_v, mk_list (vs, cfAppLib_v_ty), emp_tm, post_tm) in
  let goal_body =
    if hyps = [] then mk_imp (t, app_spec_tm)
    else mk_imp (t, mk_imp (list_mk_conj hyps, app_spec_tm)) in
  list_mk_forall (xs @ vs, goal_body);;

let mk_Arrow_of_app_goal (t:term) =
  let find_remove p l =
    let rec aux acc l = match l with
        [] -> None
      | x::xs -> if p x then Some (x, rev acc @ xs) else aux (x::acc) xs in
    aux [] l in
  let _ = find_remove in
  let rec strip_n n tm =
    if n = 0 then (tm, []) else
    let tm',arg = dest_comb tm in
    let tm'',args = strip_n (n-1) tm' in (tm'', args @ [arg]) in
  let dest_pred t = strip_n 2 t in
  let pred_v t = match dest_pred t with (_,[_;v]) -> v | _ -> failwith "pred_v" in
  let pred_x t = match dest_pred t with (_,[x;_]) -> x | _ -> failwith "pred_x" in
  let t_vars,t_body = strip_forall t in
  let hyps1,concl_tm = splitlist dest_imp t_body in
  let hyps = flat (map conjuncts hyps1) in
  let (_,fv,argsv,_,post) = dest_app concl_tm in
  let argsv_list = dest_list argsv in
  let pred_hyps,other_hyps =
    partition (fun p -> exists (fun argv -> try pred_v p = argv with Failure _ -> false)
                                argsv_list) hyps in
  let other_hyps_fvs = freesl other_hyps in
  let assoc_argsv_args = map (fun p -> (pred_v p, pred_x p)) pred_hyps in
  let pred_for v =
    let x = assoc v assoc_argsv_args in
    let need_Eq = mem x other_hyps_fvs in
    let base_pred = match (try Some (find (fun p -> pred_v p = v) pred_hyps)
                           with Failure _ -> None) with
        None -> failwith "pred_for"
      | Some p -> fst (dest_pred p) in
    if need_Eq then mk_Eq (base_pred, x) else base_pred in
  let _,post_body1 = dest_comb post in
  let _,post_body2 = dest_abs post_body1 in
  let _,pure_post = dest_comb post_body2 in
  let concl_pred,f_x,_ =
    match dest_pred pure_post with
      (cp,[fx;v]) -> (cp,fx,v)
    | _ -> failwith "dest_pred" in
  let f,_ = strip_n (length argsv_list) f_x in
  let arrows = List.fold_left (fun arrows argv -> mk_Arrow (pred_for argv, arrows))
                 concl_pred (rev argsv_list) in
  let other_hyps_vars = intersect t_vars other_hyps_fvs in
  let mk_list_conj_imp (hyps,c) = if hyps = [] then c else mk_imp (list_mk_conj hyps, c) in
  let arrows_full_tm =
    list_mk_forall (other_hyps_vars,
      mk_list_conj_imp (other_hyps, list_mk_comb (arrows, [f; fv]))) in
  mk_imp (t, arrows_full_tm);;

(* ------------------------------------------------------------------------- *)
(* app_of_Arrow_rule                                                         *)
(* ------------------------------------------------------------------------- *)

(* |- app p fv [v1; ..; vn] emp (POSTv r. &(R (f x1 .. xn) r)) from        *)
(* ar |- (A1 --> T) f fv and the theorems |- Ai xi vi                         *)
let rec cfAppLib_prove_app (p:term) (ar:thm) (args:(term * term * thm) list) =
  match args with
    [] -> failwith "app_of_Arrow_rule: no argument"
  | [(_,_,ath)] ->
      MATCH_MP (ISPEC p CFT2AUX_ARROW_APP_ONE) (CONJ ar ath)
  | (x,v,ath)::rest ->
      let a,t = dest_Arrow (rator (rator (concl ar))) in
      let f = rand (rator (concl ar)) in
      let g = variant (thm_frees ar @ freesl (map (fun (_,_,th) -> concl th) args))
                (mk_var ("g", cfAppLib_v_ty)) in
      let thg = cfAppLib_prove_app p (ASSUME (list_mk_comb (t, [mk_comb (f, x); g]))) rest in
      let that = GEN g (DISCH (list_mk_comb (t, [mk_comb (f, x); g])) thg) in
      MATCH_MP (ISPEC p CFT2AUX_ARROW_APP_STEP) (CONJ ar (CONJ ath that));;

(* a proof of the statement of mk_app_of_Arrow_goal *)
let cfAppLib_prove_rule (goal:term) =
  let xvs,body = strip_forall goal in
  let t,rest = dest_imp body in
  let hyps_tm,app_tm =
    if is_imp rest then dest_imp rest else (`T`, rest) in
  let (p,_,_,_,_) = dest_app app_tm in
  let hyp_ths = if hyps_tm = `T` then [] else CONJUNCTS (ASSUME hyps_tm) in
  let t_hyps,_ = splitlist dest_imp t in
  let n = length t_hyps in
  let prove_hyp h = EQT_ELIM (REWRITE_CONV hyp_ths h) in
  let ar = List.fold_left (fun th h -> MP th (prove_hyp h)) (ASSUME t) t_hyps in
  let _ = n in
  let nargs = (length xvs) / 2 in
  let xs = fst (chop_list nargs xvs) and vs = snd (chop_list nargs xvs) in
  let args = map2 (fun (x,v) th -> (x,v,th)) (zip xs vs) (fst (chop_list nargs hyp_ths)) in
  let th = cfAppLib_prove_app p ar args in
  let th = if hyps_tm = `T` then DISCH t th else DISCH t (DISCH hyps_tm th) in
  let th = GENL xvs th in
  EQ_MP (ALPHA (concl th) goal) th;;

let app_of_Arrow_rule (ffi_ty:hol_type) (thm:thm) =
  let thm' = DISCH_ALL thm in
  let rule_thm = cfAppLib_prove_rule (mk_app_of_Arrow_goal ffi_ty (concl thm')) in
  CONV_RULE (cfHeapsBaseLib_bool_ss_conv [ml_PRECONDITION_def; ml_Eq_def])
    (MATCH_MP rule_thm thm');;
