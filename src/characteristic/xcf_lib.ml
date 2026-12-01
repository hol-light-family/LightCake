(* ========================================================================= *)
(* xcf_lib: port of HOL4 characteristic/xcf.sml (CakeML v3479), the xcf      *)
(* tactic: a goal app p f xs H Q about a closure constant f (a NAME_v of the  *)
(* program state, defined as Closure or Recclosure) becomes the             *)
(* characteristic formula of the closure's body, cf_cf p body env' H Q,     *)
(* unfolded by cf_cf_def (cf_cleanup_conv), e.g. cf_let (SOME x) (cf_app p   *)
(* ..) (cf_var ..) env' H Q.  With HOL4's cfTacticsBaseLib fetch_v and      *)
(* fetch_def (the closure constant and its definition for a CakeML name     *)
(* "Mod.f" in a program state), which xcf uses.                              *)
(*                                                                           *)
(* HOL4's algorithm step by step: app_of_cf / app_rec_of_cf of cf.ml,       *)
(* instantiated and their side conditions evaluated, the closure rewritten   *)
(* into naryClosure / naryRecclosure form, the environment of a recursive    *)
(* closure simplified back to the closure constants, then HOL4's irule and   *)
(* cf_cleanup_conv with the STOP trick of xcf.ml (the environment, the pre-  *)
(* and the postcondition are not evaluated).  Differences, forced by HOL     *)
(* Light:                                                                     *)
(* - HOL4's computeLib compsets are Mlp_compute compsets (ml_parseLib.ml)    *)
(*   with the same rules: HOL4's listLib.list_compset is the bool rules,    *)
(*   numeral arithmetic, equality of literals and constructors (MLP_EQ_CONV) *)
(*   and the list equations of xcf_lib_list_rws; computeLib.Tys [ty] adds   *)
(*   the case equations of ty; stringLib/mlstringLib's compsets are         *)
(*   MLP_EQ_CONV on strings and mlstrings.                                   *)
(* - HOL4's irule is cf_irule: MATCH_MP_TAC (or MATCH_ACCEPT_TAC) of HOL4's *)
(*   IRULE_CANON form (evarsConseqConvLib_IRULE_CANON, with HOL4's order of  *)
(*   the antecedents: cfHol4TermOrder); the kit's IRULE orders them by HOL   *)
(*   Light's constant names in HOL4 mode, and splits the new goal's          *)
(*   conjunctions in legacy mode.                                            *)
(* - fetch_v name st: HOL4 parses name with the PEG parser only to split    *)
(*   "Mod.f" into Long "Mod" (Short "f"); here the string is split at the    *)
(*   dots.  The lookup is ml_progLib's nsLookup_conv in the environment of   *)
(*   the state (HOL4: REWRITE_CONV [nsLookup_merge_env] THENC EVAL).        *)
(* - HOL4's ERR is xcf_lib_ERR (a Failure); HOL4's infix THENCC is the      *)
(*   prefix function THENCC (ConseqConv's lenient CC_THEN_CONSEQ_CONV).      *)
(* ========================================================================= *)

needs "characteristic/cf.ml";;
needs "characteristic/xcf.ml";;
needs "characteristic/cfSyntax.ml";;
needs "characteristic/cfAppSyntax.ml";;
needs "hol4/ConseqConv.ml";;
needs "characteristic/cfTacticsBaseLib.ml";;
needs "characteristic/evarsConseqConvLib.ml";;
needs "characteristic/cfHeapsBaseSyntax.ml";;
needs "translator/ml_progLib.ml";;
needs "translator/ml_parseLib.ml";;

type_invention_error := true;;

let THENCC (l:conseq_conv) (r:conseq_conv) = CC_THEN_CONSEQ_CONV l r;;

let xcf_lib_ERR (msg:string) = Failure ("xcf: " ^ msg);;

(* ------------------------------------------------------------------------- *)
(* HOL4's irule (Tactic.irule): IRULE_CANON, then MATCH_MP_TAC, or           *)
(* MATCH_ACCEPT_TAC when no antecedent is left; one new goal, the            *)
(* (canonical) antecedent, conjunctions included                             *)
(* ------------------------------------------------------------------------- *)

let cf_irule (th:thm) : tactic =
  let th' = evarsConseqConvLib_IRULE_CANON th in
  if is_imp (snd (strip_forall (concl th'))) then MATCH_MP_TAC th'
  else MATCH_ACCEPT_TAC th';;

(* ------------------------------------------------------------------------- *)
(* Compsets (HOL4 computeLib.compset_conv)                                   *)
(* ------------------------------------------------------------------------- *)

(* HOL4 listLib.list_rws: the list equations with HOL Light names (EVERY is *)
(* ALL, EXISTS is EX, FOLDR is ITLIST); clauses on SUC are turned into a    *)
(* conditional on the numeral (mlp_prep_thm)                                 *)
let xcf_lib_list_rws =
  map mlp_prep_thm
    [ALL_DISTINCT; APPEND; EL; ALL; EX; FILTER; FLAT; ITLIST; HD; LENGTH; MAP;
     MEM; NULL; REVERSE; TL; case_def "list"];;

(* a compset: HOL4 list_compset (bool, numerals, equality of literals and   *)
(* constructors, the list equations) extended with ths and the skips        *)
let xcf_lib_compset (ths:thm list) (skips:(term * int option) list) =
  let cs = mlp_new_compset (xcf_lib_list_rws @ ths) in
  List.iter (fun (c,k) -> Mlp_compute.set_skip cs c k) skips;
  cs;;

(* the case equations of the given types (HOL4 computeLib.Tys) *)
let xcf_lib_tys (tys:string list) = map case_def tys;;

(* HOL4 pairLib.add_pair_compset *)
let xcf_lib_pair_rws = [FST; SND; case_def "prod"];;

(* a conversion from a compset made when first used *)
let xcf_lib_lazy_conv (mk:unit -> Mlp_compute.compset) : conv =
  let r = ref None in
  fun tm ->
    let cs = match !r with
        Some cs -> cs
      | None -> let cs = mk () in r := Some cs; cs in
    Mlp_compute.CBV_CONV cs tm;;

(* ------------------------------------------------------------------------- *)
(* Terms                                                                     *)
(* ------------------------------------------------------------------------- *)

let naryClosure_tm = mk_const("naryClosure",[]);;
let naryRecclosure_tm = mk_const("naryRecclosure",[]);;
let find_recfun_tm = mk_const("find_recfun",[]);;
let letrec_pull_params_tm = mk_const("letrec_pull_params",[]);;
let local_tm = mk_const("cf_local",[]);;
let STOP_tm = mk_const("STOP",[]);;

(* ------------------------------------------------------------------------- *)
(* General destructors                                                       *)
(* ------------------------------------------------------------------------- *)

(* HOL4 list_dest_comb: [f; x1; ..; xn] *)
let list_dest_comb (tm:term) = let f,xs = strip_comb tm in f :: xs;;

(* HOL4 list_dest_forall: the bound variables, outermost first *)
let list_dest_forall (tm:term) = fst (strip_forall tm);;

(* ------------------------------------------------------------------------- *)
(* Destructors                                                               *)
(* ------------------------------------------------------------------------- *)

let xcf_lib_same_const (c:term) (t:term) =
  is_const t && fst (dest_const t) = fst (dest_const c);;

let dest_naryClosure (tm:term) =
  match list_dest_comb tm with
    [f; env; vs; bod] when xcf_lib_same_const naryClosure_tm f -> (env, vs, bod)
  | _ -> failwith "dest_naryClosure";;

let is_naryClosure = can dest_naryClosure;;

let dest_naryRecclosure (tm:term) =
  match list_dest_comb tm with
    [f; env; naryfuns; g] when xcf_lib_same_const naryRecclosure_tm f -> (env, naryfuns, g)
  | _ -> failwith "dest_naryRecclosure";;

let is_naryRecclosure = can dest_naryRecclosure;;

(* ------------------------------------------------------------------------- *)
(* cf_cleanup_conv: cf_cf p e env H Q unfolded by cf_cf_def, e.g.            *)
(* cf_cf p (Var v) env H Q becomes cf_var v env H Q.  The environment and    *)
(* the pre- and postcondition are protected by STOP STOP (not evaluated),   *)
(* the inner characteristic formulae \env H Q. cf_cf p e (STOP STOP env)    *)
(* ... are eta-reduced back to cf_cf p e at the end (HOL4's PATH_CONV "lll" *)
(* of REWRITE_CONV [ETA_THM]).                                               *)
(* ------------------------------------------------------------------------- *)

let xcf_lib_cleanup_cs_conv =
  xcf_lib_lazy_conv (fun () ->
    xcf_lib_compset
      ([is_bound_Fun_def; cf_Fun_body_def; dest_opapp_def; cf_STOP_rewrite] @
       xcf_lib_tys ["option"; "exp"; "op"; "v"; "pat"; "word_size"] @
       xcf_lib_pair_rws)
      [STOP_tm, Some 1]);;

let cf_cleanup_conv : conv =
  ONCE_REWRITE_CONV [cf_STOP_thm] THENC
  xcf_lib_cleanup_cs_conv THENC
  ONCE_REWRITE_CONV [STOP_def] THENC
  PATH_CONV "lll" (REWRITE_CONV [ETA_THM]);;

(* ------------------------------------------------------------------------- *)
(* xcf                                                                       *)
(* ------------------------------------------------------------------------- *)

(* HOL4 LIST_EVAL_CONV: proves a list fact by evaluation to T *)
let xcf_lib_list_eval_cs_conv = xcf_lib_lazy_conv (fun () -> xcf_lib_compset [] []);;

let LIST_EVAL_CONV (tm:term) = EQT_ELIM (xcf_lib_list_eval_cs_conv tm);;

(* HOL4 MP_CONV conv th: th = |- A ==> B, A proved by conv *)
let xcf_lib_MP_CONV (conv:term->thm) (th:thm) =
  let a,_ = dest_imp (concl th) in MP th (conv a);;

(* the type variables of a theorem of cf.ml renamed apart from those of a   *)
(* goal term, then the theorem instantiated (HOL4 SPECL on the theorem's    *)
(* own 'ffi, here ISPECL of all its variables, p included)                  *)
let xcf_lib_ispecl (tms:term list) (th:thm) = ISPECL tms th;;

let nary_clos_app_cconv (tm:term) =
  let (p, nc, xs, h, q) = dest_app tm in
  let (env, ns, bod) = dest_naryClosure nc in
  let th = xcf_lib_ispecl [p; ns; env; bod; xs; h; q] app_of_cf in
  let th = xcf_lib_MP_CONV LIST_EVAL_CONV th in
  let th = xcf_lib_MP_CONV LIST_EVAL_CONV th in
  th;;

(* HOL4 nary_fun_conv: Fun v1 (Fun v2 .. b) = naryFun [v1; v2; ..] b *)
let naryFun_tm = mk_const("naryFun",[]);;

let mk_naryFun (ns:term) (bod:term) = list_mk_icomb "naryFun" [ns; bod];;

let nary_fun_conv (tm:term) =
  let rec build acc t =
    match (try Some (dest_comb t) with Failure _ -> None) with
      Some (Comb(Const("Fun",_),n), e) -> build (n :: acc) e
    | _ -> mk_naryFun (mk_list (rev acc, `:mlstring`)) t in
  let rhs_tm = build [] tm in
  let th = REWRITE_CONV [naryFun_def] rhs_tm in
  if aconv (rhs (concl th)) tm then SYM th else failwith "nary_fun_conv";;

let nary_clos_conv : conv =
  RAND_CONV nary_fun_conv THENC REWR_CONV (GSYM naryClosure_def);;

(* HOL4 PATH_CONV "lllr" on app p f xs H Q: the closure f *)
let xcf_lib_lllr (c:conv) = PATH_CONV "lllr" c;;

let xcf_closure_conv (defth:thm) : conseq_conv =
  THENCC (THENCC (xcf_lib_lllr (REWR_CONV defth))
                 (xcf_lib_lllr nary_clos_conv))
         nary_clos_app_cconv;;

(* HOL4 find_recfun_conv: find_recfun f (letrec_pull_params funs) *)
let find_recfun_conv =
  xcf_lib_lazy_conv (fun () ->
    xcf_lib_compset
      ([ALOOKUP_def; cf_Fun_body_def; cf_Fun_params_def; letrec_pull_params_def;
        find_recfun_ALOOKUP] @ xcf_lib_tys ["option"])
      []);;

(* HOL4 LIST_EVAL_CONV2: ALL_DISTINCT, MEM, MAP on lists of names *)
let LIST_EVAL_CONV2 =
  xcf_lib_lazy_conv (fun () -> xcf_lib_compset xcf_lib_pair_rws []);;

let nary_recclos_app_cconv (tm:term) =
  let (p, nc, xs, h, q) = dest_app tm in
  let (env, lpp_funs, f) = dest_naryRecclosure nc in
  let funs = rand lpp_funs in
  (* compute find_recfun f (letrec_pull_params funs) *)
  let fth = find_recfun_conv (list_mk_icomb "find_recfun" [f; lpp_funs]) in
  let (vs, bod) =
    try dest_pair (rand (rhs (concl fth)))
    with Failure _ -> raise (xcf_lib_ERR "frf lpp lookup failed") in
  let th = xcf_lib_ispecl [p; f; vs; bod; funs; xs; env; h; q] app_rec_of_cf in
  let th = xcf_lib_MP_CONV LIST_EVAL_CONV th in
  let th = xcf_lib_MP_CONV LIST_EVAL_CONV th in
  let th = xcf_lib_MP_CONV (fun t -> EQT_ELIM (LIST_EVAL_CONV2 t)) th in
  let th = MP th fth in
  (* the names argument of extend_env_rec *)
  CONV_RULE (PATH_CONV "lrllrllll" LIST_EVAL_CONV2) th;;

(* HOL4 xcf_recclosure_conv defs: the closure rewritten with its definition *)
(* into naryRecclosure form, app_rec_of_cf, the environment of the cf term  *)
(* simplified (list_ss with letrec_pull_params_repack and the definitions   *)
(* backwards: the closures become their constants again)                    *)
let xcf_recclosure_conv (defs:thm list) (tm:term) =
  let cnv1 = REWR_CONV (GSYM letrec_pull_params_repack) in
  let cnv2 =
    CAKE_SIMPLIFY_CONV (basic_ss [])
      ([MAP; letrec_pull_params_repack] @ xcf_lib_pair_rws @ map GSYM defs) in
  let th1 =
    (EVERY_CONV (map (fun th -> TRY_CONV (xcf_lib_lllr (REWR_CONV th))) defs) THENC
     xcf_lib_lllr cnv1) tm in
  let th2 = nary_recclos_app_cconv (rhs (concl th1)) in
  (* the environment of the cf term *)
  let th3 = CONV_RULE (PATH_CONV "lrllr" cnv2) th2 in
  CONV_RULE (RAND_CONV (REWR_CONV (SYM th1))) th3;;

(* the checks of HOL4's xcf_cconv and xcfs_cconv *)
let xcf_lib_check_app (tm:term) =
  let (ptm, defn, _, _, _) =
    try dest_app tm with Failure _ -> raise (xcf_lib_ERR "Not an app") in
  if not (is_ffi_proj (type_of ptm)) then
    raise (xcf_lib_ERR (string_of_term ptm ^ " must have type :'ffi ffi_proj"));
  defn;;

let xcf_cconv (defth:thm) (tm:term) =
  let defn = xcf_lib_check_app tm in
  if not (lhs (concl defth) = defn) then
    raise (xcf_lib_ERR ("theorem does not define " ^ string_of_term defn));
  let vtm = rhs (concl defth) in
  if is_comb vtm && is_const (fst (strip_comb vtm)) &&
     fst (dest_const (fst (strip_comb vtm))) = "Recclosure"
  then xcf_recclosure_conv [defth] tm
  else xcf_closure_conv defth tm;;

let xcfs_cconv (defs:thm list) (tm:term) =
  let defn = xcf_lib_check_app tm in
  if not (exists (fun th -> lhs (concl th) = defn) defs) then
    raise (xcf_lib_ERR ("none of the theorems define " ^ string_of_term defn));
  xcf_recclosure_conv defs tm;;

let xcf_with_def (defth:thm) : tactic = fun (_,tm as g) ->
  (cf_irule (xcf_cconv defth tm) THEN CONV_TAC cf_cleanup_conv) g;;

let xcf_with_defs (defs:thm list) : tactic = fun (_,tm as g) ->
  (cf_irule (xcfs_cconv defs tm) THEN CONV_TAC cf_cleanup_conv) g;;

(* ------------------------------------------------------------------------- *)
(* HOL4 cfTacticsBaseLib fetch_v, fetch_def                                  *)
(* ------------------------------------------------------------------------- *)

(* "Mod1.Mod2.f" as Long "Mod1" (Long "Mod2" (Short "f")); HOL4 parses the *)
(* name as a CakeML expression and takes its variable, so "op !" and        *)
(* "op :=" name the identifiers ! and := (the prefix op is dropped here)    *)
let xcf_lib_ident_of_string (name:string) =
  let name = String.trim name in
  let name =
    if String.length name > 3 && String.sub name 0 3 = "op " then
      String.trim (String.sub name 3 (String.length name - 3))
    else name in
  let parts = String.split_on_char '.' name in
  let mk s = ml_prog_mk_mlstring s in
  let rec go l =
    match l with
      [] -> failwith "fetch_v: empty name"
    | [f] -> mk_icomb (`Short:mlstring->(mlstring,mlstring)id`, mk f)
    | m::rest -> mk_icomb (mk_icomb (`Long:mlstring->(mlstring,mlstring)id->(mlstring,mlstring)id`, mk m), go rest) in
  go parts;;

let fetch_v (name:string) (st:ml_prog_state) =
  let env = ml_prog_get_env st in
  let ident = xcf_lib_ident_of_string name in
  let tm = list_mk_icomb "nsLookup" [mk_icomb (`sem_env_v:v sem_env->(mlstring,mlstring,v)namespace`, env); ident] in
  let th = (REWRITE_CONV [nsLookup_merge_env] THENC TRY_CONV nsLookup_conv THENC
            ML_PROG_EVAL_CONV) tm in
  let r = rhs (concl th) in
  match r with
    Comb(Const("SOME",_),v) -> v
  | _ -> failwith ("fetch_v: no value for " ^ name);;

let fetch_def (name:string) (st:ml_prog_state) =
  let v = fetch_v name st in
  try find (fun th -> aconv v (lhs (concl th))) (ml_prog_get_v_defs st)
  with Failure _ -> failwith ("fetch_def: no definition of " ^ name);;

let xcf (name:string) (st:ml_prog_state) : tactic = xcf_with_def (fetch_def name st);;

let xcfs (names:string list) (st:ml_prog_state) : tactic =
  xcf_with_defs (map (fun n -> fetch_def n st) names);;
