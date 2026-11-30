(* ========================================================================= *)
(* cfDiv_part2_p1: part 1 of the theory part of HOL4                         *)
(* characteristic/cfDivScript.sml (CakeML v3479), HOL4 lines 1-2466: the     *)
(* repeat function and the corresponding lemma used to prove                 *)
(* non-termination of programs in cf; this part has the tailrec approach    *)
(* (mk_single_app, the tailrec divergence lemmas, IMP_app_POSTd_old) and    *)
(* the start of the repeat approach (cause_type_error, make_single_app).    *)
(* The code part (the repeat declaration) is characteristic/cfDiv.ml        *)
(* (decision D2); characteristic/cfDiv_part2.ml loads both theory parts.     *)
(* ========================================================================= *)

needs "characteristic/cfDiv.ml";;
needs "hol4/set_sep.ml";;
needs "hol4/libext.ml";;
needs "translator/ml_translator.ml";;
needs "semantics/semanticPrimitives.ml";;
needs "characteristic/cfHeapsBase.ml";;
needs "characteristic/cfHeaps.ml";;
needs "characteristic/cfStore.ml";;
needs "characteristic/cfNormalise.ml";;
needs "characteristic/cfApp.ml";;
needs "semantics/evaluate.ml";;
needs "characteristic/cf.ml";;
needs "characteristic/cfHeapsBaseLib.ml";;
needs "characteristic/cfTacticsBaseLib.ml";;
needs "characteristic/cfTacticsLib.ml";;

type_invention_error := true;;
cake_hol4_case_names ();;

(* HOL4's header: temp_delsimps ["NORMEQ_CONV"] is a no-op here (the kit    *)
(* does not adopt HOL4's NORMEQ_ss: decision D5, a documented difference,    *)
(* doc/CONVENTIONS.md, Proofs); diminish_srw_ss ["ABBREV"] and the trace     *)
(* BasicProvers.var_eq_old have no kit counterpart (no step below needs     *)
(* them).  HOL4's option monad syntax (do .. od) is written with OPTION_BIND; *)
(* HOL4's st.clock is state_clock st, env.v is sem_env_v env, env with v := *)
(* x is sem_env_v_fupd (combin_K x) env, the mlstring literal of x is        *)
(* implode "x".  Helper lemmas that are not HOL4 theorems are DIV1AUX_.      *)

(* -- general set up -- *)

let POSTd_eq = prove
 (`(POSTd) (Q:io_event llist->bool) (r:res) (h:heap) <=>
   ?io1. r = cf_Div io1 /\ Q io1 /\ set_sep_emp h`,
  CASES_ON `r:res` THEN RFS[POSTd_def; POST_def; set_sep_cond_def; set_sep_emp_def] THEN
  EQ_TAC THEN RW[]);;

(* HOL4's append_prog is cfDiv_append_prog of characteristic/cfDiv.ml *)

let DIV1AUX_exp_size_def = REWRITE_RULE (size_aux_eqs "exp") (type_size_def "exp");;

let dest_opapp_exp_size = prove
 (`!tm f arg. dest_opapp tm = SOME(f,arg)
   ==> list_size exp_size arg < exp_size tm`,
  MATCH_MP_TAC dest_opapp_ind THEN RW[dest_opapp_def] THEN EVERY_CASE_TAC THEN
  GVS[list_size_append; DIV1AUX_exp_size_def; ARITH_ss]);;

let dest_opapp_eq_nil_IMP = prove
 (`dest_opapp exp = SOME (f,[]) ==> F`,
  CASES_ON `exp:exp` THEN
  RFS[dest_opapp_def] THEN
  RENAME1 "App op exps" THEN
  CASES_ON `op:op` THEN CASES_ON `exps:exp list` THEN
  RFS[dest_opapp_def] THEN
  EVERY_CASE_TAC THEN RFS[] THEN STRIP_TAC);;

let dest_opapp_eq_single_IMP = prove
 (`dest_opapp (App op exps) = SOME (f,[arg]) ==> op = Opapp /\ exps = [f; arg]`,
  CASES_ON `op:op` THEN CASES_ON `exps:exp list` THEN
  RFS[dest_opapp_def] THEN
  (* LIST_EQ_ss: opt-in in the kit, in HOL4's srw_ss (documented difference) *)
  EVERY_CASE_TAC THEN RFS[LIST_EQ_ss] THEN STRIP_TAC THEN
  HOL4_RVEQ_TAC THEN RENAME1 "dest_opapp exp" THEN
  CASES_ON `exp:exp` THEN RFS[dest_opapp_def] THEN
  RENAME1 "App op exps" THEN
  CASES_ON `op:op` THEN CASES_ON `exps:exp list` THEN
  RFS[dest_opapp_def] THEN
  EVERY_CASE_TAC THEN RFS[]);;

let nsLookup_build_rec_env_fresh = prove
 (`!funs (env:v sem_env) env' fname.
     ALL (\x. ~(fname = x)) (MAP FST funs)
     ==>
     nsLookup (build_rec_env funs env' (sem_env_v env)) (Short fname) =
     nsLookup (sem_env_v env) (Short fname)`,
  QSUFFICES_BY
   "!(funs:(mlstring#mlstring#exp)list) funs' (env:v sem_env) env' fname.
      ALL (\\x. ~(fname = x)) (MAP FST funs) ==>
      nsLookup
        (ITLIST (\\fxe env''. match fxe with
                    (f,x,e) -> nsBind f (Recclosure env' (funs':(mlstring#mlstring#exp)list) f) env'')
           funs (sem_env_v env)) (Short fname) = nsLookup (sem_env_v env) (Short fname)"
    (RW[build_rec_env_def]) THEN
  (* HOL4: fs[ELIM_UNCURRY]; the port's build_rec_env takes the triple with a *)
  (* match (pair_CASE), not a paired lambda: split the triple instead          *)
  HOL4_INDUCT_TAC THEN RW[build_rec_env_def] THEN
  PAIR_CASES_ON `h:mlstring#mlstring#exp` THEN RFS[]);;

let nsLookup_alist_to_ns_fresh = prove
 (`!l fname.
     ALL (\x. ~(fname = x)) (MAP FST l)
     ==>
     nsLookup (alist_to_ns (l:(N#V)list):(M,N,V)namespace) (Short fname) = NONE`,
  RFS[alist_to_ns_def; nsLookup_def; ALOOKUP_NONE; EVERY_MEM]);;

(* -- tailrec -- *)

(* HOL4 val tailrec_clos, tailrec_body *)
let cfDiv_tailrec_clos = rand (rand (rator (process_topdecs {|
  fun tailrec f x =
    case f x of
      Inl x => tailrec f x
    | Inr y => y;
  |})));;

let cfDiv_tailrec_body = rand (rand (rand (rand (rator cfDiv_tailrec_clos))));;

(* HOL4's ^tailrec_clos and ^tailrec_body: the variables tailrec_clos and   *)
(* tailrec_body of a quotation replaced by these terms                      *)
let cfDiv_tailrec_subst tm =
  vsubst [cfDiv_tailrec_clos, `tailrec_clos:(mlstring#mlstring#exp)list`;
          cfDiv_tailrec_body, `tailrec_body:exp`] tm;;

let mk_inl_def = cake_def
  `mk_inl e =
     Let (SOME (implode "x")) e (Con (SOME (Short (implode "Inl"))) [Var (Short (implode "x"))])`;;

let mk_inr_def = cake_def
  `mk_inr e =
     Let (SOME (implode "x")) e (Con (SOME (Short (implode "Inr"))) [Var (Short (implode "x"))])`;;

(* termination: the size measures, and for the call on the argument of an  *)
(* application dest_opapp_exp_size                                          *)
let DIV1AUX_TERM_TAC : tactic =
  REPEAT STRIP_TAC THEN
  (TERM_TAC ORELSE
   (RVEQ_TAC THEN FIRST_ASSUM(MP_TAC o MATCH_MP dest_opapp_exp_size) THEN TERM_TAC));;

let mk_single_app_def = cake_def_wf_clauses
  `inv_image (<) (\x:((mlstring)option#bool#exp)+(((mlstring)option#bool#(exp)list)+
                     (((mlstring)option#bool#(pat#exp)list)+
                      ((mlstring)option#bool#(mlstring#mlstring#exp)list))).
     match x with
       INL (t,x,e) -> exp_size e
     | INR (INL (t,x,es)) -> list_size exp_size es
     | INR (INR (INL (t,x,pes))) -> list_size (pair_size ast_pat_size exp_size) pes
     | INR (INR (INR (t,x,funs))) ->
         list_size (pair_size mlstring_size (pair_size mlstring_size exp_size)) funs)`
  DIV1AUX_TERM_TAC
  [`(mk_single_app:(mlstring)option->bool->exp->(exp)option) fname allow_fname (Raise e) =
      OPTION_BIND (mk_single_app fname F e) (\e. SOME (Raise e))`;
   `(mk_single_app:(mlstring)option->bool->exp->(exp)option) fname allow_fname (Handle e pes) =
      OPTION_BIND (mk_single_app fname F e) (\e.
      OPTION_BIND (mk_single_appps fname allow_fname pes) (\pes.
      if allow_fname then SOME (Handle (mk_inr e) pes) else SOME (Handle e pes)))`;
   `(mk_single_app:(mlstring)option->bool->exp->(exp)option) fname allow_fname (Lit l) =
      if allow_fname then SOME (mk_inr (Lit l)) else SOME (Lit l)`;
   `(mk_single_app:(mlstring)option->bool->exp->(exp)option) fname allow_fname (Con c es) =
      OPTION_BIND (mk_single_apps fname F es) (\es.
      if allow_fname then SOME (mk_inr (Con c es)) else SOME (Con c es))`;
   `(mk_single_app:(mlstring)option->bool->exp->(exp)option) fname allow_fname (Var (Short v)) =
      if SOME v = fname then NONE
      else if allow_fname then SOME (mk_inr (Var (Short v)))
      else SOME (Var (Short v))`;
   `(mk_single_app:(mlstring)option->bool->exp->(exp)option) fname allow_fname (Var v) =
      if allow_fname then SOME (mk_inr (Var v)) else SOME (Var v)`;
   `(mk_single_app:(mlstring)option->bool->exp->(exp)option) fname allow_fname (Fun x e) =
      let fname' = if SOME x = fname then NONE else fname in
      OPTION_BIND (mk_single_app fname' F e) (\e.
      if allow_fname then SOME (mk_inr (Fun x e)) else SOME (Fun x e))`;
   `(mk_single_app:(mlstring)option->bool->exp->(exp)option) fname allow_fname (Log lop e1 e2) =
      OPTION_BIND (mk_single_app fname F e1) (\e1.
      OPTION_BIND (mk_single_app fname F e2) (\e2.
      if allow_fname then SOME (mk_inr (Log lop e1 e2)) else SOME (Log lop e1 e2)))`;
   `(mk_single_app:(mlstring)option->bool->exp->(exp)option) fname allow_fname (If e1 e2 e3) =
      OPTION_BIND (mk_single_app fname F e1) (\e1.
      OPTION_BIND (mk_single_app fname allow_fname e2) (\e2.
      OPTION_BIND (mk_single_app fname allow_fname e3) (\e3.
      SOME (If e1 e2 e3))))`;
   `(mk_single_app:(mlstring)option->bool->exp->(exp)option) fname allow_fname (Mat e pes) =
      OPTION_BIND (mk_single_app fname F e) (\e.
      OPTION_BIND (mk_single_appps fname allow_fname pes) (\pes.
      SOME (Mat e pes)))`;
   `(mk_single_app:(mlstring)option->bool->exp->(exp)option) fname allow_fname (Tannot e ty) =
      OPTION_BIND (mk_single_app fname allow_fname e) (\e. SOME (Tannot e ty))`;
   `(mk_single_app:(mlstring)option->bool->exp->(exp)option) fname allow_fname (Lannot e l) =
      OPTION_BIND (mk_single_app fname allow_fname e) (\e. SOME (Lannot e l))`;
   `(mk_single_app:(mlstring)option->bool->exp->(exp)option) fname allow_fname (Let NONE e1 e2) =
      OPTION_BIND (mk_single_app fname F e1) (\e1.
      OPTION_BIND (mk_single_app fname allow_fname e2) (\e2.
      SOME (Let NONE e1 e2)))`;
   `(mk_single_app:(mlstring)option->bool->exp->(exp)option) fname allow_fname (Let (SOME x) e1 e2) =
      let fname' = if SOME x = fname then NONE else fname in
      OPTION_BIND (mk_single_app fname F e1) (\e1.
      OPTION_BIND (mk_single_app fname' allow_fname e2) (\e2.
      SOME (Let (SOME x) e1 e2)))`;
   `(mk_single_app:(mlstring)option->bool->exp->(exp)option) fname allow_fname (Letrec recfuns e) =
      let fname' = if EX ((=) fname o SOME) (MAP FST recfuns) then NONE else fname in
      OPTION_BIND (mk_single_appr fname' F recfuns) (\recfuns.
      OPTION_BIND (mk_single_app fname' allow_fname e) (\e.
      SOME (Letrec recfuns e)))`;
   `(mk_single_app:(mlstring)option->bool->exp->(exp)option) fname allow_fname (App op es) =
      match dest_opapp (App op es) with
        SOME (Var (Short f),[arg]) ->
          if SOME f = fname then
            if allow_fname then
              OPTION_BIND (mk_single_app fname F arg) (\arg. SOME (mk_inl arg))
            else NONE
          else
            OPTION_BIND (mk_single_app fname F arg) (\arg.
            if allow_fname then SOME (mk_inr (App op [Var (Short f); arg]))
            else SOME (App op [Var (Short f); arg]))
      | _ ->
          OPTION_BIND (mk_single_apps fname F es) (\es.
          if allow_fname then SOME (mk_inr (App op es)) else SOME (App op es))`;
   `(mk_single_apps:(mlstring)option->bool->(exp)list->((exp)list)option) fname allow_fname
      (CONS e es) =
      OPTION_BIND (mk_single_app fname allow_fname e) (\e.
      OPTION_BIND (mk_single_apps fname allow_fname es) (\es.
      SOME (CONS e es)))`;
   `(mk_single_apps:(mlstring)option->bool->(exp)list->((exp)list)option) fname allow_fname [] =
      SOME []`;
   `(mk_single_appps:(mlstring)option->bool->(pat#exp)list->((pat#exp)list)option) fname
      allow_fname (CONS (p,e) pes) =
      let fname' = if EX ((=) fname o SOME) (pat_bindings p) then NONE else fname in
      OPTION_BIND (mk_single_app fname' allow_fname e) (\e.
      OPTION_BIND (mk_single_appps fname allow_fname pes) (\pes.
      SOME (CONS (p,e) pes)))`;
   `(mk_single_appps:(mlstring)option->bool->(pat#exp)list->((pat#exp)list)option) fname
      allow_fname [] = SOME []`;
   `(mk_single_appr:(mlstring)option->bool->(mlstring#mlstring#exp)list->
                    ((mlstring#mlstring#exp)list)option) fname allow_fname
      (CONS (f,x,e) recfuns) =
      let fname' = if SOME x = fname then NONE else fname in
      OPTION_BIND (mk_single_app fname allow_fname e) (\e.
      OPTION_BIND (mk_single_appr fname allow_fname recfuns) (\recfun.
      SOME (CONS (f,x,e) recfuns)))`;
   `(mk_single_appr:(mlstring)option->bool->(mlstring#mlstring#exp)list->
                    ((mlstring#mlstring#exp)list)option) fname allow_fname [] = SOME []`];;

let mk_single_app_ind = cake_ind "mk_single_app";;

(* HOL4's second clause mk_stepfun_closure _ _ _ _ = NONE is an inaccessible *)
(* row (covered by the first), which HOL4's Define ignores                  *)
let mk_stepfun_closure_def = cake_def
  `mk_stepfun_closure env fname farg fbody =
     OPTION_BIND (mk_single_app (SOME fname) T fbody) (\gbody.
     SOME (let benv = build_rec_env [(fname,farg,fbody)] env (sem_env_v env) in
           Closure (sem_env_v_fupd (combin_K benv) env) farg gbody))`;;

let mk_tailrec_closure_def = cake_def (cfDiv_tailrec_subst
  `(mk_tailrec_closure (Recclosure env [(fname,farg,fbody)] name2) =
      OPTION_BIND (mk_stepfun_closure env fname farg fbody) (\gclosure.
      SOME (Closure (sem_env_v_fupd (combin_K (nsBind fname gclosure (sem_env_v env))) env) farg
             (App Opapp
                [App Opapp
                   [Letrec tailrec_clos (Var (Short (implode "tailrec")));
                    Var (Short fname)];
                 Var (Short farg)])))) /\
   (mk_tailrec_closure _ = NONE)`);;

(* HOL4 [local] *)
let mk_single_app_F_unchanged_gen = prove
 (`(!fname allow_fname e e'. mk_single_app fname allow_fname e = SOME e'
               /\ allow_fname = F ==> e = e') /\
   (!fname allow_fname es es'. mk_single_apps fname allow_fname es = SOME es'
               /\ allow_fname = F ==> es = es') /\
   (!fname allow_fname pes pes'. mk_single_appps fname allow_fname pes = SOME pes'
                /\ allow_fname = F ==> pes = pes') /\
   (!fname allow_fname recfuns recfuns'. mk_single_appr fname allow_fname recfuns = SOME recfuns'
                /\ allow_fname = F ==> recfuns = recfuns')`,
  MATCH_MP_TAC mk_single_app_ind THEN
  RW[mk_single_app_def] THEN RFS[] THEN
  EVERY_CASE_TAC THEN RFS[] THEN FS[] THEN
  FIRST_X_ASSUM DRULE THEN SIMP[] THEN
  IMP_RES_TAC dest_opapp_eq_single_IMP THEN
  RFS[]);;

(* HOL4: SIMP_RULE std_ss [] mk_single_app_F_unchanged_gen (the kit's      *)
(* std_ss is HOL4's; the result is                                          *)
(*   (!fname e e'. mk_single_app fname F e = SOME e' ==> e = e') /\ ..)     *)
let mk_single_app_F_unchanged =
  CONV_RULE (CAKE_SIMPLIFY_CONV std_ss []) mk_single_app_F_unchanged_gen;;

(* HOL4's mk_inr_res and mk_inl_res are polymorphic in the type of the     *)
(* errors (A here)                                                          *)
let mk_inr_res_def = cake_def
  `(mk_inr_res (Rval vs:((v)list,A)result) =
      Rval (MAP (\v. Conv (SOME (TypeStamp (implode "Inr") 4)) [v]) vs)) /\
   (mk_inr_res res = res)`;;

let mk_inl_res_def = cake_def
  `(mk_inl_res (Rval vs:((v)list,A)result) =
      Rval (MAP (\v. Conv (SOME (TypeStamp (implode "Inl") 4)) [v]) vs)) /\
   (mk_inl_res res = res)`;;

let dest_inr_v_def = cake_def
  `(dest_inr_v (Conv (SOME (TypeStamp txt n)) [v]) =
      if txt = implode "Inr" /\ n = 4 then SOME v else NONE) /\
   (dest_inr_v _ = NONE)`;;

let dest_inr_v_ind = cake_ind "dest_inr_v";;

let dest_inl_v_def = cake_def
  `(dest_inl_v (Conv (SOME (TypeStamp txt n)) [v]) =
      if txt = implode "Inl" /\ n = 4 then SOME v else NONE) /\
   (dest_inl_v _ = NONE)`;;

let dest_inl_v_ind = cake_ind "dest_inl_v";;

let dest_inr_v_IMP = prove
 (`!e1 v. dest_inr_v e1 = SOME v ==> e1 = Conv (SOME (TypeStamp (implode "Inr") 4)) [v]`,
  MATCH_MP_TAC dest_inr_v_ind THEN RW[dest_inr_v_def]);;

let dest_inl_v_IMP = prove
 (`!e1 v. dest_inl_v e1 = SOME v ==> e1 = Conv (SOME (TypeStamp (implode "Inl") 4)) [v]`,
  MATCH_MP_TAC dest_inl_v_ind THEN RW[dest_inl_v_def]);;

let evaluate_inl = prove
 (CASE_TERM
  `do_con_check (sem_env_c env) (SOME (Short (implode "Inl"))) 1 = T /\
   (!v. build_conv (sem_env_c env) (SOME (Short (implode "Inl"))) [v] =
          SOME (Conv (SOME (TypeStamp (implode "Inl") 4)) [v]))
   ==> evaluate (st:(FFI)state) env [mk_inl e] =
       match evaluate st env [e] with
         (st,Rval v) -> (st,mk_inl_res (Rval v))
       | (st,rerr) -> (st,rerr)`,
  RW[evaluate_def; mk_inl_def; nsOptBind_def; nsLookup_nsBind_compute; mk_inl_res_def] THEN
  (* HOL4's PURE_TOP_CASE_TAC: the kit's TOP_CASE_TAC (a case on a pair, as  *)
  (* HOL4's; the reduction of the case it also makes is HOL4's next fs)      *)
  REPLICATE_TAC 2 (TOP_CASE_TAC THEN RFS[] THEN HOL4_RVEQ_TAC) THEN
  IMP_RES_TAC evaluate_length THEN
  RFS[LIST_LENGTH_1]);;

(* HOL4 [local]; its variables v and consname are not used (types A, B)    *)
let build_conv_check_IMP_nsLookup = prove
 (`!env const (v:A) (consname:B) stamp n.
     (!v. build_conv env (SOME const) [v] = SOME (Conv (SOME stamp) [v])) /\
     do_con_check env (SOME const) n
     ==> nsLookup env const = SOME (n,stamp)`,
  RW[build_conv_def; do_con_check_def; nsLookup_def] THEN
  EVERY_CASE_TAC THEN RFS[]);;

let evaluate_IMP_inl = prove
 (`do_con_check (sem_env_c env) (SOME (Short (implode "Inl"))) 1 = T /\
   (!v. build_conv (sem_env_c env) (SOME (Short (implode "Inl"))) [v] =
          SOME (Conv (SOME (TypeStamp (implode "Inl") 4)) [v])) /\
   evaluate (st:(FFI)state) env [e] = (st',res)
   ==> evaluate st env [mk_inl e] = (st',mk_inl_res res)`,
  RW[evaluate_def; mk_inl_def; nsOptBind_def; nsLookup_nsBind_compute] THEN
  TOP_CASE_TAC THEN RFS[mk_inl_res_def] THEN
  IMP_RES_TAC evaluate_length THEN
  RFS[LIST_LENGTH_1]);;

let evaluate_inr = prove
 (CASE_TERM
  `do_con_check (sem_env_c env) (SOME (Short (implode "Inr"))) 1 = T /\
   (!v. build_conv (sem_env_c env) (SOME (Short (implode "Inr"))) [v] =
          SOME (Conv (SOME (TypeStamp (implode "Inr") 4)) [v]))
   ==> evaluate (st:(FFI)state) env [mk_inr e] =
       match evaluate st env [e] with
         (st,Rval v) -> (st,mk_inr_res (Rval v))
       | (st,rerr) -> (st,rerr)`,
  RW[evaluate_def; mk_inr_def; nsOptBind_def; nsLookup_nsBind_compute; mk_inr_res_def] THEN
  REPLICATE_TAC 2 (TOP_CASE_TAC THEN RFS[] THEN HOL4_RVEQ_TAC) THEN
  IMP_RES_TAC evaluate_length THEN
  RFS[LIST_LENGTH_1]);;

let evaluate_IMP_inr = prove
 (`do_con_check (sem_env_c env) (SOME (Short (implode "Inr"))) 1 = T /\
   (!v. build_conv (sem_env_c env) (SOME (Short (implode "Inr"))) [v] =
          SOME (Conv (SOME (TypeStamp (implode "Inr") 4)) [v])) /\
   evaluate (st:(FFI)state) env [e] = (st',res)
   ==> evaluate st env [mk_inr e] = (st',mk_inr_res res)`,
  RW[evaluate_def; mk_inr_def; nsOptBind_def; nsLookup_nsBind_compute] THEN
  TOP_CASE_TAC THEN RFS[mk_inr_res_def] THEN
  IMP_RES_TAC evaluate_length THEN
  RFS[LIST_LENGTH_1]);;

let mk_single_appps_MAP_FST = prove
 (`!pes x b pes'.
     mk_single_appps x b pes = SOME pes' ==>
     MAP FST pes = MAP FST pes'`,
  (* HOL4's Induct leaves the head quantified (!h. ..), which FORALL_PROD    *)
  (* splits; HOL4_INDUCT_TAC frees it: SPEC_TAC quantifies it again          *)
  HOL4_INDUCT_TAC THENL [ALL_TAC; SPEC_TAC(`h:pat#exp`,`h:pat#exp`)] THEN
  RFS[mk_single_app_def; FORALL_PROD] THEN
  RW[] THEN RFS[] THEN RES_TAC THEN RFS[]);;

(* HOL4 [local] *)
let mk_single_app_NONE_evaluate = prove
 (CASE_TERM
  `(!(st:(FFI)state) env es es'. mk_single_apps NONE T es = SOME es'
     /\ do_con_check (sem_env_c env) (SOME (Short (implode "Inr"))) 1 = T
     /\ (!v. build_conv (sem_env_c env) (SOME (Short (implode "Inr"))) [v] =
            SOME (Conv (SOME (TypeStamp (implode "Inr") 4)) [v]))
     ==> evaluate st env es' =
         match evaluate st env es with
           (st',res) -> (st', mk_inr_res res)) /\
   (!(st:(FFI)state) env v pes err_v pes'. mk_single_appps NONE T pes = SOME pes'
     /\ do_con_check (sem_env_c env) (SOME (Short (implode "Inr"))) 1 = T
     /\ (!v. build_conv (sem_env_c env) (SOME (Short (implode "Inr"))) [v] =
            SOME (Conv (SOME (TypeStamp (implode "Inr") 4)) [v]))
     ==> evaluate_match st env v pes' err_v =
         match evaluate_match st env v pes err_v with
           (st',res) -> (st', mk_inr_res res))`,
  MATCH_MP_TAC evaluate_ind THEN REPEAT STRIP_TAC THEN
  (* HOL4's PURE_TOP_CASE_TAC (a case on a pair): TOP_CASE_TAC *)
  TOP_CASE_TAC THENL
   [(* Nil *)
    RFS[mk_single_app_def] THEN HOL4_RVEQ_TAC THEN RFS[evaluate_def; mk_inr_res_def];
    (* Sequence *)
    RFS[ONCE evaluate_def; mk_single_app_def] THEN
    HOL4_RVEQ_TAC THEN EVERY_CASE_TAC THEN
    RFS[] THEN HOL4_RVEQ_TAC THEN RFS[PULL_EXISTS] THEN
    REPEAT(FIRST_X_ASSUM DRULE) THEN REPEAT(DISCH_THEN DRULE) THEN REPEAT STRIP_TAC THEN
    SIMP[ONCE evaluate_def] THEN
    RFS[mk_inr_res_def] THEN
    IMP_RES_TAC evaluate_length THEN
    RFS[LIST_LENGTH_1];
    (* Lit *)
    RFS[mk_single_app_def] THEN HOL4_RVEQ_TAC THEN RFS[evaluate_IMP_inr];
    (* Raise *)
    RFS[mk_single_app_def] THEN HOL4_RVEQ_TAC THEN RFS[evaluate_IMP_inr] THEN
    RFS[evaluate_def] THEN
    IMP_RES_TAC mk_single_app_F_unchanged THEN HOL4_RVEQ_TAC THEN
    EVERY_CASE_TAC THEN RFS[] THEN HOL4_RVEQ_TAC THEN RFS[mk_inr_res_def];
    (* Handle *)
    RFS[mk_single_app_def] THEN HOL4_RVEQ_TAC THEN RFS[ONCE evaluate_def] THEN
    IMP_RES_TAC mk_single_app_F_unchanged THEN HOL4_RVEQ_TAC THEN
    EVERY_CASE_TAC THEN RFS[] THEN HOL4_RVEQ_TAC THEN
    FS[evaluate_inr] THEN RFS[mk_inr_res_def] THEN
    HOL4_RVEQ_TAC THEN RFS[] THEN IMP_RES_TAC mk_single_appps_MAP_FST THEN RFS[];
    (* Con *)
    RFS[mk_single_app_def] THEN HOL4_RVEQ_TAC THEN
    IMP_RES_TAC mk_single_app_F_unchanged THEN HOL4_RVEQ_TAC THEN RFS[evaluate_IMP_inr];
    (* Var *)
    RENAME1 "Var n" THEN CASES_ON `n:(mlstring,mlstring)id` THEN
    RFS[mk_single_app_def] THEN HOL4_RVEQ_TAC THEN RFS[evaluate_IMP_inr];
    (* Fun *)
    RFS[mk_single_app_def] THEN HOL4_RVEQ_TAC THEN
    IMP_RES_TAC mk_single_app_F_unchanged THEN HOL4_RVEQ_TAC THEN RFS[evaluate_IMP_inr];
    (* App *)
    RFS[mk_single_app_def] THEN
    REVERSE_TAC (CASES_ON `op = Opapp`) THENL
     [CASES_ON `op:op` THEN
      HOL4_RVEQ_TAC THEN RFS[dest_opapp_def] THEN
      HOL4_RVEQ_TAC THEN SIMP[evaluate_IMP_inr] THEN
      IMP_RES_TAC mk_single_app_F_unchanged THEN HOL4_RVEQ_TAC THEN
      SIMP[] THEN EVERY_CASE_TAC THEN RFS[mk_inr_res_def] THEN
      FS[] THEN IMP_RES_TAC evaluate_length THEN
      RFS[LIST_LENGTH_1] THEN HOL4_RVEQ_TAC THEN
      FS[] THEN RFS[evaluate_IMP_inr];
      ALL_TAC] THEN
    HOL4_RVEQ_TAC THEN
    CASES_ON `es:exp list` THENL
     [RFS[dest_opapp_def] THEN
      HOL4_RVEQ_TAC THEN SIMP[evaluate_IMP_inr] THEN
      IMP_RES_TAC mk_single_app_F_unchanged THEN HOL4_RVEQ_TAC THEN
      SIMP[] THEN EVERY_CASE_TAC THEN RFS[mk_inr_res_def] THEN
      FS[] THEN IMP_RES_TAC evaluate_length THEN
      RFS[LIST_LENGTH_1] THEN HOL4_RVEQ_TAC THEN
      FS[] THEN RFS[evaluate_IMP_inr];
      ALL_TAC] THEN
    RENAME1 "dest_opapp (App Opapp (CONS exp exps))" THEN
    REVERSE_TAC (CASES_ON `exps:exp list`) THENL
     [RFS[dest_opapp_def] THEN
      (* HOL4's PURE_FULL_CASE_TAC: FULL_CASE_TAC; LIST_EQ_ss (in HOL4's     *)
      (* srw_ss, opt-in in the kit) for APPEND r [h] = [h']                    *)
      SIMP[] THEN REPEAT(FULL_CASE_TAC THEN RFS[LIST_EQ_ss] THEN HOL4_RVEQ_TAC) THEN
      RFS[mk_single_app_def] THEN HOL4_RVEQ_TAC THEN
      IMP_RES_TAC mk_single_app_F_unchanged THEN HOL4_RVEQ_TAC THEN
      RFS[evaluate_IMP_inr] THEN
      RFS[mk_inr_def] THEN
      SIMP[] THEN SIMP[evaluate_def] THEN
      TOP_CASE_TAC THEN RFS[mk_inr_res_def] THEN
      FS[] THEN IMP_RES_TAC evaluate_length THEN
      RFS[LIST_LENGTH_1] THEN HOL4_RVEQ_TAC THEN
      FS[] THEN
      IMP_RES_TAC dest_opapp_eq_nil_IMP;
      ALL_TAC] THEN
    RFS[dest_opapp_def] THEN
    HOL4_RVEQ_TAC THEN
    IMP_RES_TAC mk_single_app_F_unchanged THEN HOL4_RVEQ_TAC THEN
    SIMP[evaluate_IMP_inr];
    (* Log *)
    RFS[mk_single_app_def] THEN HOL4_RVEQ_TAC THEN
    IMP_RES_TAC mk_single_app_F_unchanged THEN HOL4_RVEQ_TAC THEN SIMP[evaluate_IMP_inr];
    (* If *)
    RFS[mk_single_app_def] THEN HOL4_RVEQ_TAC THEN
    IMP_RES_TAC mk_single_app_F_unchanged THEN HOL4_RVEQ_TAC THEN
    RFS[ONCE evaluate_def] THEN
    TOP_CASE_TAC THEN REVERSE_TAC TOP_CASE_TAC THENL
     [RFS[] THEN HOL4_RVEQ_TAC THEN RFS[mk_inr_res_def]; ALL_TAC] THEN
    RFS[do_if_def] THEN
    RW[] THEN RFS[] THEN
    HOL4_RVEQ_TAC THEN RFS[mk_inr_res_def];
    (* Mat *)
    RFS[mk_single_app_def] THEN HOL4_RVEQ_TAC THEN
    IMP_RES_TAC mk_single_app_F_unchanged THEN HOL4_RVEQ_TAC THEN
    RFS[ONCE evaluate_def] THEN
    TOP_CASE_TAC THEN REVERSE_TAC TOP_CASE_TAC THENL
     [RFS[] THEN HOL4_RVEQ_TAC THEN RFS[mk_inr_res_def]; ALL_TAC] THEN
    RFS [pair_case_eq; case_eq "result"; COND_CASE_EQ] THEN
    IMP_RES_TAC mk_single_appps_MAP_FST THEN RFS [] THEN
    HOL4_RVEQ_TAC THEN RFS[mk_inr_res_def];
    (* Let (the first of the four goals: HOL4's >- on the goal list) *)
    RENAME1 "Let xo" THEN CASES_ON `xo:mlstring option` THEN
    RFS[mk_single_app_def] THEN HOL4_RVEQ_TAC THEN
    IMP_RES_TAC mk_single_app_F_unchanged THEN HOL4_RVEQ_TAC THEN
    RFS[ONCE evaluate_def] THEN
    TOP_CASE_TAC THEN REVERSE_TAC TOP_CASE_TAC THENL
     [RFS[] THEN HOL4_RVEQ_TAC THEN RFS[mk_inr_res_def]; ALL_TAC; ALL_TAC; ALL_TAC] THEN
    RFS[] THEN HOL4_RVEQ_TAC THEN RFS[mk_inr_res_def];
    (* Letrec *)
    RFS[mk_single_app_def] THEN HOL4_RVEQ_TAC THEN
    IMP_RES_TAC mk_single_app_F_unchanged THEN HOL4_RVEQ_TAC THEN
    RFS[ONCE evaluate_def] THEN
    RW[] THEN RFS[] THEN HOL4_RVEQ_TAC THEN RFS[mk_inr_res_def];
    (* Tannot *)
    RFS[mk_single_app_def] THEN HOL4_RVEQ_TAC THEN RFS[ONCE evaluate_def];
    (* Lannot *)
    RFS[mk_single_app_def] THEN HOL4_RVEQ_TAC THEN RFS[ONCE evaluate_def];
    (* Pmatch empty row *)
    RFS[mk_single_app_def] THEN HOL4_RVEQ_TAC THEN RFS[evaluate_def] THEN HOL4_RVEQ_TAC THEN
    RFS[mk_inr_res_def];
    (* Pmatch cons (HOL4's IF_CASES_TAC: COND_CASES_TAC) *)
    RFS[mk_single_app_def] THEN HOL4_RVEQ_TAC THEN
    RFS[ONCE evaluate_def] THEN HOL4_RVEQ_TAC THEN
    REVERSE_TAC COND_CASES_TAC THENL
     [RFS[] THEN HOL4_RVEQ_TAC THEN RFS[mk_inr_res_def]; ALL_TAC] THEN
    RFS[] THEN HOL4_RVEQ_TAC THEN RFS[mk_inr_res_def] THEN
    TOP_CASE_TAC THEN GS[] THEN HOL4_RVEQ_TAC THEN RFS[mk_inr_res_def]]);;

(* HOL4 [local] *)
let mk_single_app_NONE_evaluate_single = prove
 (CASE_TERM
  `!(st:(FFI)state) env e e'. mk_single_app NONE T e = SOME e'
     /\ do_con_check (sem_env_c env) (SOME (Short (implode "Inr"))) 1
     /\ (!v. build_conv (sem_env_c env) (SOME (Short (implode "Inr"))) [v] =
            SOME (Conv (SOME (TypeStamp (implode "Inr") 4)) [v]))
     ==> evaluate st env [e'] =
         match evaluate st env [e] with
           (st',res) -> (st', mk_inr_res res)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC (CONJUNCT1 mk_single_app_NONE_evaluate) THEN
  SIMP[mk_single_app_def]);;

let partially_evaluates_to_def = cake_def
  `(partially_evaluates_to fv env (st:(FFI)state) [] = T) /\
   (partially_evaluates_to fv env st (CONS (e1,e2) r) =
      match evaluate st env [e1] with
        (st',Rval v1) ->
          (?v. dest_inr_v (HD v1) = SOME v /\ evaluate st env [e2] = (st',Rval [v]) /\
               partially_evaluates_to fv env st' r)
          \/
          (?v st'' res. dest_inl_v (HD v1) = SOME v /\ evaluate st env [e2] = (st'',res) /\
              match do_opapp [fv;v] with
                SOME (env',e3) ->
                  if state_clock st' = 0
                  then st'' = st' /\ res = Rerr (Rabort Rtimeout_error)
                  else
                    evaluate (dec_clock st') env' [e3] = (st'',res) /\
                    (match res with
                       Rval _ -> partially_evaluates_to fv env st'' r
                     | _ -> T)
              | NONE -> res = Rerr (Rabort Rtype_error))
      | (st',rerr) -> evaluate st env [e2] = (st',rerr))`;;

let partially_evaluates_to_match_def = cake_def
  `partially_evaluates_to_match fv mv err_v env (st:(FFI)state) (pr1,pr2) =
     match evaluate_match st env mv pr1 err_v with
       (st',Rval v1) ->
         (?v. dest_inr_v (HD v1) = SOME v /\
              evaluate_match st env mv pr2 err_v = (st',Rval [v]))
         \/
         (?v st'' res. dest_inl_v (HD v1) = SOME v /\
             evaluate_match st env mv pr2 err_v = (st'',res) /\
             match do_opapp [fv;v] with
               SOME (env',e3) ->
                 if state_clock st' = 0
                 then (st'' = st' /\ res = Rerr (Rabort Rtimeout_error))
                 else evaluate (dec_clock st') env' [e3] = (st'',res)
             | NONE -> res = Rerr (Rabort Rtype_error))
     | (st',rerr) -> evaluate_match st env mv pr2 err_v = (st',rerr)`;;

(* Local workarounds of two kit differences from HOL4:                       *)
(* DIV1AUX_FULL_CASE_TAC is FULL_CASE_TAC that                                *)
(* skips a case term whose scrutinee has a variable bound at its position:    *)
(* the kit keeps a binder name that is free in the context where HOL4's       *)
(* simplifier renames it, so HOL4's PURE_FULL_CASE_TAC never sees such a      *)
(* term and the kit's loops on it.  DIV1AUX_EVERY_CASE_TAC is EVERY_CASE_TAC  *)
(* with HOL4's tidy-up (the case tactics end with HOL4's bool_ss              *)
(* simplification, which unwinds existentials; the kit's do not).             *)
let DIV1AUX_FULL_CASE_TAC : tactic =
  fun (asl,w as gl) ->
    let whole = list_mk_conj(w :: map (concl o snd) asl) in
    let ok bvs t =
      (is_cond t || is_case_app t) &&
      (let x = scrutinee_of t in
       not (x = cake_true_tm) && not (x = cake_false_tm) &&
       free_in x whole && not (exists (fun v -> vfree_in v x) bvs)) in
    let rec find bvs t =
      if ok bvs t then (bvs,t) else
      match t with
        Abs(v,b) -> find (v::bvs) b
      | Comb(f,a) -> (try find bvs f with Failure _ -> find bvs a)
      | _ -> failwith "DIV1AUX_FULL_CASE_TAC" in
    (* innermost first, as HOL4's case_find_subterm *)
    let rec refine (bvs,t) =
      match t with
        Comb(f,a) -> (try refine (find bvs f) with Failure _ ->
                        try refine (find bvs a) with Failure _ -> (bvs,t))
      | Abs(v,b) -> (try refine (find (v::bvs) b) with Failure _ -> (bvs,t))
      | _ -> (bvs,t) in
    let _,t = refine (find [] whole) in
    (CASES_ON (scrutinee_of t) THEN CASE_ASM_TIDY_TAC THEN CASE_TIDY_TAC) gl;;

let DIV1AUX_EVERY_CASE_TAC : tactic =
  REPEAT (FULL_CASE_TAC THEN TRY (CONV_TAC (CAKE_SIMPLIFY_CONV bool_ss [])) THEN
          CAKE_REWRITE_TAC[]);;

(* HOL4 [local] *)
let mk_single_app_evaluate = prove
 (`(!(st:(FFI)state) env es es' fname fv. mk_single_apps (SOME fname) T es = SOME es'
     /\ do_con_check (sem_env_c env) (SOME (Short (implode "Inr"))) 1 = T
     /\ (!v. build_conv (sem_env_c env) (SOME (Short (implode "Inr"))) [v] =
            SOME (Conv (SOME (TypeStamp (implode "Inr") 4)) [v]))
     /\ do_con_check (sem_env_c env) (SOME (Short (implode "Inl"))) 1 = T
     /\ (!v. build_conv (sem_env_c env) (SOME (Short (implode "Inl"))) [v] =
            SOME (Conv (SOME (TypeStamp (implode "Inl") 4)) [v]))
     /\ nsLookup (sem_env_v env) (Short fname) = SOME fv
     ==> partially_evaluates_to fv env st (ZIP es' es)) /\
   (!(st:(FFI)state) env v pes err_v pes' fname fv. mk_single_appps (SOME fname) T pes = SOME pes'
     /\ do_con_check (sem_env_c env) (SOME (Short (implode "Inr"))) 1 = T
     /\ (!v. build_conv (sem_env_c env) (SOME (Short (implode "Inr"))) [v] =
            SOME (Conv (SOME (TypeStamp (implode "Inr") 4)) [v]))
     /\ do_con_check (sem_env_c env) (SOME (Short (implode "Inl"))) 1 = T
     /\ (!v. build_conv (sem_env_c env) (SOME (Short (implode "Inl"))) [v] =
            SOME (Conv (SOME (TypeStamp (implode "Inl") 4)) [v]))
     /\ nsLookup (sem_env_v env) (Short fname) = SOME fv
     ==> partially_evaluates_to_match fv v err_v env st (pes',pes))`,
  MATCH_MP_TAC evaluate_ind THEN REPEAT STRIP_TAC THENL
   [(* Nil *)
    RFS[mk_single_app_def] THEN HOL4_RVEQ_TAC THEN RFS[partially_evaluates_to_def];
    (* Sequence *)
    RFS[mk_single_app_def] THEN
    HOL4_RVEQ_TAC THEN RFS[partially_evaluates_to_def; ZIP] THEN
    TOP_CASE_TAC THEN TOP_CASE_TAC THEN
    RFS[PULL_EXISTS] THEN
    REPEAT(FIRST_X_ASSUM DRULE THEN REPEAT(DISCH_THEN DRULE) THEN REPEAT STRIP_TAC) THEN
    FS[partially_evaluates_to_def] THENL
     [FIRST_X_ASSUM DRULE THEN REPEAT(DISCH_THEN DRULE) THEN RFS[]; ALL_TAC] THEN
    DISJ2_TAC THEN
    REPLICATE_TAC 4 (TOP_CASE_TAC THEN RFS[]) THEN ASM_METIS_TAC[];
    (* Lit *)
    RFS[mk_single_app_def] THEN HOL4_RVEQ_TAC THEN
    RFS[partially_evaluates_to_def; evaluate_inr] THEN
    RFS[evaluate_def; mk_inr_res_def; dest_inr_v_def];
    (* Raise *)
    RFS[mk_single_app_def] THEN HOL4_RVEQ_TAC THEN
    RFS[partially_evaluates_to_def; evaluate_def] THEN
    IMP_RES_TAC mk_single_app_F_unchanged THEN HOL4_RVEQ_TAC THEN
    EVERY_CASE_TAC THEN RFS[];
    (* Handle *)
    RFS[mk_single_app_def] THEN HOL4_RVEQ_TAC THEN
    RFS[partially_evaluates_to_def] THEN
    IMP_RES_TAC mk_single_app_F_unchanged THEN HOL4_RVEQ_TAC THEN
    RFS[ONCE evaluate_def] THEN
    RFS[evaluate_inr] THEN
    EVERY_CASE_TAC THEN RFS[PULL_EXISTS] THEN HOL4_RVEQ_TAC THEN
    IMP_RES_TAC mk_single_appps_MAP_FST THEN
    RFS[mk_inr_res_def] THEN HOL4_RVEQ_TAC THEN
    IMP_RES_TAC evaluate_length THEN
    RFS[LIST_LENGTH_1] THEN
    RFS[dest_inr_v_def] THEN
    RFS[evaluate_def] THEN
    REPEAT(FIRST_X_ASSUM DRULE THEN REPEAT(DISCH_THEN DRULE) THEN REPEAT STRIP_TAC) THEN
    FS[partially_evaluates_to_match_def] THEN
    EVERY_CASE_TAC THEN RFS[];
    (* Con *)
    RFS[mk_single_app_def] THEN HOL4_RVEQ_TAC THEN
    IMP_RES_TAC mk_single_app_F_unchanged THEN HOL4_RVEQ_TAC THEN
    RFS[partially_evaluates_to_def] THEN
    RFS[evaluate_inr] THEN
    EVERY_CASE_TAC THEN RFS[] THEN
    IMP_RES_TAC evaluate_length THEN
    RFS[LIST_LENGTH_1] THEN
    RFS[mk_inr_res_def] THEN HOL4_RVEQ_TAC THEN RFS[dest_inr_v_def];
    (* Var *)
    RENAME1 "Var n" THEN CASES_ON `n:(mlstring,mlstring)id` THEN
    RFS[mk_single_app_def] THEN HOL4_RVEQ_TAC THEN
    RFS[partially_evaluates_to_def] THEN
    RFS[evaluate_inr] THEN
    EVERY_CASE_TAC THEN RFS[] THEN
    IMP_RES_TAC evaluate_length THEN
    RFS[LIST_LENGTH_1] THEN
    RFS[mk_inr_res_def] THEN HOL4_RVEQ_TAC THEN RFS[dest_inr_v_def];
    (* Fun *)
    RFS[mk_single_app_def] THEN HOL4_RVEQ_TAC THEN
    IMP_RES_TAC mk_single_app_F_unchanged THEN HOL4_RVEQ_TAC THEN
    SIMP[partially_evaluates_to_def; evaluate_inr] THEN
    SIMP[evaluate_def; mk_inr_res_def; dest_inr_v_def];
    (* App *)
    RFS[mk_single_app_def] THEN
    REVERSE_TAC (CASES_ON `op = Opapp`) THENL
     [CASES_ON `op:op` THEN
      HOL4_RVEQ_TAC THEN RFS[dest_opapp_def] THEN
      HOL4_RVEQ_TAC THEN SIMP[evaluate_inr; partially_evaluates_to_def] THEN
      IMP_RES_TAC mk_single_app_F_unchanged THEN HOL4_RVEQ_TAC THEN
      SIMP[] THEN EVERY_CASE_TAC THEN RFS[mk_inr_res_def] THEN
      FS[] THEN IMP_RES_TAC evaluate_length THEN
      RFS[LIST_LENGTH_1] THEN HOL4_RVEQ_TAC THEN
      FS[] THEN RFS[dest_inr_v_def];
      ALL_TAC] THEN
    HOL4_RVEQ_TAC THEN
    CASES_ON `es:exp list` THENL
     [RFS[dest_opapp_def] THEN
      HOL4_RVEQ_TAC THEN SIMP[partially_evaluates_to_def; evaluate_inr] THEN
      IMP_RES_TAC mk_single_app_F_unchanged THEN HOL4_RVEQ_TAC THEN
      SIMP[] THEN EVERY_CASE_TAC THEN RFS[mk_inr_res_def] THEN
      FS[] THEN IMP_RES_TAC evaluate_length THEN
      RFS[LIST_LENGTH_1] THEN HOL4_RVEQ_TAC THEN
      FS[] THEN RFS[dest_inr_v_def];
      ALL_TAC] THEN
    RENAME1 "dest_opapp (App Opapp (CONS exp exps))" THEN
    REVERSE_TAC (CASES_ON `exps:exp list`) THENL
     [RFS[dest_opapp_def] THEN
      (* HOL4's PURE_FULL_CASE_TAC: FULL_CASE_TAC; LIST_EQ_ss (opt-in) *)
      SIMP[] THEN REPEAT(FULL_CASE_TAC THEN RFS[LIST_EQ_ss] THEN HOL4_RVEQ_TAC) THEN
      RFS[mk_single_app_def] THEN HOL4_RVEQ_TAC THEN
      IMP_RES_TAC mk_single_app_F_unchanged THEN HOL4_RVEQ_TAC THEN
      TRY(MATCH_GOALSUB_ABBREV_TAC "Letrec l e" THEN
          QCASES_ON "EX ((=) (SOME fname) o SOME) (MAP FST l)" THEN
          FULL_SIMP_TAC_SS std_ss [] THEN
          IMP_RES_TAC mk_single_app_F_unchanged THEN HOL4_RVEQ_TAC THEN
          RFS[partially_evaluates_to_def; evaluate_inr; evaluate_inl] THEN
          (* DIV1AUX_FULL_CASE_TAC: the kit keeps binder names (see above) *)
          REPEAT(DIV1AUX_FULL_CASE_TAC THEN HOL4_RVEQ_TAC THEN RFS[]) THEN
          IMP_RES_TAC evaluate_length THEN
          RFS[LIST_LENGTH_1] THEN HOL4_RVEQ_TAC THEN
          RFS[mk_inr_res_def] THEN HOL4_RVEQ_TAC THEN RFS[dest_inr_v_def]) THEN
      TRY(MATCH_GOALSUB_ABBREV_TAC "mk_inr" THEN
          RFS[partially_evaluates_to_def; evaluate_inr; evaluate_inl] THEN
          REPEAT(DIV1AUX_FULL_CASE_TAC THEN HOL4_RVEQ_TAC THEN RFS[]) THEN
          IMP_RES_TAC evaluate_length THEN
          RFS[LIST_LENGTH_1] THEN HOL4_RVEQ_TAC THEN
          RFS[mk_inr_res_def] THEN HOL4_RVEQ_TAC THEN RFS[dest_inr_v_def] THEN
          IMP_RES_TAC dest_opapp_eq_nil_IMP) THEN
      IMP_RES_TAC dest_opapp_eq_nil_IMP THEN
      RFS[partially_evaluates_to_def; evaluate_inl] THEN
      RFS[evaluate_def] THEN
      REPEAT(DIV1AUX_FULL_CASE_TAC THEN HOL4_RVEQ_TAC THEN RFS[]) THEN
      IMP_RES_TAC evaluate_length THEN
      RFS[LIST_LENGTH_1] THEN HOL4_RVEQ_TAC THEN
      RFS[mk_inl_res_def] THEN HOL4_RVEQ_TAC THEN
      RFS[dest_inl_v_def; dest_inr_v_def] THEN
      RFS[getOpClass_def] THEN
      MATCH_GOALSUB_ABBREV_TAC "a1 = _" THEN
      MAP_EVERY QEXISTS_TAC ["FST a1"; "SND a1"] THEN
      SIMP[] THEN TOP_CASE_TAC THEN SIMP[];
      ALL_TAC] THEN
    RFS[dest_opapp_def] THEN
    HOL4_RVEQ_TAC THEN
    IMP_RES_TAC mk_single_app_F_unchanged THEN HOL4_RVEQ_TAC THEN
    SIMP[partially_evaluates_to_def; evaluate_inr] THEN
    SIMP[evaluate_def] THEN
    EVERY_CASE_TAC THEN RFS[mk_inr_res_def] THEN
    HOL4_RVEQ_TAC THEN
    IMP_RES_TAC evaluate_length THEN
    RFS[LIST_LENGTH_1] THEN HOL4_RVEQ_TAC THEN
    RFS[dest_inr_v_def];
    (* Log *)
    RFS[mk_single_app_def] THEN HOL4_RVEQ_TAC THEN
    IMP_RES_TAC mk_single_app_F_unchanged THEN HOL4_RVEQ_TAC THEN
    SIMP[partially_evaluates_to_def; evaluate_inr] THEN
    EVERY_CASE_TAC THEN RFS[mk_inr_res_def] THEN FS[] THEN
    IMP_RES_TAC evaluate_length THEN
    RFS[LIST_LENGTH_1] THEN HOL4_RVEQ_TAC THEN
    FS[dest_inr_v_def];
    (* If *)
    RFS[mk_single_app_def] THEN HOL4_RVEQ_TAC THEN
    IMP_RES_TAC mk_single_app_F_unchanged THEN HOL4_RVEQ_TAC THEN
    SIMP[partially_evaluates_to_def] THEN
    RFS[evaluate_def; do_if_def] THEN
    QCASES_ON "evaluate st env [e1]" THEN RENAME1 "(_,result)" THEN
    REVERSE_TAC (QCASES_ON "result") THENL [RFS[]; ALL_TAC] THEN
    RW[] THEN RFS[] THEN FS[] THEN
    FS[partially_evaluates_to_def; PULL_EXISTS] THEN
    REPEAT(FIRST_X_ASSUM DRULE THEN REPEAT(DISCH_THEN DRULE) THEN REPEAT STRIP_TAC);
    (* Mat *)
    RFS[mk_single_app_def] THEN HOL4_RVEQ_TAC THEN
    IMP_RES_TAC mk_single_app_F_unchanged THEN HOL4_RVEQ_TAC THEN
    SIMP[partially_evaluates_to_def] THEN
    QCASES_ON "evaluate st env [e]" THEN RENAME1 "(_,result)" THEN
    REVERSE_TAC (QCASES_ON "result") THENL [RFS[evaluate_def]; ALL_TAC] THEN
    RFS[evaluate_def; partially_evaluates_to_match_def; PULL_EXISTS] THEN
    IMP_RES_TAC mk_single_appps_MAP_FST THEN
    COND_CASES_TAC THEN RFS [] THEN
    REPEAT(FIRST_X_ASSUM DRULE THEN REPEAT(DISCH_THEN DRULE) THEN REPEAT STRIP_TAC) THEN
    REPEAT(TOP_CASE_TAC THEN RFS[] THEN HOL4_RVEQ_TAC);
    (* Let (HOL4's >- after reverse(Cases_on `result`): the first of 4 goals) *)
    RENAME1 "Let xo" THEN CASES_ON `xo:mlstring option` THEN
    RFS[mk_single_app_def] THEN HOL4_RVEQ_TAC THEN
    IMP_RES_TAC mk_single_app_F_unchanged THEN HOL4_RVEQ_TAC THEN
    RFS[partially_evaluates_to_def; PULL_EXISTS] THEN
    RFS[evaluate_def; nsOptBind_def] THEN
    QCASES_ON "evaluate st env [e1]" THEN RENAME1 "(_,result)" THEN
    REVERSE_TAC (QCASES_ON "result") THENL [RFS[evaluate_def]; ALL_TAC; ALL_TAC; ALL_TAC] THEN
    REPEAT(FIRST_X_ASSUM DRULE THEN REPEAT(DISCH_THEN DRULE) THEN REPEAT STRIP_TAC) THEN
    RFS[] THEN
    REPEAT(FIRST_X_ASSUM DRULE THEN REPEAT(DISCH_THEN DRULE) THEN REPEAT STRIP_TAC) THEN
    QCASES_ON "x = fname" THEN RFS[] THEN HOL4_RVEQ_TAC THEN RFS[nsLookup_nsBind_compute] THEN
    REPEAT(FIRST_X_ASSUM DRULE THEN REPEAT(DISCH_THEN DRULE) THEN REPEAT STRIP_TAC) THEN
    RFS[] THEN
    DRULE mk_single_app_NONE_evaluate_single THEN
    MATCH_GOALSUB_ABBREV_TAC "evaluate a1 a2" THEN
    DISCH_THEN(QSPECL_THEN ["a1"; "a2"] MP_TAC) THEN
    UNABBREV_ALL_TAC THEN
    SIMP[] THEN DISCH_THEN(K ALL_TAC) THEN
    (* DIV1AUX_EVERY_CASE_TAC: HOL4's case tactics unwind (see above) *)
    DIV1AUX_EVERY_CASE_TAC THEN RFS[mk_inr_res_def] THEN
    HOL4_RVEQ_TAC THEN
    IMP_RES_TAC evaluate_length THEN
    RFS[LIST_LENGTH_1] THEN
    HOL4_RVEQ_TAC THEN RFS[dest_inr_v_def];
    (* Letrec *)
    RFS[mk_single_app_def] THEN HOL4_RVEQ_TAC THEN
    IMP_RES_TAC mk_single_app_F_unchanged THEN HOL4_RVEQ_TAC THEN
    FULL_CASE_TAC THEN FULL_SIMP_TAC_SS std_ss [] THEN
    RFS[partially_evaluates_to_def; evaluate_def] THEN
    RW[] THEN RFS[PULL_EXISTS] THEN
    REPEAT(FIRST_X_ASSUM DRULE THEN REPEAT(DISCH_THEN DRULE) THEN REPEAT STRIP_TAC) THEN
    FS[o_DEF; nsLookup_build_rec_env_fresh; partially_evaluates_to_def] THEN
    DRULE mk_single_app_NONE_evaluate_single THEN
    MATCH_GOALSUB_ABBREV_TAC "evaluate a1 a2" THEN
    DISCH_THEN(QSPECL_THEN ["a1"; "a2"] MP_TAC) THEN
    UNABBREV_ALL_TAC THEN
    SIMP[] THEN DISCH_THEN(K ALL_TAC) THEN
    (* DIV1AUX_EVERY_CASE_TAC: HOL4's case tactics unwind (see above) *)
    DIV1AUX_EVERY_CASE_TAC THEN RFS[mk_inr_res_def] THEN
    HOL4_RVEQ_TAC THEN
    IMP_RES_TAC evaluate_length THEN
    RFS[LIST_LENGTH_1] THEN
    HOL4_RVEQ_TAC THEN RFS[dest_inr_v_def];
    (* Tannot *)
    RFS[mk_single_app_def] THEN HOL4_RVEQ_TAC THEN
    RFS[PULL_EXISTS] THEN FIRST_X_ASSUM DRULE THEN
    REPEAT(DISCH_THEN DRULE) THEN
    SIMP[partially_evaluates_to_def; evaluate_def];
    (* Lannot *)
    RFS[mk_single_app_def] THEN HOL4_RVEQ_TAC THEN
    RFS[PULL_EXISTS] THEN FIRST_X_ASSUM DRULE THEN
    REPEAT(DISCH_THEN DRULE) THEN
    SIMP[partially_evaluates_to_def; evaluate_def];
    (* Pmatch empty row *)
    RFS[mk_single_app_def] THEN HOL4_RVEQ_TAC THEN
    SIMP[partially_evaluates_to_match_def; evaluate_def];
    (* Pmatch cons *)
    RFS[mk_single_app_def] THEN HOL4_RVEQ_TAC THEN
    FULL_CASE_TAC THEN FULL_SIMP_TAC_SS std_ss [] THEN
    RFS[partially_evaluates_to_match_def; evaluate_def] THEN
    RW[] THEN
    RFS[PULL_EXISTS] THEN
    QCASES_ON "pmatch (sem_env_c env) (state_refs st) p v []" THEN RFS[] THEN
    REPEAT(FIRST_X_ASSUM DRULE THEN REPEAT(DISCH_THEN DRULE) THEN STRIP_TAC) THEN
    FS[o_DEF; partially_evaluates_to_def] THEN
    RFS[nsLookup_nsAppend_Short] THEN
    IMP_RES_TAC pmatch_extend THEN HOL4_RVEQ_TAC THEN
    FS[] THEN
    QPAT_X_ASSUM "MAP _ _ = pat_bindings _" (ASSUME_TAC o GSYM) THEN
    RFS[] THEN FS[nsLookup_alist_to_ns_fresh] THEN
    TRY(MATCH_ASMSUB_ABBREV_TAC "mk_single_app (SOME _) T e = SOME ea" THEN
        EVERY_CASE_TAC THEN RFS[] THEN EVERY_CASE_TAC THEN RFS[]) THEN
    DRULE mk_single_app_NONE_evaluate_single THEN
    MATCH_GOALSUB_ABBREV_TAC "evaluate a1 a2" THEN
    DISCH_THEN(QSPECL_THEN ["a1"; "a2"] MP_TAC) THEN
    UNABBREV_ALL_TAC THEN
    SIMP[] THEN DISCH_THEN(K ALL_TAC) THEN
    EVERY_CASE_TAC THEN RFS[mk_inr_res_def] THEN
    HOL4_RVEQ_TAC THEN
    IMP_RES_TAC evaluate_length THEN
    RFS[LIST_LENGTH_1] THEN
    MATCH_ASMSUB_ABBREV_TAC "evaluate _ _ _ = (_,result)" THEN
    QCASES_ON "result" THEN RFS[mk_inr_res_def] THEN HOL4_RVEQ_TAC THEN RFS[dest_inr_v_def] THEN
    IMP_RES_TAC evaluate_length THEN
    RFS[LIST_LENGTH_1] THEN RFS[dest_inr_v_def]]);;

let mk_single_app_evaluate_single = prove
 (`!(st:(FFI)state) env e e' fname fv. mk_single_app (SOME fname) T e = SOME e'
     /\ do_con_check (sem_env_c env) (SOME (Short (implode "Inr"))) 1 = T
     /\ (!v. build_conv (sem_env_c env) (SOME (Short (implode "Inr"))) [v] =
            SOME (Conv (SOME (TypeStamp (implode "Inr") 4)) [v]))
     /\ do_con_check (sem_env_c env) (SOME (Short (implode "Inl"))) 1 = T
     /\ (!v. build_conv (sem_env_c env) (SOME (Short (implode "Inl"))) [v] =
            SOME (Conv (SOME (TypeStamp (implode "Inl") 4)) [v]))
     /\ nsLookup (sem_env_v env) (Short fname) = SOME fv
     ==> partially_evaluates_to fv env st [(e',e)]`,
  REPEAT STRIP_TAC THEN
  QBY "mk_single_apps (SOME fname) T [e] = SOME [e']" (SIMP[mk_single_app_def]) THEN
  DRULE (CONJUNCT1 mk_single_app_evaluate) THEN
  REPEAT(DISCH_THEN DRULE) THEN SIMP[]);;

(* HOL4 [local] *)
let evaluate_tailrec_ind_lemma = prove
 (cfDiv_tailrec_subst
  `!ck fbody gbody env env' (st:(FFI)state) farg x v fname st' res.
     mk_single_app (SOME fname) T fbody = SOME gbody /\
     do_con_check (sem_env_c env) (SOME (Short (implode "Inr"))) 1 /\
     (!v. build_conv (sem_env_c env) (SOME (Short (implode "Inr"))) [v] =
          SOME (Conv (SOME (TypeStamp (implode "Inr") 4)) [v])) /\
     do_con_check (sem_env_c env) (SOME (Short (implode "Inl"))) 1 /\
     ~(res = Rerr (Rabort Rtimeout_error)) /\
     (!v. build_conv (sem_env_c env) (SOME (Short (implode "Inl"))) [v] =
          SOME (Conv (SOME (TypeStamp (implode "Inl") 4)) [v])) /\
     ~(fname = farg) /\
     evaluate_ck ck st
       (sem_env_v_fupd (combin_K
          (nsBind (implode "x") v
            (nsBind (implode "f")
               (Closure
                  (sem_env_v_fupd (combin_K
                     (nsBind fname (Recclosure env [(fname,farg,fbody)] fname)
                        (sem_env_v env))) env) farg gbody)
               (build_rec_env tailrec_clos
                  (sem_env_v_fupd (combin_K
                     (nsBind farg x
                        (nsBind fname
                           (Closure
                              (sem_env_v_fupd (combin_K
                                 (nsBind fname (Recclosure env [(fname,farg,fbody)] fname)
                                    (sem_env_v env))) env) farg gbody)
                           (sem_env_v env)))) env)
                  env')))) env)
       [tailrec_body] = (st',res) ==>
     ?ck'.
       evaluate_ck ck st
         (sem_env_v_fupd (combin_K
            (nsBind farg v (build_rec_env [(fname,farg,fbody)] env (sem_env_v env)))) env)
         [fbody] = (state_clock_fupd (combin_K ck') st',res)`,
  (* HOL4's COMPLETE_INDUCTION is HOL Light's num_WF *)
  MATCH_MP_TAC num_WF THEN RW[evaluate_ck_def] THEN
  POP_ASSUM MP_TAC THEN
  REPLICATE_TAC 5 (SIMP[ONCE evaluate_def]) THEN
  SIMP[build_rec_env_def; do_opapp_def; ONCE find_recfun_def] THEN
  RW[] THEN POP_ASSUM MP_TAC THEN
  SIMP[ONCE evaluate_def] THEN
  SIMP[dec_clock_def] THEN
  RW[] THEN POP_ASSUM MP_TAC THEN
  DRULE mk_single_app_evaluate_single THEN
  MATCH_GOALSUB_ABBREV_TAC "evaluate ast aenv" THEN
  DISCH_THEN(QSPECL_THEN ["ast"; "aenv"] MP_TAC) THEN
  UNABBREV_ALL_TAC THEN SIMP[nsLookup_nsBind_compute] THEN
  SIMP[build_rec_env_def; partially_evaluates_to_def] THEN
  MATCH_GOALSUB_ABBREV_TAC "evaluate ast aenv" THEN
  QCASES_ON "evaluate ast aenv [gbody]" THEN
  RENAME1 "(_,result)" THEN
  REVERSE_TAC (QCASES_ON "result") THENL
   [(* Rerror *)
    RFS[] THEN REPEAT STRIP_TAC THEN
    QEXISTS_TAC "state_clock st' + 1" THEN
    SIMP[ABBR "ast"] THEN
    DRULE evaluate_add_to_clock THEN
    HOL4_RVEQ_TAC THEN SIMP[] THEN DISCH_THEN(QSPEC_THEN "1" MP_TAC) THEN
    (* ARITH_ss: in HOL4's simp, a marker in the kit (documented) *)
    SIMP[ARITH_ss];
    ALL_TAC] THEN
  SIMP[] THEN
  STRIP_TAC THENL
   [(* Rval([Inr v]) *)
    IMP_RES_TAC evaluate_length THEN
    RFS[LIST_LENGTH_1] THEN
    HOL4_RVEQ_TAC THEN
    IMP_RES_TAC dest_inr_v_IMP THEN
    RFS[] THEN HOL4_RVEQ_TAC THEN
    SIMP[ONCE evaluate_def] THEN
    SIMP[nsOptBind_def] THEN
    SIMP[ONCE evaluate_def] THEN
    SIMP[pat_bindings_def] THEN
    SIMP [can_pmatch_all_def] THEN
    SIMP[pmatch_def] THEN
    IMP_RES_TAC build_conv_check_IMP_nsLookup THEN
    SIMP[same_type_def; same_ctor_def] THEN
    SIMP[ONCE evaluate_def] THEN
    SIMP[pat_bindings_def] THEN
    SIMP[pmatch_def] THEN
    SIMP[ONCE evaluate_def] THEN
    SIMP[same_type_def; same_ctor_def] THEN
    SIMP[pat_bindings_def] THEN
    SIMP[pmatch_def] THEN
    SIMP[ONCE evaluate_def] THEN
    REPEAT STRIP_TAC THEN
    HOL4_RVEQ_TAC THEN
    QEXISTS_TAC "state_clock q + 1" THEN
    SIMP[ABBR "ast"] THEN
    DRULE evaluate_add_to_clock THEN
    HOL4_RVEQ_TAC THEN SIMP[] THEN DISCH_THEN(QSPEC_THEN "1" MP_TAC) THEN
    SIMP[ARITH_ss];
    (* Rval([Inl v]) *)
    IMP_RES_TAC evaluate_length THEN
    RFS[LIST_LENGTH_1] THEN
    HOL4_RVEQ_TAC THEN
    IMP_RES_TAC dest_inl_v_IMP THEN
    RFS[] THEN HOL4_RVEQ_TAC THEN
    SIMP[ONCE evaluate_def] THEN
    SIMP[nsOptBind_def] THEN
    SIMP[ONCE evaluate_def] THEN
    SIMP[pat_bindings_def] THEN
    SIMP [can_pmatch_all_def] THEN
    SIMP[pmatch_def] THEN
    IMP_RES_TAC build_conv_check_IMP_nsLookup THEN
    SIMP[same_type_def; same_ctor_def] THEN
    SIMP[ONCE evaluate_def] THEN
    SIMP[pat_bindings_def] THEN
    SIMP[pmatch_def] THEN
    SIMP[evaluate_def] THEN
    SIMP[do_opapp_def; ONCE find_recfun_def] THEN
    SIMP[ONCE evaluate_def] THEN
    RW[ARITH_ss] THEN POP_ASSUM MP_TAC THEN
    SIMP[dec_clock_def; ARITH_ss] THEN
    RW[ARITH_ss] THEN POP_ASSUM MP_TAC THEN
    RFS[do_opapp_def; ONCE find_recfun_def] THEN
    UNABBREV_ALL_TAC THEN
    MATCH_GOALSUB_ABBREV_TAC
      "evaluate (state_clock_fupd (combin_K _) ast)
         (sem_env_v_fupd (combin_K (nsBind _ argv
            (nsBind _ funv (build_rec_env _ (sem_env_v_fupd (combin_K (nsBind _ argx _)) _)
                                          aenv')))) aenv)" THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(QSPEC_THEN "state_clock ast - 2" MP_TAC) THEN
    ANTS_TAC THENL
     [UNABBREV_ALL_TAC THEN
      IMP_RES_TAC evaluate_clock THEN
      RFS[ARITH_ss];
      ALL_TAC] THEN
    REPEAT(DISCH_THEN DRULE) THEN
    UNABBREV_ALL_TAC THEN
    DISCH_THEN DRULE THEN
    STRIP_TAC THEN
    DRULE evaluate_add_to_clock THEN
    SIMP[] THEN
    DISCH_THEN(QSPEC_THEN "1" ASSUME_TAC) THEN
    RFS[dec_clock_def; ARITH_ss] THEN
    HOL4_RVEQ_TAC THEN
    REPEAT(DXRULE evaluate_add_to_clock THEN
      SIMP[ARITH_ss] THEN
      DISCH_THEN(QSPEC_THEN "1" MP_TAC) THEN
      RFS[ARITH_ss] THEN
      HOL4_RVEQ_TAC) THEN
    REPEAT STRIP_TAC THEN
    RFS[state_component_equality; ARITH_ss]]);;

(* HOL4 [local] *)
let evaluate_tailrec_lemma = prove
 (cfDiv_tailrec_subst
  `!ck fbody gbody env (st:(FFI)state) farg x fname st' res.
     mk_single_app (SOME fname) T fbody = SOME gbody /\
     do_con_check (sem_env_c env) (SOME (Short (implode "Inr"))) 1 /\
     (!v. build_conv (sem_env_c env) (SOME (Short (implode "Inr"))) [v] =
          SOME (Conv (SOME (TypeStamp (implode "Inr") 4)) [v])) /\
     do_con_check (sem_env_c env) (SOME (Short (implode "Inl"))) 1 /\
     ~(res = Rerr (Rabort Rtimeout_error)) /\
     (!v. build_conv (sem_env_c env) (SOME (Short (implode "Inl"))) [v] =
          SOME (Conv (SOME (TypeStamp (implode "Inl") 4)) [v])) /\
     ~(fname = farg) /\
     evaluate_ck ck st
       (sem_env_v_fupd (combin_K
          (nsBind farg x
             (nsBind fname
                (Closure
                   (sem_env_v_fupd (combin_K
                      (build_rec_env [(fname,farg,fbody)] env (sem_env_v env))) env)
                   farg gbody) (sem_env_v env)))) env)
       [App Opapp
          [App Opapp
             [Letrec tailrec_clos (Var (Short (implode "tailrec")));
              Var (Short fname)]; Var (Short farg)]] = (st',res) ==>
     ?ck'. evaluate_ck ck st
            (sem_env_v_fupd (combin_K
               (nsBind farg x (build_rec_env [(fname,farg,fbody)] env (sem_env_v env)))) env)
            [fbody] = (state_clock_fupd (combin_K ck') st',res)`,
  REPEAT STRIP_TAC THEN
  RFS[evaluate_ck_def] THEN
  POP_ASSUM MP_TAC THEN
  REPLICATE_TAC 8 (SIMP[ONCE evaluate_def]) THEN
  SIMP[build_rec_env_def; do_opapp_def; ONCE find_recfun_def] THEN
  (* ARITH_ss: in HOL4's rw and simp, a marker in the kit (documented) *)
  RW[ARITH_ss] THEN POP_ASSUM MP_TAC THEN
  SIMP[ONCE evaluate_def] THEN
  SIMP[dec_clock_def; ARITH_ss] THEN
  RW[ARITH_ss] THEN POP_ASSUM MP_TAC THEN
  STRIP_TAC THEN
  DRULE evaluate_tailrec_ind_lemma THEN
  REPEAT(DISCH_THEN DRULE) THEN
  SIMP[evaluate_ck_def; build_rec_env_def] THEN
  DISCH_THEN DRULE THEN
  STRIP_TAC THEN
  DRULE evaluate_add_to_clock THEN
  SIMP[] THEN
  DISCH_THEN(QSPEC_THEN "2" MP_TAC) THEN
  SIMP[state_component_equality; ARITH_ss]);;

(* HOL4 [local] *)
let mk_single_app_unroll_lemma = prove
 (`!fname fbody gbody (st:(FFI)state) st' ck1 env farg ck2 x v.
     mk_single_app (SOME fname) T fbody = SOME gbody /\
     evaluate (state_clock_fupd (combin_K ck1) st)
       (sem_env_v_fupd (combin_K
          (nsBind farg x
             (nsBind fname (Recclosure env [(fname,farg,fbody)] fname)
                (sem_env_v env)))) env) [gbody] =
       (state_clock_fupd (combin_K 0) st',mk_inl_res (Rval [v])) /\
     do_con_check (sem_env_c env) (SOME (Short (implode "Inr"))) 1 /\
     (!v. build_conv (sem_env_c env) (SOME (Short (implode "Inr"))) [v] =
          SOME (Conv (SOME (TypeStamp (implode "Inr") 4)) [v])) /\
     do_con_check (sem_env_c env) (SOME (Short (implode "Inl"))) 1 /\
     (!v. build_conv (sem_env_c env) (SOME (Short (implode "Inl"))) [v] =
          SOME (Conv (SOME (TypeStamp (implode "Inl") 4)) [v])) /\
     ~(fname = farg)
     ==>
     evaluate (state_clock_fupd (combin_K ((ck1 + ck2) + 1)) st)
       (sem_env_v_fupd (combin_K
          (nsBind farg x
             (nsBind fname (Recclosure env [(fname,farg,fbody)] fname) (sem_env_v env))))
          env)
       [fbody] =
     evaluate (state_clock_fupd (combin_K ck2) st')
       (sem_env_v_fupd (combin_K
          (nsBind farg v
             (nsBind fname (Recclosure env [(fname,farg,fbody)] fname) (sem_env_v env))))
          env)
       [fbody]`,
  REPEAT STRIP_TAC THEN
  DRULE mk_single_app_evaluate_single THEN
  DISCH_THEN(QSPECL_THEN
    ["state_clock_fupd (combin_K ((ck1 + ck2) + 1)) st";
     "sem_env_v_fupd (combin_K (nsBind farg x
        (nsBind fname (Recclosure env [(fname,farg,fbody)] fname) (sem_env_v env)))) env"]
    MP_TAC) THEN
  SIMP[partially_evaluates_to_def] THEN
  DRULE evaluate_add_to_clock THEN
  SIMP[mk_inl_res_def] THEN
  DISCH_THEN(QSPEC_THEN "ck2 + 1" MP_TAC) THEN
  (* ARITH_ss (in HOL4's simp): ck1 + (ck2 + 1) is (ck1 + ck2) + 1 *)
  SIMP[dest_inr_v_def; dest_inl_v_def; dec_clock_def; do_opapp_def; ONCE find_recfun_def;
       ARITH_ss] THEN
  REPEAT STRIP_TAC THEN
  SIMP[ARITH_ss] THEN RFS[build_rec_env_def; ARITH_ss]);;

(* HOL4 [local] *)
let evaluate_tailrec_diverge_lemma = prove
 (cfDiv_tailrec_subst
  `!ck fbody gbody env env' (st:(FFI)state) farg x v fname.
     mk_single_app (SOME fname) T fbody = SOME gbody /\
     do_con_check (sem_env_c env) (SOME (Short (implode "Inr"))) 1 /\
     (!v. build_conv (sem_env_c env) (SOME (Short (implode "Inr"))) [v] =
          SOME (Conv (SOME (TypeStamp (implode "Inr") 4)) [v])) /\
     do_con_check (sem_env_c env) (SOME (Short (implode "Inl"))) 1 /\
     (!v. build_conv (sem_env_c env) (SOME (Short (implode "Inl"))) [v] =
          SOME (Conv (SOME (TypeStamp (implode "Inl") 4)) [v])) /\
     ~(fname = farg) /\
     (!ck. ?st'. evaluate_ck ck st
       (sem_env_v_fupd (combin_K
          (nsBind (implode "x") v
            (nsBind (implode "f")
               (Closure
                  (sem_env_v_fupd (combin_K
                     (nsBind fname (Recclosure env [(fname,farg,fbody)] fname)
                        (sem_env_v env))) env) farg gbody)
               (build_rec_env tailrec_clos
                  (sem_env_v_fupd (combin_K
                     (nsBind farg x
                        (nsBind fname
                           (Closure
                              (sem_env_v_fupd (combin_K
                                 (nsBind fname (Recclosure env [(fname,farg,fbody)] fname)
                                    (sem_env_v env))) env) farg gbody)
                           (sem_env_v env)))) env)
                  env')))) env)
       [tailrec_body] = (st',Rerr (Rabort Rtimeout_error))) ==>
     ?st'.
       evaluate_ck ck st
         (sem_env_v_fupd (combin_K
            (nsBind farg v (build_rec_env [(fname,farg,fbody)] env (sem_env_v env)))) env)
         [fbody] = (st',Rerr (Rabort Rtimeout_error))`,
  (* HOL4's COMPLETE_INDUCTION is HOL Light's num_WF *)
  MATCH_MP_TAC num_WF THEN RW[evaluate_ck_def] THEN
  POP_ASSUM MP_TAC THEN
  REPLICATE_TAC 5 (SIMP[ONCE evaluate_def]) THEN
  SIMP[build_rec_env_def; do_opapp_def; ONCE find_recfun_def] THEN
  SIMP[GSYM LEFT_EXISTS_IMP_THM] THEN
  QREFINE_TAC "SUC ck'" THEN
  SIMP[dec_clock_def] THEN
  REVERSE_TAC (QCASES_ON "?ck'. ~(SND (evaluate (state_clock_fupd (combin_K ck') st)
                 (sem_env_v_fupd (combin_K
                    (nsBind farg v
                      (nsBind fname
                         (Recclosure env [(fname,farg,fbody)] fname) (sem_env_v env)))) env)
                 [gbody]) = Rerr (Rabort Rtimeout_error))") THENL
   [RFS[NOT_ss] THEN
    FIRST_X_ASSUM(QSPEC_THEN "ck" ASSUME_TAC) THEN
    QCASES_ON "evaluate (state_clock_fupd (combin_K ck) st) (sem_env_v_fupd (combin_K (nsBind farg v (nsBind fname (Recclosure env [(fname,farg,fbody)] fname) (sem_env_v env)))) env) [gbody]" THEN
    RFS[] THEN HOL4_RVEQ_TAC THEN
    DRULE mk_single_app_evaluate_single THEN
    DISCH_THEN(QSPECL_THEN ["state_clock_fupd (combin_K ck) st";
       "sem_env_v_fupd (combin_K (nsBind farg v (nsBind fname (Recclosure env [(fname,farg,fbody)] fname) (sem_env_v env)))) env"] MP_TAC) THEN
    SIMP[partially_evaluates_to_def];
    ALL_TAC] THEN
  RFS[] THEN
  QCASES_ON "evaluate (state_clock_fupd (combin_K ck') st) (sem_env_v_fupd (combin_K (nsBind farg v (nsBind fname (Recclosure env [(fname,farg,fbody)] fname) (sem_env_v env)))) env) [gbody]" THEN
  RFS[] THEN
  DRULE evaluate_set_clock THEN
  SIMP[] THEN DISCH_THEN(QSPEC_THEN "0" MP_TAC) THEN
  SIMP[] THEN STRIP_TAC THEN
  DRULE evaluate_add_to_clock THEN
  SIMP[] THEN STRIP_TAC THEN
  QREFINE_TAC "ck1 + extra" THEN
  SIMP[] THEN FIRST_X_ASSUM(K ALL_TAC) THEN
  TOP_CASE_TAC THEN RFS[] THEN HOL4_RVEQ_TAC THEN
  RFS[LEFT_EXISTS_IMP_THM] THEN
  DRULE mk_single_app_evaluate_single THEN
  DISCH_THEN(QSPECL_THEN ["state_clock_fupd (combin_K ck1) st";
     "sem_env_v_fupd (combin_K (nsBind farg v (nsBind fname (Recclosure env [(fname,farg,fbody)] fname) (sem_env_v env)))) env"] MP_TAC) THEN
  SIMP[partially_evaluates_to_def] THEN
  STRIP_TAC THENL
   [(* Inr *)
    IMP_RES_TAC evaluate_length THEN
    RFS[LIST_LENGTH_1] THEN
    HOL4_RVEQ_TAC THEN RFS[] THEN
    IMP_RES_TAC dest_inr_v_IMP THEN HOL4_RVEQ_TAC THEN
    IMP_RES_TAC build_conv_check_IMP_nsLookup THEN
    SIMP[evaluate_def; nsOptBind_def; pat_bindings_def; pmatch_def;
         same_type_def; can_pmatch_all_def; same_ctor_def];
    ALL_TAC] THEN
  (* Inl *)
  RFS[do_opapp_def; ONCE find_recfun_def] THEN
  HOL4_RVEQ_TAC THEN
  REVERSE_TAC (QCASES_ON "ck1 < ck") THENL
   [DISCH_THEN(K ALL_TAC) THEN
    CCONTR_TAC THEN
    POP_ASSUM (fun th -> STRIP_ASSUME_TAC (CONV_RULE (CAKE_SIMPLIFY_CONV bool_ss [GSYM IMP_DISJ_THM]) th)) THEN
    RFS[NOT_LESS; LESS_EQ_EXISTS] THEN
    RENAME1 "ck1 = ck + ck2" THEN
    QCASES_ON "evaluate (state_clock_fupd (combin_K ck) st) (sem_env_v_fupd (combin_K (nsBind farg v (nsBind fname (Recclosure env [(fname,farg,fbody)] fname) (sem_env_v env)))) env) [fbody]" THEN
    DRULE evaluate_add_to_clock THEN
    DISCH_THEN(QSPEC_THEN "ck2" MP_TAC) THEN
    ANTS_TAC THENL [RFS[PAIR_EQ]; ALL_TAC] THEN
    RFS[];
    ALL_TAC] THEN
  IMP_RES_TAC dest_inl_v_IMP THEN
  IMP_RES_TAC evaluate_length THEN
  RFS[LIST_LENGTH_1] THEN
  HOL4_RVEQ_TAC THEN RFS[] THEN HOL4_RVEQ_TAC THEN
  REPLICATE_TAC 2 (SIMP[ONCE evaluate_def]) THEN
  SIMP[nsOptBind_def; nsLookup_nsBind_compute] THEN
  SIMP[ONCE evaluate_def] THEN
  IMP_RES_TAC build_conv_check_IMP_nsLookup THEN
  SIMP[pat_bindings_def; pmatch_def; same_type_def; can_pmatch_all_def; same_ctor_def] THEN
  REPLICATE_TAC 7 (SIMP[ONCE evaluate_def]) THEN
  SIMP[do_opapp_def; ONCE find_recfun_def] THEN
  SIMP[GSYM LEFT_EXISTS_IMP_THM] THEN
  QREFINE_TAC "extra + 2" THEN
  SIMP[LEFT_EXISTS_IMP_THM; ARITH_ss] THEN
  SIMP[dec_clock_def; ARITH_ss] THEN
  SIMP[ONCE evaluate_def; ARITH_ss] THEN
  RFS[do_opapp_def; ARITH_ss] THEN
  MATCH_GOALSUB_ABBREV_TAC
    "evaluate (state_clock_fupd (combin_K _) ast)
       (sem_env_v_fupd (combin_K (nsBind _ argv
          (nsBind _ funv (build_rec_env _ (sem_env_v_fupd (combin_K (nsBind _ argx _)) _)
                                        aenv')))) aenv)" THEN
  (* HOL4: fs[LESS_EQ,LESS_EQ_EXISTS] >> rename1 `ck = ck2 + SUC ck1`; the kit's  *)
  (* LESS_EQ rewrite loops with its arithmetic rewrites: the same decomposition *)
  RFS[LESS_EQ; LESS_EQ_EXISTS] THEN
  QBY "?ck2. ck = ck2 + SUC ck1" (QEXISTS_TAC "ck - SUC ck1" THEN ASM_ARITH_TAC) THEN
  POP_ASSUM STRIP_ASSUME_TAC THEN
  RFS[ADD1; ARITH_ss] THEN
  DRULE mk_single_app_unroll_lemma THEN
  SIMP[mk_inl_res_def] THEN
  DISCH_THEN DRULE THEN
  SIMP[ARITH_ss] THEN
  DISCH_THEN(K ALL_TAC) THEN
  STRIP_TAC THEN
  LAST_X_ASSUM(QSPEC_THEN "ck2" MP_TAC) THEN
  (* HOL4: metis_tac[ADD_SYM,ADD_ASSOC] *)
  ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN DRULE THEN
  DISCH_THEN(QSPECL_THEN ["aenv"; "aenv'"; "ast"; "farg"; "argx"; "argv"] MP_TAC) THEN
  SIMP[] THEN SIMP[build_rec_env_def]);;

(* HOL4 [local]; its variable res is not used (type A) *)
let evaluate_tailrec_div_ind_lemma = prove
 (cfDiv_tailrec_subst
  `!ck fbody gbody env env' (st:(FFI)state) farg x v fname st' (res:A).
     mk_single_app (SOME fname) T fbody = SOME gbody /\
     do_con_check (sem_env_c env) (SOME (Short (implode "Inr"))) 1 /\
     (!v. build_conv (sem_env_c env) (SOME (Short (implode "Inr"))) [v] =
          SOME (Conv (SOME (TypeStamp (implode "Inr") 4)) [v])) /\
     do_con_check (sem_env_c env) (SOME (Short (implode "Inl"))) 1 /\
     (!v. build_conv (sem_env_c env) (SOME (Short (implode "Inl"))) [v] =
          SOME (Conv (SOME (TypeStamp (implode "Inl") 4)) [v])) /\
     ~(fname = farg) /\
     ck > 0 /\
     evaluate_ck ck st
       (sem_env_v_fupd (combin_K
          (nsBind (implode "x") v
            (nsBind (implode "f")
               (Closure
                  (sem_env_v_fupd (combin_K
                     (nsBind fname (Recclosure env [(fname,farg,fbody)] fname)
                        (sem_env_v env))) env) farg gbody)
               (build_rec_env tailrec_clos
                  (sem_env_v_fupd (combin_K
                     (nsBind farg x
                        (nsBind fname
                           (Closure
                              (sem_env_v_fupd (combin_K
                                 (nsBind fname (Recclosure env [(fname,farg,fbody)] fname)
                                    (sem_env_v env))) env) farg gbody)
                           (sem_env_v env)))) env)
                  env')))) env)
       [tailrec_body] = (st',Rerr (Rabort Rtimeout_error)) ==>
     ?ck'.
       evaluate_ck ck' st
         (sem_env_v_fupd (combin_K
            (nsBind farg v (build_rec_env [(fname,farg,fbody)] env (sem_env_v env)))) env)
         [fbody] = (st',Rerr (Rabort Rtimeout_error))`,
  (* HOL4's COMPLETE_INDUCTION is HOL Light's num_WF; ARITH_ss (in HOL4's
     simp, fs and rw, a marker in the kit: documented) decides the clock
     tests with ck > 0 *)
  MATCH_MP_TAC num_WF THEN RW[evaluate_ck_def] THEN
  POP_ASSUM MP_TAC THEN
  REPLICATE_TAC 5 (SIMP[ONCE evaluate_def]) THEN
  SIMP[build_rec_env_def; do_opapp_def; ONCE find_recfun_def] THEN
  SIMP[dec_clock_def] THEN
  DRULE mk_single_app_evaluate_single THEN
  MATCH_GOALSUB_ABBREV_TAC "evaluate ast aenv" THEN
  DISCH_THEN(QSPECL_THEN ["ast"; "aenv"] MP_TAC) THEN
  UNABBREV_ALL_TAC THEN SIMP[nsLookup_nsBind_compute] THEN
  SIMP[build_rec_env_def; partially_evaluates_to_def] THEN
  MATCH_GOALSUB_ABBREV_TAC "evaluate ast aenv" THEN
  QCASES_ON "evaluate ast aenv [gbody]" THEN
  RENAME1 "(_,result)" THEN
  REVERSE_TAC (QCASES_ON "result") THENL
   [(* Rerror *)
    RFS[ARITH_ss] THEN REPEAT STRIP_TAC THEN HOL4_RVEQ_TAC THEN
    QEXISTS_TAC "state_clock ast" THEN
    SIMP[ABBR "ast"];
    ALL_TAC] THEN
  SIMP[] THEN
  STRIP_TAC THENL
   [(* Rval([Inr v]) *)
    IMP_RES_TAC evaluate_length THEN
    RFS[LIST_LENGTH_1] THEN
    HOL4_RVEQ_TAC THEN
    IMP_RES_TAC dest_inr_v_IMP THEN
    RFS[] THEN HOL4_RVEQ_TAC THEN
    REPLICATE_TAC 2 (SIMP[ONCE evaluate_def; ARITH_ss]) THEN
    SIMP[nsOptBind_def; ARITH_ss] THEN
    SIMP[ONCE evaluate_def; ARITH_ss] THEN
    SIMP[pat_bindings_def; ARITH_ss] THEN
    SIMP[pmatch_def; can_pmatch_all_def; ARITH_ss] THEN
    IMP_RES_TAC build_conv_check_IMP_nsLookup THEN
    SIMP[same_type_def; same_ctor_def; ARITH_ss] THEN
    SIMP[ONCE evaluate_def; ARITH_ss] THEN
    SIMP[pat_bindings_def; ARITH_ss] THEN
    SIMP[pmatch_def; ARITH_ss] THEN
    SIMP[ONCE evaluate_def; ARITH_ss];
    (* Rval([Inl v]) *)
    IMP_RES_TAC evaluate_length THEN
    RFS[LIST_LENGTH_1] THEN
    HOL4_RVEQ_TAC THEN
    IMP_RES_TAC dest_inl_v_IMP THEN
    RFS[] THEN HOL4_RVEQ_TAC THEN
    REPLICATE_TAC 2 (SIMP[ONCE evaluate_def; ARITH_ss]) THEN
    SIMP[nsOptBind_def; ARITH_ss] THEN
    SIMP[ONCE evaluate_def; ARITH_ss] THEN
    SIMP[pat_bindings_def; ARITH_ss] THEN
    SIMP[pmatch_def; can_pmatch_all_def; ARITH_ss] THEN
    IMP_RES_TAC build_conv_check_IMP_nsLookup THEN
    SIMP[same_type_def; same_ctor_def; ARITH_ss] THEN
    SIMP[ONCE evaluate_def; ARITH_ss] THEN
    SIMP[pat_bindings_def; ARITH_ss] THEN
    SIMP[pmatch_def; can_pmatch_all_def; ARITH_ss] THEN
    SIMP[evaluate_def; ARITH_ss] THEN
    SIMP[do_opapp_def; ONCE find_recfun_def; ARITH_ss] THEN
    (* HOL4's IF_CASES_TAC: COND_CASES_TAC *)
    COND_CASES_TAC THENL
     [STRIP_TAC THEN RFS[ABBR "ast"; do_opapp_def; ONCE find_recfun_def; ARITH_ss] THEN
      ASM_EXISTS_TAC THEN SIMP[];
      ALL_TAC] THEN
    SIMP[ONCE evaluate_def; ARITH_ss] THEN
    QPAT_X_ASSUM "evaluate _ _ [gbody] = _" ASSUME_TAC THEN
    DRULE evaluate_set_clock THEN
    SIMP[] THEN
    DISCH_THEN(QSPEC_THEN "0" STRIP_ASSUME_TAC) THEN
    DRULE mk_single_app_evaluate_single THEN
    DISCH_THEN(QSPECL_THEN ["state_clock_fupd (combin_K ck1) ast"; "aenv"] MP_TAC) THEN
    UNABBREV_ALL_TAC THEN SIMP[] THEN
    SIMP[build_rec_env_def; partially_evaluates_to_def] THEN
    RFS[dest_inr_v_def] THEN
    SIMP[do_opapp_def; ONCE find_recfun_def] THEN STRIP_TAC THEN
    COND_CASES_TAC THENL
     [RFS[dec_clock_def] THEN
      STRIP_TAC THEN HOL4_RVEQ_TAC THEN
      QEXISTS_TAC "ck1" THEN
      SIMP[state_component_equality];
      ALL_TAC] THEN
    SIMP[dec_clock_def] THEN
    MATCH_GOALSUB_ABBREV_TAC "state_clock_fupd (combin_K ack) _" THEN
    QCASES_ON "ack = 0" THENL
     [HOL4_RVEQ_TAC THEN SIMP[evaluate_def; do_opapp_def] THEN
      STRIP_TAC THEN HOL4_RVEQ_TAC THEN QEXISTS_TAC "ck1" THEN
      SIMP[state_component_equality];
      ALL_TAC] THEN
    QBY "ack < ck" (IMP_RES_TAC evaluate_clock THEN RFS[ABBR "ack"; ARITH_ss]) THEN
    STRIP_TAC THEN
    DRULE mk_single_app_unroll_lemma THEN SIMP[mk_inl_res_def] THEN
    DISCH_THEN DRULE THEN
    SIMP[ARITH_ss] THEN
    STRIP_TAC THEN
    QREFINE_TAC "ck1 + (more_clock + 1)" THEN
    SIMP[ARITH_ss] THEN POP_ASSUM(K ALL_TAC) THEN
    FIRST_X_ASSUM DRULE THEN
    DISCH_THEN DRULE THEN
    SIMP[build_rec_env_def] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    SIMP[ARITH_ss] THEN
    ASM_EXISTS_TAC THEN FIRST_X_ASSUM ACCEPT_TAC]);;

(* HOL4 [local]; its variable res is not used (type A) *)
let evaluate_tailrec_div_ind_lemma2 = prove
 (cfDiv_tailrec_subst
  `!ck fbody gbody env env' (st:(FFI)state) farg x v fname st' (res:A).
     mk_single_app (SOME fname) T fbody = SOME gbody /\
     do_con_check (sem_env_c env) (SOME (Short (implode "Inr"))) 1 /\
     (!v. build_conv (sem_env_c env) (SOME (Short (implode "Inr"))) [v] =
          SOME (Conv (SOME (TypeStamp (implode "Inr") 4)) [v])) /\
     do_con_check (sem_env_c env) (SOME (Short (implode "Inl"))) 1 /\
     (!v. build_conv (sem_env_c env) (SOME (Short (implode "Inl"))) [v] =
          SOME (Conv (SOME (TypeStamp (implode "Inl") 4)) [v])) /\
     ~(fname = farg) /\
     evaluate_ck ck st
       (sem_env_v_fupd (combin_K
          (nsBind farg v (build_rec_env [(fname,farg,fbody)] env (sem_env_v env)))) env)
       [fbody] = (st',Rerr (Rabort Rtimeout_error)) ==>
     ?ck. evaluate_ck ck st
       (sem_env_v_fupd (combin_K
          (nsBind (implode "x") v
            (nsBind (implode "f")
               (Closure
                  (sem_env_v_fupd (combin_K
                     (nsBind fname (Recclosure env [(fname,farg,fbody)] fname)
                        (sem_env_v env))) env) farg gbody)
               (build_rec_env tailrec_clos
                  (sem_env_v_fupd (combin_K
                     (nsBind farg x
                        (nsBind fname
                           (Closure
                              (sem_env_v_fupd (combin_K
                                 (nsBind fname (Recclosure env [(fname,farg,fbody)] fname)
                                    (sem_env_v env))) env) farg gbody)
                           (sem_env_v env)))) env)
                  env')))) env)
       [tailrec_body] = (st',Rerr (Rabort Rtimeout_error))`,
  (* HOL4's COMPLETE_INDUCTION is HOL Light's num_WF *)
  MATCH_MP_TAC num_WF THEN RW[evaluate_ck_def] THEN
  QREFINE_TAC "ck' + 1" THEN
  (* ARITH_ss: in HOL4's simp, a marker in the kit (documented) *)
  REPLICATE_TAC 5 (SIMP[ONCE evaluate_def; ARITH_ss]) THEN
  SIMP[build_rec_env_def; do_opapp_def; ONCE find_recfun_def; ARITH_ss] THEN
  SIMP[dec_clock_def; ARITH_ss] THEN
  POP_ASSUM MP_TAC THEN
  DRULE mk_single_app_evaluate_single THEN
  MATCH_GOALSUB_ABBREV_TAC "evaluate ast aenv" THEN
  DISCH_THEN(QSPECL_THEN ["ast"; "aenv"] MP_TAC) THEN
  UNABBREV_ALL_TAC THEN SIMP[nsLookup_nsBind_compute] THEN
  SIMP[build_rec_env_def; partially_evaluates_to_def] THEN
  MATCH_GOALSUB_ABBREV_TAC "evaluate ast aenv" THEN
  QCASES_ON "evaluate ast aenv [gbody]" THEN
  RENAME1 "(_,result)" THEN
  REVERSE_TAC (QCASES_ON "result") THENL
   [(* Rerror *)
    RFS[] THEN REPEAT STRIP_TAC THEN HOL4_RVEQ_TAC THEN
    QEXISTS_TAC "state_clock ast" THEN
    SIMP[ABBR "ast"];
    ALL_TAC] THEN
  SIMP[] THEN
  STRIP_TAC THENL
   [(* Rval([Inr v]) *)
    IMP_RES_TAC evaluate_length THEN
    RFS[LIST_LENGTH_1];
    (* Rval([Inl v]) *)
    IMP_RES_TAC evaluate_length THEN
    RFS[LIST_LENGTH_1] THEN STRIP_TAC THEN
    HOL4_RVEQ_TAC THEN
    IMP_RES_TAC dest_inl_v_IMP THEN
    RFS[] THEN HOL4_RVEQ_TAC THEN
    QPAT_X_ASSUM "evaluate _ _ [gbody] = _" ASSUME_TAC THEN
    DRULE evaluate_set_clock THEN
    DISCH_THEN(QSPEC_THEN "0" MP_TAC) THEN
    ANTS_TAC THENL [SIMP[]; ALL_TAC] THEN
    STRIP_TAC THEN
    QREFINE_TAC "ck1 + extra" THEN
    QUNABBREV_TAC "ast" THEN
    DRULE evaluate_add_to_clock THEN
    SIMP[] THEN DISCH_THEN(K ALL_TAC) THEN
    REPLICATE_TAC 2 (SIMP[ONCE evaluate_def; ARITH_ss]) THEN
    SIMP[nsOptBind_def; ARITH_ss] THEN
    SIMP[ONCE evaluate_def; ARITH_ss] THEN
    SIMP[pat_bindings_def; ARITH_ss] THEN
    SIMP[pmatch_def; can_pmatch_all_def; ARITH_ss] THEN
    IMP_RES_TAC build_conv_check_IMP_nsLookup THEN
    SIMP[same_type_def; same_ctor_def; ARITH_ss] THEN
    RFS[do_opapp_def; ONCE find_recfun_def; ARITH_ss] THEN
    (* HOL4: qhdtm_x_assum `COND` mp_tac; IF_CASES_TAC is COND_CASES_TAC *)
    QPAT_X_ASSUM "if _ then _ else _" MP_TAC THEN
    COND_CASES_TAC THENL
     [STRIP_TAC THEN HOL4_RVEQ_TAC THEN QEXISTS_TAC "0" THEN
      SIMP[evaluate_def; do_opapp_def; ONCE find_recfun_def; state_component_equality];
      ALL_TAC] THEN
    STRIP_TAC THEN
    QREFINE_TAC "extra + 2" THEN
    SIMP[ONCE evaluate_def; ARITH_ss] THEN
    SIMP[pat_bindings_def; ARITH_ss] THEN
    SIMP[pmatch_def; can_pmatch_all_def; ARITH_ss] THEN
    SIMP[evaluate_def; ARITH_ss] THEN
    SIMP[do_opapp_def; ONCE find_recfun_def; ARITH_ss] THEN
    SIMP[ONCE evaluate_def; ARITH_ss] THEN
    SIMP[dec_clock_def; ARITH_ss] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MP_CANON) THEN
    RFS[dec_clock_def] THEN
    (* HOL4's HINT_EXISTS_TAC (not in the kit): the witness it finds *)
    QEXISTS_TAC "state_clock q - 1" THEN SIMP[] THEN
    IMP_RES_TAC evaluate_clock THEN RFS[ARITH_ss]]);;

(* HOL4 [local] *)
let lprefix_mono_lprefix = prove
 (`!(f:num->(A)llist) i k.
     (!i. LPREFIX (f i) (f (i + 1)))
     ==> LPREFIX (f i) (f (i + (k:num)))`,
  RW[] THEN HOL4_INDUCT_ON "k" THEN RFS[] THEN
  FIRST_X_ASSUM(QSPEC_THEN "i + k" ASSUME_TAC) THEN
  RFS[ADD1] THEN
  ASM_METIS_TAC[LPREFIX_TRANS]);;

(* HOL4 [local] *)
let gify = prove
 (`!g n.
     (!i. g i < g (i + 1))
     ==> ?k (i:num). g i = (n:num) + k`,
  REPEAT STRIP_TAC THEN
  QBY "n <= g n"
   (HOL4_INDUCT_ON "n" THEN SIMP[] THEN
    QPAT_X_ASSUM "!i. _ < _" (QSPEC_THEN "n" MP_TAC) THEN
    SIMP[] THEN STRIP_TAC THEN
    (* HOL4: fs[LESS_EQ,LESS_EQ_EXISTS,ADD1] >> metis_tac[ADD_ASSOC], on      *)
    (* HOL4's arithmetic normal form; here the same step by arithmetic       *)
    REWRITE_TAC[ADD1] THEN ASM_ARITH_TAC) THEN
  RFS[LESS_EQ_EXISTS] THEN
  ASM_METIS_TAC[ADD_SYM]);;

let lprefix_lub_unskip = prove
 (`(!i. LPREFIX ((f:num->(A)llist) i) (f (i + 1))) /\
   (!i. g i < g (i + 1)) /\
   lprefix_lub (IMAGE (\i. f i) (:num)) l
   ==>
   lprefix_lub (IMAGE (\i. f (g i)) (:num)) l`,
  RW[lprefix_lub_def] THENL [ASM_METIS_TAC[]; ALL_TAC] THEN
  LAST_X_ASSUM MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN HOL4_RVEQ_TAC THEN
  (* HOL4's script names the variable of the IMAGE i; the port's is x *)
  DRULE gify THEN
  DISCH_THEN(QSPEC_THEN "x" STRIP_ASSUME_TAC) THEN
  DRULE lprefix_mono_lprefix THEN
  DISCH_THEN(QSPECL_THEN ["x"; "k"] ASSUME_TAC) THEN
  MATCH_MP_TAC(GEN_ALL LPREFIX_TRANS) THEN ASM_EXISTS_TAC THEN SIMP[] THEN
  ASM_METIS_TAC[]);;

let mk_tailrec_closure_sound_basic = prove
 (`!fv env. mk_tailrec_closure (Recclosure env [(fname,farg,fbody)] fname) = SOME fv
     /\ do_con_check (sem_env_c env) (SOME (Short (implode "Inr"))) 1
     /\ (!v. build_conv (sem_env_c env) (SOME (Short (implode "Inr"))) [v] =
            SOME (Conv (SOME (TypeStamp (implode "Inr") 4)) [v]))
     /\ do_con_check (sem_env_c env) (SOME (Short (implode "Inl"))) 1
     /\ (!v. build_conv (sem_env_c env) (SOME (Short (implode "Inl"))) [v] =
            SOME (Conv (SOME (TypeStamp (implode "Inl") 4)) [v]))
     /\ ~(fname = farg)
     /\ cfApp_app_basic (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) fv x H Q
     ==> cfApp_app_basic p (Recclosure env [(fname,farg,fbody)] fname) x H Q`,
  RW[mk_tailrec_closure_def; mk_stepfun_closure_def; cfApp_app_basic_def] THEN
  FIRST_X_ASSUM DRULE THEN
  DISCH_THEN DRULE THEN
  STRIP_TAC THEN
  ASM_EXISTS_TAC THEN RFS[do_opapp_def] THEN
  SIMP[find_recfun_def] THEN
  ASM_EXISTS_TAC THEN
  SIMP[] THEN HOL4_RVEQ_TAC THEN QCASES_ON "r" THEN
  RFS[evaluate_to_heap_def] THEN
  TRY(
    RENAME1 "lprefix_lub _ _" THEN
    (* HOL4's conj_asm1_tac (not in the kit) *)
    MATCH_MP_TAC (TAUT `!a b. a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
     [STRIP_TAC THEN
      QPAT_X_ASSUM "!ck. ?st. _" MP_TAC THEN
      SIMP[GSYM LEFT_EXISTS_IMP_THM] THEN
      QREFINE_TAC "ck1 + 2" THEN
      (* ARITH_ss: in HOL4's simp, a marker in the kit (documented) *)
      SIMP[LEFT_EXISTS_IMP_THM; ARITH_ss] THEN
      SIMP[evaluate_ck_def; ARITH_ss] THEN
      REPLICATE_TAC 8 (SIMP[ONCE evaluate_def; ARITH_ss]) THEN
      SIMP[build_rec_env_def; nsLookup_nsBind_compute; do_opapp_def; ONCE find_recfun_def;
           ARITH_ss] THEN
      SIMP[ONCE dec_clock_def; ARITH_ss] THEN
      SIMP[ONCE evaluate_def; ARITH_ss] THEN
      SIMP[dec_clock_def; ARITH_ss] THEN
      STRIP_TAC THEN
      MATCH_MP_TAC (CONV_RULE (CAKE_SIMPLIFY_CONV (srw_ss ())
                                 [build_rec_env_def; evaluate_ck_def])
                      evaluate_tailrec_diverge_lemma) THEN
      ASM_EXISTS_TAC THEN SIMP[] THEN
      ASM_EXISTS_TAC THEN SIMP[];
      DISCH_TAC] THEN
    MATCH_ASMSUB_ABBREV_TAC "lprefix_lub (IMAGE f _)" THEN
    QBY "!i. LPREFIX (f i) (f (i + 1))"
      (RW[ABBR "f"; LPREFIX_fromList; from_toList] THEN
       SIMP[evaluate_ck_def] THEN
       QBY "state_clock_fupd (combin_K (i + 1)) (st:(FFI)state) =
            state_clock_fupd (combin_K (state_clock (state_clock_fupd (combin_K i) st) + 1))
              (state_clock_fupd (combin_K i) st)"
         (SIMP[state_component_equality]) THEN
       ASM_METIS_TAC[io_events_mono_def; evaluate_add_to_clock_io_events_mono]) THEN
    (* HOL4's GEN_ALL (the quantifier order of its qspecl_then below) *)
    DRULE(kit_hol4_gen_all lprefix_lub_unskip) THEN
    (* HOL4: simp[SimpR ``$==>``, lprefix_lub_def], which unfolds only the   *)
    (* conclusion; the kit's SIMPR does not restrict SIMP on ==>              *)
    CONV_TAC (RAND_CONV (CAKE_SIMPLIFY_CONV (srw_ss ()) [lprefix_lub_def])) THEN
    STRIP_TAC THEN
    CONJ_TAC THENL
     [POP_ASSUM(QSPECL_THEN ["l"; "\\ck. ck + 2"] MP_TAC) THEN
      SIMP[ARITH_ss] THEN
      ANTS_TAC THENL [SIMP[ETA_THM]; ALL_TAC] THEN
      (* HOL4: qhdtm_x_assum `lprefix_lub` kall_tac *)
      QPAT_X_ASSUM "lprefix_lub _ _" (K ALL_TAC) THEN STRIP_TAC THEN
      QUNABBREV_TAC "f" THEN
      REPEAT STRIP_TAC THEN
      RFS[lprefix_lub_def] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      HOL4_RVEQ_TAC THEN
      MATCH_GOALSUB_ABBREV_TAC "evaluate_ck ck ast aenv aexp" THEN
      QCASES_ON "evaluate_ck ck ast aenv aexp" THEN
      SIMP[evaluate_ck_def] THEN
      REPLICATE_TAC 8 (SIMP[ONCE evaluate_def; ARITH_ss]) THEN
      SIMP[build_rec_env_def; do_opapp_def; ONCE find_recfun_def; dec_clock_def; ARITH_ss] THEN
      SIMP[ONCE evaluate_def; ARITH_ss] THEN
      DRULE evaluate_tailrec_div_ind_lemma2 THEN
      REPEAT(DISCH_THEN DRULE) THEN
      DISCH_THEN(QSPEC_THEN "ck" MP_TAC) THEN SIMP[ABBR "aexp"] THEN
      (* HOL4 unabbreviates first; the kit's abbreviation of the variable ck  *)
      (* would then be undone, so the instance is taken first                  *)
      QPAT_X_ASSUM "!ck. ?st. evaluate_ck _ _ _ _ = _" (QSPEC_THEN "ck" ASSUME_TAC) THEN
      UNABBREV_ALL_TAC THEN
      RFS[] THEN HOL4_RVEQ_TAC THEN DISCH_THEN DRULE THEN
      SIMP[evaluate_ck_def; build_rec_env_def] THEN
      ASM_METIS_TAC[FST];
      POP_ASSUM(QSPECL_THEN ["l"; "\\ck. ck + 3"] MP_TAC) THEN
      SIMP[ARITH_ss] THEN
      ANTS_TAC THENL [SIMP[ETA_THM]; ALL_TAC] THEN
      QPAT_X_ASSUM "lprefix_lub _ _" (K ALL_TAC) THEN STRIP_TAC THEN
      QUNABBREV_TAC "f" THEN
      RFS[lprefix_lub_def] THEN
      REPEAT STRIP_TAC THEN LAST_X_ASSUM MATCH_MP_TAC THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      HOL4_RVEQ_TAC THEN
      MATCH_GOALSUB_ABBREV_TAC "evaluate_ck (ck + 3) ast aenv aexp" THEN
      QCASES_ON "evaluate_ck (ck + 3) ast aenv aexp" THEN
      QPAT_ASSUM "!ck. ?st'. evaluate_ck ck ast aenv aexp = _"
        (QSPEC_THEN "ck + 3" STRIP_ASSUME_TAC) THEN
      RFS[] THEN HOL4_RVEQ_TAC THEN
      POP_ASSUM MP_TAC THEN UNABBREV_ALL_TAC THEN
      SIMP[evaluate_ck_def] THEN
      REPLICATE_TAC 8 (SIMP[ONCE evaluate_def; ARITH_ss]) THEN
      SIMP[build_rec_env_def; do_opapp_def; ONCE find_recfun_def; dec_clock_def; ARITH_ss] THEN
      SIMP[ONCE evaluate_def; ARITH_ss] THEN
      STRIP_TAC THEN
      DRULE evaluate_tailrec_div_ind_lemma THEN
      REPEAT(DISCH_THEN DRULE) THEN
      (* HOL4's script names this clock i; the port's is ck *)
      DISCH_THEN(QSPEC_THEN "ck + 1" MP_TAC) THEN SIMP[ARITH_ss] THEN
      SIMP[build_rec_env_def] THEN
      SIMP[evaluate_ck_def] THEN
      DISCH_THEN DRULE THEN
      STRIP_TAC THEN
      RENAME1 "evaluate (state_clock_fupd (combin_K newclock) _)" THEN
      QEXISTS_TAC "newclock" THEN
      SIMP[]]) THEN
  QEXISTS_TAC "ck" THEN
  QREFINE_TAC "state_clock_fupd (combin_K _) st'" THEN
  RFS[st2heap_def] THEN
  MATCH_MP_TAC evaluate_tailrec_lemma THEN
  SIMP[]);;

let mk_tailrec_closure_sound = prove
 (`!fv env. mk_tailrec_closure (Recclosure env [(fname,farg,fbody)] fname) = SOME fv
     /\ do_con_check (sem_env_c env) (SOME (Short (implode "Inr"))) 1
     /\ (!v. build_conv (sem_env_c env) (SOME (Short (implode "Inr"))) [v] =
            SOME (Conv (SOME (TypeStamp (implode "Inr") 4)) [v]))
     /\ do_con_check (sem_env_c env) (SOME (Short (implode "Inl"))) 1
     /\ (!v. build_conv (sem_env_c env) (SOME (Short (implode "Inl"))) [v] =
            SOME (Conv (SOME (TypeStamp (implode "Inl") 4)) [v]))
     /\ ~(fname = farg)
     /\ cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) fv [x] H Q
     ==> cfApp_app p (Recclosure env [(fname,farg,fbody)] fname) [x] H Q`,
  ASM_METIS_TAC[mk_tailrec_closure_sound_basic; cfApp_app_def]);;

let some_tailrec_clos_def = cake_def (cfDiv_tailrec_subst
  `some_tailrec_clos env = Recclosure env tailrec_clos (implode "tailrec")`);;

let POSTv_eq = prove
 (`(POSTv) (Q:v->hprop) (r:res) (h:heap) <=> ?v. r = cf_Val v /\ Q v h`,
  CASES_ON `r:res` THEN RFS[POSTd_def; POST_def; set_sep_cond_def; set_sep_emp_def]);;

let get_index_def = cake_def
  `get_index (st:A) states i = if i = 0 then (i,st) else
                                (i, states (get_index st states (i - 1)))`;;

let FFI_full_IN_st2heap_IMP = prove
 (`cf_FFI_full io IN st2heap p (s:(FFI)state) ==> ffi_state_io_events (state_ffi s) = io`,
  STRIP_TAC THEN RFS[st2heap_def] THENL
   [RFS[store2heap_def; FFI_full_NOT_IN_store2heap_aux]; ALL_TAC] THEN
  CASES_ON `p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)` THEN
  RFS[ffi2heap_def] THEN
  QCASES_ON "parts_ok (state_ffi s) (q,r)" THEN RFS[]);;

let evaluate_ck_timeout_error_IMP = prove
 (`evaluate_ck ck (st:(FFI)state) env exps = (st1,Rerr (Rabort Rtimeout_error)) /\
   ck0 <= ck ==>
   ?st2. evaluate_ck ck0 st env exps = (st2,Rerr (Rabort Rtimeout_error))`,
  RW[] THEN CCONTR_TAC THEN RFS[] THEN
  RFS[evaluate_ck_def] THEN
  QCASES_ON "evaluate (state_clock_fupd (combin_K ck0) st) env exps" THEN RFS[] THEN
  (* NOT_ss and ARITH_ss: opt-in in the kit, in HOL4's fs (documented) *)
  DRULE evaluate_add_to_clock THEN RFS[NOT_ss] THEN
  QEXISTS_TAC "ck - ck0" THEN RFS[ARITH_ss]);;

(* HOL4 [local]: a second copy of the theorem above, as in HOL4 *)
let lprefix_mono_lprefix = prove
 (`!(f:num->(A)llist) i k.
     (!i. LPREFIX (f i) (f (i + 1)))
     ==> LPREFIX (f i) (f (i + (k:num)))`,
  RW[] THEN HOL4_INDUCT_ON "k" THEN RFS[] THEN
  FIRST_X_ASSUM(QSPEC_THEN "i + k" ASSUME_TAC) THEN
  RFS[ADD1] THEN
  ASM_METIS_TAC[LPREFIX_TRANS]);;

(* HOL4 [local]: a second copy of the theorem above, as in HOL4 *)
let gify = prove
 (`!g n.
     (!i. g i < g (i + 1))
     ==> ?k (i:num). g i = (n:num) + k`,
  REPEAT STRIP_TAC THEN
  QBY "n <= g n"
   (HOL4_INDUCT_ON "n" THEN SIMP[] THEN
    QPAT_X_ASSUM "!i. _ < _" (QSPEC_THEN "n" MP_TAC) THEN
    SIMP[] THEN STRIP_TAC THEN
    (* HOL4: fs[LESS_EQ,LESS_EQ_EXISTS,ADD1] >> metis_tac[ADD_ASSOC], on      *)
    (* HOL4's arithmetic normal form; here the same step by arithmetic       *)
    REWRITE_TAC[ADD1] THEN ASM_ARITH_TAC) THEN
  RFS[LESS_EQ_EXISTS] THEN
  ASM_METIS_TAC[ADD_SYM]);;

let lprefix_lub_skip = prove
 (`(!i. LPREFIX ((f:num->(A)llist) i) (f (i + 1))) /\
   (!i. g i < g (i + 1)) /\
   lprefix_lub (IMAGE (\i. f (g i)) (:num)) l
   ==>
   lprefix_lub (IMAGE (\i. f i) (:num)) l`,
  RW[lprefix_lub_def] THENL
   [(* HOL4's script names the variable of the IMAGE i; the port's is x *)
    DRULE gify THEN
    DISCH_THEN(QSPEC_THEN "x" STRIP_ASSUME_TAC) THEN
    DRULE lprefix_mono_lprefix THEN
    DISCH_THEN(QSPECL_THEN ["x"; "k"] ASSUME_TAC) THEN
    MATCH_MP_TAC(GEN_ALL LPREFIX_TRANS) THEN ASM_EXISTS_TAC THEN SIMP[] THEN
    ASM_METIS_TAC[];
    ALL_TAC] THEN
  LAST_X_ASSUM MATCH_MP_TAC THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_METIS_TAC[]);;

let SUM_GENLIST_SUC = prove
 (`SUM (list_of_seq f (SUC n)) = f n + SUM (list_of_seq f n)`,
  RFS[GENLIST; SNOC_APPEND; SUM_APPEND; ARITH_ss]);;

let SUM_GENLIST_LESS_EQ = prove
 (`!n m f. n <= m ==> SUM (list_of_seq f n) <= SUM (list_of_seq f m)`,
  (* HOL4's Cases_on `m` frees the bound m first (FREEUP); the kit's CASES_ON *)
  (* does not: GEN_TAC first                                                *)
  HOL4_INDUCT_TAC THEN GEN_TAC THEN CASES_ON `m:num` THEN RFS[GENLIST_CONS]);;

let tailrec_POSTd = prove
 (`!(p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) env fv xv H Q.
     nsLookup (sem_env_c env) (Short (implode "Inr")) = SOME (1,inr) /\ same_type inr inl /\
     nsLookup (sem_env_c env) (Short (implode "Inl")) = SOME (1,inl) /\ ~(inr = inl) /\
     (?Hs events vs io.
        vs 0 = xv /\ H ==>> Hs 0 /\
        (!i. ?P. Hs i = P STAR set_sep_one (cf_FFI_full (events i))) /\
        (!i.
           (cfApp_app p fv [vs i] (Hs i)
              (POSTv v'. set_sep_cond (v' = Conv (SOME inl) [vs (SUC i)]) STAR
                         Hs (SUC i)))) /\
        lprefix_lub (IMAGE (llist_fromList o events) (:num)) io /\
        Q io)
     ==>
     cfApp_app p (some_tailrec_clos env) [fv; xv] H ((POSTd) Q)`,
  REPEAT STRIP_TAC THEN
  RW[cfApp_app_def; cfApp_app_basic_def] THEN
  RFS[some_tailrec_clos_def; do_opapp_def; ONCE find_recfun_def] THEN
  RFS[POSTv_eq; PULL_EXISTS; SEP_EXISTS_THM; cond_STAR] THEN
  REWRITE_TAC[CONJ_ASSOC] THEN
  ONCE_REWRITE_TAC[CONJ_COMM] THEN
  SIMP[ONCE evaluate_to_heap_def] THEN
  RFS[evaluate_ck_def; evaluate_def; PULL_EXISTS; st2heap_clock] THEN
  QBY "SPLIT3 (st2heap p st) (h_i,h_k,{})" (RFS[SPLIT3_def; SPLIT_def]) THEN
  ASM_EXISTS_TAC THEN RFS[] THEN
  (* HOL4's goal_assum (first_assum o mp_then Any mp_tac) (not in the kit): *)
  (* the witness it finds                                                   *)
  QEXISTS_TAC "H" THEN RFS[] THEN
  REPEAT STRIP_TAC THEN
  RENAME_TAC ["SPLIT (st2heap p st1) (h_j,h_l)"] THEN
  QEXISTS_TAC "cf_Div io" THEN
  RFS[POSTd_eq] THEN RFS[set_sep_emp_def] THEN
  QEXISTS_TAC "(:heap_part) DIFF h_l" THEN
  QEXISTS_TAC "(:heap_part)" THEN
  CONJ_TAC THENL
   [RFS[SPLIT3_def; IN_DISJOINT; EXTENSION] THEN
    (* EXCLUDED_MIDDLE and NOT_ss: in HOL4's fs, not in the kit's default  *)
    (* simpset (documented)                                                *)
    RFS[EXCLUDED_MIDDLE; NOT_ss];
    ALL_TAC] THEN
  RFS[evaluate_to_heap_def] THEN
  RFS[cfApp_app_def; cfApp_app_basic_def; POSTv_eq; PULL_EXISTS] THEN
  RFS[evaluate_to_heap_def; PULL_EXISTS; cond_STAR] THEN
  QABBREV_TAC "assert_Hs = \\i st. ?h_i h_k. SPLIT (st2heap p st) (h_i,h_k) /\\ Hs i h_i" THEN
  QBY "!i st0. assert_Hs i st0 ==>
         ?env exp ck st1. assert_Hs (i+1) st1 /\\ do_opapp [fv; vs i] = SOME (env,exp) /\\
           evaluate_ck ck st0 env [exp] = (st1,Rval [Conv (SOME inl) [vs (i+1)]]) /\\
           state_clock st1 = 0"
   (RFS[ABBR "assert_Hs"; PULL_EXISTS] THEN REPEAT STRIP_TAC THEN
    FIRST_ASSUM DRULE THEN DISCH_THEN DRULE THEN
    STRIP_TAC THEN RFS[ADD1] THEN
    RFS[evaluate_ck_def] THEN
    DRULE evaluate_set_clock THEN
    DISCH_THEN (QSPEC_THEN "0" MP_TAC) THEN STRIP_TAC THEN RFS[] THEN
    QEXISTS_TAC "ck1" THEN RFS[st2heap_clock] THEN
    RENAME_TAC ["SPLIT3 (st2heap p st4) (h1,h2,h3)"] THEN
    QEXISTS_TAC "h1" THEN RFS[] THEN
    QEXISTS_TAC "h2 UNION h3" THEN RFS[] THEN
    (* HOL4: fs[SPLIT3_def,SPLIT_def,IN_DISJOINT,AC UNION_COMM UNION_ASSOC] *)
    (* >> metis_tac[]: the set reasoning by SPLIT_TAC, as in app_opapp_intro *)
    SPLIT_TAC) THEN
  (* HOL4 writes the pair x as let (i,st0) = x (here FST x and SND x), then *)
  (* fs[FORALL_PROD] >> metis_tac[], SKOLEM_THM and rename_conv to its       *)
  (* names clocks and states                                                 *)
  QBY "!x. ?ck st1. assert_Hs (FST x) (SND x) ==>
         ?env exp. assert_Hs (FST x + 1) st1 /\\ do_opapp [fv; vs (FST x)] = SOME (env,exp) /\\
           evaluate_ck ck (SND x) env [exp] = (st1,Rval [Conv (SOME inl) [vs (FST x + 1)]]) /\\
           state_clock st1 = 0"
    (REWRITE_TAC[FORALL_PAIR_THM] THEN ASM_MESON_TAC[]) THEN
  POP_ASSUM (MP_TAC o REWRITE_RULE[SKOLEM_THM]) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `clocks:num#(FFI)state->num`
    (X_CHOOSE_TAC `states:num#(FFI)state->(FFI)state`)) THEN
  QABBREV_TAC "get_i = get_index st1 states" THEN
  QABBREV_TAC "cks = clocks o get_i" THEN
  QABBREV_TAC "sts = \\i. if i = 0 then st1 else states (get_index st1 states (i-1))" THEN
  QBY "!i. ?env exp. do_opapp [fv; vs i] = SOME (env,exp) /\\
          evaluate_ck (cks i) (sts i) env [exp] = (sts (i+1),Rval [Conv (SOME inl) [vs (i + 1)]]) /\\
          state_clock (sts (i+1)) = 0 /\\ assert_Hs i (sts i) /\\ assert_Hs (i+1) (sts (i+1))"
   (HOL4_INDUCT_TAC THENL
     [RFS[ABBR "sts"; ABBR "cks"; ABBR "get_i"] THEN
      QBY "assert_Hs 0 st1" (RFS[ABBR "assert_Hs"] THEN ASM_EXISTS_TAC THEN RFS[SEP_IMP_def]) THEN
      RFS[] THEN ONCE_REWRITE_TAC[get_index_def] THEN RFS[] THEN
      FIRST_X_ASSUM DRULE THEN STRIP_TAC THEN RFS[];
      ALL_TAC] THEN
    (* ARITH_ss: in HOL4's fs and simp, a marker in the kit (documented) *)
    RFS[ADD1; ARITH_ss] THEN
    FIRST_X_ASSUM DRULE THEN
    STRIP_TAC THEN RFS[ARITH_ss] THEN
    QBY "states (i + 1,sts (i + 1)) = sts (i+2)"
      (RFS[ABBR "sts"; ABBR "cks"; ABBR "get_i"; ARITH_ss] THEN
       ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN
       SIMP[ONCE get_index_def; ARITH_ss]) THEN
    QBY "clocks (i + 1,sts (i + 1)) = cks (i+1)"
      (RFS[ABBR "sts"; ABBR "cks"; ABBR "get_i"; ARITH_ss] THEN
       ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN
       SIMP[ONCE get_index_def; ARITH_ss]) THEN
    RFS[]) THEN
  QABBREV_TAC "cks_sum = \\i. SUM (list_of_seq cks i) + 3 * i" THEN
  (* HOL4's qabbrev_tac with the antiquotation ^tailrec_clos: the steps of *)
  (* QABBREV_TAC on the term (cfDiv_tailrec_subst puts the closure in)      *)
  CAKE_CLEAN_ASM_TAC THEN
  kit_hol4_abb (cfDiv_tailrec_subst
    `\i. sem_env_v_fupd (combin_K (nsBind (implode "x") ((vs:num->v) i)
           (nsBind (implode "f") (fv:v) (build_rec_env tailrec_clos (env:v sem_env) (sem_env_v env))))) env`,
    `nth_env:num->(v)sem_env`) THEN
  SUBGOAL_THEN (cfDiv_tailrec_subst
      `sem_env_v_fupd (combin_K (nsBind (implode "x") ((vs:num->v) 0)
         (nsBind (implode "f") (fv:v) (build_rec_env tailrec_clos (env:v sem_env) (sem_env_v env)))))
         env = (nth_env:num->(v)sem_env) 0`) ASSUME_TAC THENL
   [RFS[ABBR "nth_env"]; ALL_TAC] THEN
  RFS[] THEN POP_ASSUM(K ALL_TAC) THEN
  (* HOL4's qabbrev_tac `body = ^let_a`, as above *)
  CAKE_CLEAN_ASM_TAC THEN kit_hol4_abb (cfDiv_tailrec_body, `body:exp`) THEN
  QBY "!i n. i <= n ==> ?st'. evaluate_ck (cks_sum n - cks_sum i) (sts i) (nth_env i) [body] =
             (st',Rerr (Rabort Rtimeout_error)) /\\ ffi_state_io_events (state_ffi st') = events n"
   (COMPLETE_INDUCT_ON "n - i" THEN RW[] THEN
    RFS[PULL_FORALL] THEN QCASES_ON "n = i" THEN RFS[] THEN HOL4_RVEQ_TAC THENL
     [SIMP[ONCE evaluate_def; ABBR "body"; evaluate_ck_def] THEN
      SIMP[ONCE evaluate_def; ABBR "nth_env"] THEN
      REPLICATE_TAC 4 (SIMP[ONCE evaluate_def]) THEN
      FIRST_X_ASSUM (QSPEC_THEN "i" MP_TAC) THEN RW[] THEN RFS[] THEN
      QUNABBREV_TAC "assert_Hs" THEN RFS[] THEN
      LAST_X_ASSUM (QSPEC_THEN "i" MP_TAC) THEN
      RW[] THEN RFS[] THEN RFS[STAR_def; set_sep_one_def; SPLIT_def; EXTENSION] THEN
      MATCH_MP_TAC FFI_full_IN_st2heap_IMP THEN ASM_METIS_TAC[];
      ALL_TAC] THEN
    SIMP[ONCE evaluate_def; ABBR "body"; evaluate_ck_def] THEN
    SIMP[ONCE evaluate_def; ABBR "nth_env"] THEN
    REPLICATE_TAC 3 (SIMP[ONCE evaluate_def]) THEN
    QPAT_X_ASSUM "!i. ?x. _" (QSPEC_THEN "i" MP_TAC) THEN RW[] THEN RFS[] THEN
    QBY "cks_sum i + 3 + cks i <= cks_sum n"
      (RFS[ABBR "cks_sum"] THEN
       QBY "SUC i <= n" (RFS[ARITH_ss]) THEN
       (* HOL4: pop_assum mp_tac >> simp[Once LESS_EQ_EXISTS] >> rw[ADD1,..]; *)
       (* the kit's ONCE rewrites the conclusion first: the same decomposition *)
       QBY "?p'. n = i + (p' + 1)" (QEXISTS_TAC "n - (i + 1)" THEN ASM_ARITH_TAC) THEN
       POP_ASSUM STRIP_ASSUME_TAC THEN RW[ADD1; LEFT_ADD_DISTRIB] THEN RFS[] THEN
       QSUFF_TAC "SUM (list_of_seq cks i) + cks i <= SUM (list_of_seq cks (i + (p' + 1)))" THENL
        [RFS[ARITH_ss]; ALL_TAC] THEN
       RFS[GSYM SUM_GENLIST_SUC; ARITH_ss] THEN
       MATCH_MP_TAC SUM_GENLIST_LESS_EQ THEN RFS[ARITH_ss]) THEN
    SIMP[dec_clock_def; nsOptBind_def; ARITH_ss] THEN
    RFS[evaluate_ck_def] THEN
    DRULE evaluate_add_to_clock THEN RFS[] THEN
    DISCH_THEN (QSPEC_THEN "(cks_sum n - (cks_sum i + 1)) - cks i" MP_TAC) THEN
    QBY "cks i + ((cks_sum n - (cks_sum i + 1)) - cks i) = cks_sum n - (cks_sum i + 1)"
      ASM_ARITH_TAC THEN
    RFS[] THEN
    DISCH_THEN(K ALL_TAC) THEN
    REPLICATE_TAC 3 (SIMP[ONCE evaluate_def; ARITH_ss]) THEN
    RFS[pat_bindings_def; ARITH_ss] THEN
    RFS[pmatch_def; can_pmatch_all_def; same_ctor_def; same_type_def; ARITH_ss] THEN
    RFS[build_rec_env_def; ARITH_ss] THEN
    REPLICATE_TAC 3 (SIMP[ONCE evaluate_def; ARITH_ss]) THEN
    REPLICATE_TAC 3 (SIMP[ONCE evaluate_def; ARITH_ss]) THEN
    SIMP[ONCE evaluate_def; ARITH_ss] THEN
    SIMP[do_opapp_def; ONCE find_recfun_def; ARITH_ss] THEN
    SIMP[ONCE evaluate_def; ARITH_ss] THEN
    RFS[dec_clock_def; ARITH_ss] THEN
    QBY "cks i + (cks_sum i + 3) = cks_sum (i+1)"
      (RFS[ABBR "cks_sum"; GSYM ADD1] THEN RFS[GENLIST] THEN
       RFS[SNOC_APPEND; SUM_APPEND; ARITH_ss]) THEN
    RFS[AND_IMP_INTRO; build_rec_env_def; ARITH_ss]) THEN
  POP_ASSUM (QSPEC_THEN "0" MP_TAC) THEN
  RFS[ABBR "sts"] THEN STRIP_TAC THEN
  QBY "cks_sum 0 = 0" (RFS[ABBR "cks_sum"]) THEN RFS[] THEN
  CONJ_TAC THENL
   [RW[] THEN FIRST_ASSUM (QSPEC_THEN "ck" MP_TAC) THEN
    STRIP_TAC THEN IMP_RES_TAC evaluate_ck_timeout_error_IMP THEN
    POP_ASSUM MATCH_MP_TAC THEN
    UNABBREV_ALL_TAC THEN RFS[GENLIST_CONS; ARITH_ss];
    ALL_TAC] THEN
  MATCH_MP_TAC (GEN_ALL lprefix_lub_skip) THEN
  QEXISTS_TAC "cks_sum" THEN
  RFS[LPREFIX_fromList; from_toList] THEN
  RW[] THENL
   [RFS[evaluate_ck_def] THEN
    MP_TAC (ISPECL [`state_clock_fupd (combin_K ck) (st1:(FFI)state)`;
                    `(nth_env:num->(v)sem_env) 0`; `[body:exp]`; `1`]
                   (CONJUNCT1 evaluate_add_to_clock_io_events_mono)) THEN
    RFS[io_events_mono_def];
    RFS[ABBR "cks_sum"] THEN
    QSUFF_TAC "SUM (list_of_seq cks ck) <= SUM (list_of_seq cks (ck + 1))" THENL
     [RFS[ARITH_ss]; ALL_TAC] THEN
    MATCH_MP_TAC SUM_GENLIST_LESS_EQ THEN RFS[ARITH_ss];
    ALL_TAC] THEN
  QPAT_X_ASSUM "lprefix_lub _ io" MP_TAC THEN
  MATCH_MP_TAC (METIS[]
    `!(x:num->(io_event)llist) y (u:num->bool) io.
       x = y ==> lprefix_lub (IMAGE x u) io ==> lprefix_lub (IMAGE y u) io`) THEN
  RFS[FUN_EQ_THM] THEN RW[] THEN
  (* HOL4's qspec_then `ck`: the variable here is x (from FUN_EQ_THM)        *)
  (* FS, not HOL4's fs (RFS): the kit's RFS[FUN_EQ_THM] unwrapped the Abbrevs *)
  (* cks_sum and nth_env, which HOL4 keeps                                    *)
  FIRST_X_ASSUM (QSPEC_THEN "x" STRIP_ASSUME_TAC) THEN FS[]);;

(* HOL4's variables body, args and argsv are not used (types A, B, C)      *)
let app_opapp_intro = prove
 (`!(body:A) f (args:B) env x arg1v fv (argsv:C) arg1 arg2 arg1v' arg2v H P.
     (!st:(FFI)state.
        evaluate st (sem_env_v_fupd (combin_K (nsBind x arg1v (sem_env_v env))) env) [f] =
        (st,Rval [fv])) /\
     (!st:(FFI)state.
        evaluate st (sem_env_v_fupd (combin_K (nsBind x arg1v (sem_env_v env))) env) [arg1] =
        (st,Rval [arg1v'])) /\
     (!st:(FFI)state.
        evaluate st (sem_env_v_fupd (combin_K (nsBind x arg1v (sem_env_v env))) env) [arg2] =
        (st,Rval [arg2v])) /\
     cfApp_app p fv [arg1v'; arg2v] H P
     ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       (Closure env x (App Opapp [App Opapp [f; arg1]; arg2])) [arg1v] H P`,
  REPEAT STRIP_TAC THEN
  RFS[cfApp_app_def; cfApp_app_basic_def] THEN
  RW[] THEN RENAME1 "SPLIT (st2heap p st) (h_i,h_k)" THEN
  FIRST_X_ASSUM DRULE THEN DISCH_THEN DRULE THEN STRIP_TAC THEN
  SIMP[do_opapp_def] THEN
  RFS[POSTv_def; POST_def] THEN
  EVERY_CASE_TAC THEN RFS[SEP_CLAUSES; SEP_F_def] THEN
  RFS[SEP_EXISTS_THM; cond_STAR] THEN
  RFS[evaluate_to_heap_def] THEN HOL4_RVEQ_TAC THEN
  IMP_RES_TAC SPLIT_of_SPLIT3_2u3 THEN
  FIRST_X_ASSUM DRULE THEN
  DISCH_THEN DRULE THEN STRIP_TAC THEN
  EVERY_CASE_TAC THEN RFS[] THEN
  TRY(
    RENAME1 "lprefix_lub _ _" THEN
    RENAME1 "SPLIT3 heap (h1,h2 UNION h3,h4)" THEN
    (* HOL4: by fs[SPLIT3_def] >> rveq >> fs[] >> metis_tac[DISJOINT_SYM,..]: *)
    (* the kit's METIS does not finish in this context; the set reasoning by   *)
    (* SPLIT_TAC (characteristic/cfHeapsBaseLib.ml)                             *)
    QBY "SPLIT3 heap (h1,h2,h3 UNION h4)" SPLIT_TAC THEN
    ASM_EXISTS_TAC THEN RFS[] THEN
    ASM_EXISTS_TAC THEN RFS[] THEN
    CONJ_TAC THENL
     [RFS[evaluate_ck_def; evaluate_def] THEN
      RW[dec_clock_def] THEN
      DRULE evaluate_set_clock THEN
      DISCH_THEN(QSPEC_THEN "0" MP_TAC) THEN
      SIMP[] THEN STRIP_TAC THEN
      RENAME1 "evaluate (state_clock_fupd (combin_K ck2) _)" THEN
      QCASES_ON "ck2 < ck1" THENL
       [DRULE evaluate_minimal_clock THEN
        DISCH_THEN(QSPEC_THEN "ck2" MP_TAC) THEN
        (* ARITH_ss: in HOL4's simp, a marker in the kit (documented) *)
        SIMP[ARITH_ss] THEN STRIP_TAC THEN SIMP[];
        ALL_TAC] THEN
      (* HOL4: fs[LESS_EQ] >> fs[LESS_EQ_EXISTS]; the kit's LESS_EQ rewrite *)
      (* loops with its arithmetic rewrites: the same decomposition          *)
      RFS[LESS_EQ] THEN RFS[LESS_EQ_EXISTS] THEN
      QBY "?p. ck2 = ck1 + p" (QEXISTS_TAC "ck2 - ck1" THEN ASM_ARITH_TAC) THEN
      POP_ASSUM STRIP_ASSUME_TAC THEN RFS[] THEN
      DRULE evaluate_add_to_clock THEN SIMP[] THEN
      DISCH_THEN(K ALL_TAC) THEN RW[];
      ALL_TAC] THEN
    MATCH_MP_TAC(GEN_ALL lprefix_lub_skip) THEN
    RFS[evaluate_ck_def] THEN
    DRULE evaluate_set_clock THEN
    DISCH_THEN(QSPEC_THEN "0" MP_TAC) THEN
    SIMP[] THEN
    STRIP_TAC THEN
    RENAME1 "evaluate (state_clock_fupd (combin_K ack1) _)" THEN
    QEXISTS_TAC "(+) (ack1 + 2)" THEN
    CONJ_TAC THENL
     [RW[evaluate_ck_def; LPREFIX_fromList; from_toList] THEN
      MATCH_GOALSUB_ABBREV_TAC "evaluate a1 a2 a3" THEN
      QSPECL_THEN ["a1"; "a2"; "a3"] ASSUME_TAC
        (CONJUNCT1 evaluate_add_to_clock_io_events_mono) THEN
      RFS[io_events_mono_def; ABBR "a1"];
      ALL_TAC] THEN
    CONJ_TAC THENL [SIMP[ARITH_ss]; ALL_TAC] THEN
    RFS[evaluate_def; dec_clock_def] THEN
    DRULE evaluate_add_to_clock THEN
    RFS[ARITH_ss]) THEN
  RENAME1 "SPLIT3 heap (h1,h2 UNION h3,h4)" THEN
  QBY "SPLIT3 heap (h1,h2,h3 UNION h4)" SPLIT_TAC THEN
  ASM_EXISTS_TAC THEN RFS[] THEN
  ASM_EXISTS_TAC THEN RFS[] THEN
  SIMP[evaluate_ck_def; evaluate_def] THEN
  QREFINE_TAC "SUC _" THEN
  SIMP[dec_clock_def] THEN
  RENAME1 "evaluate_ck ck1 _ _ [exp] = _" THEN
  RFS[evaluate_ck_def] THEN
  QPAT_X_ASSUM "evaluate (state_clock_fupd (combin_K ck1) _) _ [exp] = _" ASSUME_TAC THEN
  DRULE evaluate_set_clock THEN
  DISCH_THEN(QSPEC_THEN "0" MP_TAC) THEN SIMP[] THEN
  STRIP_TAC THEN
  RENAME1 "evaluate (state_clock_fupd (combin_K ck2) _) _ [exp] = _" THEN
  DRULE evaluate_add_to_clock THEN
  SIMP[] THEN STRIP_TAC THEN
  QREFINE_TAC "ck2 + extra" THEN
  SIMP[ARITH_ss] THEN
  QREFINE_TAC "SUC _" THEN
  SIMP[ARITH_ss] THEN
  ASM_METIS_TAC[]);;

let IMP_app_POSTd_old = prove
 (`mk_stepfun_closure env fname farg fbody = SOME stepv /\
   nsLookup (sem_env_c env) (Short (implode "Inr")) = SOME (1,TypeStamp (implode "Inr") 4) /\
   nsLookup (sem_env_c env) (Short (implode "Inl")) = SOME (1,TypeStamp (implode "Inl") 4) /\
   do_con_check (sem_env_c env) (SOME (Short (implode "Inr"))) 1 /\
   (!v. build_conv (sem_env_c env) (SOME (Short (implode "Inr"))) [v] =
        SOME (Conv (SOME (TypeStamp (implode "Inr") 4)) [v])) /\
   do_con_check (sem_env_c env) (SOME (Short (implode "Inl"))) 1 /\
   (!v. build_conv (sem_env_c env) (SOME (Short (implode "Inl"))) [v] =
        SOME (Conv (SOME (TypeStamp (implode "Inl") 4)) [v])) /\ ~(fname = farg) /\
   (?Hs events vs io.
      vs 0 = xv /\ H ==>> Hs 0 STAR set_sep_one (cf_FFI_full (events 0)) /\
      (!i.
         cfApp_app p stepv [vs i] (Hs i STAR set_sep_one (cf_FFI_full (events i)))
           (POSTv v'.
              set_sep_cond (v' = Conv (SOME (TypeStamp (implode "Inl") 4)) [vs (SUC i)]) STAR
              Hs (SUC i) STAR set_sep_one (cf_FFI_full (events (SUC i))))) /\
      lprefix_lub (IMAGE (llist_fromList o events) (:num)) io /\ Q io) ==>
   cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
     (Recclosure env [(fname,farg,fbody)] fname) [xv] H ((POSTd) Q)`,
  STRIP_TAC THEN
  MATCH_MP_TAC mk_tailrec_closure_sound THEN RFS[] THEN
  RFS[mk_tailrec_closure_def] THEN
  HOL4_RVEQ_TAC THEN RFS[] THEN HOL4_RVEQ_TAC THEN RFS[] THEN
  MATCH_MP_TAC app_opapp_intro THEN
  RFS[evaluate_def; build_rec_env_def] THEN
  RFS[GSYM some_tailrec_clos_def] THEN
  MATCH_MP_TAC (GEN_ALL tailrec_POSTd) THEN RFS[same_type_def] THEN
  QEXISTS_TAC "\\i. Hs i STAR set_sep_one (cf_FFI_full (events i))" THEN
  QEXISTS_TAC "events" THEN
  QEXISTS_TAC "vs" THEN
  QEXISTS_TAC "io" THEN
  RFS[] THEN CONJ_TAC THENL
   [RW[] THEN QEXISTS_TAC "Hs i" THEN RFS[];
    ALL_TAC] THEN
  RW[] THEN RFS[STAR_ASSOC]);;

(* -- repeat -- *)

(* HOL4 val repeat_clos, repeat_body *)
let cfDiv_repeat_clos = rand (rand (rator (process_topdecs {|
  fun repeat f x = repeat f (f x);
  |})));;

let cfDiv_repeat_body = rand (rand (rand (rand (rator cfDiv_repeat_clos))));;

let cause_type_error_def = cake_def
  `cause_type_error = App (FromTo CharT IntT) [Lit (IntLit (&0))]`;;

(* HOL4: evaluate (a [simp] theorem; the name is HOL Light's evaluate)     *)
let cf_evaluate = prove
 (`evaluate (s:(FFI)state) env [cause_type_error] = (s,Rerr (Rabort Rtype_error))`,
  RFS[evaluate_def; cause_type_error_def; check_type_def; do_opapp_def; do_app_def]);;
let _ = cake_add_simps [cf_evaluate];;

let then_tyerr_def = cake_def
  `then_tyerr e = Let NONE e cause_type_error`;;

let make_single_app_def = cake_def_wf_clauses
  `inv_image (<) (\x:((mlstring)option#bool#exp)+(((mlstring)option#(exp)list)+
                     (((mlstring)option#bool#(pat#exp)list)+
                      ((mlstring)option#(mlstring#mlstring#exp)list))).
     match x with
       INL (t,x,e) -> exp_size e
     | INR (INL (t,es)) -> list_size exp_size es
     | INR (INR (INL (t,x,pes))) -> list_size (pair_size ast_pat_size exp_size) pes
     | INR (INR (INR (t,funs))) ->
         list_size (pair_size mlstring_size (pair_size mlstring_size exp_size)) funs)`
  DIV1AUX_TERM_TAC
  [`(make_single_app:(mlstring)option->bool->exp->(exp)option) fname allow_fname (Raise e) =
      OPTION_BIND (make_single_app fname F e) (\e. SOME (Raise e))`;
   `(make_single_app:(mlstring)option->bool->exp->(exp)option) fname allow_fname
      (Handle e pes) =
      OPTION_BIND (make_single_app fname F e) (\e.
      OPTION_BIND (make_single_appps fname allow_fname pes) (\pes.
      if allow_fname then SOME (Handle (then_tyerr e) pes) else SOME (Handle e pes)))`;
   `(make_single_app:(mlstring)option->bool->exp->(exp)option) fname allow_fname (Lit l) =
      if allow_fname then SOME (then_tyerr (Lit l)) else SOME (Lit l)`;
   `(make_single_app:(mlstring)option->bool->exp->(exp)option) fname allow_fname (Con c es) =
      OPTION_BIND (make_single_apps fname es) (\es.
      if allow_fname then SOME (then_tyerr (Con c es)) else SOME (Con c es))`;
   `(make_single_app:(mlstring)option->bool->exp->(exp)option) fname allow_fname
      (Var (Short v)) =
      if SOME v = fname then NONE
      else if allow_fname then SOME (then_tyerr (Var (Short v)))
      else SOME (Var (Short v))`;
   `(make_single_app:(mlstring)option->bool->exp->(exp)option) fname allow_fname (Var v) =
      if allow_fname then SOME (then_tyerr (Var v)) else SOME (Var v)`;
   `(make_single_app:(mlstring)option->bool->exp->(exp)option) fname allow_fname (Fun x e) =
      let fname' = if SOME x = fname then NONE else fname in
      OPTION_BIND (make_single_app fname' F e) (\e.
      if allow_fname then SOME (then_tyerr (Fun x e)) else SOME (Fun x e))`;
   `(make_single_app:(mlstring)option->bool->exp->(exp)option) fname allow_fname
      (Log lop e1 e2) =
      OPTION_BIND (make_single_app fname F e1) (\e1.
      OPTION_BIND (make_single_app fname F e2) (\e2.
      if allow_fname then SOME (then_tyerr (Log lop e1 e2)) else SOME (Log lop e1 e2)))`;
   `(make_single_app:(mlstring)option->bool->exp->(exp)option) fname allow_fname
      (If e1 e2 e3) =
      OPTION_BIND (make_single_app fname F e1) (\e1.
      OPTION_BIND (make_single_app fname allow_fname e2) (\e2.
      OPTION_BIND (make_single_app fname allow_fname e3) (\e3.
      SOME (If e1 e2 e3))))`;
   `(make_single_app:(mlstring)option->bool->exp->(exp)option) fname allow_fname (Mat e pes) =
      OPTION_BIND (make_single_app fname F e) (\e.
      OPTION_BIND (make_single_appps fname allow_fname pes) (\pes.
      SOME (Mat e pes)))`;
   `(make_single_app:(mlstring)option->bool->exp->(exp)option) fname allow_fname
      (Tannot e ty) =
      OPTION_BIND (make_single_app fname allow_fname e) (\e. SOME (Tannot e ty))`;
   `(make_single_app:(mlstring)option->bool->exp->(exp)option) fname allow_fname
      (Lannot e l) =
      OPTION_BIND (make_single_app fname allow_fname e) (\e. SOME (Lannot e l))`;
   `(make_single_app:(mlstring)option->bool->exp->(exp)option) fname allow_fname
      (Let NONE e1 e2) =
      OPTION_BIND (make_single_app fname F e1) (\e1.
      OPTION_BIND (make_single_app fname allow_fname e2) (\e2.
      SOME (Let NONE e1 e2)))`;
   `(make_single_app:(mlstring)option->bool->exp->(exp)option) fname allow_fname
      (Let (SOME x) e1 e2) =
      let fname' = if SOME x = fname then NONE else fname in
      OPTION_BIND (make_single_app fname F e1) (\e1.
      OPTION_BIND (make_single_app fname' allow_fname e2) (\e2.
      SOME (Let (SOME x) e1 e2)))`;
   `(make_single_app:(mlstring)option->bool->exp->(exp)option) fname allow_fname
      (Letrec recfuns e) =
      let fname' = if EX ((=) fname o SOME) (MAP FST recfuns) then NONE else fname in
      OPTION_BIND (make_single_appr fname' recfuns) (\recfuns.
      OPTION_BIND (make_single_app fname' allow_fname e) (\e.
      SOME (Letrec recfuns e)))`;
   `(make_single_app:(mlstring)option->bool->exp->(exp)option) fname allow_fname (App op es) =
      match dest_opapp (App op es) with
        SOME (Var (Short f),[arg]) ->
          if SOME f = fname then
            if allow_fname then
              OPTION_BIND (make_single_app fname F arg) (\arg. SOME arg)
            else NONE
          else
            OPTION_BIND (make_single_app fname F arg) (\arg.
            if allow_fname then SOME (then_tyerr (App op [Var (Short f); arg]))
            else SOME (App op [Var (Short f); arg]))
      | _ ->
          OPTION_BIND (make_single_apps fname es) (\es.
          if allow_fname then SOME (then_tyerr (App op es)) else SOME (App op es))`;
   `(make_single_apps:(mlstring)option->(exp)list->((exp)list)option) fname (CONS e es) =
      OPTION_BIND (make_single_app fname F e) (\e.
      OPTION_BIND (make_single_apps fname es) (\es.
      SOME (CONS e es)))`;
   `(make_single_apps:(mlstring)option->(exp)list->((exp)list)option) fname [] = SOME []`;
   `(make_single_appps:(mlstring)option->bool->(pat#exp)list->((pat#exp)list)option) fname
      allow_fname (CONS (p,e) pes) =
      let fname' = if EX ((=) fname o SOME) (pat_bindings p) then NONE else fname in
      OPTION_BIND (make_single_app fname' allow_fname e) (\e.
      OPTION_BIND (make_single_appps fname allow_fname pes) (\pes.
      SOME (CONS (p,e) pes)))`;
   `(make_single_appps:(mlstring)option->bool->(pat#exp)list->((pat#exp)list)option) fname
      allow_fname [] = SOME []`;
   `(make_single_appr:(mlstring)option->(mlstring#mlstring#exp)list->
                      ((mlstring#mlstring#exp)list)option) fname (CONS (f,x,e) recfuns) =
      let fname' = if SOME x = fname then NONE else fname in
      OPTION_BIND (make_single_app fname F e) (\e.
      OPTION_BIND (make_single_appr fname recfuns) (\recfun.
      SOME (CONS (f,x,e) recfuns)))`;
   `(make_single_appr:(mlstring)option->(mlstring#mlstring#exp)list->
                      ((mlstring#mlstring#exp)list)option) fname [] = SOME []`];;

let make_single_app_ind = cake_ind "make_single_app";;
