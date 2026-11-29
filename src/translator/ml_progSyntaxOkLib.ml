(* ========================================================================= *)
(* ml_progSyntaxOkLib: prog_syntax_ok of a CakeML program by evaluation.     *)
(* Not a port of a HOL4 file: HOL4 proves prog_syntax_ok with EVAL, or takes *)
(* it from the run of the compiler by evaluation (compile_cake checks it).   *)
(*                                                                           *)
(* prog_syntax_ok prog (translator/ml_prog.ml) is IS_SOME                    *)
(* (check_cons_dec_list (sem_env_c ml_init_env) prog): the constructor       *)
(* checks that CakeML's official semantics semantics_prog makes and the      *)
(* translator's semantics_dec_list does not (prog_syntax_ok_semantics: the   *)
(* two agree on programs that pass them).                                    *)
(* - ml_prog_syntax_ok_rule th, for th |- c = [d1; ...; dn] (the definition  *)
(*   of a program constant c), proves |- prog_syntax_ok c by call-by-value   *)
(*   evaluation (Compute) of the right side; th is used by congruence only,  *)
(*   so the program term is not rewritten.  It fails unless the evaluation   *)
(*   gives T.                                                                *)
(* - ML_PROG_SYNTAX_OK_CONV is the evaluation, also for the other terms of   *)
(*   the checks (check_cons_dec_list env decs: the constructor environment   *)
(*   of the prefix of a program, as for the Candle prover's program).        *)
(* - ml_prog_syntax_ok_cs is its compset: Compute.bool_compset, the numeral  *)
(*   conversions, ml_progLib's equations of literals, the definitions of the *)
(*   checks, the namespace operations and the case constants.  Every user   *)
(*   shares it, so extending it (Compute.add_thms) changes the results of    *)
(*   the others: a client that needs more builds a compset of its own.       *)
(* The constructor lookups (ALOOKUP on the literal constructor environment)  *)
(* are done in one pass each, with a cache of the theorems, and the mlstring *)
(* comparisons are cached too: the same few dozen lookups recur thousands of *)
(* times in a large program such as the Candle kernel's code.                *)
(* ========================================================================= *)

needs "hol4/vocab.ml";;
needs "semantics/ast.ml";;
needs "semantics/namespace.ml";;
needs "semantics/semanticPrimitives.ml";;
needs "translator/evaluate_dec.ml";;
needs "translator/ml_prog.ml";;
needs "translator/ml_progLib.ml";;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Cached conversions: mlstring equations and constructor lookups            *)
(* ------------------------------------------------------------------------- *)

let ml_prog_mlstring_eq_cache = (Hashtbl.create 1000 : (string * string, thm) Hashtbl.t);;

(* implode s1 = implode s2 for literals (ML_PROG_MLSTRING_EQ_CONV), cached   *)
let ML_PROG_MLSTRING_EQ_CACHED_CONV tm =
  let a,b = dest_eq tm in
  let key = (ml_prog_dest_mlstring a, ml_prog_dest_mlstring b) in
  try Hashtbl.find ml_prog_mlstring_eq_cache key with Not_found ->
  let th = ML_PROG_MLSTRING_EQ_CONV tm in
  Hashtbl.add ml_prog_mlstring_eq_cache key th; th;;

let ML_PROG_ALOOKUP_NIL = CONJUNCT1 ALOOKUP_THM;;
let ML_PROG_ALOOKUP_CONS = CONJUNCT2 ALOOKUP_THM;;
let ML_PROG_COND_T = prove (`!a b:A. (if T then a else b) = a`, REWRITE_TAC[]);;
let ML_PROG_COND_F = prove (`!a b:A. (if F then a else b) = b`, REWRITE_TAC[]);;

(* ALOOKUP l q for a literal list l with literal mlstring keys and a literal *)
(* key q (HOL4 ALOOKUP_def, step by step)                                    *)
let rec ML_PROG_ALOOKUP_CONV tm =
  let l = rand (rator tm) in
  if is_const l then REWR_CONV ML_PROG_ALOOKUP_NIL tm else
  let th1 = REWR_CONV ML_PROG_ALOOKUP_CONS tm in
  let c = rand (concl th1) in
  let gab,b = dest_comb c in
  let ga,a = dest_comb gab in
  let cnd,g = dest_comb ga in
  let eqth = ML_PROG_MLSTRING_EQ_CACHED_CONV g in
  let th2 = AP_THM (AP_THM (AP_TERM cnd eqth) a) b in
  if rand (concl eqth) = ml_prog_T_tm then
    TRANS th1 (TRANS th2 (ISPECL [a;b] ML_PROG_COND_T))
  else
    let th3 = TRANS th1 (TRANS th2 (ISPECL [a;b] ML_PROG_COND_F)) in
    TRANS th3 (ML_PROG_ALOOKUP_CONV b);;

let ml_prog_alookup_cache = (Hashtbl.create 1000 : (term,thm) Hashtbl.t);;

let ML_PROG_ALOOKUP_CACHED_CONV tm =
  try Hashtbl.find ml_prog_alookup_cache tm with Not_found ->
  let th = ML_PROG_ALOOKUP_CONV tm in
  Hashtbl.add ml_prog_alookup_cache tm th; th;;

(* ------------------------------------------------------------------------- *)
(* The compset, the conversion and the rule                                  *)
(* ------------------------------------------------------------------------- *)

let ml_prog_syntax_ok_cs =
  let cs = Compute.bool_compset () in
  Compute.set_skip cs `COND: bool -> A -> A -> A` (Some 1);
  num_compute_add_convs cs;
  Compute.add_conv (`(=):A->A->bool`,2,ml_prog_lit_eq_conv) cs;
  Compute.add_conv (`ALOOKUP:(A#B)list->A->B option`,2,ML_PROG_ALOOKUP_CACHED_CONV) cs;
  Compute.add_thms
    [prog_syntax_ok_def; check_cons_dec_list_def; one_con_check_def; do_con_check_def;
     every_exp_def; build_tdefs_def; build_constrs_def; alist_to_ns_def; nsAppend_def;
     nsLift_def; nsSing_def; nsEmpty_def; nsLookup_def; REVERSE; APPEND; MAP;
     LENGTH; ALL; IS_SOME_DEF; sem_env_INFO.ri_accessors; ml_init_env_def;
     case_def "dec"; case_def "exp"; case_def "option"; case_def "list"; case_def "prod";
     case_def "id"; case_def "namespace"; injectivity "option"; PAIR_EQ] cs;
  cs;;

let ML_PROG_SYNTAX_OK_CONV tm = Compute.CBV_CONV ml_prog_syntax_ok_cs tm;;

(* |- c = [d1; ...; dn]  gives  |- prog_syntax_ok c                         *)
let ml_prog_syntax_ok_rule (th:thm) =
  EQT_ELIM (CONV_RULE (RAND_CONV ML_PROG_SYNTAX_OK_CONV) (AP_TERM `prog_syntax_ok` th));;
