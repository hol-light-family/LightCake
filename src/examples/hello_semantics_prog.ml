(* ========================================================================= *)
(* The Hello World headline for CakeML's official semantics: a corollary of  *)
(* hello_semantics (helloProg.ml; HOL4 examples/helloProgScript.sml, line    *)
(* 43) that is not in HOL4: a LightCake addition, as the Candle prover's     *)
(* semantics_thm_strong (decision D8).                                       *)
(*                                                                           *)
(* hello_semantics is stated, as in HOL4, with semantics_dec_list, the       *)
(* semantics of the translator (translator/evaluate_dec.ml: evaluate_decs    *)
(* without the constructor checks).  CakeML's official semantics is          *)
(* semantics_prog (semantics/semantics.ml, with evaluate_decs of             *)
(* semantics/evaluate.ml).  The two agree on programs that pass the          *)
(* constructor checks: prog_syntax_ok_semantics (translator/ml_prog.ml)      *)
(* says that prog_syntax_ok prog implies semantics_dec_list st ml_init_env   *)
(* prog = semantics_prog st ml_init_env prog.  So hello_semantics holds for  *)
(* the official semantics because prog_syntax_ok hello_prog holds, which     *)
(* this file proves by evaluation (EX1AUX_prog_syntax_ok_hello).  The        *)
(* corollary hello_semantics_prog is hello_semantics with semantics_prog in  *)
(* place of semantics_dec_list, bound as the OCaml term                      *)
(* hello_semantics_prog_statement (checked here to be                        *)
(* hello_semantics_statement with that one constant replaced); the check at  *)
(* the end of this file fails loudly unless hello_semantics_prog has no      *)
(* hypotheses and its conclusion is alpha-equivalent to that term.  The      *)
(* other notions of the statement are those of hello_semantics_statement.ml, *)
(* which lists the files that define them.                                   *)
(*                                                                           *)
(* In HOL4 the step is part of helloProof                                    *)
(* (examples/compilation/x64/proofs/helloProofScript.sml), which composes    *)
(* hello_semantics with the correctness of the compiler: its SRULE           *)
(* [hello_compiled, prog_syntax_ok_semantics] takes prog_syntax_ok           *)
(* hello_prog from hello_compiled, the run of the compiler by evaluation     *)
(* (compile_cake checks prog_syntax_ok: HOL4                                 *)
(* compiler/backend/cv_compute/backend_asmScript.sml).                       *)
(*                                                                           *)
(* The evaluation: prog_syntax_ok hello_prog is IS_SOME                      *)
(* (check_cons_dec_list (sem_env_c ml_init_env) hello_prog), decided by      *)
(* call-by-value evaluation (Compute) of the program term of hello_prog_def  *)
(* with the compset EX1AUX_cons_cs.  It is a copy of                         *)
(* can3aux_cons_cs (HOL4's EVAL of prog_syntax_ok, in                        *)
(* candle/prover/candle_prover_semantics.ml), with its cached conversions    *)
(* for ALOOKUP on literal lists and for mlstring equations; loading that     *)
(* file would bring the Candle prover into the load closure of this one.     *)
(* The evaluation takes about 40 seconds of CPU time (39.1 s on 2026-11-28;  *)
(* this file prints the time).                                               *)
(* Local helpers are EX1AUX_.                                                *)
(* ========================================================================= *)

needs "examples/hello_semantics_statement.ml";;
needs "examples/helloProg.ml";;
needs "hol4/vocab.ml";;
needs "semantics/ast.ml";;
needs "semantics/namespace.ml";;
needs "semantics/semanticPrimitives.ml";;
needs "semantics/semantics.ml";;
needs "translator/evaluate_dec.ml";;
needs "translator/ml_prog.ml";;
needs "translator/ml_progLib.ml";;

prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The statement: hello_semantics_statement with semantics_prog in place of  *)
(* semantics_dec_list                                                        *)
(* ------------------------------------------------------------------------- *)

let hello_semantics_prog_statement =
  `!(cl:(mlstring)list) (fs:IO_fs)
    (ext:ffiname->(mlstring)list#IO_fs->byte list->byte list->
         ((mlstring)list#IO_fs)oracle_result).
     wfcl cl /\ wfFS fs /\ STD_streams fs
     ==> ?io_events.
           semantics_prog (ml_init_state (basis_ffi ext cl fs))
             ml_init_env hello_prog (Terminate Success io_events) /\
           extract_fs ext (cl,fs) io_events =
           SOME (TextIOProof_add_stdo 1 "stdout" fs
                   (implode "Hello World!\n"))`;;

let () =
  let old_c = find_term (fun t -> is_const t && fst (dest_const t) = "semantics_dec_list")
                hello_semantics_statement in
  let new_c = mk_mconst ("semantics_prog", type_of old_c) in
  if aconv (subst [new_c,old_c] hello_semantics_statement) hello_semantics_prog_statement
  then () else failwith "hello_semantics_prog_statement is not hello_semantics_statement";;

(* ------------------------------------------------------------------------- *)
(* prog_syntax_ok hello_prog by evaluation.  The compset and its             *)
(* conversions are a copy of those in candle_prover_semantics.ml             *)
(* (can3aux_mlstring_eq_cache, CAN3AUX_MLSTRING_EQ_CONV,                     *)
(* CAN3AUX_ALOOKUP_CONV, can3aux_alookup_cache, CAN3AUX_ALOOKUP_CACHED_CONV, *)
(* can3aux_cons_cs): the constructor lookups (ALOOKUP on the literal         *)
(* constructor environment) are done in one pass each, with a cache of the   *)
(* theorems, and the mlstring comparisons are cached too.                    *)
(* ------------------------------------------------------------------------- *)

let EX1AUX_mlstring_eq_cache = (Hashtbl.create 1000 : (string * string, thm) Hashtbl.t);;

let EX1AUX_MLSTRING_EQ_CONV tm =
  let a,b = dest_eq tm in
  let key = (ml_prog_dest_mlstring a, ml_prog_dest_mlstring b) in
  try Hashtbl.find EX1AUX_mlstring_eq_cache key with Not_found ->
  let th = ML_PROG_MLSTRING_EQ_CONV tm in
  Hashtbl.add EX1AUX_mlstring_eq_cache key th; th;;

let EX1AUX_alookup_nil = CONJUNCT1 ALOOKUP_THM;;
let EX1AUX_alookup_cons = CONJUNCT2 ALOOKUP_THM;;
let EX1AUX_T_tm = `T`;;
let EX1AUX_cond_t = prove (`!a b:A. (if T then a else b) = a`, REWRITE_TAC[]);;
let EX1AUX_cond_f = prove (`!a b:A. (if F then a else b) = b`, REWRITE_TAC[]);;

(* ALOOKUP l q for a literal list l with literal mlstring keys and a literal *)
(* key q (HOL4 ALOOKUP_def, step by step)                                    *)
let rec EX1AUX_ALOOKUP_CONV tm =
  let l = rand (rator tm) in
  if is_const l then REWR_CONV EX1AUX_alookup_nil tm else
  let th1 = REWR_CONV EX1AUX_alookup_cons tm in
  let c = rand (concl th1) in
  let gab,b = dest_comb c in
  let ga,a = dest_comb gab in
  let cnd,g = dest_comb ga in
  let eqth = EX1AUX_MLSTRING_EQ_CONV g in
  let th2 = AP_THM (AP_THM (AP_TERM cnd eqth) a) b in
  if rand (concl eqth) = EX1AUX_T_tm then
    TRANS th1 (TRANS th2 (ISPECL [a;b] EX1AUX_cond_t))
  else
    let th3 = TRANS th1 (TRANS th2 (ISPECL [a;b] EX1AUX_cond_f)) in
    TRANS th3 (EX1AUX_ALOOKUP_CONV b);;

let EX1AUX_alookup_cache = (Hashtbl.create 1000 : (term,thm) Hashtbl.t);;

let EX1AUX_ALOOKUP_CACHED_CONV tm =
  try Hashtbl.find EX1AUX_alookup_cache tm with Not_found ->
  let th = EX1AUX_ALOOKUP_CONV tm in
  Hashtbl.add EX1AUX_alookup_cache tm th; th;;

let EX1AUX_cons_cs =
  let cs = Compute.bool_compset () in
  Compute.set_skip cs `COND: bool -> A -> A -> A` (Some 1);
  num_compute_add_convs cs;
  Compute.add_conv (`(=):A->A->bool`,2,ml_prog_lit_eq_conv) cs;
  Compute.add_conv (`ALOOKUP:(A#B)list->A->B option`,2,EX1AUX_ALOOKUP_CACHED_CONV) cs;
  Compute.add_thms
    [prog_syntax_ok_def; check_cons_dec_list_def; one_con_check_def; do_con_check_def;
     every_exp_def; build_tdefs_def; build_constrs_def; alist_to_ns_def; nsAppend_def;
     nsLift_def; nsSing_def; nsEmpty_def; nsLookup_def; REVERSE; APPEND; MAP;
     LENGTH; ALL; IS_SOME_DEF; sem_env_INFO.ri_accessors; ml_init_env_def;
     case_def "dec"; case_def "exp"; case_def "option"; case_def "list"; case_def "prod";
     case_def "id"; case_def "namespace"; injectivity "option"; PAIR_EQ] cs;
  cs;;

(* the definition of the program is used by congruence only (no rewriting    *)
(* of the program term), as for the Candle prover's basis_decs_ok            *)
let EX1AUX_prog_syntax_ok_hello =
  let t0 = Sys.time () in
  let th = EQT_ELIM (CONV_RULE (RAND_CONV (Compute.CBV_CONV EX1AUX_cons_cs))
                       (AP_TERM `prog_syntax_ok` hello_prog_def)) in
  Format.print_string ("prog_syntax_ok hello_prog by evaluation: " ^
                       Printf.sprintf "%.1f" (Sys.time () -. t0) ^ " seconds\n");
  Format.print_flush ();
  th;;

(* ------------------------------------------------------------------------- *)
(* The corollary (not in HOL4)                                               *)
(* ------------------------------------------------------------------------- *)

let hello_semantics_prog = prove
 (hello_semantics_prog_statement,
  REWRITE_TAC[GSYM (MATCH_MP prog_syntax_ok_semantics EX1AUX_prog_syntax_ok_hello)] THEN
  ACCEPT_TAC hello_semantics);;

(* ------------------------------------------------------------------------- *)
(* The check: hello_semantics_prog is this statement                         *)
(* ------------------------------------------------------------------------- *)

let () =
  if hyp hello_semantics_prog = [] &&
     aconv (concl hello_semantics_prog) hello_semantics_prog_statement
  then () else failwith "hello_semantics_prog is not the statement of the corollary";;
