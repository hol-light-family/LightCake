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
(* this file proves by evaluation (prog_syntax_ok_hello_prog).  The          *)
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
(* with ml_prog_syntax_ok_rule (translator/ml_progSyntaxOkLib.ml, HOL4's     *)
(* EVAL of prog_syntax_ok).  It takes about 40 seconds of CPU time; this     *)
(* file prints the time.                                                     *)
(* ========================================================================= *)

needs "examples/hello_semantics_statement.ml";;
needs "examples/helloProg.ml";;
needs "semantics/semantics.ml";;
needs "translator/ml_prog.ml";;
needs "translator/ml_progSyntaxOkLib.ml";;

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
(* prog_syntax_ok hello_prog by evaluation (ml_progSyntaxOkLib.ml)           *)
(* ------------------------------------------------------------------------- *)

let prog_syntax_ok_hello_prog =
  let t0 = Sys.time () in
  let th = ml_prog_syntax_ok_rule hello_prog_def in
  Format.print_string ("prog_syntax_ok hello_prog by evaluation: " ^
                       Printf.sprintf "%.1f" (Sys.time () -. t0) ^ " seconds\n");
  Format.print_flush ();
  th;;

(* ------------------------------------------------------------------------- *)
(* The corollary (not in HOL4)                                               *)
(* ------------------------------------------------------------------------- *)

let hello_semantics_prog = prove
 (hello_semantics_prog_statement,
  REWRITE_TAC[GSYM (MATCH_MP prog_syntax_ok_semantics prog_syntax_ok_hello_prog)] THEN
  ACCEPT_TAC hello_semantics);;

(* ------------------------------------------------------------------------- *)
(* The check: hello_semantics_prog is this statement                         *)
(* ------------------------------------------------------------------------- *)

let () =
  if hyp hello_semantics_prog = [] &&
     aconv (concl hello_semantics_prog) hello_semantics_prog_statement
  then () else failwith "hello_semantics_prog is not the statement of the corollary";;
