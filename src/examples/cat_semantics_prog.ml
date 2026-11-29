(* ========================================================================= *)
(* The cat headline for CakeML's official semantics: a corollary of          *)
(* cat_semantics_thm (catProg.ml; HOL4 examples/catProgScript.sml, line 316) *)
(* that is not in HOL4: a LightCake addition, as hello_semantics_prog        *)
(* (hello_semantics_prog.ml) and the Candle prover's semantics_thm_strong    *)
(* (decision D8).  It is named like the corollaries of the other example     *)
(* programs (hello_semantics_prog, echo_semantics_prog,                      *)
(* wordcount_semantics_prog), without the suffix _thm of HOL4's              *)
(* cat_semantics_thm.                                                        *)
(*                                                                           *)
(* In words: let fs be any well-formed file system (wfFS) with the standard  *)
(* streams (STD_streams: stdin open for reading on descriptor 0, stdout and  *)
(* stderr open for writing at their ends on descriptors 1 and 2, and 0, 1    *)
(* and 2 the only descriptors of the three streams) and a free file          *)
(* descriptor (the number of open descriptors is below the maximum and below *)
(* 256 EXP 8), cl any well-formed command line (wfcl: not empty, fewer than  *)
(* 65536 arguments, each shorter than 65536 characters and without the       *)
(* character 0) whose arguments TL cl are all names of files of fs           *)
(* (inFS_fname), and ext any oracle for the FFI calls that are not the basis *)
(* library's.  Then the CakeML program cat_prog (the declarations of the     *)
(* whole basis library, then the functions print_stream, do_onefile, cat1,   *)
(* cat and cat_main, which print the contents of the files named on the      *)
(* command line one character at a time, then the call val () = cat_main ()) *)
(* run under CakeML's official semantics semantics_prog from the initial     *)
(* state with the FFI state basis_ffi ext cl fs terminates successfully (an  *)
(* uncaught exception would also count, as in HOL4: Terminate Success        *)
(* excludes only FFI failure, timeout and type error), with some list        *)
(* io_events of I/O events, and replaying io_events on the model of the      *)
(* command line and file system (extract_fs) gives exactly fs with stdout    *)
(* extended by the concatenation of the contents of those files              *)
(* (catfiles_string fs (TL cl)), in order.                                   *)
(*                                                                           *)
(* cat_semantics_thm is stated, as in HOL4, with semantics_dec_list, the     *)
(* semantics of the translator (translator/evaluate_dec.ml: evaluate_decs    *)
(* without the constructor checks).  CakeML's official semantics is          *)
(* semantics_prog (semantics/semantics.ml, with evaluate_decs of             *)
(* semantics/evaluate.ml).  The two agree on programs that pass the          *)
(* constructor checks: prog_syntax_ok_semantics (translator/ml_prog.ml) says *)
(* that prog_syntax_ok prog implies semantics_dec_list st ml_init_env prog = *)
(* semantics_prog st ml_init_env prog.  So cat_semantics_thm holds for the   *)
(* official semantics because prog_syntax_ok cat_prog holds, which this file *)
(* proves by evaluation (prog_syntax_ok_cat_prog).  The corollary            *)
(* cat_semantics_prog is cat_semantics_thm with semantics_prog in place of   *)
(* semantics_dec_list, bound as the OCaml term cat_semantics_prog_statement  *)
(* (checked here to be cat_semantics_thm_statement with that one constant    *)
(* replaced); the check at the end of this file fails loudly unless          *)
(* cat_semantics_prog has no hypotheses and its conclusion is                *)
(* alpha-equivalent to that term.  The other notions of the statement are    *)
(* those of cat_semantics_thm_statement.ml, which lists the files that       *)
(* define them.                                                              *)
(*                                                                           *)
(* In HOL4 the step is part of catProof                                      *)
(* (examples/compilation/x64/proofs/catProofScript.sml), which composes      *)
(* cat_semantics_thm with the correctness of the compiler: its SRULE         *)
(* [cat_compiled, prog_syntax_ok_semantics] takes prog_syntax_ok cat_prog    *)
(* from cat_compiled, the run of the compiler by evaluation (compile_cake    *)
(* checks prog_syntax_ok: HOL4                                               *)
(* compiler/backend/cv_compute/backend_asmScript.sml).                       *)
(*                                                                           *)
(* The evaluation: prog_syntax_ok cat_prog is IS_SOME (check_cons_dec_list   *)
(* (sem_env_c ml_init_env) cat_prog), decided by call-by-value evaluation    *)
(* (Compute) of the program term of cat_prog_def with ml_prog_syntax_ok_rule *)
(* (translator/ml_progSyntaxOkLib.ml, HOL4's EVAL of prog_syntax_ok).  It    *)
(* takes about 40 seconds of CPU time; this file prints the time.            *)
(* ========================================================================= *)

needs "examples/cat_semantics_thm_statement.ml";;
needs "examples/catProg.ml";;
needs "semantics/semantics.ml";;
needs "translator/ml_prog.ml";;
needs "translator/ml_progSyntaxOkLib.ml";;

prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The statement: cat_semantics_thm_statement with semantics_prog in place   *)
(* of semantics_dec_list                                                     *)
(* ------------------------------------------------------------------------- *)

let cat_semantics_prog_statement =
  `!(fs:IO_fs) (cl:(mlstring)list)
    (ext:ffiname->(mlstring)list#IO_fs->byte list->byte list->
         ((mlstring)list#IO_fs)oracle_result).
     ALL (inFS_fname fs) (TL cl) /\
     CARD (set_of_list (MAP FST (IO_fs_infds fs))) <
       MIN (IO_fs_maxFD fs) (256 EXP 8) /\
     wfcl cl /\ wfFS fs /\ STD_streams fs
     ==> ?io_events.
           semantics_prog (ml_init_state (basis_ffi ext cl fs))
             ml_init_env cat_prog (Terminate Success io_events) /\
           extract_fs ext (cl,fs) io_events =
           SOME (TextIOProof_add_stdo 1 "stdout" fs
                   (catfiles_string fs (TL cl)))`;;

let () =
  let old_c = find_term (fun t -> is_const t && fst (dest_const t) = "semantics_dec_list")
                cat_semantics_thm_statement in
  let new_c = mk_mconst ("semantics_prog", type_of old_c) in
  if aconv (subst [new_c,old_c] cat_semantics_thm_statement) cat_semantics_prog_statement
  then () else failwith "cat_semantics_prog_statement is not cat_semantics_thm_statement";;

(* ------------------------------------------------------------------------- *)
(* prog_syntax_ok cat_prog by evaluation (ml_progSyntaxOkLib.ml)             *)
(* ------------------------------------------------------------------------- *)

let prog_syntax_ok_cat_prog =
  let t0 = Sys.time () in
  let th = ml_prog_syntax_ok_rule cat_prog_def in
  Format.print_string ("prog_syntax_ok cat_prog by evaluation: " ^
                       Printf.sprintf "%.1f" (Sys.time () -. t0) ^ " seconds\n");
  Format.print_flush ();
  th;;

(* ------------------------------------------------------------------------- *)
(* The corollary (not in HOL4)                                               *)
(* ------------------------------------------------------------------------- *)

let cat_semantics_prog = prove
 (cat_semantics_prog_statement,
  REWRITE_TAC[GSYM (MATCH_MP prog_syntax_ok_semantics prog_syntax_ok_cat_prog)] THEN
  ACCEPT_TAC cat_semantics_thm);;

(* ------------------------------------------------------------------------- *)
(* The check: cat_semantics_prog is this statement                           *)
(* ------------------------------------------------------------------------- *)

let () =
  if hyp cat_semantics_prog = [] &&
     aconv (concl cat_semantics_prog) cat_semantics_prog_statement
  then () else failwith "cat_semantics_prog is not the statement of the corollary";;
