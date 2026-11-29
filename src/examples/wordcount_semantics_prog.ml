(* ========================================================================= *)
(* The wordcount headline for CakeML's official semantics: a corollary of    *)
(* wordcount_semantics (wordcountProg.ml; HOL4                               *)
(* examples/wordcountProgScript.sml, line 238) that is not in HOL4: a        *)
(* LightCake addition, as hello_semantics_prog (hello_semantics_prog.ml) and *)
(* the Candle prover's semantics_thm_strong (decision D8).                   *)
(*                                                                           *)
(* In words: let cl be any well-formed command line (wfcl: not empty, fewer  *)
(* than 65536 arguments, each shorter than 65536 characters and without the  *)
(* character 0), fs any well-formed file system (wfFS) with the standard     *)
(* streams (STD_streams: stdin open for reading on descriptor 0, stdout and  *)
(* stderr open for writing at their ends on descriptors 1 and 2, and 0, 1    *)
(* and 2 the only descriptors of the three streams), ext any oracle for the  *)
(* FFI calls that are not the basis library's, and contents and fs' as       *)
(* wordcount_precond says: if cl has exactly one argument fname, then fs has *)
(* a free file descriptor (the number of open descriptors is below the       *)
(* maximum and below 256 EXP 8), fname is a file of fs with the contents     *)
(* contents, and fs' = fs; otherwise stdin is unread (descriptor 0 at offset *)
(* 0), contents is all of it (TextIOProof_stdin_content), and fs' is fs with *)
(* stdin read to its end (fastForwardFD fs 0).  Then the CakeML program      *)
(* wordcount_prog (the declarations of the whole basis library, then the     *)
(* translations of splitwords and wc_lines and the functions inputLinesFrom  *)
(* and wordcount, then the call val () = wordcount ()) run under CakeML's    *)
(* official semantics semantics_prog from the initial state with the FFI     *)
(* state basis_ffi ext cl fs terminates successfully (an uncaught exception  *)
(* would also count, as in HOL4: Terminate Success excludes only FFI         *)
(* failure, timeout and type error), with some list io_events of I/O events, *)
(* and replaying io_events on the model of the command line and file system  *)
(* (extract_fs) gives exactly fs' with stdout extended by the number of      *)
(* words of contents (TOKENS isSpace: the maximal runs of non-space          *)
(* characters) in decimal, a space, the number of its lines (splitlines; a   *)
(* last line without a newline counts too) in decimal, and a newline.        *)
(*                                                                           *)
(* wordcount_semantics is stated, as in HOL4, with semantics_dec_list, the   *)
(* semantics of the translator (translator/evaluate_dec.ml: evaluate_decs    *)
(* without the constructor checks).  CakeML's official semantics is          *)
(* semantics_prog (semantics/semantics.ml, with evaluate_decs of             *)
(* semantics/evaluate.ml).  The two agree on programs that pass the          *)
(* constructor checks: prog_syntax_ok_semantics (translator/ml_prog.ml) says *)
(* that prog_syntax_ok prog implies semantics_dec_list st ml_init_env prog = *)
(* semantics_prog st ml_init_env prog.  So wordcount_semantics holds for the *)
(* official semantics because prog_syntax_ok wordcount_prog holds, which     *)
(* this file proves by evaluation (prog_syntax_ok_wordcount_prog).  The      *)
(* corollary wordcount_semantics_prog is wordcount_semantics with            *)
(* semantics_prog in place of semantics_dec_list, bound as the OCaml term    *)
(* wordcount_semantics_prog_statement (checked here to be                    *)
(* wordcount_semantics_statement with that one constant replaced); the check *)
(* at the end of this file fails loudly unless wordcount_semantics_prog has  *)
(* no hypotheses and its conclusion is alpha-equivalent to that term.  The   *)
(* other notions of the statement are those of                               *)
(* wordcount_semantics_statement.ml, which lists the files that define them. *)
(*                                                                           *)
(* In HOL4 the step is part of wordcountProof                                *)
(* (examples/compilation/x64/proofs/wordcountProofScript.sml), which         *)
(* composes wordcount_semantics with the correctness of the compiler: its    *)
(* SRULE [wordcount_compiled, prog_syntax_ok_semantics] takes prog_syntax_ok *)
(* wordcount_prog from wordcount_compiled, the run of the compiler by        *)
(* evaluation (compile_cake checks prog_syntax_ok: HOL4                      *)
(* compiler/backend/cv_compute/backend_asmScript.sml).                       *)
(*                                                                           *)
(* The evaluation: prog_syntax_ok wordcount_prog is IS_SOME                  *)
(* (check_cons_dec_list (sem_env_c ml_init_env) wordcount_prog), decided by  *)
(* call-by-value evaluation (Compute) of the program term of                 *)
(* wordcount_prog_def with ml_prog_syntax_ok_rule                            *)
(* (translator/ml_progSyntaxOkLib.ml, HOL4's EVAL of prog_syntax_ok).  It    *)
(* takes about 40 seconds of CPU time; this file prints the time.            *)
(* ========================================================================= *)

needs "examples/wordcount_semantics_statement.ml";;
needs "examples/wordcountProg.ml";;
needs "semantics/semantics.ml";;
needs "translator/ml_prog.ml";;
needs "translator/ml_progSyntaxOkLib.ml";;

prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The statement: wordcount_semantics_statement with semantics_prog in place *)
(* of semantics_dec_list                                                     *)
(* ------------------------------------------------------------------------- *)

let wordcount_semantics_prog_statement =
  `!(cl:(mlstring)list) (fs:IO_fs) (contents:(char)list) (fs':IO_fs)
    (ext:ffiname->(mlstring)list#IO_fs->byte list->byte list->
         ((mlstring)list#IO_fs)oracle_result).
     wordcount_precond cl fs contents fs' /\ wfcl cl /\ wfFS fs /\
     STD_streams fs
     ==> ?io_events.
           semantics_prog (ml_init_state (basis_ffi ext cl fs))
             ml_init_env wordcount_prog (Terminate Success io_events) /\
           extract_fs ext (cl,fs) io_events =
           SOME (TextIOProof_add_stdo 1 "stdout" fs'
                   (mlstring_concat
                      [toString (&(LENGTH (TOKENS isSpace contents)));
                       implode " ";
                       toString (&(LENGTH (splitlines contents)));
                       implode "\n"]))`;;

let () =
  let old_c = find_term (fun t -> is_const t && fst (dest_const t) = "semantics_dec_list")
                wordcount_semantics_statement in
  let new_c = mk_mconst ("semantics_prog", type_of old_c) in
  if aconv (subst [new_c,old_c] wordcount_semantics_statement) wordcount_semantics_prog_statement
  then () else failwith "wordcount_semantics_prog_statement is not wordcount_semantics_statement";;

(* ------------------------------------------------------------------------- *)
(* prog_syntax_ok wordcount_prog by evaluation (ml_progSyntaxOkLib.ml)       *)
(* ------------------------------------------------------------------------- *)

let prog_syntax_ok_wordcount_prog =
  let t0 = Sys.time () in
  let th = ml_prog_syntax_ok_rule wordcount_prog_def in
  Format.print_string ("prog_syntax_ok wordcount_prog by evaluation: " ^
                       Printf.sprintf "%.1f" (Sys.time () -. t0) ^ " seconds\n");
  Format.print_flush ();
  th;;

(* ------------------------------------------------------------------------- *)
(* The corollary (not in HOL4)                                               *)
(* ------------------------------------------------------------------------- *)

let wordcount_semantics_prog = prove
 (wordcount_semantics_prog_statement,
  REWRITE_TAC[GSYM (MATCH_MP prog_syntax_ok_semantics prog_syntax_ok_wordcount_prog)] THEN
  ACCEPT_TAC wordcount_semantics);;

(* ------------------------------------------------------------------------- *)
(* The check: wordcount_semantics_prog is this statement                     *)
(* ------------------------------------------------------------------------- *)

let () =
  if hyp wordcount_semantics_prog = [] &&
     aconv (concl wordcount_semantics_prog) wordcount_semantics_prog_statement
  then () else failwith "wordcount_semantics_prog is not the statement of the corollary";;
