(* ========================================================================= *)
(* The headline statement of the echo example in the HOL Light port of      *)
(* CakeML v3479: HOL4 examples/echoProgScript.sml                            *)
(*   echo_semantics    (line 65; the theorem that basis_ffiLib's            *)
(*                      prove_sem_thm makes, basis/basis_ffiLib.sml)         *)
(* bound as the OCaml term echo_semantics_statement.  The statement         *)
(* mentions echo_prog, the program constant defined by prove_sem_thm in     *)
(* echoProg.ml (HOL4 likewise defines it there, echo_prog_def), which this  *)
(* file therefore loads first, together with the files of the other         *)
(* notions.  The check at the end of this file ties the proved theorem to   *)
(* the term: it fails loudly unless echo_semantics has no hypotheses and    *)
(* its conclusion is alpha-equivalent to echo_semantics_statement.          *)
(*                                                                           *)
(* In words: let cl be any well-formed command line (wfcl: not empty, fewer  *)
(* than 65536 arguments, each shorter than 65536 characters and without the  *)
(* character 0), fs any well-formed file system (wfFS) with the standard     *)
(* streams (STD_streams: stdin open for reading on descriptor 0, stdout and  *)
(* stderr open for writing at their ends on descriptors 1 and 2, and 0, 1    *)
(* and 2 the only descriptors of the three streams), and ext any oracle for  *)
(* the FFI calls that are not the basis library's. Then the CakeML program   *)
(* echo_prog (the declarations of the whole basis library, then the function *)
(* echo, which prints the arguments separated by spaces and then a newline,  *)
(* then the call val () = echo ()) run from the initial state with the FFI   *)
(* state basis_ffi ext cl fs terminates successfully (an uncaught exception  *)
(* would also count, as in HOL4: Terminate Success excludes only FFI         *)
(* failure, timeout and type error), with some list io_events of I/O events, *)
(* and replaying io_events on the model of the command line and file system  *)
(* (extract_fs) gives exactly fs with stdout extended by the arguments TL cl *)
(* (the command line without its first element, the program's name) joined   *)
(* by single spaces, and a newline.                                          *)
(*                                                                           *)
(* The statement is HOL4's, with its free variables quantified in the order *)
(* of their first occurrence (HOL4's theorem has them free).  HOL4's        *)
(* notation as the port writes it (as in hello_semantics_statement.ml):     *)
(*   init_state            ml_init_state                                    *)
(*   init_env              ml_init_env                                      *)
(*   add_stdout fs s       TextIOProof_add_stdo 1 "stdout" fs s (HOL4's     *)
(*                         Overload add_stdout = add_stdo 1 "stdout")       *)
(*   s1 ^ s2               strcat s1 s2 (HOL4's Overload of ^)              *)
(*   the mlstring literals implode " " and implode "\n" (the escape is a    *)
(*                         newline: HOL Light's string syntax)               *)
(*   the oracle ext        of type ffiname -> (mlstring)list#IO_fs ->       *)
(*                         byte list -> byte list ->                         *)
(*                         ((mlstring)list#IO_fs)oracle_result               *)
(*                         (byte is HOL4's word8)                            *)
(* TL [] is unspecified in HOL Light, but wfcl cl implies cl <> [] (wfcl_  *)
(* def, CommandLineProof.ml), so TL cl is determined here: no DROP 1.      *)
(* prove_sem_thm's last step (HOL4: SIMP_RULE bool_ss, whose UNWIND_ss       *)
(* eliminates the existential result of whole_prog_spec_IMP by its equation *)
(* add_stdout fs s = result) leaves one existential, io_events, as for      *)
(* hello_semantics.                                                          *)
(*                                                                           *)
(* Notions used, with the files of the port that define them (paths under   *)
(* src/), besides those of hello_semantics_statement.ml (semantics_dec_list, *)
(* ml_init_state, ml_init_env, basis_ffi, extract_fs, wfcl, wfFS,            *)
(* STD_streams, TextIOProof_add_stdo, implode; the same files):             *)
(*   echo_prog (echo_prog_def, the basis program and two declarations;      *)
(*     ml_prog_fetch "echo_prog_def"): examples/echoProg.ml, by              *)
(*     prove_sem_thm from the program state of basis/basisProg.ml extended   *)
(*     with the declaration of echo; the CakeML text is HOL4's               *)
(*   concatWith, strcat, mlstring_concat: basis/pure/mlstring.ml;            *)
(*     intersperse: basis/pure/mllist.ml                                     *)
(*   TL: HOL Light's lists.ml                                                *)
(* ========================================================================= *)

needs "examples/echoProg.ml";;
needs "semantics/ffi/ffi.ml";;
needs "translator/ml_prog.ml";;
needs "translator/evaluate_dec.ml";;
needs "basis/pure/mlstring.ml";;
needs "basis/pure/mllist.ml";;
needs "basis/fsFFI.ml";;
needs "basis/fsFFIProps.ml";;
needs "basis/CommandLineProof.ml";;
needs "basis/TextIOProof_p1.ml";;
needs "basis/basis_ffi.ml";;

prioritize_num();;
type_invention_error := true;;

(* HOL4 echo_semantics (echoProgScript.sml line 65) *)
let echo_semantics_statement =
  `!(cl:(mlstring)list) (fs:IO_fs)
    (ext:ffiname->(mlstring)list#IO_fs->byte list->byte list->
         ((mlstring)list#IO_fs)oracle_result).
     wfcl cl /\ wfFS fs /\ STD_streams fs
     ==> ?io_events.
           semantics_dec_list (ml_init_state (basis_ffi ext cl fs))
             ml_init_env echo_prog (Terminate Success io_events) /\
           extract_fs ext (cl,fs) io_events =
           SOME (TextIOProof_add_stdo 1 "stdout" fs
                   (strcat (concatWith (implode " ") (TL cl))
                           (implode "\n")))`;;

(* ------------------------------------------------------------------------- *)
(* The headline check: echo_semantics (echoProg.ml) is this statement        *)
(* ------------------------------------------------------------------------- *)

let () =
  if hyp echo_semantics = [] &&
     aconv (concl echo_semantics) echo_semantics_statement
  then () else failwith "echo_semantics is not the headline statement";;
