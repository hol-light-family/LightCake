(* ========================================================================= *)
(* The headline statement of the Hello World example in the HOL Light port  *)
(* of CakeML v3479: HOL4 examples/helloProgScript.sml                        *)
(*   hello_semantics   (line 43; the theorem that basis_ffiLib's            *)
(*                      prove_sem_thm makes, basis/basis_ffiLib.sml)         *)
(* bound as the OCaml term hello_semantics_statement.  The statement         *)
(* mentions hello_prog, the program constant defined by prove_sem_thm in    *)
(* helloProg.ml (HOL4 likewise defines it there, hello_prog_def), which     *)
(* this file therefore loads first, together with the files of the other    *)
(* notions.  The check at the end of this file ties the proved theorem to   *)
(* the term: it fails loudly unless hello_semantics has no hypotheses and   *)
(* its conclusion is alpha-equivalent to hello_semantics_statement.         *)
(*                                                                           *)
(* In words: let cl be any well-formed command line (wfcl: not empty, fewer  *)
(* than 65536 arguments, each shorter than 65536 characters and without the  *)
(* character 0), fs any well-formed file system (wfFS) with the standard     *)
(* streams (STD_streams: stdin open for reading on descriptor 0, stdout and  *)
(* stderr open for writing at their ends on descriptors 1 and 2, and 0, 1    *)
(* and 2 the only descriptors of the three streams), and ext any oracle for  *)
(* the FFI calls that are not the basis library's. Then the CakeML program   *)
(* hello_prog (the declarations of the whole basis library, then fun hello u *)
(* = TextIO.print followed by the string Hello World! and a newline, then    *)
(* the call val () = hello ()) run from the initial state with the FFI state *)
(* basis_ffi ext cl fs terminates successfully (an uncaught exception would  *)
(* also count, as in HOL4: Terminate Success excludes only FFI failure,      *)
(* timeout and type error), with some list io_events of I/O events, and      *)
(* replaying io_events on the model of the command line and file system      *)
(* (extract_fs) gives exactly fs with that string appended to stdout.        *)
(* Checked: the literal has 13 characters, EL 12 = CHR 10, and it is the   *)
(* StrLit of hello_prog's hello declaration (aconv).                        *)
(*                                                                           *)
(* The statement is HOL4's, with its free variables quantified in the order *)
(* of their first occurrence (HOL4's theorem has them free).  HOL4's        *)
(* notation as the port writes it:                                          *)
(*   init_state            ml_init_state                                    *)
(*   init_env              ml_init_env                                      *)
(*   add_stdout fs s       TextIOProof_add_stdo 1 "stdout" fs s (HOL4's     *)
(*                         Overload add_stdout = add_stdo 1 "stdout")       *)
(*   the mlstring literal  implode "Hello World!\n" (the escape is a        *)
(*                         newline: HOL Light's string syntax)               *)
(*   the oracle ext        of type ffiname -> (mlstring)list#IO_fs ->       *)
(*                         byte list -> byte list ->                         *)
(*                         ((mlstring)list#IO_fs)oracle_result               *)
(*                         (byte is HOL4's word8)                            *)
(* prove_sem_thm's last step (HOL4: SIMP_RULE bool_ss, whose UNWIND_ss       *)
(* eliminates the existential result of whole_prog_spec_IMP by its equation *)
(* add_stdout fs s = result) leaves one existential, io_events, as the      *)
(* HOL4 users of hello_semantics expect (helloProof's new_specification of  *)
(* hello_io_events).                                                         *)
(*                                                                           *)
(* Notions used, with the files of the port that define them (paths under   *)
(* src/):                                                                    *)
(*   hello_prog (hello_prog_def, a list of 98 declarations, about 1.2       *)
(*     million term nodes; ml_prog_fetch "hello_prog_def"):                  *)
(*     examples/helloProg.ml, by prove_sem_thm from                          *)
(*     the program state of basis/basisProg.ml extended with the declaration *)
(*     of hello; the CakeML text is HOL4's                                   *)
(*   semantics_dec_list, evaluate_dec_list_with_clock, evaluate_dec_list:   *)
(*     translator/evaluate_dec.ml (Terminate Success: some clock gives a     *)
(*     result that is not an FFI error, a timeout or a type error, and the   *)
(*     events of the final FFI state; evaluate_dec_list_eq_evaluate_decs     *)
(*     relates it to evaluate_decs of semantics/evaluate.ml)                 *)
(*   ml_init_state, ml_init_env: translator/ml_prog.ml                       *)
(*   behaviour (Terminate), outcome (Success), io_event:                     *)
(*     semantics/ffi/ffi.ml                                                  *)
(*   basis_ffi, basis_ffi_oracle, extract_fs, extract_fs_with_numchars:      *)
(*     basis/basis_ffi.ml (the oracle of the basis FFI: command line, file   *)
(*     system, runtime; ext for every other FFI name)                        *)
(*   wfcl, validArg: basis/CommandLineProof.ml, basis/clFFI.ml               *)
(*   wfFS, STD_streams, liveFS, consistentFS: basis/fsFFIProps.ml            *)
(*   IO_fs and its fields, the file-system FFI model: basis/fsFFI.ml        *)
(*   TextIOProof_add_stdo, TextIOProof_up_stdo, TextIOProof_stdo:            *)
(*     basis/TextIOProof_p1.ml                                               *)
(*   implode, mlstring: basis/pure/mlstring.ml                               *)
(* ========================================================================= *)

needs "examples/helloProg.ml";;
needs "semantics/ffi/ffi.ml";;
needs "translator/ml_prog.ml";;
needs "translator/evaluate_dec.ml";;
needs "basis/pure/mlstring.ml";;
needs "basis/fsFFI.ml";;
needs "basis/fsFFIProps.ml";;
needs "basis/CommandLineProof.ml";;
needs "basis/TextIOProof_p1.ml";;
needs "basis/basis_ffi.ml";;

prioritize_num();;
type_invention_error := true;;

(* HOL4 hello_semantics (helloProgScript.sml line 43) *)
let hello_semantics_statement =
  `!(cl:(mlstring)list) (fs:IO_fs)
    (ext:ffiname->(mlstring)list#IO_fs->byte list->byte list->
         ((mlstring)list#IO_fs)oracle_result).
     wfcl cl /\ wfFS fs /\ STD_streams fs
     ==> ?io_events.
           semantics_dec_list (ml_init_state (basis_ffi ext cl fs))
             ml_init_env hello_prog (Terminate Success io_events) /\
           extract_fs ext (cl,fs) io_events =
           SOME (TextIOProof_add_stdo 1 "stdout" fs
                   (implode "Hello World!\n"))`;;

(* ------------------------------------------------------------------------- *)
(* The headline check: hello_semantics (helloProg.ml) is this statement      *)
(* ------------------------------------------------------------------------- *)

let () =
  if hyp hello_semantics = [] &&
     aconv (concl hello_semantics) hello_semantics_statement
  then () else failwith "hello_semantics is not the headline statement";;
