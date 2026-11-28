(* ========================================================================= *)
(* The headline statement of the wordcount example in the HOL Light port of *)
(* CakeML v3479: HOL4 examples/wordcountProgScript.sml                       *)
(*   wordcount_semantics  (line 238; the theorem that basis_ffiLib's        *)
(*                         prove_sem_thm makes, basis/basis_ffiLib.sml)      *)
(* bound as the OCaml term wordcount_semantics_statement.  The statement    *)
(* mentions wordcount_prog, the program constant defined by prove_sem_thm   *)
(* in wordcountProg.ml (HOL4 likewise defines it there,                      *)
(* wordcount_prog_def), which this file therefore loads first, together     *)
(* with the files of the other notions.  The check at the end of this file *)
(* ties the proved theorem to the term: it fails loudly unless               *)
(* wordcount_semantics has no hypotheses and its conclusion is alpha-       *)
(* equivalent to wordcount_semantics_statement.                              *)
(*                                                                           *)
(* In words: let cl be any well-formed command line (wfcl: not empty, fewer *)
(* than 65536 arguments, each shorter than 65536 characters and without the *)
(* character 0), fs any well-formed file system (wfFS) with the standard     *)
(* streams (STD_streams: stdin open for reading on descriptor 0, stdout and *)
(* stderr open for writing at their ends on descriptors 1 and 2, and 0, 1   *)
(* and 2 the only descriptors of the three streams), ext any oracle for the *)
(* FFI calls that are not the basis library's, and contents and fs' as      *)
(* wordcount_precond says: if cl has exactly one argument fname, then fs    *)
(* has a free file descriptor (the number of open descriptors is below the *)
(* maximum and below 256 EXP 8), fname is a file of fs with the contents    *)
(* contents, and fs' = fs; otherwise stdin is unread (descriptor 0 at       *)
(* offset 0), contents is all of it (TextIOProof_stdin_content), and fs' is *)
(* fs with stdin read to its end (fastForwardFD fs 0). Then the CakeML      *)
(* program wordcount_prog (the declarations of the whole basis library,     *)
(* then the translations of splitwords and wc_lines and the functions       *)
(* inputLinesFrom and wordcount, then the call val () = wordcount ()) run   *)
(* from the initial state with the FFI state basis_ffi ext cl fs terminates *)
(* successfully (an uncaught exception would also count, as in HOL4:       *)
(* Terminate Success excludes only FFI failure, timeout and type error),    *)
(* with some list io_events of I/O events, and replaying io_events on the   *)
(* model of the command line and file system (extract_fs) gives exactly fs' *)
(* with stdout extended by the number of words of contents (TOKENS isSpace: *)
(* the maximal runs of non-space characters) in decimal, a space, the       *)
(* number of its lines (splitlines) in decimal, and a newline.               *)
(*                                                                           *)
(* The statement is HOL4's, with its free variables quantified in the order *)
(* of their first occurrence, here cl, fs, contents, fs', ext (HOL4's       *)
(* theorem has them free); its first hypothesis is wordcount_whole_prog_    *)
(* spec's, then prove_sem_thm's (HOL4: DISCH_ALL and SIMP_RULE bool_ss      *)
(* [GSYM CONJ_ASSOC, AND_IMP_INTRO]).  HOL4's notation as the port writes  *)
(* it (as in hello_semantics_statement.ml):                                  *)
(*   init_state            ml_init_state                                    *)
(*   init_env              ml_init_env                                      *)
(*   add_stdout fs s       TextIOProof_add_stdo 1 "stdout" fs s (HOL4's     *)
(*                         Overload add_stdout = add_stdo 1 "stdout")       *)
(*   concat                mlstring_concat                                  *)
(*   mlint$toString        toString (basis/pure/mlint.ml)                   *)
(*   the mlstring literals implode " " and implode "\n" (the escape is a    *)
(*                         newline: HOL Light's string syntax)               *)
(*   hasFreeFD fs, in wordcount_precond, written out as in catProg          *)
(*   the oracle ext        of type ffiname -> (mlstring)list#IO_fs ->       *)
(*                         byte list -> byte list ->                         *)
(*                         ((mlstring)list#IO_fs)oracle_result               *)
(*                         (byte is HOL4's word8)                            *)
(* prove_sem_thm's last step (HOL4: SIMP_RULE bool_ss, whose UNWIND_ss       *)
(* eliminates the existential result of whole_prog_spec_IMP by its equation *)
(* add_stdout fs' s = result) leaves one existential, io_events, as for     *)
(* hello_semantics.                                                          *)
(*                                                                           *)
(* Notions used, with the files of the port that define them (paths under   *)
(* src/), besides those of hello_semantics_statement.ml (semantics_dec_list, *)
(* ml_init_state, ml_init_env, basis_ffi, extract_fs, wfcl, wfFS,            *)
(* STD_streams, TextIOProof_add_stdo, implode; the same files):             *)
(*   wordcount_prog (wordcount_prog_def, the basis program and the          *)
(*     declarations of wordcountProg; ml_prog_fetch "wordcount_prog_def"):  *)
(*     examples/wordcountProg.ml, by prove_sem_thm from the program state   *)
(*     of basis/basisProg.ml extended with the translations of splitwords   *)
(*     and wc_lines and the two functions; the CakeML text is HOL4's        *)
(*   wordcount_precond: examples/wordcountProg.ml                            *)
(*   TextIOProof_stdin_content: basis/TextIOProof_p5.ml; fastForwardFD:      *)
(*     basis/fsFFIProps.ml; IO_fs and its fields: basis/fsFFI.ml            *)
(*   toString (of an integer): basis/pure/mlint.ml; mlstring_concat:         *)
(*     basis/pure/mlstring.ml; TOKENS, isSpace: hol4/string4.ml;            *)
(*     splitlines: misc/misc_p2.ml (a last line without a newline counts)    *)
(*   LENGTH, set_of_list, CARD, MIN, EXP: HOL Light; ALOOKUP: hol4/vocab.ml  *)
(* ========================================================================= *)

needs "examples/wordcountProg.ml";;
needs "semantics/ffi/ffi.ml";;
needs "translator/ml_prog.ml";;
needs "translator/evaluate_dec.ml";;
needs "basis/pure/mlstring.ml";;
needs "basis/pure/mlint.ml";;
needs "basis/fsFFI.ml";;
needs "basis/fsFFIProps.ml";;
needs "basis/CommandLineProof.ml";;
needs "basis/TextIOProof_p1.ml";;
needs "basis/basis_ffi.ml";;

prioritize_num();;
type_invention_error := true;;

(* HOL4 wordcount_semantics (wordcountProgScript.sml line 238) *)
let wordcount_semantics_statement =
  `!(cl:(mlstring)list) (fs:IO_fs) (contents:(char)list) (fs':IO_fs)
    (ext:ffiname->(mlstring)list#IO_fs->byte list->byte list->
         ((mlstring)list#IO_fs)oracle_result).
     wordcount_precond cl fs contents fs' /\ wfcl cl /\ wfFS fs /\
     STD_streams fs
     ==> ?io_events.
           semantics_dec_list (ml_init_state (basis_ffi ext cl fs))
             ml_init_env wordcount_prog (Terminate Success io_events) /\
           extract_fs ext (cl,fs) io_events =
           SOME (TextIOProof_add_stdo 1 "stdout" fs'
                   (mlstring_concat
                      [toString (&(LENGTH (TOKENS isSpace contents)));
                       implode " ";
                       toString (&(LENGTH (splitlines contents)));
                       implode "\n"]))`;;

(* ------------------------------------------------------------------------- *)
(* The headline check: wordcount_semantics (wordcountProg.ml) is this       *)
(* statement                                                                 *)
(* ------------------------------------------------------------------------- *)

let () =
  if hyp wordcount_semantics = [] &&
     aconv (concl wordcount_semantics) wordcount_semantics_statement
  then () else failwith "wordcount_semantics is not the headline statement";;
