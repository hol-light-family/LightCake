(* ========================================================================= *)
(* The headline statement of the cat example in the HOL Light port of       *)
(* CakeML v3479: HOL4 examples/catProgScript.sml                             *)
(*   cat_semantics_thm  (line 316; the theorem that basis_ffiLib's          *)
(*                       prove_sem_thm makes, basis/basis_ffiLib.sml)        *)
(* bound as the OCaml term cat_semantics_thm_statement.  The statement      *)
(* mentions cat_prog, the program constant defined by prove_sem_thm in      *)
(* catProg.ml (HOL4 likewise defines it there, cat_prog_def), which this    *)
(* file therefore loads first, together with the files of the other         *)
(* notions.  The check at the end of this file ties the proved theorem to   *)
(* the term: it fails loudly unless cat_semantics_thm has no hypotheses and *)
(* its conclusion is alpha-equivalent to cat_semantics_thm_statement.       *)
(*                                                                           *)
(* In words: let fs be any well-formed file system (wfFS) with the standard *)
(* streams (STD_streams: stdin open for reading on descriptor 0, stdout and *)
(* stderr open for writing at their ends on descriptors 1 and 2, and 0, 1   *)
(* and 2 the only descriptors of the three streams) and a free file         *)
(* descriptor (the number of open descriptors is below the maximum and      *)
(* below 256 EXP 8), cl any well-formed command line (wfcl: not empty,      *)
(* fewer than 65536 arguments, each shorter than 65536 characters and       *)
(* without the character 0) whose arguments TL cl are all names of files of *)
(* fs (inFS_fname), and ext any oracle for the FFI calls that are not the   *)
(* basis library's.  Then the CakeML program cat_prog (the declarations of  *)
(* the whole basis library, then the functions print_stream, do_onefile,    *)
(* cat1, cat and cat_main, which print the contents of the files named on  *)
(* the command line one character at a time, then the call val () =        *)
(* cat_main ()) run from the initial state with the FFI state basis_ffi ext *)
(* cl fs terminates successfully (an uncaught exception would also count,   *)
(* as in HOL4: Terminate Success excludes only FFI failure, timeout and     *)
(* type error), with some list io_events of I/O events, and replaying       *)
(* io_events on the model of the command line and file system (extract_fs) *)
(* gives exactly fs with stdout extended by the concatenation of the       *)
(* contents of those files (catfiles_string fs (TL cl)), in order.          *)
(*                                                                           *)
(* The statement is HOL4's, with its free variables quantified in the order *)
(* of their first occurrence, here fs, cl, ext (HOL4's theorem has them     *)
(* free); its hypotheses are cat_whole_prog_spec's, then prove_sem_thm's    *)
(* (HOL4: DISCH_ALL and SIMP_RULE bool_ss [GSYM CONJ_ASSOC, AND_IMP_INTRO]). *)
(* HOL4's notation as the port writes it (as in                           *)
(* hello_semantics_statement.ml):                                            *)
(*   init_state            ml_init_state                                    *)
(*   init_env              ml_init_env                                      *)
(*   EVERY                 ALL                                              *)
(*   hasFreeFD fs          CARD (set_of_list (MAP FST (IO_fs_infds fs))) <  *)
(*                         MIN (IO_fs_maxFD fs) (256 EXP 8) (HOL4's         *)
(*                         Overload hasFreeFD, fsFFIProps)                   *)
(*   add_stdout fs s       TextIOProof_add_stdo 1 "stdout" fs s (HOL4's     *)
(*                         Overload add_stdout = add_stdo 1 "stdout")       *)
(*   the oracle ext        of type ffiname -> (mlstring)list#IO_fs ->       *)
(*                         byte list -> byte list ->                         *)
(*                         ((mlstring)list#IO_fs)oracle_result               *)
(*                         (byte is HOL4's word8)                            *)
(* TL [] is unspecified in HOL Light, but wfcl cl implies cl <> [] (wfcl_   *)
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
(*   cat_prog (cat_prog_def, the basis program and six declarations;        *)
(*     ml_prog_fetch "cat_prog_def"): examples/catProg.ml, by prove_sem_thm *)
(*     from the program state of basis/basisProg.ml extended with the       *)
(*     declarations of catProg; the CakeML text is HOL4's                   *)
(*   catfiles_string, file_contents: examples/catProg.ml                     *)
(*   inFS_fname: basis/fsFFIProps.ml; IO_fs and its fields: basis/fsFFI.ml  *)
(*   mlstring_concat: basis/pure/mlstring.ml                                 *)
(*   TL, ALL, MAP, set_of_list, CARD, MIN, EXP, FST: HOL Light's lists.ml,   *)
(*     sets.ml, arith.ml, pair.ml                                            *)
(* ========================================================================= *)

needs "examples/catProg.ml";;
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

(* HOL4 cat_semantics_thm (catProgScript.sml line 316) *)
let cat_semantics_thm_statement =
  `!(fs:IO_fs) (cl:(mlstring)list)
    (ext:ffiname->(mlstring)list#IO_fs->byte list->byte list->
         ((mlstring)list#IO_fs)oracle_result).
     ALL (inFS_fname fs) (TL cl) /\
     CARD (set_of_list (MAP FST (IO_fs_infds fs))) <
       MIN (IO_fs_maxFD fs) (256 EXP 8) /\
     wfcl cl /\ wfFS fs /\ STD_streams fs
     ==> ?io_events.
           semantics_dec_list (ml_init_state (basis_ffi ext cl fs))
             ml_init_env cat_prog (Terminate Success io_events) /\
           extract_fs ext (cl,fs) io_events =
           SOME (TextIOProof_add_stdo 1 "stdout" fs
                   (catfiles_string fs (TL cl)))`;;

(* ------------------------------------------------------------------------- *)
(* The headline check: cat_semantics_thm (catProg.ml) is this statement     *)
(* ------------------------------------------------------------------------- *)

let () =
  if hyp cat_semantics_thm = [] &&
     aconv (concl cat_semantics_thm) cat_semantics_thm_statement
  then () else failwith "cat_semantics_thm is not the headline statement";;
