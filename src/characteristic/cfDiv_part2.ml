(* ========================================================================= *)
(* The theory part of HOL4 characteristic/cfDivScript.sml of CakeML v3479:   *)
(* the divergence lemmas for cf (the tailrec approach and the repeat         *)
(* approach with its FFI_part versions).  The code part (the repeat          *)
(* declaration, repeat_v_def) is characteristic/cfDiv.ml (decision D2).  The *)
(* theory is in two consecutive parts, the second loading the first:        *)
(* cfDiv_part2_p1.ml (HOL4 lines 1-2466: the tailrec approach,               *)
(* IMP_app_POSTd_old, cause_type_error .. make_single_app) and               *)
(* cfDiv_part2_p2.ml (HOL4 lines 2467-4821: make_stepfun_closure ..          *)
(* repeat_POSTd_one_FFI_part, repeat_POSTd, repeat_POSTe, the llist lemmas   *)
(* and IMP_app_POSTd_one_FFI_part_FLATTEN).                                  *)
(* ========================================================================= *)

needs "characteristic/cfDiv_part2_p1.ml";;
needs "characteristic/cfDiv_part2_p2.ml";;
