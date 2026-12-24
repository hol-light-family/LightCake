(* ========================================================================= *)
(* ml_parseLib: the parser of ml_parseLib_core.ml (parse_topdecs,            *)
(* process_topdecs, Mlp_compute) and add_cakeml, which appends to            *)
(* ml_progLib's program.  bin/lightcake needs only ml_parseLib_core.ml, not  *)
(* ml_progLib.ml and what it loads.                                          *)
(* ========================================================================= *)

needs "translator/ml_progLib.ml";;
needs "translator/ml_parseLib_core.ml";;

(* HOL4 basisFunctionsLib: add_cakeml = append_prog o process_topdecs, with   *)
(* append_prog tm = ml_prog_update (add_prog (EVAL tm) pick_name); the AST   *)
(* of process_topdecs is a value, so its EVAL changes nothing.               *)

let add_cakeml (s:string) =
  ml_prog_update_current (ml_prog_add_prog (process_topdecs s) ml_prog_pick_name);;

let add_cakeml_at (line,col) (s:string) =
  ml_prog_update_current
    (ml_prog_add_prog (process_topdecs_at (line,col) s) ml_prog_pick_name);;
