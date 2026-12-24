(* ========================================================================= *)
(* panStatic_err: the type staterr of HOL4 pancake/panStaticScript.sml       *)
(* (CakeML v3479), the error categories of Pancake's static checks.          *)
(*                                                                           *)
(* Notes on the rendering:                                                   *)
(* - The rest of panStaticScript.sml is src/pancake/panStatic.ml, which      *)
(*   needs this file.  staterr is on its own so that compiler/compiler.ml    *)
(*   (the constructor StaticError of compile_error) can have it without      *)
(*   loading Pancake: compile_pancake is in compiler/compiler_pancake.ml.    *)
(* ========================================================================= *)

needs "basis/pure/mlstring.ml";;

type_invention_error := true;;

(* Error categories for printing *)

let staterr_INDUCT,staterr_RECURSION = cake_type
  "staterr = ScopeErr mlstring
           | WarningErr mlstring
           | GenErr mlstring
           | ShapeErr mlstring";;
