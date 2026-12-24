(* ========================================================================= *)
(* compiler_pancake: compile_pancake of HOL4 compiler/compilerScript.sml     *)
(* (CakeML v3479), the compiler of Pancake programs.                         *)
(*                                                                           *)
(* Notes on the rendering:                                                   *)
(* - The rest of compilerScript.sml is src/compiler/compiler.ml; this        *)
(*   definition is on its own so that compiler.ml does not need Pancake.     *)
(* - HOL4's pattern return () is errorMonad_return _ (the unit type has one *)
(*   value); its paired lambda is HOL Light's \(msg,loc). t; staterr and     *)
(*   its constructors are panStatic's (pancake/panStatic_err.ml).            *)
(* ========================================================================= *)

needs "compiler/compiler.ml";;
needs "pancake/parser/panPtreeConversion.ml";;
needs "pancake/panStatic.ml";;
needs "pancake/pan_passes.ml";;

type_invention_error := true;;

let compile_pancake_def = cake_def
  `compile_pancake (asm_conf:(A)asm_config) (c:backend_config) input =
     let _ = empty_ffi (implode "finished: start up") in
     match parse_topdecs_to_ast input with
       INR errs ->
         (M_failure (ParseError (mlstring_concat
            (MAP (\(msg,loc). mlstring_concat
                    [msg; implode " at "; locs_to_string (implode input) (SOME loc);
                     implode "\n"])
                 errs))),Nil,[])
     | INL funs ->
         (match static_check funs with
            (errorMonad_error e,warns) ->
              (M_failure (StaticError e),Nil,MAP StaticError warns)
          | (errorMonad_return _,warns) ->
              let _ = empty_ffi (implode "finished: lexing and parsing") in
              (match pan_compile_tap asm_conf c funs with
                 (NONE,td) -> (M_failure AssembleError,td,MAP StaticError warns)
               | (SOME (bytes,data,c),td) ->
                   (M_success (bytes,data,c),td,MAP StaticError warns)))`;;
