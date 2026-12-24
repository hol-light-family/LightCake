(* ========================================================================= *)
(* primTypes_sem: add_to_sem_env and prim_sem_env of HOL4 semantics/         *)
(* primTypesScript.sml (CakeML v3479), on their own because they need        *)
(* evaluate.ml, which bin/lightcake does not load (the compiler needs only   *)
(* primTypes.ml).                                                            *)
(* ========================================================================= *)

needs "semantics/primTypes.ml";;
needs "semantics/evaluate.ml";;

type_invention_error := true;;

let add_to_sem_env_def = cake_def
  `add_to_sem_env (st:(FFI)state,env:v sem_env) prog =
     match evaluate_decs st env prog with
       (st,Rval env') -> SOME (st,extend_dec_env env' env)
     | (st,Rerr _) -> NONE`;;

let prim_sem_env_def = cake_def
  `prim_sem_env (ffi:(FFI)ffi_state) =
     add_to_sem_env
       (state_REC 0 [] ffi 0 0 NONE,sem_env_REC nsEmpty nsEmpty)
       prim_types_program`;;
