(* ========================================================================= *)
(* xcf: port of HOL4 characteristic/xcfScript.sml (CakeML v3479).            *)
(* Definitions used to trick EVAL in xcf.sml: STOP STOP x is x, but the      *)
(* evaluation in the CF tactic xcf does not look into it (HOL4 computeLib    *)
(* set_skip), so that the environment and the pre- and postcondition of a   *)
(* characteristic formula cf_cf p e env H Q are not evaluated.  The tactic   *)
(* is the CF tools' (HOL4 characteristic/xcf.sml).                           *)
(*                                                                           *)
(* HOL4's cf and cf_def are cf_cf and cf_cf_def (characteristic/cf_p2.ml);   *)
(* the inner STOP of STOP STOP x has its own type variables, as in HOL4      *)
(* (they are annotated here: type_invention_error).                          *)
(* ========================================================================= *)

needs "characteristic/cf.ml";;

type_invention_error := true;;

let STOP_def = cake_def
  `STOP (x:A) (y:B) = y`;;

let cf_STOP_thm = prove
 (`cf_cf (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) x env H Q =
   cf_cf p x (STOP (STOP:A->B->B) env) (STOP (STOP:C->D->D) H) (STOP (STOP:E->G->G) Q)`,
  RW[STOP_def]);;

let cf_STOP = prove
 (`cf_cf (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) x =
   \env H Q. cf_cf p x (STOP (STOP:A->B->B) env) (STOP (STOP:C->D->D) H)
                       (STOP (STOP:E->G->G) Q)`,
  RW[STOP_def; FUN_EQ_THM]);;

let cf_STOP_rewrite =
  end_itlist CONJ
    (map (CONV_RULE (RAND_CONV (ONCE_REWRITE_CONV [cf_STOP])) o SPEC_ALL)
       (CONJUNCTS cf_cf_def));;
