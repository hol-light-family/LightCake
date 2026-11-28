(* ========================================================================= *)
(* Word8Prog_part2: the specification part of HOL4 basis/Word8ProgScript.sml *)
(* (CakeML v3479), decision D2: the attribute [xlet_auto_match] of its four *)
(* unicity theorems.  HOL4 registers them in theory Word8Prog, so that      *)
(* xlet_auto sees them in every theory with Word8Prog among its ancestors;  *)
(* the theorems are proved in basis/Word8Prog.ml (translator code, loaded   *)
(* before the CF tools), and the registration call of cfLetAutoLib.ml is    *)
(* made here; spec files that need Word8Prog's registrations load this file *)
(* (basis/Word8ArrayProof.ml does, so its descendants see them too).         *)
(* ========================================================================= *)

needs "basis/Word8Prog.ml";;
needs "characteristic/cfLetAutoLib.ml";;

type_invention_error := true;;

(* HOL4: Theorem WORD_UNICITY_R[xlet_auto_match], WORD_UNICITY_L[...],      *)
(* n2w_UNICITY[...], WORD_n2w_UNICITY_L[...] (Word8ProgScript.sml)            *)
let _ = export_match_thms [WORD_UNICITY_R; WORD_UNICITY_L; n2w_UNICITY; WORD_n2w_UNICITY_L];;
