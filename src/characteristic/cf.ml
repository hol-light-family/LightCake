(* ========================================================================= *)
(* characteristic/cfScript.sml of CakeML v3479: the characteristic formulae  *)
(* cf_cf of the CakeML expressions (HOL4: cf_def) and their soundness        *)
(* cf_sound.  The theory is in four consecutive parts, each loading the one  *)
(* before: cf_p1.ml (HOL4 lines 1-1040: n-ary functions and closures,        *)
(* environments, patterns, cf_cases), cf_p2.ml (1041-2050: htriple_valid,    *)
(* the app_ and cf_ definitions, cf_def), cf_p3.ml (2052-2652: the lemmas    *)
(* for Letrec, Mat, Handle, FFI and the clocks) and cf_p4.ml (2653-3685:     *)
(* cf_sound and its corollaries).                                            *)
(* ========================================================================= *)

needs "characteristic/cf_p1.ml";;
needs "characteristic/cf_p2.ml";;
needs "characteristic/cf_p3.ml";;
needs "characteristic/cf_p4.ml";;
