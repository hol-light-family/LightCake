(* ========================================================================= *)
(* cfComputeLib: port of HOL4 characteristic/cfComputeLib.sml (CakeML        *)
(* v3479): the auxiliary definitions of the characteristic formulae that the *)
(* CF tactics evaluate, added to a compset.                                  *)
(*                                                                           *)
(* HOL4's computeLib compsets are the Mlp_compute compsets of                *)
(* translator/ml_parseLib.ml (HOL Light's Compute with faster                *)
(* instantiation); computeLib.Defs is add_thms of the definitions, prepared  *)
(* by mlp_prep_thm (clauses on 0 and SUC v as one conditional, paired        *)
(* lambdas as projections).  HOL4's names of the definitions: Fun_body_def,  *)
(* Fun_params_def, extend_env_v_def, extend_env_def, extend_env_v_rec_def    *)
(* and extend_env_rec_def are cf_Fun_body_def, cf_Fun_params_def,           *)
(* cf_extend_env_v_def, cf_extend_env_def, cf_extend_env_v_rec_def and      *)
(* cf_extend_env_rec_def (doc/names.tsv).                                    *)
(* ========================================================================= *)

needs "characteristic/cf.ml";;
needs "characteristic/cfNormalise.ml";;
needs "translator/ml_parseLib.ml";;

type_invention_error := true;;

let cfComputeLib_cf_aux_defs =
  [is_bound_Fun_def; cf_Fun_body_def; cf_Fun_params_def; naryFun_def;
   letrec_pull_params_def; naryClosure_def; naryRecclosure_def;
   cf_extend_env_v_def; cf_extend_env_def; build_rec_env_aux_def;
   cf_extend_env_v_rec_def; cf_extend_env_rec_def; v_of_pat_def;
   v_of_pat_norest_def; pat_typechecks_def; pat_without_Pref_Pas_def;
   validate_pat_def; exp2v_def; exp2v_list_def; dest_opapp_def];;

let add_cf_aux_compset (cs:Mlp_compute.compset) =
  Mlp_compute.add_thms (map mlp_prep_thm cfComputeLib_cf_aux_defs) cs; cs;;
