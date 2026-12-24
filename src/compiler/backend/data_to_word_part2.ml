(* ========================================================================= *)
(* data_to_word_part2: the end of HOL4 compiler/backend/data_to_wordScript  *)
(* .sml (CakeML v3479), structure_le and AnyArith_call_tree_thm.            *)
(*                                                                           *)
(* Notes on the rendering:                                                   *)
(* - The rest of data_to_wordScript.sml is data_to_word.ml and            *)
(*   data_to_word_call_tree.ml (AnyArith_call_tree).  These are on their    *)
(*   own so that bin/lightcake, which needs neither, does not evaluate the  *)
(*   call graph of the stubs (four evaluations, 35 s of its start-up); the  *)
(*   proofs that use AnyArith_call_tree_thm (data_to_word_bignumProof.ml)   *)
(*   load this file.                                                         *)
(* ========================================================================= *)

needs "compiler/backend/data_to_word.ml";;
needs "compiler/backend/data_to_word_call_tree.ml";;

type_invention_error := true;;

let D2WAUX_th_FT = D2WAUX_call_graph_th `F` `T`;;
let D2WAUX_th_TF = D2WAUX_call_graph_th `T` `F`;;
let D2WAUX_th_TT = D2WAUX_call_graph_th `T` `T`;;

let structure_le_def = sem1aux_def
  `(structure_le word_depth_Leaf _ <=> T) /\
   (structure_le _ Unknown <=> T) /\
   (structure_le (word_depth_Const k1 t1) (word_depth_Const k2 t2) <=>
      k1 <= k2 /\ structure_le t1 t2) /\
   (structure_le (word_depth_Call n1 t2) (word_depth_Call m1 u2) <=>
      n1 = m1 /\ structure_le t2 u2) /\
   (structure_le (word_depth_Branch t1 t2) (word_depth_Branch u1 u2) <=>
      structure_le t1 u1 /\ structure_le t2 u2) /\
   (structure_le _ _ <=> F)`;;

let D2WAUX_structure_le_cs =
  let cs = Compute.bool_compset () in
  num_compute_add_convs cs;
  Compute.add_thms [structure_le_def; AnyArith_call_tree_def] cs;
  cs;;

(* HOL4 proves each case by rewriting data_conf to data_conf with          *)
(* <| call_empty_ffi := b1; has_longdiv := b2 |> (component equality) and *)
(* then with th_b1b2, AnyArith_call_tree_def and structure_le_def          *)

let D2WAUX_ANYARITH_CASE_TAC (b1,b2,th) : tactic =
  SUBGOAL_THEN
    (vsubst [b1,`b1:bool`; b2,`b2:bool`]
      `data_conf = data_to_word_config_call_empty_ffi_fupd (combin_K b1)
                     (data_to_word_config_has_longdiv_fupd (combin_K b2)
                        (data_conf:data_to_word_config))`)
    (fun eq -> ONCE_REWRITE_TAC[eq]) THENL
   [REWRITE_TAC[data_to_word_config_component_equality;
                (record_info "data_to_word_config").ri_accfupds; K_THM] THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[th] THEN CONV_TAC(Compute.WEAK_CBV_CONV D2WAUX_structure_le_cs)];;

let AnyArith_call_tree_thm = prove
 (`!data_conf:data_to_word_config.
     structure_le
       (full_call_graph AnyArith_location
          (fromAList (data_to_word_stubs (:A) data_conf)))
       AnyArith_call_tree`,
  GEN_TAC THEN
  ASM_CASES_TAC `data_to_word_config_call_empty_ffi data_conf` THEN
  ASM_CASES_TAC `data_to_word_config_has_longdiv data_conf` THENL
   [D2WAUX_ANYARITH_CASE_TAC (`T`,`T`,D2WAUX_th_TT);
    D2WAUX_ANYARITH_CASE_TAC (`T`,`F`,D2WAUX_th_TF);
    D2WAUX_ANYARITH_CASE_TAC (`F`,`T`,D2WAUX_th_FT);
    D2WAUX_ANYARITH_CASE_TAC (`F`,`F`,D2WAUX_th_FF)]);;
