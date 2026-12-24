(* ========================================================================= *)
(* CakeML kit: GEN_TAC, CHOOSE_TAC and the STRIP_TAC family with a fast      *)
(* test for constant names (loaded first by kit/kit.ml).                     *)
(*                                                                           *)
(* HOL Light's mk_primed_var (equal.ml), which GEN_TAC and CHOOSE_TAC use    *)
(* for the name of the new variable, tests whether the name is a constant    *)
(* by can get_const_type, a linear search of the list of all constants       *)
(* (tens of thousands when bin/lightcake has loaded, by string comparison,   *)
(* and to the end of the list each time, since a variable name is no         *)
(* constant).                                                                *)
(*                                                                           *)
(* kit_is_const_name answers the same question from a hash table of the      *)
(* names of constants, brought up to date at each call: HOL Light only adds  *)
(* constants, at the front of the list, so the names to add are those before *)
(* the list seen last time.  The tactics below are copies of HOL Light's     *)
(* (tactics.ml) with kit_mk_primed_var for mk_primed_var; they give the same *)
(* results.  The kit and the port use them; HOL Light's own tactics, and     *)
(* the libraries that src/prelude.ml loads before the kit, keep the          *)
(* originals (loading this file before the libraries saved nothing more).    *)
(* ========================================================================= *)

let kit_is_const_name =
  let names = (Hashtbl.create 65536 : (string, unit) Hashtbl.t)
  and seen = ref ([] : (string * hol_type) list) in
  fun s ->
    let l = constants() in
    (if l != !seen then
       let rec add l' =
         if l' != !seen then
           match l' with
             (n,_) :: t -> Hashtbl.replace names n (); add t
           | [] -> () in
       add l; seen := l);
    Hashtbl.mem names s;;

let kit_mk_primed_var =
  let rec svariant avoid s =
    if mem s avoid || (kit_is_const_name s && not(is_hidden s)) then
      svariant avoid (s^"'")
    else s in
  fun avoid v ->
    let s,ty = dest_var v in
    let s' = svariant (mapfilter (fst o dest_var) avoid) s in
    mk_var(s',ty);;

let (GEN_TAC: tactic) =
  fun (asl,w) ->
    try let x,bod = dest_forall w in
        let avoids = itlist (union o thm_frees o snd) asl (frees w) in
        let x' = kit_mk_primed_var avoids x in
        let afn = CONV_RULE(GEN_ALPHA_CONV x) in
        null_meta,[asl,vsubst[x',x] bod],
        fun i [th] -> afn (GEN x' th)
    with Failure _ -> failwith "GEN_TAC";;

let (CHOOSE_TAC: thm_tactic) =
  fun xth ->
    try let x = fst(dest_exists(concl xth)) in
        fun (asl,w) ->
          let avoids = itlist (union o thm_frees o snd) asl
                              (union (frees w) (thm_frees xth)) in
          let x' = kit_mk_primed_var avoids x in
          X_CHOOSE_TAC x' xth (asl,w)
      with Failure _ -> failwith "CHOOSE_TAC";;

let (CHOOSE_THEN: thm_tactical) =
  fun ttac th -> CHOOSE_TAC th THEN POP_ASSUM ttac;;

let STRIP_THM_THEN =
  FIRST_TCL [CONJUNCTS_THEN; DISJ_CASES_THEN; CHOOSE_THEN];;

let STRIP_ASSUME_TAC =
  let DISCARD_TAC th =
    let tm = concl th in
    fun (asl,w as g) ->
       if exists (fun a -> aconv tm (concl(snd a))) asl then ALL_TAC g
       else failwith "DISCARD_TAC: not already present" in
  (REPEAT_TCL STRIP_THM_THEN)
  (fun gth -> FIRST [CONTR_TAC gth; ACCEPT_TAC gth;
                     DISCARD_TAC gth; ASSUME_TAC gth]);;

let STRUCT_CASES_THEN ttac = REPEAT_TCL STRIP_THM_THEN ttac;;

let STRUCT_CASES_TAC = STRUCT_CASES_THEN
     (fun th -> SUBST1_TAC th ORELSE ASSUME_TAC th);;

let STRIP_GOAL_THEN ttac =  FIRST [GEN_TAC; CONJ_TAC; DISCH_THEN ttac];;

let (STRIP_TAC: tactic) =
  fun g ->
    try STRIP_GOAL_THEN STRIP_ASSUME_TAC g
    with Failure _ -> failwith "STRIP_TAC";;
