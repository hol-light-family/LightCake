(* ========================================================================= *)
(* cfHeapsBaseLib: port of HOL4 characteristic/cfHeapsBaseLib.sml (CakeML    *)
(* v3479), the tactics for heap entailments H1 ==>> H2 of CF's separation    *)
(* logic: SPLIT_TAC, hpull (conditions and existentials of the left side to  *)
(* the goal), hsimpl_cancel (common factors, and cells, references, arrays,  *)
(* byte arrays and IO parts with the same location), hpullr (conditions and *)
(* existentials of the right side), hcancel, hsimpl, and hinst (an evar      *)
(* standing alone on one side is instantiated), and xsimpl's heap part      *)
(* sep_imp_instantiate_tac (HOL4 cfTacticsLib).                              *)
(*                                                                           *)
(* HOL4's algorithms step by step (the traversal of ConseqConv's depth       *)
(* engine, the order of the entries, the first matching factor, the AC       *)
(* rearrangement of the factors, HOL4's lemmas of cfHeapsBase), so that the  *)
(* goals left are HOL4's.  Differences:                                      *)
(* - HOL4's bool_ss (in heap_clean_conv and after hsimpl's steps) is         *)
(*   cfHeapsBaseLib_bool_ss_conv: HOL Light's basic simpset (HOL4's BOOL_ss, *)
(*   the IMP and COND congruences) with HOL4's NOT_ss rewrites, UNWIND_ss    *)
(*   (HOL Light's UNWIND_CONV, FORALL_UNWIND_CONV) and EXISTS_REFL, COND_ID, *)
(*   EXCLUDED_MIDDLE.                                                        *)
(* - HOL4's local SEP_CLAUSES (set_sep's with STARPOST_def, cond_eq_def) is  *)
(*   cfHeapsBaseLib_SEP_CLAUSES (set_sep.ml binds SEP_CLAUSES).              *)
(* - rearrange_star_conv proves the permutation with HOL Light's AC and      *)
(*   set_sep's LSORTAUX_STAR_AC (HOL4: full_simp_tac with AC STAR_COMM       *)
(*   STAR_ASSOC); as in HOL4 every copy of the moved factor is dropped from  *)
(*   the rest, so identical factors that occur twice do not cancel.         *)
(* - SPLIT_TAC is set reasoning (SET_TAC) on the goal and on the SPLIT,      *)
(*   SPLIT3, DISJOINT, SUBSET, IN facts and set equations among the          *)
(*   assumptions, after unfolding SPLIT, SPLIT3 and SEP_EQ (HOL4: fs with    *)
(*   the set definitions, then                                               *)
(*   metis_tac).                                                              *)
(* - HOL4's simp in sep_imp_instantiate_tac (srw_ss + ARITH_ss with the     *)
(*   assumptions) is the kit's SIMP with the ARITH_LIN_ss marker (HOL4's     *)
(*   normalisation of linear sums too).                                      *)
(* - rew_heap and rew_heap_AC (HOL4 full_simp_tac bool_ss with the heap      *)
(*   rewrites) normalise the STAR products by HOL Light's ordered AC         *)
(*   rewriting with LSORTAUX_STAR_AC: another normal form than HOL4's.       *)
(* ========================================================================= *)

needs "characteristic/cfHeapsBase.ml";;
needs "hol4/set_sep.ml";;
needs "characteristic/cfHeapsBaseSyntax.ml";;
needs "hol4/ConseqConv.ml";;
needs "characteristic/cfTacticsBaseLib.ml";;
needs "characteristic/evarsConseqConvLib.ml";;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* SPLIT_TAC                                                                 *)
(* ------------------------------------------------------------------------- *)

let SPLIT_TAC : tactic =
  let is_set_fact tm =
    let tm = if is_neg tm then rand tm else tm in
    (try let c = fst (strip_comb tm) in
         is_const c && mem (fst (dest_const c)) ["SPLIT"; "SPLIT3"; "DISJOINT"; "SUBSET"; "IN"]
     with Failure _ -> false) ||
    (is_eq tm &&
     (match type_of (lhs tm) with
        Tyapp("fun",[_;b]) -> b = bool_ty
      | _ -> false)) in
  REPEAT (FIRST_X_ASSUM (MP_TAC o check (is_set_fact o concl))) THEN
  REWRITE_TAC[SPLIT_def; SPLIT3_def; SEP_EQ_def] THEN SET_TAC[];;

(* ------------------------------------------------------------------------- *)
(* HOL4's bool_ss for this library                                           *)
(* ------------------------------------------------------------------------- *)

let cfHeapsBaseLib_bool_ss =
  ss_of_conv `!x:A. P x` (CHANGED_CONV FORALL_UNWIND_CONV)
   (ss_of_conv `?x:A. P x` (CHANGED_CONV UNWIND_CONV)
     (basic_ss [NOT_IMP; DE_MORGAN_THM; NOT_FORALL_THM; NOT_EXISTS_THM;
                EXISTS_REFL; COND_ID; EXCLUDED_MIDDLE]));;

(* HOL4's simplifier goes under a binder with its Conv.ABS_CONV, which      *)
(* renames the binder when a context fact mentions it: variant (free_vars   *)
(* at) Bvar, names compared whatever the types; HOL Light's ABS_CONV and    *)
(* capture avoidance compare names and types, and can leave the binder the  *)
(* name of a free variable of another type (e.g. a frame goal: the right    *)
(* x after the rewriting of input by the left input = APPEND x x' became    *)
(* x'', the name of the left bool; HOL4: x''').  The result of the bool_ss  *)
(* conversion gets HOL4's names: a binder named as a free variable of its   *)
(* abstraction is renamed by cf_hol4_variant against those (outer binders   *)
(* first; HOL4's Term.dest_abs renames such a binder in the same way at the *)
(* next traversal)                                                           *)
let rec cfHeapsBaseLib_hol4_clash_conv_core (tm:term) : thm option =
  match tm with
    Abs(v,_) ->
      let n = fst (dest_var v) in
      let fvs = frees tm in
      let th1 = if exists (fun w -> fst (dest_var w) = n) fvs
                then Some (ALPHA_CONV (cf_hol4_variant fvs v) tm) else None in
      let tm1 = match th1 with Some th -> rand (concl th) | None -> tm in
      let v1,b1 = dest_abs tm1 in
      (match cfHeapsBaseLib_hol4_clash_conv_core b1, th1 with
         None,None -> None
       | None,Some th -> Some th
       | Some thb,None -> Some (ABS v1 thb)
       | Some thb,Some th -> Some (TRANS th (ABS v1 thb)))
  | Comb(f,x) ->
      (match cfHeapsBaseLib_hol4_clash_conv_core f, cfHeapsBaseLib_hol4_clash_conv_core x with
         None,None -> None
       | Some thf,None -> Some (AP_THM thf x)
       | None,Some thx -> Some (AP_TERM f thx)
       | Some thf,Some thx -> Some (MK_COMB (thf,thx)))
  | _ -> None;;

let cfHeapsBaseLib_hol4_clash_conv : conv = fun tm ->
  let vs = variables tm in
  let rec dup l =
    match l with
      [] -> false
    | v::r -> let n = fst (dest_var v) in exists (fun w -> fst (dest_var w) = n) r || dup r in
  if not (dup vs) then REFL tm else
  match cfHeapsBaseLib_hol4_clash_conv_core tm with
    Some th -> th
  | None -> REFL tm;;

let cfHeapsBaseLib_bool_ss_conv thl =
  SIMPLIFY_CONV cfHeapsBaseLib_bool_ss thl THENC cfHeapsBaseLib_hol4_clash_conv;;

(* HOL4 Conv.LIST_FORALL_SIMP_CONV: drop the vacuous outer foralls *)
let LIST_FORALL_SIMP_CONV t =
  let vs,body = strip_forall t in
  if vs = [] then failwith "LIST_FORALL_SIMP_CONV" else
  let vs_free = filter (fun v -> vfree_in v body) vs in
  if length vs_free = length vs then failwith "LIST_FORALL_SIMP_CONV" else
  let t' = list_mk_forall(vs_free,body) in
  let th1 = DISCH t (GENL vs_free (SPECL vs (ASSUME t))) in
  let th2 = DISCH t' (GENL vs (SPECL vs_free (ASSUME t'))) in
  IMP_ANTISYM_RULE th1 th2;;

(* ------------------------------------------------------------------------- *)
(* Normalization of STAR                                                     *)
(* ------------------------------------------------------------------------- *)

(* HOL4 full_simp_tac with this bool_ss: each assumption, newest first,      *)
(* simplified with the newer ones (already simplified), then the goal with  *)
(* all of them (the order of the kit's RFS, which is HOL4's fs).  On the    *)
(* kit's simplifier strategy (CAKE_SIMPLIFY_CONV, the same simpset): HOL    *)
(* Light's SIMPLIFY_CONV took minutes on an assumption with many bound      *)
(* variables named like free ones (write_spec's induction hypothesis        *)
(* in xif)                                                                  *)
let cfHeapsBaseLib_full_simp_tac (thl:thm list) : tactic =
  let conv l = CAKE_SIMPLIFY_CONV cfHeapsBaseLib_bool_ss l in
  POP_ASSUM_LIST (fun asms ->
     let simped =
       rev_itlist (fun th acc -> CONV_RULE (conv (thl @ acc)) th :: acc) asms [] in
     MAP_EVERY CAKE_ASSUME_TAC simped) THEN
  ASM (fun l -> CONV_TAC (conv (thl @ l))) [];;

(* HOL4 rew_heap_thms (AC STAR_COMM STAR_ASSOC is set_sep's LSORTAUX_STAR_AC: *)
(* the AC normal form is HOL Light's ordered rewriting, not HOL4's)           *)
let rew_heap_thms =
  [LSORTAUX_STAR_AC; SEP_CLAUSES; STARPOST_emp; SEP_IMPPOST_def; STARPOST_def; cond_eq_def];;

let rew_heap = cfHeapsBaseLib_full_simp_tac rew_heap_thms;;
let rew_heap_AC = cfHeapsBaseLib_full_simp_tac [LSORTAUX_STAR_AC];;

let cfHeapsBaseLib_SEP_CLAUSES = [SEP_CLAUSES; STARPOST_def; cond_eq_def];;

let heap_clean_conv =
  cfHeapsBaseLib_bool_ss_conv cfHeapsBaseLib_SEP_CLAUSES THENC
  DEPTH_CONV (REWR_CONV SEP_F_to_cond);;

let SEP_IMPPOST_VARIANTS =
  [SEP_IMPPOST_def; SEP_IMPPOSTv_def; SEP_IMPPOSTe_def; SEP_IMPPOSTf_def;
   SEP_IMPPOSTd_def; SEP_IMPPOSTv_inv_def; SEP_IMPPOSTe_inv_def];;

let SEP_IMP_conv (convl:conv) (convr:conv) t =
  let l,r = dest_sep_imp t in
  let rew_t = MATCH_MP (MATCH_MP SEP_IMP_rew (convl l)) (convr r) in
  UNCHANGED_CONV (REWR_CONV rew_t) t;;

(* t = the factors rest followed by tm (HOL4: proved by AC) *)
let rearrange_star_conv tm rest t =
  let rearranged = list_mk_star (rest @ [tm]) in
  if t = rearranged then REFL t else
  try AC LSORTAUX_STAR_AC (mk_eq(t,rearranged))
  with Failure _ -> failwith "rearrange_star_conv";;

(* ------------------------------------------------------------------------- *)
(* hpullable                                                                 *)
(* ------------------------------------------------------------------------- *)

let hpullable_rec tm =
  do_list (fun h -> if cf_is_cond h || is_sep_exists h then
                      failwith "hpullable: need to first call xpull" else ())
          (list_dest dest_star tm);;

let hpullable tm = let l,_ = dest_sep_imp tm in hpullable_rec l;;

(* ------------------------------------------------------------------------- *)
(* hpull                                                                     *)
(* ------------------------------------------------------------------------- *)

let cfHeapsBaseLib_beta_cc = REDEPTH_STRENGTHEN_CONSEQ_CONV (REDEPTH_CONV BETA_CONV);;

(* HOL4's Term.dest_abs (standard kernel, src/0/Term.sml) renames a binder   *)
(* whose name is the name of a free variable of its body (CLASH: variant     *)
(* (free_vars Body) Bvar, names compared whatever the types, constant names  *)
(* avoided), and HOL4's REDEPTH_CONV BETA_CONV after a pull opens the pulled *)
(* binder that way: nested pulls of SEP_EXISTS of different types give x,    *)
(* x', x'', .. in HOL4 when the earlier ones occur in the rest of the heaps, *)
(* where HOL Light's capture avoidance (variables by name and type) keeps x. *)
(* The pulled binder (named base in HOL4: x, the rule's, which HOL4's INST    *)
(* keeps; or the abstraction's after munge_bvars) is renamed by HOL4's rule  *)
(* against the free variables of the abstraction (e.g. in                    *)
(* inputUntil_2_spec_STR_lemma)                                               *)
let cfHeapsBaseLib_hol4_binder (base:string) (abs_tm:term) =
  let v,_ = dest_abs abs_tm in
  let v0 = mk_var (base, type_of v) in
  let fvs = frees abs_tm in
  if exists (fun w -> fst (dest_var w) = base) fvs then cf_hol4_variant fvs v0 else v0;;

let cfHeapsBaseLib_hol4_rename_top_conv (base:string) : conv = fun tm ->
  let ren abs_tm =
    let v' = cfHeapsBaseLib_hol4_binder base abs_tm in
    if v' = bndvar abs_tm then REFL abs_tm else ALPHA_CONV v' abs_tm in
  if is_abs tm then ren tm
  else if is_comb tm && is_abs (rand tm) then RAND_CONV ren tm
  else REFL tm;;

(* the binder name of the pull rules hpull_exists_single (!x. J x ==>> H')  *)
(* and hsimpl_exists_single (?x. H' ==>> J x after IMP_EXISTS_PRECOND_CANON), *)
(* which HOL4's first-order rewriting keeps: x                               *)
let cfHeapsBaseLib_pull_binder = "x";;

(* the beta step after a pull together with HOL4's renaming of the pulled    *)
(* binder, in one conversion (a renaming alone is alpha-equivalent, which    *)
(* the consequence conversions count as no change, as HOL4's do: in HOL4 the *)
(* new name comes with the beta step's rebuilding of the binder); at the top *)
(* of the antecedent, where the pull put the new binder                      *)
let cfHeapsBaseLib_beta_rename_cc (base:string) : conseq_conv =
  STRENGTHEN_CONSEQ_CONV
    (REDEPTH_CONV BETA_CONV THENC cfHeapsBaseLib_hol4_rename_top_conv base) Conseq_strengthen;;

let hpull_one_conseq_conv_core t =
  let l,_ = dest_sep_imp t in
  let ls = list_dest dest_star l in
  let rearrange_conv tm =
    let rest = filter (fun x -> not (aconv tm x)) ls in
    SEP_IMP_conv (rearrange_star_conv tm rest) REFL in
  let pull tm =
    if cf_is_cond tm then
      Some (THEN_CONSEQ_CONV (rearrange_conv tm)
              (CONSEQ_TOP_REWRITE_CONV ([],[hpull_prop; hpull_prop_single],[])
                 Conseq_strengthen))
    else if is_sep_exists tm then
      Some (EVERY_CONSEQ_CONV
              [rearrange_conv tm;
               CONSEQ_TOP_REWRITE_CONV ([],[hpull_exists_single],[]) Conseq_strengthen;
               cfHeapsBaseLib_beta_rename_cc cfHeapsBaseLib_pull_binder])
    else None in
  match find_map pull ls with
    Some cc -> cc t
  | None -> raise Conseq_unchanged;;

let hpull_setup_conv = SEP_IMP_conv (TRY_CONV heap_clean_conv) REFL;;

let hpull_one_conseq_conv =
  THEN_DCC (STRENGTHEN_CONSEQ_CONV hpull_setup_conv)
           (STRENGTHEN_CONSEQ_CONV hpull_one_conseq_conv_core);;

let hpull_conseq_conv =
  THEN_DCC (STRENGTHEN_CONSEQ_CONV hpull_setup_conv)
           (REDEPTH_CONSEQ_CONV (STRENGTHEN_CONSEQ_CONV hpull_one_conseq_conv_core));;

let hpull_one = CONSEQ_CONV_TAC hpull_one_conseq_conv;;
let hpull = CONSEQ_CONV_TAC hpull_conseq_conv;;

(* ------------------------------------------------------------------------- *)
(* hsimpl_cancel                                                             *)
(* ------------------------------------------------------------------------- *)

let cfHeapsBaseLib_frame_thms = [SEP_IMP_FRAME; SEP_IMP_frame_single_l; SEP_IMP_frame_single_r];;

let cfHeapsBaseLib_frame_cell_thms =
  [SEP_IMP_cell_frame; SEP_IMP_cell_frame_single_l; SEP_IMP_cell_frame_single_r;
   SEP_IMP_cell_frame_single;
   SEP_IMP_REF_frame; SEP_IMP_REF_frame_single_l; SEP_IMP_REF_frame_single_r;
   SEP_IMP_REF_frame_single;
   SEP_IMP_ARRAY_frame; SEP_IMP_ARRAY_frame_single_l; SEP_IMP_ARRAY_frame_single_r;
   SEP_IMP_ARRAY_frame_single;
   SEP_IMP_W8ARRAY_frame; SEP_IMP_W8ARRAY_frame_single_l;
   SEP_IMP_W8ARRAY_frame_single_r; SEP_IMP_W8ARRAY_frame_single;
   SEP_IMP_IO_frame; SEP_IMP_IO_frame_single_l; SEP_IMP_IO_frame_single_r;
   SEP_IMP_IO_frame_single];;

let cfHeapsBaseLib_frame_cc =
  CONSEQ_TOP_REWRITE_CONV ([],cfHeapsBaseLib_frame_thms,[]) Conseq_strengthen;;
let cfHeapsBaseLib_frame_cell_cc =
  CONSEQ_TOP_REWRITE_CONV ([],cfHeapsBaseLib_frame_cell_thms,[]) Conseq_strengthen;;

let hsimpl_cancel_one_conseq_conv_core t =
  let l,r = dest_sep_imp t in
  let ls = list_dest dest_star l and rs = list_dest dest_star r in
  let is = filter (fun x -> exists (aconv x) rs) ls in
  let rearrange_conv tm1 tm2 =
    let ls' = filter (fun x -> not (aconv tm1 x)) ls
    and rs' = filter (fun x -> not (aconv tm2 x)) rs in
    SEP_IMP_conv (rearrange_star_conv tm1 ls') (rearrange_star_conv tm2 rs') in
  let cell_loc tm =
    try Some (fst (dest_cell tm)) with Failure _ ->
    try Some (fst (dest_REF tm)) with Failure _ ->
    try Some (fst (dest_ARRAY tm)) with Failure _ ->
    try Some (fst (dest_W8ARRAY tm)) with Failure _ ->
    try let _,_,ns = dest_IO tm in Some ns with Failure _ -> None in
  let same_cell_kind tm1 tm2 =
    (is_cell tm1 && is_cell tm2) || (is_REF tm1 && is_REF tm2) ||
    (is_ARRAY tm1 && is_ARRAY tm2) || (is_W8ARRAY tm1 && is_W8ARRAY tm2) ||
    (is_IO tm1 && is_IO tm2) in
  let find_matching_cells () =
    find_map (fun tm1 ->
        match cell_loc tm1 with
          None -> None
        | Some loc ->
            find_map (fun tm2 ->
                match cell_loc tm2 with
                  Some loc' when aconv loc loc' && same_cell_kind tm1 tm2 -> Some (tm1,tm2)
                | _ -> None) rs) ls in
  match is with
    tm::_ -> THEN_CONSEQ_CONV (rearrange_conv tm tm) cfHeapsBaseLib_frame_cc t
  | [] ->
      match find_matching_cells () with
        Some (tm1,tm2) ->
          THEN_CONSEQ_CONV (rearrange_conv tm1 tm2) cfHeapsBaseLib_frame_cell_cc t
      | None -> raise Conseq_unchanged;;

let hsimpl_cancel_one_conseq_conv = STRENGTHEN_CONSEQ_CONV hsimpl_cancel_one_conseq_conv_core;;
let hsimpl_cancel_conseq_conv = REDEPTH_CONSEQ_CONV hsimpl_cancel_one_conseq_conv;;
let hsimpl_cancel_one = CONSEQ_CONV_TAC hsimpl_cancel_one_conseq_conv;;
let hsimpl_cancel = CONSEQ_CONV_TAC hsimpl_cancel_conseq_conv;;

(* ------------------------------------------------------------------------- *)
(* hpullr                                                                    *)
(* ------------------------------------------------------------------------- *)

let hpullr_conseq_conv_core t =
  let _,r = dest_sep_imp t in
  let rs = list_dest dest_star r in
  let rearrange_conv tm =
    let rest = filter (fun x -> not (aconv tm x)) rs in
    SEP_IMP_conv REFL (rearrange_star_conv tm rest) in
  let simpl tm =
    if cf_is_cond tm then
      Some (EVERY_CONSEQ_CONV
              [rearrange_conv tm;
               CONSEQ_TOP_REWRITE_CONV ([],[hsimpl_prop; hsimpl_prop_single],[])
                 Conseq_strengthen])
    else if is_sep_exists tm then
      Some (EVERY_CONSEQ_CONV
              [rearrange_conv tm;
               CONSEQ_TOP_REWRITE_CONV ([],[hsimpl_exists_single],[]) Conseq_strengthen;
               cfHeapsBaseLib_beta_rename_cc cfHeapsBaseLib_pull_binder])
    else None in
  match find_map simpl rs with
    Some cc -> cc t
  | None -> raise Conseq_unchanged;;

let hpullr_setup_conv = SEP_IMP_conv REFL (TRY_CONV heap_clean_conv);;

let hpullr_one_conseq_conv =
  THEN_DCC (STRENGTHEN_CONSEQ_CONV hpullr_setup_conv)
           (STRENGTHEN_CONSEQ_CONV hpullr_conseq_conv_core);;

let hpullr_conseq_conv =
  THEN_DCC (STRENGTHEN_CONSEQ_CONV hpullr_setup_conv)
           (REDEPTH_CONSEQ_CONV (STRENGTHEN_CONSEQ_CONV hpullr_conseq_conv_core));;

let hpullr_one = CONSEQ_CONV_TAC hpullr_one_conseq_conv;;
let hpullr = CONSEQ_CONV_TAC hpullr_conseq_conv;;

(* ------------------------------------------------------------------------- *)
(* hcancel (hsimpl_cancel + hpullr) and hsimpl                               *)
(* ------------------------------------------------------------------------- *)

let hcancel_setup_conv =
  SEP_IMP_conv (TRY_CONV heap_clean_conv) (TRY_CONV heap_clean_conv);;

let cfHeapsBaseLib_unfold_entries =
  map (fun th -> (true,STRENGTHEN_CONSEQ_CONV (REWR_CONV th)))
    [SEP_IMPPOST_unfold; SEP_IMPPOSTv_def; SEP_IMPPOSTe_def; SEP_IMPPOSTf_def;
     SEP_IMPPOSTd_def; SEP_IMPPOSTv_inv_def; SEP_IMPPOSTe_inv_def];;

let cfHeapsBaseLib_post_entries =
  [(false,STRENGTHEN_CONSEQ_CONV (TRY_CONV LIST_FORALL_SIMP_CONV));
   (false,STRENGTHEN_CONSEQ_CONV (cfHeapsBaseLib_bool_ss_conv [hsimpl_gc; SEP_IMP_REFL]))];;

let hcancel_conseq_conv =
  EXT_DEPTH_CONSEQ_CONV true true
    (cfHeapsBaseLib_unfold_entries @
     [(true,STRENGTHEN_CONSEQ_CONV hcancel_setup_conv);
      (true,hsimpl_cancel_conseq_conv);
      (true,hpullr_conseq_conv)] @
     cfHeapsBaseLib_post_entries);;

let hcancel = CONSEQ_CONV_TAC hcancel_conseq_conv;;

let hsimpl_conseq_conv =
  EXT_DEPTH_CONSEQ_CONV true true
    (cfHeapsBaseLib_unfold_entries @
     [(true,STRENGTHEN_CONSEQ_CONV hcancel_setup_conv);
      (true,hpull_conseq_conv);
      (true,hsimpl_cancel_conseq_conv);
      (true,hpullr_conseq_conv)] @
     cfHeapsBaseLib_post_entries);;

let hsimpl = CONSEQ_CONV_TAC hsimpl_conseq_conv;;

(* ------------------------------------------------------------------------- *)
(* hinst: instantiate an existential standing alone on one side of a        *)
(* conjunct H1 ==>> H2 (HOL4 sep_imp_instantiate), repeatedly, then          *)
(* bool_ss with hsimpl_gc and SEP_IMP_REFL                                   *)
(* ------------------------------------------------------------------------- *)

let sep_imp_instantiate ((term,evars):term * term list) =
  let find_inst t =
    let h1,h2 = dest_sep_imp t in
    if mem h1 evars && not (mem h2 evars) then
      {instantiation = [h2,h1]; new_evars = []}
    else if mem h2 evars && not (mem h1 evars) then
      {instantiation = [h1,h2]; new_evars = []}
    else failwith "sep_imp_instantiate" in
  tryfind find_inst (conjuncts term);;

let hinst_ecc =
  then_ecc (repeat_ecc (instantiate_ecc sep_imp_instantiate))
           (lift_conseq_conv_ecc (cfHeapsBaseLib_bool_ss_conv [hsimpl_gc; SEP_IMP_REFL]));;

let hinst = CONSEQ_CONV_TAC (STRENGTHEN_CONSEQ_CONV (ecc_conseq_conv hinst_ecc));;

(* xsimpl's heap part (HOL4 cfTacticsLib): TRY hinst \\ simp [SEP_IMP_REFL,  *)
(* hsimpl_gc]; xsimpl itself is                                              *)
(*   simp [PULL_EXISTS, BOOL_T, BOOL_F] \\                                   *)
(*   CHANGED_TAC (rpt (hsimpl \\ sep_imp_instantiate_tac))                   *)
(*   ORELSE sep_imp_instantiate_tac                                          *)
(* (cfTacticsLib, with BOOL_T and BOOL_F of cfTactics)                       *)
let sep_imp_instantiate_tac : tactic =
  TRY hinst THEN SIMP[ARITH_LIN_ss; SEP_IMP_REFL; hsimpl_gc];;
