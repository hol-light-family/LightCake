(* ========================================================================= *)
(* CakeML kit: the project simpset and HOL4-style simplification tactics.   *)
(*                                                                           *)
(*   SIMP thl   HOL4 simp[thl]: simplify the goal with the project simpset,  *)
(*              the assumptions and thl.                                    *)
(*   FS thl     HOL4 fs[thl]: simplify each assumption (oldest first, with   *)
(*              the older ones), strip them back in, then simplify the goal. *)
(*   GVS thl    HOL4 gvs[thl]: like FS, but each assumption is simplified    *)
(*              with all the others, equations var = t are eliminated, and   *)
(*              this is repeated until nothing changes.                     *)
(*   RW thl     HOL4 rw[thl]: strip the goal, split its conditionals,        *)
(*              eliminate var equations, simplify.                           *)
(*   VAR_EQ_TAC HOL4 rveq: substitute away one assumption var = t / t = var. *)
(*   RFS thl    FS in the other order: newest first, with the newer ones    *)
(*              (this is the order of HOL4's fs; FS has the order of rfs).  *)
(*   GS thl     HOL4 gs[thl]: GVS without the elimination of variables.     *)
(*   DECIDE_TAC HOL4 decide_tac: ARITH_TAC with the arithmetic assumptions. *)
(*   COOPER_TAC HOL4 intLib.COOPER_TAC (quantifier-free goals).             *)
(*   ARITH_ss   a marker for the lists above: arithmetic (HOL4 ARITH_ss);   *)
(*              more markers: ARITH_LIN_ss, NOT_ss, ONCE th, CONGR th,       *)
(*              SIMPL t, SIMPR t, LIST_EQ_ss, ELIM_UNCURRY,                  *)
(*              RECORD_SELFID_ss (below).                                    *)
(*   bool_ss, std_ss, arith_ss, list_ss (), srw_ss (), SQI_ss: HOL4's named *)
(*              simpsets, for CAKE_SIMPLIFY_CONV ss thl and SIMP_TAC_SS,     *)
(*              ASM_SIMP_TAC_SS, FULL_SIMP_TAC_SS, REV_FULL_SIMP_TAC_SS.     *)
(* Their simplifier strategy is HOL Light's TOP_DEPTH_SQCONV without the    *)
(* second pass over a combination after a complete congruence step (below);*)
(* HOL Light's own SIMP_CONV, SIMP_TAC, ASM_SIMP_TAC, ... are unchanged.    *)
(* The project simpset (HOL4's srw_ss) holds the case equations,             *)
(* distinctness and injectivity of every registered datatype, the record     *)
(* theorems, and whatever cake_add_simps registers.                         *)
(* The behaviour follows HOL4's simplifier (HOL4 mode, marked so below);    *)
(* cake_with_legacy_kit f runs f with the kit of release 015 (the legacy    *)
(* switch, next section).                                                    *)
(* ========================================================================= *)

(* KITNEW lines (kit_new_log := true): the places where an extended        *)
(* tactic behaves differently from its earlier form (for the full-load     *)
(* checks)                                                                 *)

let kit_new_log = ref false;;
let kit_note (s:string) = if !kit_new_log then Format.print_string ("KITNEW "^s^"\n");;

(* KITDIFF lines (kit_check := true, for the full-load checks of changes): *)
(* where a changed tactic would give a different                           *)
(* result, the old and the new result are both computed, a KITDIFF line is *)
(* printed when they differ, and the old one is used, so that a full load   *)
(* in check mode tells which proofs a change would affect                   *)

let kit_check = ref false;;
let kit_diff (s:string) = Format.print_string ("KITDIFF "^s^"\n");;

(* in check mode: run old () and new_ (), report a difference (by eq) and *)
(* return the old result (or raise its exception)                          *)
type 'a kit_result = Kit_ok of 'a | Kit_exn of exn;;

let kit_check_results (name:string) (eq:'a -> 'a -> bool) (r_old:'a kit_result)
                      (r_new:'a kit_result) : 'a =
  (match r_old,r_new with
     Kit_ok a,Kit_ok b -> if not (eq a b) then kit_diff (name ^ ": different results")
   | Kit_ok _,Kit_exn _ -> kit_diff (name ^ ": the new one fails")
   | Kit_exn _,Kit_ok _ -> kit_diff (name ^ ": the old one fails")
   | Kit_exn _,Kit_exn _ -> ());
  match r_old with Kit_ok a -> a | Kit_exn e -> raise e;;

let kit_check_both (name:string) (eq:'a -> 'a -> bool) (old:unit -> 'a) (new_:unit -> 'a) : 'a =
  let r_old = (try Kit_ok (old ()) with e -> Kit_exn e) in
  let r_new = (try Kit_ok (new_ ()) with e -> Kit_exn e) in
  kit_check_results name eq r_old r_new;;

(* ------------------------------------------------------------------------- *)
(* The legacy switch.  The kit's simplification follows HOL4's simplifier in *)
(* the points listed in doc/CONVENTIONS.md, Proofs (the order of the         *)
(* rewrites, ONCE, HOL4's rewrite maker, the default simpset, the strips,   *)
(* the orientation of variable equations, clean assumptions, protected      *)
(* abbreviations); kit_hol4_mode () is true then.  Inside                   *)
(* cake_with_legacy_kit f the whole kit (also its tactics) behaves as in    *)
(* release 015: the simplifier of release 015, kept for the translator's    *)
(* internal simplifications and for the few top-level rules whose stored    *)
(* statements depend on the simplifier (do_app_cases and the like).  The    *)
(* switch is read when a tactic or conversion runs, never when it is made.  *)
(* ------------------------------------------------------------------------- *)

let kit_legacy_mode = ref false;;

let kit_hol4_mode () = not !kit_legacy_mode;;

let cake_with_legacy_kit (f:unit -> 'a) : 'a =
  let old = !kit_legacy_mode in
  kit_legacy_mode := true;
  try let r = f () in kit_legacy_mode := old; r
  with e -> (kit_legacy_mode := old; raise e);;

(* A diagnostic: one HOL4 behaviour switched off, to find the change that a *)
(* proof depends on: cake_with_hol4_off ["N04"] f runs f with all but the   *)
(* listed ones.  The names (doc/CONVENTIONS.md, Proofs) of the items       *)
(* of the simplifier are:  S01b (order of rewrites), S02b, S03 (ONCE), S04, *)
(* S05b (flipped iffs), S06 (rules as (l = r) <=> T), S07 (unwinding),     *)
(* S09a, S09c, S09d, S09e, S09g (the default simpset's additions), S10a    *)
(* (literal injectivity), CL1b (CHR numerals), A01 (ARITH_ss), A05b (the  *)
(* arithmetic rewrites), X01 (strips), N04 (variable equations in GVS, GS  *)
(* and RW), N04r (in HOL4_RVEQ_TAC and HOL4_VAR_EQ_TAC), H01c              *)
(* (clean assumptions), R05b (protected abbreviations); since update 018:  *)
(* BINDR (binders renamed), SIMPR5 (strict congruences first), ABBC        *)
(* (strict Abbrev congruence), NOTT (~T in RW), EM (excluded middle),      *)
(* ASMCTX (assumption contexts), A04 (all arithmetic facts), MULC          *)
(* (products), SIZE (size definitions), PSET (pred_set rewrites) and       *)
(* ABBREV (HOL4's ABBREV_ss fragment, see diminish_srw_ss).  The items of  *)
(* the kit's tactics and definitions since update 018 (kit/tactics.ml,    *)
(* kit/define.ml): QBY1, IND1, IND2, FREEUP, CTIDY, IRFULL, STRIND and     *)
(* A14; of the CF tools (characteristic/): CFEL, CFLTN and CFUNION.        *)

let kit_hol4_off = ref ([] : string list);;

let kit_hol4 (id:string) : bool =
  not !kit_legacy_mode && (!kit_hol4_off = [] || not (mem id !kit_hol4_off));;

let cake_with_hol4_off (ids:string list) (f:unit -> 'a) : 'a =
  let old = !kit_hol4_off in
  kit_hol4_off := sort (<) (setify (ids @ old));
  try let r = f () in kit_hol4_off := old; r
  with e -> (kit_hol4_off := old; raise e);;

(* Constants that are defined after the kit (hol4/string4.ml's CHR,         *)
(* hol4/basic.ml's Abbrev): whether one exists yet (once it does, the      *)
(* answer is kept), and its definition |- !x. c x = t, taken from the      *)
(* kernel's list of definitions when first needed.                         *)

let kit_const_exists =
  let known = ref ([]:string list) in
  fun (c:string) ->
    mem c !known ||
    (cake_ptab_sync ();
     if Hashtbl.mem cake_ptab_consts c then (known := c :: !known; true) else false);;

let kit_lazy_def (c:string) : unit -> thm =
  let memo = ref None in
  fun () ->
    match !memo with
      Some th -> th
    | None ->
        let d = try find (fun th -> try fst(dest_const(lhs(concl th))) = c
                                    with Failure _ -> false) (definitions())
                with Failure _ -> failwith ("kit_lazy_def: no definition of " ^ c) in
        let v,_ = dest_abs (rhs (concl d)) in
        let th = GEN v (CONV_RULE (RAND_CONV BETA_CONV) (AP_THM d v)) in
        memo := Some th; th;;

(* HOL4's Abbrev (markerTheory, hol4/basic.ml marker_Abbrev_def): the       *)
(* abbreviation tactics assume Abbrev (v = t) (see the simplifier below)    *)

let kit_abbrev_def : unit -> thm = kit_lazy_def "Abbrev";;

let kit_is_abbrev (tm:term) : bool =
  match tm with
    Comb(Const("Abbrev",_),_) -> true
  | _ -> false;;

(* |- v = t  to  |- Abbrev (v = t), and |- Abbrev p  to  |- p *)
let kit_mk_abbrev (th:thm) : thm =
  EQ_MP (SYM (SPEC (concl th) (kit_abbrev_def ()))) th;;

let kit_dest_abbrev (th:thm) : thm =
  let c = concl th in
  if not (kit_is_abbrev c) then failwith "kit_dest_abbrev: not an Abbrev" else
  EQ_MP (SPEC (rand c) (kit_abbrev_def ())) th;;

(* The rewrite maker of the kit's simpsets: HOL Light's mk_rewrites, except *)
(* that no rewrite has a bare variable as its left side (one not free in    *)
(* the hypotheses, so a pattern that matches every term of its type), as in *)
(* HOL4's IMP_EQ_CANON (simp/src/Cond_rewr.sml): a conclusion b or ~b with *)
(* b such a variable (from an induction hypothesis !b. .. ==> b /\ ..) is  *)
(* not used, and an equation x = t with x such a variable (from INJ's       *)
(* !x y. .. /\ f x = f y ==> x = y) is used as (x = t) <=> T.  HOL Light's  *)
(* mk_rewrites makes b <=> T, b <=> F and x = t of them, which the          *)
(* simplifier tries at every subterm of the type, proving the condition    *)
(* each time (FS ran for minutes on such assumptions).  The rewrite maker  *)
(* of release 015 (the legacy mode's; HOL4 mode: kit_hol4_mk_rewrites).    *)

let kit_mk_rewrites =
  let mk = mk_rewrites true in
  let tf = [`T`; `F`] in
  let bad th =
    let c = concl th in
    let eqn = if is_imp c then rand c else c in
    is_eq eqn && is_var (lhs eqn) && not (mem (lhs eqn) (freesl (hyp th))) in
  let fix th =
    let c = concl th in
    let eqn = if is_imp c then rand c else c in
    if type_of (lhs eqn) = bool_ty && mem (rhs eqn) tf then []
    else if is_imp c then [DISCH (lhand c) (EQT_INTRO (UNDISCH th))]
    else [EQT_INTRO th] in
  fun th sofar ->
    let ths = mk th [] in
    if not (exists bad ths) then ths @ sofar
    else (kit_note "rewrite with a variable left side";
          flat (map (fun t -> if bad t then fix t else [t]) ths) @ sofar);;

(* HOL4's default simpsets have no SATISFY_ss: drop the satisfy_prover of HOL Light's basic_ss *)
let cake_basic_ss thl =
  let Simpset(n,p,_,_) = basic_ss thl in Simpset(n,p,[],kit_mk_rewrites);;

(* ------------------------------------------------------------------------- *)
(* Character literals (HOL4 mode).  HOL4 writes every character as CHR n;    *)
(* HOL Light's parser, and so the programs of the port, write the literals   *)
(* ASCII b7 .. b0.  The default simpset puts CHR numerals into that form     *)
(* (CAKE_CHR_CONV: CHR n, n a numeral, to its literal; also in every theorem *)
(* made into rewrites, see below) and decides equations of literals          *)
(* (injectivity "char"), so that [simp] lemmas stated with CHR 10 apply to   *)
(* the goals of program code, and character and string literals compare.    *)
(* (translator/ml_parseLib.ml's MLP_CHR_CONV is the same conversion.)       *)
(* ------------------------------------------------------------------------- *)

let kit_chr_def : unit -> thm = kit_lazy_def "CHR";;

let CAKE_CHR_CONV : conv =
  let memo = Hashtbl.create 256 in
  fun tm ->
    match tm with
      Comb(Const("CHR",_),n) when is_numeral n ->
        let k = string_of_num (dest_numeral n) in
        (try Hashtbl.find memo k with Not_found ->
           let th = (REWR_CONV (kit_chr_def ()) THENC NUM_REDUCE_CONV) tm in
           Hashtbl.replace memo k th; th)
    | _ -> failwith "CAKE_CHR_CONV";;

let kit_has_chr_numeral (tm:term) : bool =
  can (find_term (fun t -> match t with
                             Comb(Const("CHR",_),n) -> is_numeral n
                           | _ -> false)) tm;;

(* the CHR numerals of a theorem's conclusion as literals *)
let kit_chr_norm (th:thm) : thm =
  if kit_const_exists "CHR" && kit_has_chr_numeral (concl th)
  then CONV_RULE (ONCE_DEPTH_CONV CAKE_CHR_CONV) th else th;;

(* ------------------------------------------------------------------------- *)
(* The rewrite maker of HOL4 mode: HOL4's IMP_EQ_CANON (simp/src/            *)
(* Cond_rewr.sml) on HOL Light's way of splitting a theorem (mk_rewrites:    *)
(* quantifiers stripped, conjunctions split, the antecedents collected into *)
(* one condition whose own variables are existentially quantified).  The    *)
(* leaves:                                                                   *)
(*  - l = r with l occurring in r (a looping rewrite): (l = r) <=> T and     *)
(*    (r = l) <=> T (HOL Light enters its EQT form under the key l, where it *)
(*    never applies, so an assumption l = r did not prove a goal l = r);    *)
(*  - l = r with a variable of r that is neither in l nor free in the        *)
(*    hypotheses of the theorem, or with l a boolean variable: (l = r) <=> T *)
(*    (HOL4's rewrites with existential variables);                         *)
(*  - l = r with l a variable of another type, not free in the hypotheses:  *)
(*    (l = r) <=> T, as before in the kit (HOL4 keeps l = r, a rewrite of    *)
(*    every term of the type; values of type :1 are rewritten to one by a   *)
(*    conversion instead, below);                                            *)
(*  - otherwise l = r.  An iff (a = b) <=> p, also one of the forms <=> T    *)
(*    above, is used flipped too, (b = a) <=> p, unless p is an equation     *)
(*    other than one between a variable and a constant (HOL4's flip_eqp);    *)
(*  - ~(a = b) gives (a = b) <=> F and (b = a) <=> F (as HOL Light), ~t      *)
(*    gives t <=> F, a boolean variable b or ~b (not free in the             *)
(*    hypotheses) and T give nothing, any other t gives t <=> T;             *)
(*  - Abbrev (v = t) (HOL4's protected abbreviation) gives the folding       *)
(*    rewrite t = v, and b = v x for t = \x. b (Cond_rewr.sml's Abbrev case);*)
(*    an Abbrev of anything else gives nothing.                              *)
(* For ONCE th (a bounded rewrite in HOL4) the loop and left-side checks are *)
(* not made.  The CHR numerals of the theorem are put into literal form     *)
(* first.                                                                    *)
(* ------------------------------------------------------------------------- *)

let kit_hol4_mk_rewrites =
  let IMP_CONJ_CONV = REWR_CONV(ITAUT `p ==> q ==> r <=> p /\ q ==> r`)
  and IMP_EXISTS_RULE =
    let cnv = REWR_CONV(ITAUT `(!x:A. P x ==> Q) <=> (?x:A. P x) ==> Q`) in
    fun v th -> CONV_RULE cnv (GEN v th) in
  (* HOL Light's collect_condition (simp.ml, mk_rewrites) *)
  let collect_condition oldhyps th =
    let conds = subtract (hyp th) oldhyps in
    if conds = [] then th else
    let jth = itlist DISCH conds th in
    let kth = CONV_RULE (REPEATC IMP_CONJ_CONV) jth in
    let cond,eqn = dest_imp(concl kth) in
    let fvs = subtract (subtract (frees cond) (frees eqn)) (freesl oldhyps) in
    itlist IMP_EXISTS_RULE fvs kth in
  let tt = `T` and ff = `F` in
  (* HOL4's 0 is a constant; its other numerals are not (nor are HOL Light's) *)
  let zero_tm = `0` in
  let is_cnst t = is_const t || t = zero_tm in
  let simple_rhs t =
    not (is_eq t) ||
    (let l,r = dest_eq t in (is_var l && is_cnst r) || (is_cnst l && is_var r)) in
  let flip_rule = CONV_RULE (LAND_CONV (REWR_CONV EQ_SYM_EQ)) in
  let rec funeq_conv t =
    if is_abs (rhs t) then
      (REWR_CONV FUN_EQ_THM THENC BINDER_CONV (RAND_CONV BETA_CONV THENC funeq_conv)) t
    else REWR_CONV EQ_SYM_EQ t in
  fun (bounded:bool) th sofar ->
    (* the items (all on in HOL4 mode; cake_with_hol4_off for diagnosis):   *)
    (* with S05b, S06, R05b and CL1b off this is release 015's maker        *)
    let s05 = kit_hol4 "S05b" and s06 = kit_hol4 "S06" and r05 = kit_hol4 "R05b" in
    let rec eq_leaf oldhyps hfv th sofar =
      let collect = collect_condition oldhyps in
      let l,r = dest_eq (concl th) in
      if s06 && not bounded && (if is_var l then vfree_in l r else free_in l r) then
        collect (EQT_INTRO (SYM th)) :: collect (EQT_INTRO th) :: sofar
      else if s06 && (l = tt || l = ff) then collect (SYM th) :: sofar
      else
        let bare = is_var l && not (mem l hfv) in
        if bare && type_of l = bool_ty && (r = tt || r = ff) then sofar else
        let extra = s06 && exists (fun v -> not (mem v hfv) && not (vfree_in v l)) (frees r) in
        let keep = not extra && (not bare || (bounded && s06)) in
        let base = if keep then th else EQT_INTRO th in
        let bl,br = dest_eq (concl base) in
        (* the net takes the rewrites of a list from its end (ss_of_thms,   *)
        (* AUGMENT_SIMPSET), the first entered first at a key: the flipped  *)
        (* rewrite goes before the base one, which is tried first (HOL4)    *)
        if s05 && is_eq bl && simple_rhs br && not (aconv (lhand bl) (rand bl))
        then collect (flip_rule base) :: collect base :: sofar
        else collect base :: sofar in
    let rec split oldhyps hfv th sofar =
      let tm = concl th in
      if is_forall tm then split oldhyps hfv (SPEC_ALL th) sofar
      else if is_conj tm then
        split oldhyps hfv (CONJUNCT1 th) (split oldhyps hfv (CONJUNCT2 th) sofar)
      else if is_imp tm then split oldhyps hfv (UNDISCH th) sofar
      else if is_eq tm then eq_leaf oldhyps hfv th sofar
      else if is_neg tm then
        let t = rand tm in
        if is_var t && not (mem t hfv) then sofar else
        let collect = collect_condition oldhyps in
        (* HOL Light's order of the two (HOL4 has the other one) *)
        if is_eq t then collect (EQF_INTRO (GSYM th)) :: collect (EQF_INTRO th) :: sofar
        else collect (EQF_INTRO th) :: sofar
      else if (s06 && tm = tt) || (is_var tm && not (mem tm hfv)) then sofar
      else if r05 && kit_is_abbrev tm then
        if not (is_eq (rand tm)) then sofar else
        let bth = kit_dest_abbrev th in
        let sofar' = if is_abs (rhs (concl bth))
                     then eq_leaf oldhyps hfv (SPEC_ALL (CONV_RULE funeq_conv bth)) sofar
                     else sofar in
        eq_leaf oldhyps hfv (SYM bth) sofar'
      else collect_condition oldhyps (EQT_INTRO th) :: sofar in
    let th = if kit_hol4 "CL1b" then kit_chr_norm th else th in
    split (hyp th) (freesl (hyp th)) th sofar;;

(* HOL4 mode: the rewrites of th at priority prio in a net (HOL Light's     *)
(* net_of_thm gives 1 to equations and 3 to conditional rewrites, which    *)
(* ss_of_thms and AUGMENT_SIMPSET use; HOL4's order of the rewrites at one  *)
(* key is: the context, then the theorems given to the tactic, then the     *)
(* simpset's own, each in its own order; see kit_simplify_conv)             *)
let kit_net_of_thm_prio (prio:int) rep th =
  let tm = concl th in
  let lconsts = freesl (hyp th) in
  let matchable = can o term_match lconsts in
  match tm with
    Comb(Comb(Const("=",_),(Abs(x,Comb(Var(s,ty) as v,x')) as l)),v')
         when x' = x && v' = v && not(x = v) ->
        let conv tm =
          match tm with
            Abs(y,Comb(t,y')) when y = y' && not(free_in y t) ->
              INSTANTIATE(term_match [] v t) th
          | _ -> failwith "REWR_CONV (ETA_AX special case)" in
        enter lconsts (l,(prio,conv))
  | Comb(Comb(Const("=",_),l),r) ->
      if rep && free_in l r then
        let th' = EQT_INTRO th in
        enter lconsts (l,(prio,REWR_CONV th'))
      else if rep && matchable l r && matchable r l then
        enter lconsts (l,(prio,ORDERED_REWR_CONV term_order th))
      else enter lconsts (l,(prio,REWR_CONV th))
  | Comb(Comb(_,t),Comb(Comb(Const("=",_),l),r)) ->
        if rep && free_in l r then
          let th' = DISCH t (EQT_INTRO(UNDISCH th)) in
          enter lconsts (l,(prio,IMP_REWR_CONV th'))
        else if rep && matchable l r && matchable r l then
          enter lconsts (l,(prio,ORDERED_IMP_REWR_CONV term_order th))
        else enter lconsts(l,(prio,IMP_REWR_CONV th))
  | _ -> failwith "kit_net_of_thm_prio";;

(* the theorems thl added to a simpset at priority prio, the rewrites of an *)
(* earlier theorem before those of a later one at each key; the provers are *)
(* given the theorems as by itlist AUGMENT_SIMPSET (unchanged)              *)
let kit_augment_prio (prio:int) (thl:thm list) (Simpset(net,prover,provers,rewmaker)) =
  let net' = rev_itlist (fun th net -> itlist (kit_net_of_thm_prio prio true) (rewmaker th []) net)
                        thl net in
  let provers' = itlist (fun th prs -> map (C augment [th]) prs) thl provers in
  Simpset(net',prover,provers',rewmaker);;

let combin_K_DEF = new_definition `combin_K = \(x:A) (y:B). x`;;

let K_THM = prove
 (`!(x:A) (y:B). combin_K x y = x`,
  REWRITE_TAC[combin_K_DEF]);;

(* ------------------------------------------------------------------------- *)
(* Rewrite nets made once per theorem list.  A tactic that rewrites each      *)
(* assumption or each goal of a case split with the same long list of         *)
(* theorems (record accessor theorems, case equations, definitions) would     *)
(* canonicalize the list and build its net again at every call.  HOL Light's   *)
(* rewriting functions are redefined here with a small memo: the net of a     *)
(* list is reused for the same flag, base net and theorems (physical          *)
(* equality), so the nets and hence the results are the same; only nets that  *)
(* took some time to build are kept (the last cake_memo_keep of them).        *)
(* ------------------------------------------------------------------------- *)

let cake_memo_keep = 16 and cake_memo_min_time = 0.002;;

let cake_same_thms l1 l2 =
  let rec go a b =
    match a,b with
      [],[] -> true
    | x::a',y::b' -> x == y && go a' b'
    | _ -> false in
  go l1 l2;;

(* look up a memo (most recent first; a hit moves to the front), or make the *)
(* value and keep it if that took at least cake_memo_min_time               *)
let cake_memo (memo:('a * 'b) list ref) (key:'a -> bool) (k:'a) (make:unit -> 'b) =
  let rec split acc l =
    match l with
      [] -> None
    | (k',v as e)::t -> if key k' then Some(v, e :: List.rev_append acc t)
                        else split (e::acc) t in
  match split [] !memo with
    Some(v,l) -> memo := l; v
  | None ->
      let t0 = Sys.time() in
      let v = make() in
      (if Sys.time() -. t0 >= cake_memo_min_time then
         memo := (k,v) :: (if length !memo >= cake_memo_keep then butlast !memo
                           else !memo));
      v;;

let cake_rw_net_memo = ref ([] : ((bool * gconv net * thm list) * gconv net) list);;

let kit_rw_net rep (builtin_net:gconv net) thl : gconv net =
  cake_memo cake_rw_net_memo
    (fun (r,b,l) -> r = rep && b == builtin_net && cake_same_thms l thl)
    (rep,builtin_net,thl)
    (fun () -> let thl_canon = itlist (mk_rewrites false) thl [] in
               itlist (net_of_thm rep) thl_canon builtin_net);;

(* Replaces HOL Light's GENERAL_REWRITE_CONV: the same, with the net memo    *)
let GENERAL_REWRITE_CONV rep (cnvl:conv->conv) (builtin_net:gconv net) thl =
  cnvl (REWRITES_CONV (kit_rw_net rep builtin_net thl));;

(* the rewriting with assumptions (ASM_REWRITE_TAC thl and the others): the *)
(* net of the list asms @ thl is the net of thl (from the memo) with the     *)
(* rewrites of asms added on top, which is the same net (itlist inserts     *)
(* from the right), so that the net of a long list thl is made once for     *)
(* all the goals of a case split, whose assumptions differ (a memo of the  *)
(* whole list missed whenever the assumptions changed)                     *)
let kit_asm_rw_conv rep (cnvl:conv->conv) (builtin_net:gconv net) (asms:thm list) thl =
  let net = kit_rw_net rep builtin_net thl in
  let net' = if asms = [] then net
             else itlist (net_of_thm rep) (itlist (mk_rewrites false) asms []) net in
  cnvl (REWRITES_CONV net');;

let kit_asm_rw_tac rep (cnvl:conv->conv) (builtin:unit -> gconv net) thl : tactic =
  fun (asl,w as g) ->
    CONV_TAC (kit_asm_rw_conv rep cnvl (builtin()) (map snd asl) thl) g;;

let kit_asm_rw_rule rep (cnvl:conv->conv) (builtin:unit -> gconv net) thl th =
  CONV_RULE (kit_asm_rw_conv rep cnvl (builtin()) (map ASSUME (hyp th)) thl) th;;

(* Replace HOL Light's rewriting front ends (simp.ml: GEN_REWRITE_CONV ..   *)
(* ONCE_ASM_REWRITE_TAC below) with the same definitions, so that they use  *)
(* the memo: the same nets, made once per theorem list                       *)

let GEN_REWRITE_CONV (cnvl:conv->conv) thl =
  GENERAL_REWRITE_CONV false cnvl empty_net thl;;
let PURE_REWRITE_CONV thl =
  GENERAL_REWRITE_CONV true TOP_DEPTH_CONV empty_net thl;;
let REWRITE_CONV thl =
  GENERAL_REWRITE_CONV true TOP_DEPTH_CONV (basic_net()) thl;;
let PURE_ONCE_REWRITE_CONV thl =
  GENERAL_REWRITE_CONV false ONCE_DEPTH_CONV empty_net thl;;
let ONCE_REWRITE_CONV thl =
  GENERAL_REWRITE_CONV false ONCE_DEPTH_CONV (basic_net()) thl;;
let GEN_REWRITE_RULE cnvl thl = CONV_RULE(GEN_REWRITE_CONV cnvl thl);;
let PURE_REWRITE_RULE thl = CONV_RULE(PURE_REWRITE_CONV thl);;
let REWRITE_RULE thl = CONV_RULE(REWRITE_CONV thl);;
let PURE_ONCE_REWRITE_RULE thl = CONV_RULE(PURE_ONCE_REWRITE_CONV thl);;
let ONCE_REWRITE_RULE thl = CONV_RULE(ONCE_REWRITE_CONV thl);;
let PURE_ASM_REWRITE_RULE thl th =
  kit_asm_rw_rule true TOP_DEPTH_CONV (fun () -> empty_net) thl th;;
let ASM_REWRITE_RULE thl th =
  kit_asm_rw_rule true TOP_DEPTH_CONV basic_net thl th;;
let PURE_ONCE_ASM_REWRITE_RULE thl th =
  kit_asm_rw_rule false ONCE_DEPTH_CONV (fun () -> empty_net) thl th;;
let ONCE_ASM_REWRITE_RULE thl th =
  kit_asm_rw_rule false ONCE_DEPTH_CONV basic_net thl th;;
let GEN_REWRITE_TAC cnvl thl = CONV_TAC(GEN_REWRITE_CONV cnvl thl);;
let PURE_REWRITE_TAC thl = CONV_TAC(PURE_REWRITE_CONV thl);;
let REWRITE_TAC thl = CONV_TAC(REWRITE_CONV thl);;
let PURE_ONCE_REWRITE_TAC thl = CONV_TAC(PURE_ONCE_REWRITE_CONV thl);;
let ONCE_REWRITE_TAC thl = CONV_TAC(ONCE_REWRITE_CONV thl);;
let (PURE_ASM_REWRITE_TAC: thm list -> tactic) =
  kit_asm_rw_tac true TOP_DEPTH_CONV (fun () -> empty_net);;
let (ASM_REWRITE_TAC: thm list -> tactic) =
  kit_asm_rw_tac true TOP_DEPTH_CONV basic_net;;
let (PURE_ONCE_ASM_REWRITE_TAC: thm list -> tactic) =
  kit_asm_rw_tac false ONCE_DEPTH_CONV (fun () -> empty_net);;
let (ONCE_ASM_REWRITE_TAC: thm list -> tactic) =
  kit_asm_rw_tac false ONCE_DEPTH_CONV basic_net;;

(* ------------------------------------------------------------------------- *)
(* The kit's simplifier strategy KIT_TOP_DEPTH_SQCONV: HOL Light's          *)
(* TOP_DEPTH_SQCONV (simp.ml) without the second pass over a combination     *)
(* whose operator and operand have been simplified, by the subterms or by a *)
(* congruence rule that leaves no argument as it is: only the rewrites at   *)
(* the top of the new term are tried (the subterms are results of the       *)
(* strategy, which goes on until it fails, or subterms on which it failed). *)
(* HOL Light before be9b91e made that pass always (on a big induction       *)
(* hypothesis 550,000 calls for a term of size 220); since be9b91e it skips *)
(* it unless a congruence rule applies, so implications and conditionals    *)
(* (the rules of basic_congs) still get it, and with a congruence rule such *)
(* as HOL4's MAP_CONG (CONGR in the kit's lists), whose antecedent f x =    *)
(* g x is "simplified" by a beta step each time, HOL Light's strategy loops *)
(* (as before be9b91e).  After a rule that leaves an                       *)
(* argument as it is (the range of nsum and sum), the kit does the second   *)
(* pass, as HOL Light (kit_cong_partial).  The helper functions are HOL     *)
(* Light's, with a cache of side-condition proofs and a shortcut for        *)
(* binders named like free variables (below).  SIMP, FS, GVS, RW,           *)
(* CAKE_SIMP_CONV, CAKE_SIMPLIFY_CONV and the other kit tactics use it.     *)
(* ------------------------------------------------------------------------- *)

(* The conditions of conditional rewrites are proved by the simplifier      *)
(* (the simpset's prover), at a depth lev; the same condition is often      *)
(* tried many times in one simplification, all failing (an induction        *)
(* hypothesis !x. P x ==> f x = T rewrites every f t, and its condition     *)
(* contains f again: 1230 attempts at 14 different conditions, 36 s, in     *)
(* simplifying one assumption of flat_patternProof's compile_exp_esgc_free). *)
(* The results (theorem or failure) are kept for each simpset (the same    *)
(* object, so the same context), depth and condition, during one call of    *)
(* SIMPLIFY_CONV; the prover is deterministic, so the results are the same. *)

let kit_cond_cache = (Hashtbl.create 1000 : (term, (simpset * int * thm option)) Hashtbl.t);;

let kit_cond_prove prover strat (ss:simpset) (lev:int) (cnd:term) : thm =
  let hit = try Some (find (fun (s,l,_) -> s == ss && l = lev)
                           (Hashtbl.find_all kit_cond_cache cnd))
            with Failure _ -> None in
  match hit with
    Some (_,_,Some th) -> th
  | Some (_,_,None) -> failwith "kit_cond_prove: cached failure"
  | None ->
      let r = try Some (prover strat ss (lev-1) cnd) with Failure _ -> None in
      (if Hashtbl.length kit_cond_cache > 100000 then Hashtbl.reset kit_cond_cache);
      Hashtbl.add kit_cond_cache cnd (ss,lev,r);
      match r with Some th -> th | None -> failwith "kit_cond_prove";;

(* A bound variable named like a free variable of the context (HOL4 style  *)
(* statements and induction hypotheses reuse names under binders: ?l i cs. *)
(* beside free l i cs).  HOL Light simplifies the body of \v. b with v as  *)
(* it is and, if the result depends on a context fact about the free v (so *)
(* ABS fails), all again with a genvar for v: under n such binders the body *)
(* is simplified up to 2^n times (compile_thm of word_bignumProof: FS 25    *)
(* times slower than with primed bound names).  The kit does the same, but  *)
(* as soon as a rewrite uses a hypothesis of the context that mentions v    *)
(* (which would make ABS fail at the end), the attempt with v is abandoned  *)
(* (exception Kit_binder_abort) and the genvar route taken: the same        *)
(* theorems, without the work wasted (HOL4's Opening.sml EQ_CONGPROC        *)
(* renames such a binder up front).  Only rewrites that are used count: the *)
(* proofs of side conditions are not watched, their results are.  The      *)
(* context: the hypotheses of the theorems given to SIMPLIFY_CONV and the   *)
(* antecedents assumed under implications (kit_context_hyps, lazily, each   *)
(* once).  kit_binder_shortcut := false restores the plain route.          *)

let kit_binder_shortcut = ref true;;

let kit_context_hyps = ref (lazy ([]:term list));;
let kit_context_frees = ref (lazy ([]:term list));;

(* the hypotheses of thl, each once (the assumption theorems of FS and GVS  *)
(* carry the hypotheses of the ones they were simplified with)              *)
let kit_dedup_hyps (thl:thm list) : term list =
  let seen = ref [] in
  do_list (fun th -> do_list (fun h -> if not (List.memq h !seen) then seen := h :: !seen)
                             (hyp th)) thl;
  !seen;;

let kit_set_context (hs:term list Lazy.t) =
  kit_context_hyps := hs;
  kit_context_frees := lazy (itlist (fun h acc -> union (frees h) acc) (Lazy.force hs) []);;

let kit_with_context (cxto:term option) (f:unit -> 'a) : 'a =
  match cxto with
    None -> f ()
  | Some cxt ->
      let oh = !kit_context_hyps and ofr = !kit_context_frees in
      kit_context_hyps := lazy (cxt :: Lazy.force oh);
      kit_context_frees := lazy (union (frees cxt) (Lazy.force ofr));
      let restore () = kit_context_hyps := oh; kit_context_frees := ofr in
      (try let r = f () in restore (); r
       with e -> (restore (); raise e));;

(* the binders being simplified with their own variable that is free in the *)
(* context, innermost first, each with the context hypotheses mentioning it *)
exception Kit_binder_abort of term;;

let kit_active_binders = ref ([] : (term * term list) list);;

(* the flags of the ONCE rewrites of the latest kit simpset (set by          *)
(* CAKE_AUGMENTED_SS below).  While one is unused the shortcut is off: an   *)
(* abandoned attempt would not use up the ONCE rewrites that HOL Light's    *)
(* full attempt uses up, so the genvar route could differ.                  *)
let kit_current_once_flags = ref ([] : bool ref list);;

let kit_once_pending () = exists (fun r -> not !r) !kit_current_once_flags;;

(* HOL4 mode: a ONCE rewrite counts as used only when it has rewritten, a  *)
(* conditional one when its condition is proved (HOL4's bounded rewrites).  *)
(* Its conversion leaves its flag here, and the strategy sets the flag     *)
(* after the rewrite succeeded.                                            *)
let kit_once_hit = ref (None : bool ref option);;

let kit_once_commit (h:bool ref option) =
  match h with Some r -> r := true | None -> ();;

(* A strict congruence rule (SIMPL, SIMPR below; priority 5): when it       *)
(* matches, the term's arguments are simplified only as the rule says, or  *)
(* not at all (HOL4's congruences; a HOL Light congruence that changes     *)
(* nothing gives way to the usual traversal of the term)                    *)
exception Kit_strict_unchanged;;

(* a rewrite of the strategy produced th: if it uses a hypothesis about an   *)
(* active binder's variable, abandon the innermost such binder's attempt   *)
(* (where HOL Light's ABS fails first; its genvar route decides the outer  *)
(* ones)                                                                    *)
let kit_check_abort (th:thm) : unit =
  match !kit_active_binders with
    [] -> ()
  | act ->
      let hs = hyp th in
      if hs = [] then () else
      match (try Some (find (fun (_,vhs) -> exists (fun h -> List.memq h vhs) hs) act)
             with Failure _ -> None) with
        Some (v,_) -> raise (Kit_binder_abort v)
      | None -> ();;

(* A congruence rule a1 ==> .. ==> (c x1 .. xn = c y1 .. yn) leaves an     *)
(* argument as it is if no antecedent's result (the variable on the right   *)
(* of !vs. ctx ==> t = t', t' a variable or one applied to the bound        *)
(* variables) occurs in it: the rules of HOL Light's basic_congs for nsum   *)
(* and sum leave the range alone (nsum s (\i. f i) = nsum s g), those for   *)
(* ==> and if-then-else and HOL4's MAP_CONG (CONGR) leave nothing.  After a *)
(* step with such a partial rule, the kit's strategy simplifies the result  *)
(* again from the top, as HOL Light's does (without it the range stays as  *)
(* it is, unlike HOL Light's SIMP_CONV: Library/binomial.ml's              *)
(* BINOMIAL_THEOREM)                                                       *)
let kit_cong_partial (th:thm) : bool =
  try
    let ants,c = splitlist dest_imp (concl th) in
    let outs = mapfilter (fun a ->
        let _,b = strip_forall a in
        let eqn = if is_imp b then rand b else b in
        let h = fst(strip_comb(rand eqn)) in
        if is_var h then h else fail()) ants in
    let _,args = strip_comb (rand c) in
    exists (fun a -> not (exists (fun v -> vfree_in v a) outs)) args
  with Failure _ -> false;;

(* A chain of rewrites at one position that comes back to a term it has     *)
(* already passed through would go on forever, as with an assumption        *)
(* state_clock s = state_clock (state_refs_fupd f s), which rewrites         *)
(* state_clock s to a term that the record rules (accfupds) rewrite back to  *)
(* state_clock s (a stack overflow in SIMP[] on candle_kernel_funs'        *)
(* goals): the kit's strategy stops such a chain where the term recurs.  The *)
(* strategy is deterministic, so this only changes what would not           *)
(* terminate; not while a ONCE rewrite is unused (its first use could lead   *)
(* back to the term).  kit_rw_chain holds the terms of the current chain.  *)
let kit_rw_chain = ref ([] : term list);;

let kit_with_chain (c:term list) (f:'a -> 'b) (x:'a) : 'b =
  let old = !kit_rw_chain in
  kit_rw_chain := c;
  try let r = f x in kit_rw_chain := old; r
  with e -> (kit_rw_chain := old; raise e);;

(* mk_primed_var with the kit's table of constants (parse.ml) instead of   *)
(* get_const_type, a search of the list of all constants for every name   *)
(* tried: the same variables (HOL4's variant: primed past the names of the *)
(* variables of avoid, of any type, and the names of constants)           *)
let kit_primed_var (avoid:term list) (v:term) : term =
  cake_ptab_sync ();
  let names = mapfilter (fst o dest_var) avoid in
  let s,ty = dest_var v in
  let rec svariant s =
    if mem s names || (Hashtbl.mem cake_ptab_consts s && not (is_hidden s))
    then svariant (s^"'") else s in
  mk_var(svariant s,ty);;

let KIT_TOP_DEPTH_SQCONV =
  let nonlooping th =
    let l,r = dest_eq(rand(concl th)) in
    let matchable = can o term_match (freesl(hyp th)) in
    not(free_in l r) &&
    (not(matchable l r && matchable r l) || term_order l r) in
  let IMP_REWRITES_CONV strat (Simpset(net,prover,provers,rewmaker) as ss) lev
                        pconvs tm =
    tryfind (fun (n,cnv) ->
      if n >= 4 then fail() else
      let th = (kit_once_hit := None; cnv tm) in
      let hit = !kit_once_hit in
      kit_once_hit := None;
      let etm = concl th in
      if is_eq etm then (kit_once_commit hit; kit_check_abort th; th) else
      if lev <= 0 then failwith "IMP_REWRITES_CONV: Too deep" else
      let cnd = lhand etm in
      let mvs = subtract (frees cnd) (union (frees tm) (freesl(hyp th))) in
      let th' =
        if mvs = [] then th else
        let th1 = try INSTANTIATE (find_witnesses provers mvs cnd) th
                  with Failure _ -> th in
        if nonlooping th1 then th1
        else if th1 != th && nonlooping th then th
        else failwith "IMP_REWRITES_CONV: looping instance" in
      (* a side condition is proved without the binder checks: an attempt   *)
      (* that fails must not abandon a binder; a proof that succeeds is       *)
      (* checked through r, which carries its hypotheses                      *)
      let cth =
        match !kit_active_binders with
          [] -> kit_with_chain [] (kit_cond_prove prover strat ss lev) (lhand(concl th'))
        | act ->
            kit_active_binders := [];
            (try let c = kit_with_chain [] (kit_cond_prove prover strat ss lev)
                                        (lhand(concl th')) in
                 kit_active_binders := act; c
             with e -> (kit_active_binders := act; raise e)) in
      let r = MP th' cth in kit_once_commit hit; kit_check_abort r; r) pconvs in
  let rec RUN_SUB_CONV strat ss lev triv th =
    let tm = concl th in
    if is_imp tm then
      let subtm = lhand tm in
      let avs,bod = strip_forall subtm in
      let (t,t'),ss',mk_fun,cxto =
        try dest_eq bod,ss,I,None with Failure _ ->
        let cxt,deq = dest_imp bod in
        dest_eq deq,AUGMENT_SIMPSET (ASSUME cxt) ss,DISCH cxt,Some cxt in
      let eth,triv' = try kit_with_context cxto (fun () -> strat ss' lev t),false
                      with Failure _ -> REFL t,triv in
      let eth' = GENL avs (mk_fun eth) in
      let th' = if is_var t' then INST [rand(concl eth),t'] th
                else GEN_PART_MATCH lhand th (concl eth') in
      let th'' = MP th' eth' in
      RUN_SUB_CONV strat ss lev triv' th''
    else if triv then fail() else th in
  (* GEN_SUB_CONV gives the theorem and whether a congruence rule that      *)
  (* leaves an argument as it is (partial, below) made it                    *)
  let GEN_SUB_CONV strat ss lev pconvs tm =
    (* HOL4 mode (SIMPR5): the strict congruence rules (priority 5: SIMPL,  *)
    (* SIMPR, the Abbrev rule) are tried before the others (HOL Light's      *)
    (* implication rule would else simplify the antecedent and use it as    *)
    (* context), as HOL4 tries the rules of a tactic's list first; the net  *)
    (* keeps the entries of one key sorted by priority                       *)
    let pconvs =
      if exists (fun (n,_) -> n = 5) pconvs && kit_hol4 "SIMPR5" &&
         exists (fun (n,_) -> n = 4) pconvs then
        (kit_hol4_touch "SIMPR5";
         let strict,others = partition (fun (n,_) -> n = 5) pconvs in strict @ others)
      else pconvs in
    try tryfind (fun (n,cnv) ->
          if n < 4 then fail() else
          let th = cnv tm in
          if n = 5 then
            (try RUN_SUB_CONV strat ss lev true th,false
             with Failure _ -> raise Kit_strict_unchanged) else
          let r = RUN_SUB_CONV strat ss lev true th in
          if kit_cong_partial th then
            (if aconv (rand(concl r)) tm then fail() else r,true)
          else r,false) pconvs
    with Failure _ ->
        if is_comb tm then
          let l,r = dest_comb tm in
          (try let th1 = strat ss lev l in
               try let th2 = strat ss lev r in MK_COMB(th1,th2)
               with Failure _ -> AP_THM th1 r
           with Failure _ -> AP_TERM l (strat ss lev r)),false
        else if is_abs tm then
          let v,bod = dest_abs tm in
          let via_genvar () =
            (* a fresh _vN for v, apart from bod and the context (fresh.ml) *)
            let gth = kit_fresh_abs v bod (Lazy.force !kit_context_frees) (strat ss lev) in
            let gtm = concl gth in
            let l,r = dest_eq gtm in
            let v' = variant (frees gtm) v in
            let l' = alpha v' l and r' = alpha v' r in
            EQ_MP (ALPHA gtm (mk_eq(l',r'))) gth in
          let direct () =
            let th = strat ss lev bod in
            try ABS v th with Failure _ -> via_genvar () in
          let in_context = mem v (Lazy.force !kit_context_frees) in
          (* HOL4 mode (BINDR): a binder that is free in the context is      *)
          (* renamed before the body is simplified, as HOL4's EQ_CONGPROC     *)
          (* does (Opening.sml), to HOL4's variant of the context's and the  *)
          (* body's free variables; an unchanged body leaves the term, and   *)
          (* so the name, as it is                                            *)
          if in_context && kit_hol4 "BINDR" then
            (let v' = kit_primed_var (Lazy.force !kit_context_frees @ frees bod) v in
             let bth = strat ss lev (vsubst [v',v] bod) in
             kit_hol4_touch "BINDR";
             (try TRANS (ALPHA_CONV v' tm) (ABS v' bth) with Failure _ -> via_genvar ()),false)
          else
          (* HOL4 mode: with a ONCE rewrite pending, the binder is renamed   *)
          (* before the body is simplified, as HOL4's EQ_CONGPROC does       *)
          (* (Opening.sml): the direct attempt would spend the ONCE rewrite  *)
          (* on the body and then fail at ABS                                *)
          if in_context && kit_once_pending () && kit_hol4 "S04" then via_genvar (),false
          else if not !kit_binder_shortcut || not in_context || kit_once_pending ()
          then direct (),false else
          let watched () =
            let vhs = filter (vfree_in v) (Lazy.force !kit_context_hyps) in
            let old_act = !kit_active_binders in
            kit_active_binders := (v,vhs) :: old_act;
            match (try Kit_ok (strat ss lev bod) with e -> Kit_exn e) with
              Kit_ok th -> kit_active_binders := old_act;
                           (try ABS v th with Failure _ -> via_genvar ())
            | Kit_exn (Kit_binder_abort v') when v' == v ->
                kit_active_binders := old_act; via_genvar ()
            | Kit_exn e -> kit_active_binders := old_act; raise e in
          watched (),false
        else failwith "GEN_SUB_CONV" in
  (* the chain of the position goes on from tm to the result of th: stop   *)
  (* if that result is a term of the chain                                *)
  let continue_chain strat ss lev (seen:term list) (th:thm) =
    let tm' = rand(concl th) in
    if exists (aconv tm') seen && not (kit_once_pending ()) then th else
    try TRANS th (kit_with_chain seen (strat ss lev) tm') with Failure _ -> th in
  let rec TOP_DEPTH_SQCONV (Simpset(net,prover,provers,rewmaker) as ss) lev tm =
    let pconvs = lookup tm net in
    let seen = tm :: !kit_rw_chain in
    try let th1 = IMP_REWRITES_CONV TOP_DEPTH_SQCONV ss lev pconvs tm in
        continue_chain TOP_DEPTH_SQCONV ss lev seen th1
    with Failure _ ->
      let th1,partial =
        try kit_with_chain [] (GEN_SUB_CONV TOP_DEPTH_SQCONV ss lev pconvs) tm
        with Kit_strict_unchanged -> failwith "TOP_DEPTH_SQCONV: strict congruence" in
      let tm1 = rand(concl th1) in
      if partial then
        (* HOL Light's second pass: an argument that the congruence rule left *)
        (* as it is (the range of a sum) is simplified there                *)
        continue_chain TOP_DEPTH_SQCONV ss lev seen th1
      else
      try let th2 = IMP_REWRITES_CONV TOP_DEPTH_SQCONV ss lev (lookup tm1 net) tm1 in
          TRANS th1 (continue_chain TOP_DEPTH_SQCONV ss lev (tm1 :: seen) th2)
      with Failure _ -> th1 in
  TOP_DEPTH_SQCONV;;


let kit_simp_depth = ref 0;;

let kit_simplify_conv ss thl tm =
  (if !kit_simp_depth = 0 then Hashtbl.reset kit_cond_cache);
  incr kit_simp_depth;
  let old_hyps = !kit_context_hyps and old_frees = !kit_context_frees
  and old_act = !kit_active_binders in
  kit_set_context (lazy (kit_dedup_hyps thl));
  kit_active_binders := [];
  let leave () = kit_context_hyps := old_hyps; kit_context_frees := old_frees;
                 kit_active_binders := old_act;
                 decr kit_simp_depth;
                 if !kit_simp_depth = 0 then Hashtbl.reset kit_cond_cache in
  (* HOL4 mode: the context thl (the assumptions, newest first) comes      *)
  (* before every rewrite of the simpset at each key, the first theorem    *)
  (* first (HOL4: Ho_Net puts later entries in front, and the context is   *)
  (* added last, from the end of its list); HOL Light's GEN_SIMPLIFY_CONV  *)
  (* sorts the rewrites by kind (equations, conversions, conditional ones)  *)
  (* and keeps them in the order of addition, the simpset's own first and  *)
  (* the last theorem of thl before the others                             *)
  let simplify () =
    if kit_hol4 "S01b" then
      kit_with_chain [] (TRY_CONV (KIT_TOP_DEPTH_SQCONV (kit_augment_prio (-1) thl ss) 3)) tm
    else kit_with_chain [] (GEN_SIMPLIFY_CONV KIT_TOP_DEPTH_SQCONV ss 3 thl) tm in
  let r = try simplify () with e -> (leave (); raise e) in
  leave (); r;;


(* the kit's simplification with an arbitrary simpset (as HOL Light's       *)
(* SIMPLIFY_CONV ss thl, which, like SIMP_CONV, SIMP_RULE, SIMP_TAC,         *)
(* ASM_SIMP_TAC and their PURE_ versions, is HOL Light's own: the kit       *)
(* redefined them with its strategy in earlier versions, which made HOL    *)
(* Light's libraries loaded after LightCake see a different simplifier)     *)
(* For the attribution of a fallback measurement (kit_hol4_touch, set by   *)
(* the measurement driver after the kit is loaded): the rewrites of the    *)
(* default simpset's items EM, PSET and SIZE count as used when the        *)
(* simplified term has what they apply to (a disjunction; a set constant;  *)
(* a size function)                                                         *)
let kit_touch_hook0 = !kit_hol4_touch_hook;;

let kit_touch_simpset_items =
  let pset = ["IN"; "UNION"; "INTER"; "DIFF"; "DELETE"; "INSERT"; "EMPTY"; "UNIV"; "IMAGE";
              "SUBSET"; "FINITE"; "CARD"; "CROSS"; "UNIONS"; "INTERS"; "DISJOINT"] in
  let is_size n = let l = String.length n in l > 5 && String.sub n (l - 5) 5 = "_size" in
  fun (tm:term) ->
    if !kit_hol4_touch_hook != kit_touch_hook0 && kit_hol4_mode () then
      let em = ref false and ps = ref false and sz = ref false in
      let rec go t =
        match t with
          Const(n,_) -> (if not !ps && mem n pset then ps := true);
                        (if not !sz && is_size n then sz := true)
        | Comb(Comb(Const("\\/",_),a),b) -> em := true; go a; go b
        | Comb(f,x) -> go f; go x
        | Abs(_,b) -> go b
        | _ -> () in
      go tm;
      (if !em && kit_hol4 "EM" then kit_hol4_touch "EM");
      (if !ps && kit_hol4 "PSET" then kit_hol4_touch "PSET");
      (if !sz && kit_hol4 "SIZE" then kit_hol4_touch "SIZE");;

let CAKE_SIMPLIFY_CONV ss thl tm = kit_touch_simpset_items tm; kit_simplify_conv ss thl tm;;

(* HOL4 mode (ASMCTX): the assumptions of a goal as the context of a       *)
(* simplification are ASSUMEs of their conclusions, as in HOL4, so their   *)
(* free variables are fixed, also for an assumption theorem without        *)
(* hypotheses (ASSUME_TAC of a theorem with free variables), which the      *)
(* simplifier would else use as a general rule; the theorems themselves    *)
(* discharge the ASSUMEs in the result.  No change when every assumption   *)
(* theorem is the ASSUME of its conclusion (KIT7S's prototype of CONS2).   *)
let KIT_ASM_SIMPLIFY_CONV ss (asms:thm list) (tm:term) : thm =
  let plain th = match hyp th with [h] -> h == concl th || h = concl th | _ -> false in
  if forall plain asms || not (kit_hol4 "ASMCTX") then CAKE_SIMPLIFY_CONV ss asms tm else
  (kit_hol4_touch "ASMCTX";
   let r = CAKE_SIMPLIFY_CONV ss (map (fun th -> if plain th then th else ASSUME (concl th)) asms) tm in
   itlist (fun th r -> if plain th then r else PROVE_HYP th r) asms r);;

(* HOL Light's SIMP_TAC and ASM_SIMP_TAC (basic_ss, no project simpset) on  *)
(* the kit's strategy, for the proofs that need it: with HOL Light's own,   *)
(* ASM_SIMP_TAC does not terminate on an assumption s = t when t has a      *)
(* paired lambda binding a variable named s (\(s,u). ..), which the kit's   *)
(* binder shortcut handles (holSyntaxExtra_p4's term_ok_VSUBST)             *)
let CAKE_SIMP_TAC thl = CONV_TAC (CAKE_SIMPLIFY_CONV (basic_ss []) thl);;
let CAKE_ASM_SIMP_TAC = ASM CAKE_SIMP_TAC;;

(* a few arithmetic rewrites in the spirit of HOL4's ARITH_RWTS_ss *)

let cake_arith_rewrites =
  [ADD_CLAUSES; MULT_CLAUSES; SUB_0; SUB_REFL; ADD_SUB; ADD_SUB2;
   LE_REFL; LT_REFL; LE_0; LT_0; LE_SUC_LT; LT_SUC_LE; SUC_INJ; NOT_SUC;
   EQ_ADD_LCANCEL; EQ_ADD_RCANCEL; EQ_ADD_LCANCEL_0; EQ_ADD_RCANCEL_0;
   LE_ADD_LCANCEL; LE_ADD_RCANCEL; LT_ADD_LCANCEL; LT_ADD_RCANCEL;
   ADD_EQ_0; MULT_EQ_0; EXP; LT_SUC; LE_SUC; PRE;
   ARITH_RULE `!x. MIN 0 x = 0 /\ MIN x 0 = 0`;
   ARITH_RULE `!x. MAX 0 x = x /\ MAX x 0 = x`;
   ARITH_RULE `!x. x <= x + c <=> T`; ARITH_RULE `!x. x < x + c <=> 0 < c`;
   ARITH_RULE `!x. x <= c + x <=> T`; ARITH_RULE `!x. x < c + x <=> 0 < c`;
   ARITH_RULE `!x. x < SUC x`; ARITH_RULE `!x. x <= SUC x`;
   ARITH_RULE `!x. 0 < SUC x`; ARITH_RULE `!x. ~(SUC x <= 0)`;
   ARITH_RULE `!x. x >= x`; ARITH_RULE `!x. ~(x > x)`;
   ARITH_RULE `!x. x >= 0`; ARITH_RULE `!x. SUC x > 0`;
   ARITH_RULE `!x. (SUC x = 1 <=> x = 0) /\ (1 = SUC x <=> x = 0)`;
   ARITH_RULE `!x. (SUC x = 2 <=> x = 1) /\ (2 = SUC x <=> x = 1)`;
   LENGTH_EQ_NIL; MESON[LENGTH_EQ_NIL] `!l:A list. 0 = LENGTH l <=> l = []`];;

let cake_basic_rewrites =
  [K_THM; I_THM; o_THM; FST; SND; PAIR; LET_DEF; LET_END_DEF;
   HD; TL; LENGTH; APPEND; APPEND_NIL; MAP; NULL; REVERSE; MEM;
   ALL; EX; NOT_CONS_NIL; CONS_11; option_INJ; option_DISTINCT;
   PAIR_EQ; COND_ID; EXISTS_REFL; UNWIND_THM1; UNWIND_THM2;
   MESON[] `!a:A. ?x. a = x`;
   MESON[] `!a:A P. (!x. x = a ==> P x) <=> P a`;
   MESON[] `!a:A P. (!x. a = x ==> P x) <=> P a`] @
  cake_arith_rewrites;;

(* ------------------------------------------------------------------------- *)
(* HOL4 mode: rewrites of HOL4's srw_ss that the kit's lists above lack, in  *)
(* the default simpset: HOL4's arithmetic_rewrites (numSimps.sml,           *)
(* ARITH_RWTS_ss: subtraction, MIN and MAX, cancellation of products,       *)
(* exponentials, MOD and DIV), the shifts by 0 (wordsLib's SHIFT_ZERO),     *)
(* the casts of numerals to integers (integerTheory's INT_INJ, INT_LE,      *)
(* INT_LT), values of type :1 (oneTheory's one), list_of_seq f 0 = [] (HOL4 *)
(* GENLIST f 0 = []), NOT_IMP (HOL4's NOT_ss has it; the rest of NOT_ss,    *)
(* De Morgan, stays the opt-in marker NOT_ss), MEM for x IN set_of_list l   *)
(* (one term in HOL4), the injectivity of character literals, HOL4's       *)
(* EXCLUDED_MIDDLE both ways (EM), the pred_set rewrites (PSET, below) and *)
(* the size definitions of the datatypes (SIZE, kit_hol4_base_ss).        *)
(* ------------------------------------------------------------------------- *)

let kit_hol4_arith_rewrites =
  let ar = ARITH_RULE in
  let ne0 = ARITH_RULE `!b. 1 < b ==> ~(b = 0) /\ ~(b = 1) /\ 2 <= b` in
  let mult_eq_div = prove
   (`!n y z. ~(n = 0) ==> (n * y = z <=> y = z DIV n /\ z MOD n = 0)`,
    REPEAT STRIP_TAC THEN EQ_TAC THENL
     [DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[DIV_MULT; MOD_MULT];
      STRIP_TAC THEN FIRST_ASSUM(MP_TAC o SPEC `z:num` o MATCH_MP DIVISION) THEN
      ASM_REWRITE_TAC[ADD_CLAUSES] THEN MESON_TAC[MULT_SYM]]) in
  [MULT_EQ_1; SUC_SUB1; SUB_EQ_0; SUB_SUC;
   ar `!n m. n - m <= n <=> T`;
   ar `!m n p. m - n > p <=> m > n + p`;
   ar `!m n p. m - n < p <=> m < n + p /\ 0 < p`;
   ar `!m n p. m - n >= p <=> m >= n + p \/ 0 >= p`;
   ar `!m n p. m - n <= p <=> m <= n + p`;
   prove(`!b1 b2 x. b1 EXP x = b2 EXP x <=> x = 0 \/ b1 = b2`,
         REWRITE_TAC[EXP_MONO_EQ] THEN MESON_TAC[]);
   prove(`!b. 1 < b ==> !n m. b EXP n = b EXP m <=> n = m`,
         REPEAT STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ne0) THEN
         ASM_REWRITE_TAC[EQ_EXP]);
   prove(`!b. 1 < b ==> !n m. b EXP m < b EXP n <=> m < n`,
         REPEAT STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ne0) THEN
         ASM_REWRITE_TAC[LT_EXP]);
   prove(`!b. 1 < b ==> !n m. b EXP m <= b EXP n <=> m <= n`,
         REPEAT STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ne0) THEN
         ASM_REWRITE_TAC[LE_EXP]);
   prove(`!a b n. a EXP n < b EXP n <=> a < b /\ 0 < n`,
         REWRITE_TAC[EXP_MONO_LT] THEN ARITH_TAC);
   EXP_MONO_LE;
   CONJUNCT1 LE;
   ar `!n m. ~(SUC n <= m) <=> m <= n`;
   prove(`!p q n m. n * SUC q EXP p = m * SUC q EXP p <=> n = m`,
         REWRITE_TAC[EQ_MULT_RCANCEL; EXP_EQ_0; NOT_SUC]);
   LE_MULT_LCANCEL;
   prove(`!m n p. m * n <= p * n <=> n = 0 \/ m <= p`,
         REWRITE_TAC[LE_MULT_RCANCEL] THEN MESON_TAC[]);
   prove(`!m n p. m * n < m * p <=> 0 < m /\ n < p`,
         REWRITE_TAC[LT_MULT_LCANCEL] THEN ARITH_TAC);
   prove(`!m n p. m * n < p * n <=> 0 < n /\ m < p`,
         REWRITE_TAC[LT_MULT_RCANCEL] THEN ARITH_TAC);
   prove(`(!m n. m < m * n <=> 0 < m /\ 1 < n) /\ (!m n. m < n * m <=> 0 < m /\ 1 < n)`,
         REWRITE_TAC[ARITH_RULE `m < m * n <=> m * 1 < m * n`;
                     ARITH_RULE `m < n * m <=> 1 * m < n * m`] THEN
         REWRITE_TAC[LT_MULT_LCANCEL; LT_MULT_RCANCEL] THEN ARITH_TAC);
   prove(`(!m n. m * n < m <=> 0 < m /\ n = 0) /\ (!m n. m * n < n <=> 0 < n /\ m = 0)`,
         REWRITE_TAC[ARITH_RULE `m * n < m <=> m * n < m * 1`;
                     ARITH_RULE `m * n < n <=> m * n < 1 * n`] THEN
         REWRITE_TAC[LT_MULT_LCANCEL; LT_MULT_RCANCEL] THEN ARITH_TAC);
   prove(`(!m n. m <= m * n <=> m = 0 \/ 0 < n) /\ (!m n. m <= n * m <=> m = 0 \/ 0 < n)`,
         REWRITE_TAC[ARITH_RULE `m <= m * n <=> m * 1 <= m * n`;
                     ARITH_RULE `m <= n * m <=> 1 * m <= n * m`] THEN
         REWRITE_TAC[LE_MULT_LCANCEL; LE_MULT_RCANCEL] THEN ARITH_TAC);
   prove(`(!m n. m * n <= m <=> m = 0 \/ n <= 1) /\ (!m n. m * n <= n <=> n = 0 \/ m <= 1)`,
         REWRITE_TAC[ARITH_RULE `m * n <= m <=> m * n <= m * 1`;
                     ARITH_RULE `m * n <= n <=> m * n <= 1 * n`] THEN
         REWRITE_TAC[LE_MULT_LCANCEL; LE_MULT_RCANCEL] THEN ARITH_TAC);
   ar `!n. MIN n n = n`; ar `!n. MAX n n = n`;
   ar `!n m p. (MIN m n <= p <=> m <= p \/ n <= p) /\ (p <= MIN m n <=> p <= m /\ p <= n)`;
   ar `!n m p. (p <= MAX m n <=> p <= m \/ p <= n) /\ (MAX m n <= p <=> m <= p /\ n <= p)`;
   ar `!n m p. (MIN m n < p <=> m < p \/ n < p) /\ (p < MIN m n <=> p < m /\ p < n)`;
   ar `!n m p. (p < MAX m n <=> p < m \/ p < n) /\ (MAX m n < p <=> m < p /\ n < p)`;
   ar `!m n. MIN m n = MAX m n <=> m = n`;
   ar `!m n. MIN m n < MAX m n <=> ~(m = n)`;
   prove(`!x y. 0 < y ==> (x MOD y = x <=> x < y)`,
         REPEAT STRIP_TAC THEN EQ_TAC THENL
          [DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[MOD_LT_EQ] THEN ASM_ARITH_TAC;
           SIMP_TAC[MOD_LT]]);
   DIV_1; MOD_1; MOD_LT;
   prove(`!n. 0 < n ==> 0 MOD n = 0`, REWRITE_TAC[MOD_0]);
   MOD_MOD_REFL;
   prove(`(!x y z. NUMERAL (BIT1 x) * y = NUMERAL z <=>
                   y = NUMERAL z DIV NUMERAL (BIT1 x) /\ NUMERAL z MOD NUMERAL (BIT1 x) = 0) /\
          (!x y z. ~(NUMERAL (BIT0 x) = 0) ==>
                   (NUMERAL (BIT0 x) * y = NUMERAL z <=>
                    y = NUMERAL z DIV NUMERAL (BIT0 x) /\ NUMERAL z MOD NUMERAL (BIT0 x) = 0))`,
         CONJ_TAC THEN REPEAT GEN_TAC THENL
          [MATCH_MP_TAC mult_eq_div THEN GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [NUMERAL] THEN
           REWRITE_TAC[BIT1_DEF; NOT_SUC];
           MATCH_ACCEPT_TAC mult_eq_div]);
   prove(`!m n. 0 < n ==> m MOD n < n`, SIMP_TAC[MOD_LT_EQ; ARITH_RULE `0 < n <=> ~(n = 0)`]);
   prove(`!n d. 0 < n /\ 1 < d ==> n DIV d < n`,
         REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RDIV_LT_EQ; ARITH_RULE `1 < d ==> ~(d = 0)`] THEN
         MATCH_MP_TAC(ARITH_RULE `0 < n /\ 2 * n <= d * n ==> n < d * n`) THEN
         ASM_REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_ARITH_TAC);
   prove(`!m n. ~(SUC n EXP m = 0)`, REWRITE_TAC[EXP_EQ_0; NOT_SUC]);
   prove(`!n m. ~(SUC (n + n) = m + m)`,
         REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o AP_TERM `EVEN`) THEN
         REWRITE_TAC[EVEN; EVEN_ADD]);
   ar `!m n. ~(SUC (m + n) <= m)`;
   ar `!x y w. x + y < w + x <=> y < w`;
   ar `!x y w. y + x < x + w <=> y < w`;
   CONJUNCT1 LT];;

(* ------------------------------------------------------------------------- *)
(* HOL4 mode (PSET): HOL4's pred_set rewrites of srw_ss.  The [simp]         *)
(* theorems of pred_setScript that HOL Light's sets.ml has with the same    *)
(* statement (IN_INSERT, IN_UNION, NOT_IN_EMPTY, IMAGE_CLAUSES for          *)
(* IMAGE_EMPTY and IMAGE_INSERT, CARD_CLAUSES for CARD_EMPTY and           *)
(* CARD_INSERT, UNIONS_0 for BIGUNION_EMPTY, ..); IN_CROSS, IN_BIGUNION,   *)
(* IN_BIGINTER, DISJOINT_INSERT' and DISJOINT_UNION_BOTH in HOL4's forms;  *)
(* and the X_applied forms that pred_setScript's add_applied hook makes of *)
(* its IN_X theorems: x IN s on the left as the application s x            *)
(* (INSERT_applied: (y INSERT s) x <=> x = y \/ x IN s), with UNIV_applied *)
(* and EMPTY_applied.  hol4/basic.ml binds the HOL4 names.                 *)
(* ------------------------------------------------------------------------- *)

(* the X_applied form of a theorem !vs. x IN s <=> t (also x IN s and      *)
(* ~(x IN s)): !vs. s x <=> t (pred_setScript's add_applied, SIMP_RULE     *)
(* bool_ss [SimpLHS, IN_DEF])                                              *)
let kit_applied_form (th:thm) : thm =
  let vs,b = strip_forall (concl th) in
  let is_in t = is_comb t && is_comb (rator t) &&
                (match rator (rator t) with Const("IN",_) -> true | _ -> false) in
  let cnv = if is_iff b && is_in (lhand b) then LAND_CONV (REWR_CONV IN)
            else if is_in b then REWR_CONV IN
            else if is_neg b && is_in (rand b) then RAND_CONV (REWR_CONV IN)
            else failwith "kit_applied_form" in
  GENL vs (CONV_RULE cnv (SPECL vs th));;

let kit_hol4_pset_rewrites =
  let in_cross = prove
   (`!(P:A->bool) (Q:B->bool) x. x IN P CROSS Q <=> FST x IN P /\ SND x IN Q`,
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; FST; SND])
  and in_bigunion = prove
   (`!(x:A) sos. x IN UNIONS sos <=> ?s. x IN s /\ s IN sos`,
    REWRITE_TAC[IN_UNIONS] THEN MESON_TAC[])
  and in_biginter = prove
   (`!(x:A) B. x IN INTERS B <=> !P. P IN B ==> x IN P`,
    REWRITE_TAC[IN_INTERS])
  and disjoint_insert' = prove
   (`!(x:A) s t. DISJOINT t (x INSERT s) <=> DISJOINT t s /\ ~(x IN t)`,
    ONCE_REWRITE_TAC[DISJOINT_SYM] THEN REWRITE_TAC[DISJOINT_INSERT])
  and disjoint_union_both = prove
   (`!(s:A->bool) t u.
       (DISJOINT (s UNION t) u <=> DISJOINT s u /\ DISJOINT t u) /\
       (DISJOINT u (s UNION t) <=> DISJOINT s u /\ DISJOINT t u)`,
    MESON_TAC[DISJOINT_UNION; DISJOINT_SYM]) in
  let ins = [IN_INSERT; IN_UNION; IN_INTER; IN_DIFF; IN_DELETE; IN_SING; IN_IMAGE;
             in_cross; in_bigunion; in_biginter] in
  ins @
  [NOT_IN_EMPTY; IN_UNIV; UNION_EMPTY; INTER_EMPTY; EMPTY_SUBSET; SUBSET_REFL; SUBSET_EMPTY;
   NOT_INSERT_EMPTY; EMPTY_DELETE; IMAGE_CLAUSES; IMAGE_EQ_EMPTY; FINITE_EMPTY;
   FINITE_INSERT; FINITE_UNION; FINITE_DELETE; FINITE_SING; FINITE_DIFF; CARD_CLAUSES;
   UNIONS_0; UNIONS_INSERT; INTERS_0; INTERS_INSERT; DISJOINT_INSERT; disjoint_insert';
   disjoint_union_both; UNION_UNIV; INTER_UNIV; SUBSET_UNIV; UNIV_SUBSET; EMPTY_DIFF] @
  map kit_applied_form (ins @ [IN_UNIV; NOT_IN_EMPTY]);;

let kit_hol4_default_groups =
  ["S09a",[WORD_SHL_ZERO; WORD_USHR_ZERO; WORD_ISHR_ZERO; WORD_ROR_ZERO; WORD_ROL_ZERO;
           INT_OF_NUM_EQ; INT_OF_NUM_LE; INT_OF_NUM_LT];
   "S09d",[GEN_ALL (CONJUNCT1 list_of_seq)];
   "S09e",[NOT_IMP];
   "S09g",[IN_SET_OF_LIST];
   "S10a",[injectivity "char"];
   "A05b",kit_hol4_arith_rewrites;
   (* EM: HOL4's EXCLUDED_MIDDLE and EXCLUDED_MIDDLE' (bool_ss, BOOL_ss)   *)
   "EM",[EXCLUDED_MIDDLE; TAUT `!t. ~t \/ t`];
   "PSET",kit_hol4_pset_rewrites];;

let kit_hol4_default_rewrites = flat (map snd kit_hol4_default_groups);;

(* ------------------------------------------------------------------------- *)
(* HOL4 mode: HOL4's UNWIND_FORALL_CONV (simp/src/Unwind.sml; UNWIND_ss of   *)
(* bool_ss).  The outermost variable x of !x y1 .. yk. body is eliminated    *)
(* when body has, in a negative position (a conjunct of an antecedent of its *)
(* chain of implications, of a negated conjunction, or a negated disjunct), *)
(* an equation x = t or t = x (x not free in t), or x or ~x for a boolean x *)
(* (the values T and F): the result is !y1 .. yk. body' with that conjunct  *)
(* removed and t for x.  HOL Light's FORALL_UNWIND_CONV, tried first, looks *)
(* at the first antecedent only, for equations only.                         *)
(* ------------------------------------------------------------------------- *)

let kit_hol4_unwind_forall_conv : conv =
  let tt = `T` and ff = `F` in
  let rec neg acc t =
    if is_conj t then let c1,c2 = dest_conj t in neg (neg acc c2) c1 else t :: acc in
  let rec pos acc t =
    if is_disj t then let d1,d2 = dest_disj t in pos (pos acc d2) d1
    else if is_neg t then neg acc (rand t)
    else if is_imp t then let h,c = dest_imp t in neg (pos acc c) h
    else acc in
  (* HOL4's check_var: the value that the conjunct c gives to x *)
  let value x c =
    if is_eq c then
      let a,b = dest_eq c in
      if (is_var a && vfree_in a b) || (is_var b && vfree_in b a) then None
      else if a = x then Some b else if b = x then Some a else None
    else if is_neg c && rand c = x then Some ff
    else if c = x then Some tt
    else None in
  (* HOL4's elim_term: the term with the conjunct c removed (c ==> result   *)
  (* is equivalent to it); None: c does not occur in a negative position;  *)
  (* Some None: the term is ~c                                              *)
  let rec elim_neg c t =
    if is_conj t then
      let c1,c2 = dest_conj t in
      match elim_neg c c1 with
        None -> (match elim_neg c c2 with
                   None -> None
                 | Some None -> Some (Some c1)
                 | Some (Some u) -> Some (Some (mk_conj(c1,u))))
      | Some None -> Some (Some c2)
      | Some (Some u) -> Some (Some (mk_conj(u,c2)))
    else if aconv c t then Some None else None in
  let rec elim c t =
    if is_neg t then
      (match elim_neg c (rand t) with
         None -> None
       | Some None -> Some None
       | Some (Some u) -> Some (Some (mk_neg u)))
    else if is_imp t then
      let h,b = dest_imp t in
      match elim_neg c h with
        None -> (match elim c b with
                   None -> None
                 | Some None -> Some (Some (mk_neg h))
                 | Some (Some u) -> Some (Some (mk_imp(h,u))))
      | Some None -> Some (Some b)
      | Some (Some u) -> Some (Some (mk_imp(u,b)))
    else if is_disj t then
      let d1,d2 = dest_disj t in
      match elim c d1 with
        None -> (match elim c d2 with
                   None -> None
                 | Some None -> Some (Some d1)
                 | Some (Some u) -> Some (Some (mk_disj(d1,u))))
      | Some None -> Some (Some d2)
      | Some (Some u) -> Some (Some (mk_disj(u,d2)))
    else None in
  (* |- body <=> (c ==> rest), proved on the propositional skeleton (atoms  *)
  (* as variables p0 .. pk), by cases on the atom of c; cached by skeleton  *)
  let skel_cache = Hashtbl.create 100 in
  let prop_equiv body c rest =
    let atoms = ref [] in
    let rec sk t =
      if is_conj t || is_disj t || is_imp t then
        let op,_ = strip_comb t in mk_comb(mk_comb(op,sk (lhand t)),sk (rand t))
      else if is_neg t then mk_neg (sk (rand t))
      else if t = tt || t = ff then t
      else
        try snd (find (fun (a,_) -> aconv a t) !atoms) with Failure _ ->
          let p = mk_var("p" ^ string_of_int (length !atoms),bool_ty) in
          atoms := (t,p) :: !atoms; p in
    let sbody = sk body in
    let sc = sk c in
    let srest = sk rest in
    let goal = mk_eq(sbody,mk_imp(sc,srest)) in
    let sth =
      try Hashtbl.find skel_cache goal with Not_found ->
        let q = if is_neg sc then rand sc else sc in
        let th = prove(goal, BOOL_CASES_TAC q THEN REWRITE_TAC[]) in
        Hashtbl.replace skel_cache goal th; th in
    INST (map (fun (a,p) -> (a,p)) !atoms) sth in
  let onepoint = map (fun t -> GEN_REWRITE_CONV I [t])
    [MESON[] `(!x:A. x = a ==> q x) <=> q a`; MESON[] `(!x:A. a = x ==> q x) <=> q a`;
     prove(`(!x. x ==> q x) <=> q T`, REWRITE_TAC[FORALL_BOOL_THM]);
     prove(`(!x. ~x ==> q x) <=> q F`, REWRITE_TAC[FORALL_BOOL_THM])] in
  fun tm ->
    let vs,body = strip_forall tm in
    if vs = [] then failwith "kit_hol4_unwind_forall_conv" else
    let x = hd vs and ys = tl vs in
    if mem x ys then failwith "kit_hol4_unwind_forall_conv" else
    let c = try find (fun c -> value x c <> None) (pos [] body)
              with Failure _ -> failwith "kit_hol4_unwind_forall_conv" in
    let rest = match elim c body with
        Some (Some u) -> u
      | Some None -> ff
      | None -> failwith "kit_hol4_unwind_forall_conv" in
    (* !x ys. body <=> !ys x. body *)
    let tm2 = list_mk_forall(ys @ [x],body) in
    let th1 = if ys = [] then REFL tm else
              IMP_ANTISYM_RULE (DISCH tm (GENL (ys @ [x]) (SPECL vs (ASSUME tm))))
                               (DISCH tm2 (GENL vs (SPECL (ys @ [x]) (ASSUME tm2)))) in
    (* !x. body <=> !x. c ==> rest <=> rest[t/x] *)
    let th2 = MK_FORALL x (prop_equiv body c rest) in
    let th3 = tryfind (fun cnv -> cnv (rand (concl th2))) onepoint in
    let th4 = TRANS th2 (CONV_RULE (RAND_CONV (TRY_CONV BETA_CONV)) th3) in
    TRANS th1 (itlist MK_FORALL ys th4);;

(* HOL4 mode: values of type :1 are one (HOL4's oneTheory one [simp], a     *)
(* rewrite !v:1. v = one: HOL4's simplifier keeps rewrites with a bare      *)
(* variable on the left when it is not boolean)                             *)
let kit_unit_conv : conv =
  let one_tm = `one` and one_ty = `:1` in
  fun tm -> if type_of tm = one_ty && not (tm = one_tm) then ISPEC tm one
            else failwith "kit_unit_conv";;

(* HOL4 mode: HOL4's ABBREV_ss (in srw_ss): an Abbrev (v = t) is simplified *)
(* only in t (Abbrev_CONG), and a malformed one (not v = t, or t a variable) *)
(* is unwrapped and flipped (markerLib's TIDY_ABBREV_CONV)                  *)
let kit_abbrev_cong =
  let memo = ref None in
  let v = mk_var("v",aty) and r1 = mk_var("r1",aty) and r2 = mk_var("r2",aty) in
  let eq_v = mk_comb(`(=):A->A->bool`,v) in
  fun () -> match !memo with Some th -> th | None ->
    let ab = mk_const("Abbrev",[]) in
    let eq = mk_eq(r1,r2) in
    let th = DISCH eq (AP_TERM ab (AP_TERM eq_v (ASSUME eq))) in
    memo := Some th; th;;

let kit_tidy_abbrev_conv : conv = fun tm ->
  if not (kit_is_abbrev tm) then failwith "kit_tidy_abbrev_conv" else
  let p = rand tm in
  let malformed = not (is_eq p) || not (is_var (lhs p)) || is_var (rhs p) in
  if not malformed then failwith "kit_tidy_abbrev_conv" else
  let th = SPEC p (kit_abbrev_def ()) in
  if is_eq p then TRANS th (ISPECL [lhs p; rhs p] EQ_SYM_EQ) else th;;

(* ------------------------------------------------------------------------- *)
(* The registry.                                                             *)
(*                                                                           *)
(* Global part: the kit's basic rewrites and the theorems of every datatype  *)
(* and record (they only mention their own constants).  File part: what a    *)
(* file registers with cake_add_simps (HOL4's [simp]) is used by the files   *)
(* that load it with needs (directly or not), as HOL4's srw_ss follows the   *)
(* ancestry of a theory; so a file's simpset does not depend on what other   *)
(* files happen to be loaded in the same session.  Outside the loading of a  *)
(* file (interactive work), the simpset is that of the file named by         *)
(* cake_begin "path.ml" (its needs closure), or else all registrations.      *)
(* ------------------------------------------------------------------------- *)

let cake_simp_thms = ref ([]:thm list);;          (* the global part *)

let cake_base_ss () =
  let numconvs =
    [`m + n:num`; `m * n:num`; `m - n:num`; `SUC n`; `m EXP n`;
     `m DIV n`; `m MOD n`; `m < n:num`; `m <= n:num`; `m > n:num`;
     `m >= n:num`; `m:num = n`; `PRE n`; `EVEN n`; `ODD n`] in
  (* conversions in a simpset must fail (not return x = x) when they do not *)
  (* apply, or the simplifier loops: hence CHANGED_CONV                     *)
  let ss0 = itlist (fun k ss -> ss_of_conv k (CHANGED_CONV NUM_RED_CONV) ss)
                   numconvs (cake_basic_ss []) in
  let ss0 = ss_of_conv `?x:A. P x` (CHANGED_CONV UNWIND_CONV) ss0 in
  ss_of_conv `!x:A. P x` (CHANGED_CONV FORALL_UNWIND_CONV) ss0;;

let cake_global_ss = ref (cake_basic_ss []);;

(* HOL4 mode: the base simpset is cake_base_ss with HOL4's rewrite maker,   *)
(* HOL4's unwinding, the values of type :1, the rewrites of                 *)
(* kit_hol4_default_rewrites and, once the constants exist, CHR numerals    *)
(* and HOL4's Abbrev (ABBREV_ss)                                            *)
let kit_hol4_avail () = (kit_const_exists "CHR", kit_const_exists "Abbrev");;

let kit_hol4_base_ss =
  (* the keys made once, so that later constants cannot capture their names *)
  let forall_key = `!x:A. P x` and unit_key = `x:1` in
  let n_var = mk_var("n",`:num`) and p_var = mk_var("p",bool_ty) in
  fun () ->
  let ss = ss_of_maker (kit_hol4_mk_rewrites false) (cake_base_ss ()) in
  let ss = if kit_hol4 "S07" then ss_of_conv forall_key kit_hol4_unwind_forall_conv ss
           else ss in
  let ss = if kit_hol4 "S09c" then ss_of_conv unit_key kit_unit_conv ss else ss in
  let chr,abb = kit_hol4_avail () in
  let ss = if chr && kit_hol4 "CL1b"
           then ss_of_conv (mk_comb(mk_const("CHR",[]),n_var)) CAKE_CHR_CONV ss else ss in
  (* HOL4's ABBREV_ss: Abbrev_CONG and TIDY_ABBREV_CONV (the folding rewrite *)
  (* of an Abbrev assumption is the rewrite maker's, as in HOL4); not in a   *)
  (* file that called diminish_srw_ss ["ABBREV"]                            *)
  let ss = if abb && kit_hol4 "R05b" && kit_hol4 "ABBREV" then
             let ss1 = ss_of_conv (mk_comb(mk_const("Abbrev",[]),p_var)) kit_tidy_abbrev_conv ss in
             (* ABBC: Abbrev_CONG as a strict congruence (only t of Abbrev   *)
             (* (v = t) is simplified, else the Abbrev is left as it is), as *)
             (* HOL4's congruences                                           *)
             if kit_hol4 "ABBC" then
               let Simpset(net,prover,provers,rewmaker) = ss1 in
               let rule = kit_abbrev_cong () in
               let cnv tm = let th = GEN_PART_MATCH (lhand o rand) rule tm in
                            kit_hol4_touch "ABBC"; th in
               Simpset(enter [] (lhs (rand (concl rule)),(5,cnv)) net,prover,provers,rewmaker)
             else ss_of_congs [kit_abbrev_cong ()] ss1
           else ss in
  (* SIZE: the size definition of every datatype, as HOL4's srw_ss has them *)
  (* (TypeBase); those of later types are added by kit_sync_size_defs       *)
  let ss = if kit_hol4 "SIZE" then ss_of_thms (!the_size_defs) ss else ss in
  ss_of_thms (flat (map (fun (id,l) -> if kit_hol4 id then l else []) kit_hol4_default_groups)) ss;;

(* HOL4 mode: a global simpset and a cache of context simpsets for each set *)
(* of switched-off items (kit_hol4_off; normally only the empty set)        *)
type kit_hol4_cfg_ss =
  { cfg_avail : (bool * bool) ref;
    cfg_global : simpset ref;
    cfg_cache : (string * simpset * thm list list) list ref;
    cfg_sizes : thm list ref };;   (* the_size_defs as last added (SIZE) *)

let kit_hol4_cfgs = ref ([] : (string list * kit_hol4_cfg_ss) list);;

(* files being loaded (innermost first), their needs, their registrations *)

let cake_loading = ref ([] : string list);;
let cake_file_deps = ref ([] : (string * string list) list);;
let cake_simp_buckets = ref ([] : (string * thm list) list);;
let cake_context = ref (None : string option);;   (* set by cake_begin *)

(* simpsets per context ("*" = everything), built lazily, each with the    *)
(* registrations made since it was last used (newest first): a cached     *)
(* simpset is brought up to date only when it is used again, so a          *)
(* registration costs no ss_of_thms per cached simpset (each cached simpset *)
(* of a session with all the semantics got the theorems of every new type); *)
(* the additions are made in the same order as before, so the simpset is   *)
(* the same                                                                  *)
let cake_ss_cache = ref ([] : (string * simpset * thm list list) list);;

(* the files named by the needs lines of a file (on the load path); a needs  *)
(* line naming a file that is not on the load path is skipped with a         *)
(* warning (otherwise file_on_path's Not_found would escape mapfilter and  *)
(* the whole list would be empty, so that cake_begin on a file whose       *)
(* prerequisites are partly unwritten would give only the global simps)    *)
let read_needs_lines file =
  try
    let ic = open_in file in
    let n = in_channel_length ic in
    let s = really_input_string ic n in
    close_in ic;
    let ls = String.split_on_char '\n' s in
    mapfilter (fun l ->
        let l = String.trim l in
        if String.length l > 7 && String.sub l 0 7 = "needs \"" then
          let k = try String.index_from l 7 '"' with Not_found -> failwith "" in
          let f = String.sub l 7 (k - 7) in
          try file_on_path (!load_path) f with Not_found ->
            (warn true (file ^ ": needs \"" ^ f ^ "\": no such file on the load path " ^
                        "(left out of its simpset closure)");
             failwith "")
        else failwith "") ls
  with _ -> [];;

let rec cake_file_closure f acc =
  if mem f acc then acc else
  let ds = try assoc f (!cake_file_deps) with Failure _ -> [] in
  itlist cake_file_closure ds (f::acc);;

(* the closures as sets, kept until cake_file_deps changes (cake_begin and  *)
(* needs call kit_deps_changed): cake_add_simps asks whether the new file  *)
(* is in the closure of every cached simpset, and computing them again at  *)
(* each call took 0.1 s per call with 157 cached simpsets (22 s of          *)
(* candle_kernel_perms' 83 s).  The same sets as cake_file_closure.        *)
let kit_closure_memo = (Hashtbl.create 200 : (string, (string, unit) Hashtbl.t) Hashtbl.t);;
let kit_deps_table = ref (None : (string, string list) Hashtbl.t option);;

let kit_deps_changed () =
  Hashtbl.reset kit_closure_memo; kit_deps_table := None;;

let kit_closure_set (k:string) : (string, unit) Hashtbl.t =
  try Hashtbl.find kit_closure_memo k with Not_found ->
  let deps = match !kit_deps_table with
      Some t -> t
    | None -> let t = Hashtbl.create 1000 in
              List.iter (fun (g,ds) -> if not (Hashtbl.mem t g) then Hashtbl.add t g ds)
                        (!cake_file_deps);
              kit_deps_table := Some t; t in
  let seen = Hashtbl.create 100 in
  let rec go f =
    if not (Hashtbl.mem seen f) then
      (Hashtbl.add seen f ();
       List.iter go (try Hashtbl.find deps f with Not_found -> [])) in
  go k; Hashtbl.add kit_closure_memo k seen; seen;;

let cake_context_key () =
  match !cake_loading with
    f::_ -> f
  | [] -> (match !cake_context with Some f -> f | None -> "*");;

let kit_ss_for_in (cache:(string * simpset * thm list list) list ref) (global:simpset) key =
  match filter (fun (k,_,_) -> k = key) (!cache) with
    (_,ss,[])::_ -> ss
  | (_,ss,pend)::_ ->
      let ss' = itlist ss_of_thms pend ss in
      cache := map (fun (k,_,_ as e) -> if k = key then (k,ss',[]) else e) (!cache);
      ss'
  | [] ->
  let thms =
    if key = "*" then flat (map snd (!cake_simp_buckets))
    else
      let cl = cake_file_closure key [] in
      flat (mapfilter (fun f -> assoc f (!cake_simp_buckets)) cl) in
  let ss = ss_of_thms thms global in
  cache := (key,ss,[]) :: !cache; ss;;

(* built with the items of kit_hol4_off off (the current setting) *)
let kit_rebuild_hol4_cfg (c:kit_hol4_cfg_ss) =
  c.cfg_avail := kit_hol4_avail ();
  c.cfg_sizes := !the_size_defs;
  c.cfg_global := ss_of_thms (!cake_simp_thms) (kit_hol4_base_ss());
  c.cfg_cache := [];;

let kit_hol4_cfg () : kit_hol4_cfg_ss =
  let key = !kit_hol4_off in
  try assoc key !kit_hol4_cfgs with Failure _ ->
    let c = { cfg_avail = ref (false,false); cfg_global = ref (cake_basic_ss []);
              cfg_cache = ref []; cfg_sizes = ref [] } in
    kit_rebuild_hol4_cfg c;
    kit_hol4_cfgs := (key,c) :: !kit_hol4_cfgs; c;;

(* SIZE: the size definitions made since the simpsets of c were built (the  *)
(* datatype package conses them onto the_size_defs) are added to them, as  *)
(* cake_add_global_simps adds a new type's theorems                        *)
let kit_sync_size_defs (c:kit_hol4_cfg_ss) =
  let cur = !the_size_defs and old = !(c.cfg_sizes) in
  if cur != old then
    let rec prefix l =
      if l == old then Some [] else
      match l with
        [] -> None
      | h::t -> (match prefix t with Some p -> Some (h::p) | None -> None) in
    match prefix cur with
      Some news ->
        c.cfg_sizes := cur;
        if kit_hol4 "SIZE" then
          (c.cfg_global := ss_of_thms news (!(c.cfg_global));
           c.cfg_cache := map (fun (k,ss,p) -> k,ss,news::p) (!(c.cfg_cache)))
    | None -> kit_rebuild_hol4_cfg c;;

(* HOL4's diminish_srw_ss (BasicProvers): the fragments named are removed   *)
(* from the simpset of the file being loaded (or of the file named by       *)
(* cake_begin), from then on; HOL4's fragment names: "ABBREV" (ABBREV_ss:   *)
(* the Abbrev congruence and TIDY_ABBREV_CONV; the folding rewrite of an    *)
(* Abbrev assumption is the rewrite maker's and stays, as in HOL4), and     *)
(* "NORMEQ" (accepted: HOL4's NORMEQ_ss is not in the kit's simpset); other *)
(* names fail (HOL4 raises an exception when no fragment is removed).  HOL  *)
(* mode only: the legacy mode has no such fragment.                         *)
let kit_diminished = ref ([] : (string * string list) list);;

let kit_srw_fragments = ["ABBREV","ABBREV"; "NORMEQ",""];;

let diminish_srw_ss (names:string list) : unit =
  let ids = map (fun n -> try assoc n kit_srw_fragments with Failure _ ->
                   failwith ("diminish_srw_ss: the kit's simpset has no fragment " ^ n))
                names in
  let ids = filter (fun i -> i <> "") ids in
  let f = match !cake_loading with
      f::_ -> f
    | [] -> (match !cake_context with Some f -> f | None -> "*") in
  let old = try assoc f !kit_diminished with Failure _ -> [] in
  kit_diminished := (f,sort (<) (setify (ids @ old))) ::
                    filter (fun (g,_) -> g <> f) !kit_diminished;;

(* the simpset of a context, in the current mode (in HOL4 mode, built again *)
(* when CHR or Abbrev has been defined since; a diminished file's simpset   *)
(* is that of the configuration with its fragments off)                     *)
let cake_ss_for key =
  if kit_hol4_mode () then
    let get () =
      let c = kit_hol4_cfg () in
      (if kit_hol4_avail () <> !(c.cfg_avail) then kit_rebuild_hol4_cfg c);
      kit_sync_size_defs c;
      kit_ss_for_in c.cfg_cache (!(c.cfg_global)) key in
    match (try assoc key !kit_diminished with Failure _ -> []) with
      [] -> get ()
    | ids -> cake_with_hol4_off ids get
  else kit_ss_for_in cake_ss_cache (!cake_global_ss) key;;

(* the simpset of the current context *)
let cake_active_ss () = cake_ss_for (cake_context_key());;

(* kept for compatibility: the current simpset as a reference *)
let cake_ss = ref (cake_basic_ss []);;

let cake_rebuild_ss () =
  cake_global_ss := ss_of_thms (!cake_simp_thms) (cake_base_ss());
  cake_ss_cache := [];
  (* the HOL4-mode simpsets: made again when next used *)
  kit_hol4_cfgs := [];;

(* global registration (datatypes, records): every cached simpset grows    *)
(* (when it is next used)                                                   *)

let cake_add_global_simps thl =
  cake_simp_thms := thl @ !cake_simp_thms;
  cake_global_ss := ss_of_thms thl (!cake_global_ss);
  cake_ss_cache := map (fun (k,ss,p) -> k,ss,thl::p) (!cake_ss_cache);
  List.iter (fun (_,c) ->
               c.cfg_global := ss_of_thms thl (!(c.cfg_global));
               c.cfg_cache := map (fun (k,ss,p) -> k,ss,thl::p) (!(c.cfg_cache)))
            !kit_hol4_cfgs;;

(* registration by a file (HOL4 [simp]) *)

let cake_add_simps thl =
  let f = match !cake_loading with f::_ -> f
          | [] -> (match !cake_context with Some f -> f | None -> "*") in
  let old = try assoc f (!cake_simp_buckets) with Failure _ -> [] in
  cake_simp_buckets := (f,thl @ old) ::
                       filter (fun (g,_) -> g <> f) (!cake_simp_buckets);
  (* the caches that see f: f itself, "*", and anything being loaded *)
  let update cache =
    cache := mapfilter (fun (k,ss,p) ->
                 if k = f || k = "*" then (k,ss,thl::p)
                 else if mem k (!cake_loading) then failwith ""
                 else if Hashtbl.mem (kit_closure_set k) f then failwith ""
                 else (k,ss,p)) (!cache) in
  update cake_ss_cache; List.iter (fun (_,c) -> update c.cfg_cache) !kit_hol4_cfgs;;

(* remove registered rewrites (by conclusion), everywhere *)
let cake_del_simps thl =
  let keep th = not (exists (equals_thm th) thl) in
  cake_simp_thms := filter keep (!cake_simp_thms);
  cake_simp_buckets := map (fun (f,l) -> f,filter keep l) (!cake_simp_buckets);
  cake_rebuild_ss();;

(* interactive work on a file: use the simpset of its needs closure *)

let cake_begin file =
  (* the file need not exist yet: then it is file in the src directory *)
  let f = try file_on_path (!load_path) file
          with Not_found -> Filename.concat cakeml_src_dir file in
  cake_file_deps := (f,read_needs_lines f) ::
                    filter (fun (g,_) -> g <> f) (!cake_file_deps);
  kit_deps_changed ();
  cake_context := Some f;
  cake_ss_cache := filter (fun (k,_,_) -> k <> f) (!cake_ss_cache);
  List.iter (fun (_,c) -> c.cfg_cache := filter (fun (k,_,_) -> k <> f) (!(c.cfg_cache)))
            !kit_hol4_cfgs;;

let cake_end () = cake_context := None;;

(* Replaces HOL Light's needs (the same loading): it records the file being  *)
(* loaded and its needs lines, for the file-scoped simpsets above            *)

let needs s =
  let s' = file_on_path (!load_path) s in
  let fileid = (Filename.basename s',Digest.file s') in
  if List.mem fileid (!loaded_files) then needs s else
  begin
    cake_file_deps := (s',read_needs_lines s') ::
                      filter (fun (g,_) -> g <> s') (!cake_file_deps);
    kit_deps_changed ();
    cake_loading := s' :: !cake_loading;
    (try needs s with e -> (cake_loading := tl (!cake_loading); raise e));
    cake_loading := tl (!cake_loading)
  end;;

(* the case theorems of every datatype known so far, and those of each new
   datatype as it is made *)

let cake_register_type_simps tyname =
  let ci = case_info_of_tyname tyname in
  cake_add_global_simps (ci.ci_def :: ci.ci_distinct @ ci.ci_inject);;

let () =
  cake_simp_thms := cake_basic_rewrites @ all_case_rewrites();
  cake_rebuild_ss();;

let cake_type s =
  let res = cake_type s in
  do_list cake_register_type_simps (!cake_last_types);
  res;;

(* ------------------------------------------------------------------------- *)
(* The bijections of an enumeration type with 0 .. k-1 (HOL4's Datatype      *)
(* makes them for every type whose constructors are all nullary;             *)
(* EnumType.sml).  cake_enum_bijections "ty" defines ty2num (ty2num C_i = i, *)
(* constructors in the order of the type's specification) and num2ty         *)
(* (num2ty n = C_n for n < k; ARB otherwise, unspecified as in HOL4), and    *)
(* returns HOL4's theorems by name: ty2num_thm, num2ty_thm, ty2num_11,       *)
(* num2ty_11, ty2num_ONTO, num2ty_ONTO, num2ty_ty2num, ty2num_num2ty,        *)
(* ty_EQ_ty, and num2ty_def; ty2num_thm and num2ty_thm are added to the      *)
(* simpset, as HOL4's TypeBase does.  Not automatic (opt-in): files that     *)
(* define such functions themselves (ag32) keep working.                   *)
(*   let funcT_enum = cake_enum_bijections "funcT";;                         *)
(*   let funcT2num_11 = assoc "funcT2num_11" funcT_enum;;                    *)
(* ------------------------------------------------------------------------- *)

(* r < k (k a numeral) as r = k-1 \/ .. \/ r = 0 \/ F                        *)
let kit_lt_numeral_cases_conv =
  let lt0,ltsuc = CONJ_PAIR LT in
  let step t =
    let l,r = dest_binop `(<):num->num->bool` t in
    if not (is_numeral r) then failwith "kit_lt_numeral_cases_conv" else
    if dest_numeral r =/ num_0 then REWR_CONV lt0 t
    else (RAND_CONV num_CONV THENC REWR_CONV ltsuc) t in
  REPEATC (CHANGED_CONV (ONCE_DEPTH_CONV step)) THENC REWRITE_CONV[];;

let cake_enum_bijections (tyname:string) : (string * thm) list =
  let ci = try case_info_of_tyname tyname
           with Failure _ -> failwith ("cake_enum_bijections: no datatype " ^ tyname) in
  let pats = ci.ci_pats in
  if pats = [] || exists (fun (vs,_) -> vs <> []) pats then
    failwith ("cake_enum_bijections: " ^ tyname ^ " is not an enumeration") else
  let cs = map snd pats in
  let ty = type_of (hd cs) in
  if tyvars ty <> [] then failwith ("cake_enum_bijections: " ^ tyname ^ " is polymorphic") else
  let k = length cs in
  let repn = tyname ^ "2num" and absn = "num2" ^ tyname in
  if can get_const_type repn || can get_const_type absn then
    failwith ("cake_enum_bijections: " ^ repn ^ " or " ^ absn ^ " is already a constant") else
  let numty = `:num` in
  let nums = map mk_small_numeral (0--(k-1)) in
  let _,_,rth = assoc tyname (!inductive_type_store) in
  let repv = mk_var(repn,mk_fun_ty ty numty) in
  let rep_thm = kit_new_recursive_definition rth
                  (list_mk_conj (map2 (fun c n -> mk_eq(mk_comb(repv,c),n)) cs nums)) in
  let rep = fst(strip_comb(lhs(hd(conjuncts(concl rep_thm))))) in
  let absv = mk_var(absn,mk_fun_ty numty ty) and n = mk_var("n",numty) in
  let chain = itlist2 (fun c i acc -> mk_cond(mk_eq(n,i),c,acc)) cs nums
                      (mk_const("ARB",[ty,aty])) in
  let abs_def = new_definition (mk_eq(mk_comb(absv,n),chain)) in
  let abs = fst(strip_comb(lhs(snd(strip_forall(concl abs_def))))) in
  let k_tm = mk_small_numeral k in
  let a = mk_var("a",ty) and a' = mk_var("a'",ty)
  and r = mk_var("r",numty) and r' = mk_var("r'",numty) in
  let rep_a = mk_comb(rep,a) and abs_r = mk_comb(abs,r) in
  let lt x = mk_binop `(<):num->num->bool` x k_tm in
  let cases_tac = GEN_TAC THEN
    STRUCT_CASES_TAC (SPEC a ci.ci_nchotomy) in
  let abs_thm = prove
   (list_mk_conj (map2 (fun c i -> mk_eq(mk_comb(abs,i),c)) cs nums),
    REWRITE_TAC[abs_def] THEN CONV_TAC(DEPTH_CONV NUM_EQ_CONV) THEN REWRITE_TAC[]) in
  let abs_rep = prove
   (mk_forall(a,mk_eq(mk_comb(abs,rep_a),a)),
    cases_tac THEN REWRITE_TAC[rep_thm; abs_thm]) in
  let rep_lt = prove
   (mk_forall(a,lt rep_a),
    cases_tac THEN REWRITE_TAC[rep_thm] THEN CONV_TAC NUM_REDUCE_CONV) in
  let rep_11 = prove
   (list_mk_forall([a;a'],mk_eq(mk_eq(rep_a,mk_comb(rep,a')),mk_eq(a,a'))),
    REPEAT GEN_TAC THEN EQ_TAC THENL
     [DISCH_THEN(MP_TAC o AP_TERM abs) THEN REWRITE_TAC[abs_rep];
      DISCH_THEN SUBST1_TAC THEN REFL_TAC]) in
  let eq_ty = prove
   (list_mk_forall([a;a'],mk_eq(mk_eq(a,a'),mk_eq(rep_a,mk_comb(rep,a')))),
    REWRITE_TAC[rep_11]) in
  let rep_abs = prove
   (mk_forall(r,mk_eq(lt r,mk_eq(mk_comb(rep,abs_r),r))),
    GEN_TAC THEN EQ_TAC THENL
     [CONV_TAC(LAND_CONV kit_lt_numeral_cases_conv) THEN
      DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
      REWRITE_TAC[abs_thm; rep_thm];
      DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[rep_lt]]) in
  let abs_11 = prove
   (list_mk_forall([r;r'],mk_imp(lt r,mk_imp(lt r',
      mk_eq(mk_eq(abs_r,mk_comb(abs,r')),mk_eq(r,r'))))),
    REPEAT GEN_TAC THEN REWRITE_TAC[rep_abs] THEN REPEAT DISCH_TAC THEN EQ_TAC THENL
     [DISCH_THEN(MP_TAC o AP_TERM rep) THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN REFL_TAC]) in
  let rep_onto = prove
   (mk_forall(r,mk_eq(lt r,mk_exists(a,mk_eq(r,rep_a)))),
    GEN_TAC THEN EQ_TAC THENL
     [DISCH_TAC THEN EXISTS_TAC abs_r THEN ASM_MESON_TAC[rep_abs];
      STRIP_TAC THEN ASM_REWRITE_TAC[rep_lt]]) in
  let abs_onto = prove
   (mk_forall(a,mk_exists(r,mk_conj(mk_eq(a,abs_r),lt r))),
    GEN_TAC THEN EXISTS_TAC rep_a THEN REWRITE_TAC[abs_rep; rep_lt]) in
  cake_add_global_simps [rep_thm; abs_thm];
  [repn ^ "_thm",rep_thm; absn ^ "_thm",abs_thm; repn ^ "_11",rep_11; absn ^ "_11",abs_11;
   repn ^ "_ONTO",rep_onto; absn ^ "_ONTO",abs_onto; absn ^ "_" ^ repn,abs_rep;
   repn ^ "_" ^ absn,rep_abs; tyname ^ "_EQ_" ^ tyname,eq_ty; absn ^ "_def",abs_def];;

(* ------------------------------------------------------------------------- *)
(* Conversions and rules.                                                    *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* DECIDE_TAC (HOL4 decide_tac): ARITH_TAC with the arithmetic assumptions   *)
(* only (boolean combinations of num relations), first those that share an  *)
(* atom with the goal (transitively), then, if that fails, all of them.     *)
(* ------------------------------------------------------------------------- *)

let kit_num_rel tm =
  (is_eq tm || (try mem (fst(dest_const(rator(rator tm)))) ["<"; "<="; ">"; ">="]
                with Failure _ -> false)) &&
  (try type_of (lhand tm) = kit_num_ty with Failure _ -> false);;

let rec kit_is_arith tm =
  if is_neg tm then kit_is_arith (rand tm)
  else if is_conj tm || is_disj tm || is_imp tm then
    kit_is_arith (lhand tm) && kit_is_arith (rand tm)
  else if is_eq tm && type_of (lhand tm) = bool_ty then
    kit_is_arith (lhand tm) && kit_is_arith (rand tm)
  else kit_num_rel tm;;

(* the atoms of an arithmetic formula: its maximal subterms of type num that *)
(* are not sums, differences, products, SUC, PRE or numerals                 *)
let kit_arith_atoms =
  let ops = ["+"; "-"; "*"; "SUC"; "PRE"; "NUMERAL"; "BIT0"; "BIT1"; "_0"] in
  let rec num_atoms tm acc =
    if is_numeral tm then acc else
    let f,args = strip_comb tm in
    if is_const f && mem (fst(dest_const f)) ops then itlist num_atoms args acc
    else insert tm acc in
  let rec go tm acc =
    if is_neg tm then go (rand tm) acc
    else if is_conj tm || is_disj tm || is_imp tm || (is_eq tm && type_of (lhand tm) = bool_ty)
    then go (lhand tm) (go (rand tm) acc)
    else if is_comb tm && is_comb (rator tm) then num_atoms (lhand tm) (num_atoms (rand tm) acc)
    else acc in
  fun tm -> go tm [];;

(* the facts that share an atom with the goal, directly or through others *)
let kit_relevant_facts (goal:term) (facts:thm list) =
  let tagged = map (fun th -> th,kit_arith_atoms (concl th)) facts in
  let rec close atoms chosen rest =
    let new_,rest' = partition (fun (_,ats) -> exists (fun a -> mem a atoms) ats) rest in
    if new_ = [] then chosen else
    close (itlist (fun (_,ats) acc -> union ats acc) new_ atoms) (chosen @ new_) rest' in
  map fst (close (kit_arith_atoms goal) [] tagged);;

let DECIDE_TAC : tactic = fun (asl,w as g) ->
  let facts = filter (kit_is_arith o concl) (map snd asl) in
  let rel = kit_relevant_facts w facts in
  let with_facts fs = MAP_EVERY MP_TAC fs THEN ARITH_TAC in
  if length rel = length facts then with_facts facts g else
  (with_facts rel ORELSE with_facts facts) g;;

(* ------------------------------------------------------------------------- *)
(* ARITH_ss (HOL4 ARITH_ss, for the easy cases): a marker theorem; any kit   *)
(* simplification tactic given it in its list (SIMP[ARITH_ss], FS, RFS, GVS, *)
(* RW, CAKE_SIMP_CONV, ...) also                                             *)
(*  - decides relations of num (<, <=, =, >, >=) by linear arithmetic, with  *)
(*    the arithmetic facts of the context that share an atom with them       *)
(*    (assumptions and antecedents; at most kit_arith_max_facts of them);    *)
(*    the results, also failures, are cached;                                *)
(*  - cancels numerals in a subtraction: (m + n + 1) - 1 = m + n;            *)
(*  - rewrites m < n - p to m + p < n;                                       *)
(*  - in HOL4 mode, also normalises linear sums (as ARITH_LIN_ss, below).    *)
(* Without the marker nothing changes.  The decision is made through the    *)
(* simplifier's conditional rewriting: m < n ==> (m < n <=> T) and           *)
(* ~(m < n) ==> (m < n <=> F), with the conditions guarded by ARITH_COND     *)
(* (the identity) and proved by an arithmetic prover that holds the context  *)
(* (never by simplification, which would apply the same rewrites again).    *)
(* ------------------------------------------------------------------------- *)

let ARITH_ss = CONJUNCT1 (CONJ TRUTH TRUTH);;

let ARITH_COND_DEF = new_definition `ARITH_COND (p:bool) <=> p`;;

let kit_arith_cond_tm = `ARITH_COND`;;

let kit_arith_max_facts = ref 10;;

let kit_arith_cache = (Hashtbl.create 1000 : (term,thm option) Hashtbl.t);;

(* |- p from the facts fs, by ARITH_RULE on fs ==> p (cached, also failures); *)
(* with wide, the exceptions other than Failure that HOL Light's ARITH_RULE  *)
(* raises on some terms are failures too (Match_failure on comparisons of    *)
(* symbolic numerals such as NUMERAL (BIT1 n) < NUMERAL (BIT0 m), calc_num.ml) *)
let kit_arith_attempt (wide:bool) (fs:thm list) (p:term) : thm option =
  let key = itlist (curry mk_imp o concl) fs p in
  let res =
    try Hashtbl.find kit_arith_cache key with Not_found ->
      match (try Some (Some (ARITH_RULE key)) with
               Failure _ -> Some None
             | (Match_failure _ | Invalid_argument _ | Not_found) when wide -> None) with
        Some r ->
          (if Hashtbl.length kit_arith_cache > 50000 then Hashtbl.reset kit_arith_cache);
          Hashtbl.add kit_arith_cache key r; r
      | None -> None in
  match res with
    Some ith -> Some (rev_itlist (fun f th -> MP th f) fs ith)
  | None -> None;;

(* the facts in groups that share no atom (HOL4's connected components,     *)
(* Cache.RCACHE); a fact without atoms is a group of its own                *)
let kit_arith_components (facts:thm list) : thm list list =
  let rec close atoms chosen rest =
    let new_,rest' = partition (fun (_,ats) -> exists (fun a -> mem a atoms) ats) rest in
    if new_ = [] then chosen,rest else
    close (itlist (fun (_,ats) acc -> union ats acc) new_ atoms) (chosen @ new_) rest' in
  let rec comps rest =
    match rest with
      [] -> []
    | (th,ats)::rest' ->
        let chosen,rest'' = if ats = [] then [th,ats],rest' else close ats [th,ats] rest' in
        map fst chosen :: comps rest'' in
  comps (map (fun th -> th,kit_arith_atoms (concl th)) facts);;

(* HOL4 mode (A04): the most facts given to ARITH_RULE in one attempt after *)
(* the first one failed                                                     *)
let kit_arith_all_facts = ref 30;;

let kit_arith_false_tm = `F`;;

(* |- p from facts (the context), by ARITH_RULE on the relevant facts; HOL4 *)
(* mode (A04): HOL4's ARITH_ss gives its decision procedure every           *)
(* arithmetic fact of the context (numSimps CTXT_ARITH, through             *)
(* Cache.RCACHE: the facts that share atoms with p, then a contradiction    *)
(* among each group of the others), so when the first attempt fails, all   *)
(* the facts that share atoms with p are tried (if they were more than     *)
(* kit_arith_max_facts), then each group of the others for F; such a       *)
(* contradiction proves p but not ~p, so that a relation becomes T (HOL4's *)
(* CTXT_ARITH tries the relation before its negation).  These attempts use  *)
(* the facts of HOL4's arithmetic context (numSimps is_arith_thm: a theorem  *)
(* with hypotheses, or without free variables; so not a rule of the        *)
(* tactic's list with pattern variables)                                    *)
let kit_arith_decide (facts:thm list) (p:term) : thm =
  let rel0 = kit_relevant_facts p facts in
  let rel = if length rel0 > !kit_arith_max_facts
            then fst (chop_list (!kit_arith_max_facts) rel0) else rel0 in
  match kit_arith_attempt false rel p with
    Some th -> th
  | None ->
      if length rel = length facts || not (kit_hol4 "A04") then failwith "kit_arith_decide" else
      let ctx th = not (hyp th = []) || frees (concl th) = [] in
      let cap l = if length l > !kit_arith_all_facts
                  then fst (chop_list (!kit_arith_all_facts) l) else l in
      let rel1 = if length rel0 > length rel then filter ctx rel0 else [] in
      let others = if is_neg p then [] else
                   filter (fun th -> ctx th && not (exists (fun r -> r == th) rel0)) facts in
      if rel1 = [] && others = [] then failwith "kit_arith_decide" else
      (kit_hol4_touch "A04";
       match (if rel1 = [] then None else kit_arith_attempt true (cap rel1) p) with
         Some th -> th
       | None ->
           let rec contra cs =
             match cs with
               [] -> failwith "kit_arith_decide"
             | c::rest -> (match kit_arith_attempt true (cap c) kit_arith_false_tm with
                             Some fth -> CONTR p fth
                           | None -> contra rest) in
           contra (kit_arith_components others));;

let kit_arith_prover =
  let apply facts tm =
    if not (is_comb tm && rator tm = kit_arith_cond_tm) then failwith "kit_arith_prover" else
    EQ_MP (SYM (SPEC (rand tm) ARITH_COND_DEF)) (kit_arith_decide facts (rand tm))
  and augment facts thl =
    filter (kit_is_arith o concl) (flat (map CONJUNCTS thl)) @ facts in
  mk_prover apply augment [];;

(* the condition prover of an ARITH_ss simpset: ARITH_COND conditions go to *)
(* the arithmetic prover, all others to HOL Light's basic_prover as before   *)
let kit_arith_condition_prover strat (Simpset(_,_,provers,_) as ss) lev tm =
  if is_comb tm && rator tm = kit_arith_cond_tm
  then tryfind (fun pr -> apply_prover pr tm) provers
  else basic_prover strat ss lev tm;;

let kit_arith_ss_rewrites =
  let tac = REWRITE_TAC[ARITH_COND_DEF] in
  map (fun tm -> prove(tm,tac))
   [`!m n:num. ARITH_COND (m < n) ==> (m < n <=> T)`;
    `!m n:num. ARITH_COND (~(m < n)) ==> (m < n <=> F)`;
    `!m n:num. ARITH_COND (m <= n) ==> (m <= n <=> T)`;
    `!m n:num. ARITH_COND (~(m <= n)) ==> (m <= n <=> F)`;
    `!m n:num. ARITH_COND (m = n) ==> (m = n <=> T)`;
    `!m n:num. ARITH_COND (~(m = n)) ==> (m = n <=> F)`;
    `!m n:num. ARITH_COND (m > n) ==> (m > n <=> T)`;
    `!m n:num. ARITH_COND (~(m > n)) ==> (m > n <=> F)`;
    `!m n:num. ARITH_COND (m >= n) ==> (m >= n <=> T)`;
    `!m n:num. ARITH_COND (~(m >= n)) ==> (m >= n <=> F)`] @
  [ARITH_RULE `!m n p:num. m < n - p <=> m + p < n`];;

(* (... + k + ...) - j with numerals k >= j: the sum with k - j for k *)
let kit_sub_numeral_conv tm =
  let a,b = dest_binary "-" tm in
  if not (is_numeral b) || type_of b <> kit_num_ty then failwith "kit_sub_numeral_conv" else
  let summands = striplist (dest_binary "+") a in
  let nums,others = partition is_numeral summands in
  if nums = [] || others = [] then failwith "kit_sub_numeral_conv" else
  let c = itlist (fun t s -> dest_numeral t +/ s) nums (num 0) and k = dest_numeral b in
  if c </ k then failwith "kit_sub_numeral_conv" else
  let r = c -/ k in
  let target = if r =/ num 0 then list_mk_binop `(+):num->num->num` others
               else list_mk_binop `(+):num->num->num` (others @ [mk_numeral r]) in
  ARITH_RULE (mk_eq(tm,target));;

let kit_arith_ss (ss:simpset) : simpset =
  let ss1 = ss_of_conv `m - n:num` kit_sub_numeral_conv (ss_of_thms kit_arith_ss_rewrites ss) in
  ss_of_prover kit_arith_condition_prover (ss_of_provers [kit_arith_prover] ss1);;

(* ------------------------------------------------------------------------- *)
(* ARITH_LIN_ss: ARITH_ss and the normalisation of linear num terms of       *)
(* HOL4's ARITH_ss (numSimps CTXT_ARITH on terms of type num, with           *)
(* lin_of_term and term_of_lin): a sum or difference is put in the normal    *)
(* form (p1 + .. + pk + c) - (n1 + .. + nm), the atoms sorted, like atoms    *)
(* and numerals collected (x + x becomes 2 times x); with no subtraction     *)
(* among its summands always (an identity), with one only when the           *)
(* arithmetic facts of the context prove it (cut-off subtraction):           *)
(* n - 1 + 1 = n under ~(n = 0), a - n + n + m = a + m under n <= a, and     *)
(* k - 1 - (c - 1 - x) and k - (c - x) both (k + x) - c when the context     *)
(* allows.  The normal form of a normal form is itself, so it cannot loop;   *)
(* the proofs are cached (ARITH_RULE).  In HOL4 mode the marker ARITH_ss   *)
(* means the same (HOL4's ARITH_ss normalises sums); in the legacy mode    *)
(* ARITH_ss does not normalise (release 015).                              *)
(* ------------------------------------------------------------------------- *)

let ARITH_LIN_ss = CONJUNCT2 (CONJ TRUTH (CONJ TRUTH TRUTH));;

(* the linear form of a num term: (atom, coefficient) list sorted by atom, *)
(* and a constant; a subtraction gives negative coefficients (HOL4         *)
(* lin_of_term: +, -, numerals, numeral times t; anything else an atom)   *)
(* a numeral NUMERAL n with n not a binary numeral (a variable: rewrite    *)
(* rules about numerals), on which HOL Light's ARITH_RULE can raise          *)
(* Match_failure (calc_num.ml); MULC leaves the products with one alone      *)
let kit_has_symbolic_numeral (tm:term) : bool =
  can (find_term (fun t -> match t with
                             Comb(Const("NUMERAL",_),_) -> not (is_numeral t)
                           | _ -> false)) tm;;

let kit_lin_of_term (tm:term) : (term * num) list * num =
  let add t c l =
    let rec ins l = match l with
        [] -> [t,c]
      | (u,d)::rest -> if u = t then (u,d +/ c)::rest else (u,d)::ins rest in
    ins l in
  let rec go tm sign (l,k) =
    match tm with
      Comb(Comb(Const("+",_),a),b) -> go b sign (go a sign (l,k))
    | Comb(Comb(Const("-",_),a),b) -> go b (minus_num sign) (go a sign (l,k))
    | Comb(Comb(Const("*",_),a),b) when is_numeral a ->
        add b (sign */ dest_numeral a) l,k
    (* HOL4 mode (MULC): t times a numeral is a multiple of t as well (HOL4's *)
    (* MUL_CANON_CONV puts the numeral first)                                *)
    | Comb(Comb(Const("*",_),a),b)
        when is_numeral b && kit_hol4 "MULC" && not (kit_has_symbolic_numeral a) ->
        kit_hol4_touch "MULC"; add a (sign */ dest_numeral b) l,k
    | _ -> if is_numeral tm then l,k +/ (sign */ dest_numeral tm)
           else add tm sign l,k in
  let l,k = go tm (num 1) ([],num 0) in
  sort (fun (a,_) (b,_) -> compare a b < 0) (filter (fun (_,c) -> not (c =/ num 0)) l),k;;

let kit_num_add_tm = `(+):num->num->num` and kit_num_sub_tm = `(-):num->num->num`
and kit_num_mul_tm = `( * ):num->num->num`;;

(* HOL4 term_of_lin: (positive summands + constant) - (negative ones) *)
let kit_term_of_lin ((l,k):(term * num) list * num) : term =
  let mk (t,c) = if c =/ num 1 then t else mk_binop kit_num_mul_tm (mk_numeral c) t in
  let pos = map mk (filter (fun (_,c) -> c >/ num 0) l)
  and neg = map (fun (t,c) -> mk (t,minus_num c)) (filter (fun (_,c) -> c </ num 0) l) @
            (if k </ num 0 then [mk_numeral (minus_num k)] else []) in
  let sum l = end_itlist (mk_binop kit_num_add_tm) l in
  if k >/ num 0 then
    let kt = mk_numeral k in
    if pos = [] then (if neg = [] then kt else mk_binop kit_num_sub_tm kt (sum neg))
    else if neg = [] then sum (pos @ [kt])
    else mk_binop kit_num_sub_tm (sum (pos @ [kt])) (sum neg)
  else if pos = [] then (if neg = [] then kit_num_zero else failwith "kit_term_of_lin")
  else if neg = [] then sum pos
  else mk_binop kit_num_sub_tm (sum pos) (sum neg);;

let kit_lin_cache = (Hashtbl.create 1000 : (term,thm option) Hashtbl.t);;

(* tm = nf, or ARITH_COND (tm = nf) ==> tm = nf if a summand of tm (split *)
(* at +) is a subtraction (proved by the arithmetic prover with the       *)
(* context); fails on a normal form                                       *)
let kit_lin_norm_conv (tm:term) : thm =
  if not (type_of tm = kit_num_ty) then failwith "kit_lin_norm_conv" else
  let nf = kit_term_of_lin (kit_lin_of_term tm) in
  if nf = tm then failwith "kit_lin_norm_conv: normal form" else
  let eq = mk_eq(tm,nf) in
  let has_minus = exists (fun t -> is_comb t && is_comb (rator t) &&
                                   rator (rator t) = kit_num_sub_tm)
                         (striplist (dest_binary "+") tm) in
  if has_minus then
    let c = mk_comb(kit_arith_cond_tm,eq) in
    DISCH c (EQ_MP (SPEC eq ARITH_COND_DEF) (ASSUME c))
  else
    let r = try Hashtbl.find kit_lin_cache eq with Not_found ->
      let r = try Some (ARITH_RULE eq) with Failure _ -> None in
      (if Hashtbl.length kit_lin_cache > 50000 then Hashtbl.reset kit_lin_cache);
      Hashtbl.add kit_lin_cache eq r; r in
    match r with Some th -> th | None -> failwith "kit_lin_norm_conv";;

(* HOL4 mode (MULC): t times k, k a numeral and t not, as k times t (HOL4's *)
(* MUL_CANON_CONV of ARITH_ss; here only the numerals are moved, the        *)
(* factors are not sorted)                                                   *)
let kit_mul_canon_conv : conv = fun tm ->
  match tm with
    Comb(Comb(Const("*",_),a),b)
      when is_numeral b && not (is_numeral a) && kit_hol4 "MULC" &&
           not (kit_has_symbolic_numeral a) ->
      kit_hol4_touch "MULC"; ISPECL [a;b] MULT_SYM
  | _ -> failwith "kit_mul_canon_conv";;

let kit_arith_lin_ss (ss:simpset) : simpset =
  ss_of_conv `m * n:num` kit_mul_canon_conv
    (ss_of_conv `m + n:num` kit_lin_norm_conv
      (ss_of_conv `m - n:num` kit_lin_norm_conv (kit_arith_ss ss)));;

(* ------------------------------------------------------------------------- *)
(* ------------------------------------------------------------------------- *)
(* HOL4 ELIM_UNCURRY: a paired lambda \(x1,..,xn). t (HOL4 UNCURRY) becomes *)
(* \p. t with the xi replaced by FST p, FST (SND p), ..; ELIM_UNCURRY_CONV  *)
(* on such a lambda, or ELIM_UNCURRY in the list of a kit simplification     *)
(* tactic (a marker, like ARITH_ss).                                       *)
(* ------------------------------------------------------------------------- *)

let ELIM_UNCURRY_CONV : conv = fun tm ->
  if is_abs tm then failwith "ELIM_UNCURRY_CONV" else
  let vstr,bod = try dest_gabs tm with Failure _ -> failwith "ELIM_UNCURRY_CONV" in
  if not (is_pair vstr) then failwith "ELIM_UNCURRY_CONV" else
  let p = variant (frees tm) (mk_var("p",type_of vstr)) in
  let rec projs v t =
    if is_pair v then
      let l,r = dest_pair v in
      projs l (mk_icomb(mk_const("FST",[]),t)) @ projs r (mk_icomb(mk_const("SND",[]),t))
    else [t,v] in
  prove(mk_eq(tm,mk_abs(p,vsubst (projs vstr p) bod)),
        REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; FST; SND]);;

let ELIM_UNCURRY = CONJUNCT2 (CONJ TRUTH TRUTH);;

(* ------------------------------------------------------------------------- *)
(* ONCE th (HOL4 Once th) in the list of a kit simplification tactic: the  *)
(* rewrites of th are used once, at the first subterm (top down) where one *)
(* applies: once per call of the tactic, in FS and RFS (HOL4 mode) once    *)
(* for each assumption and once on the goal; in HOL4 mode conditional      *)
(* rewrites too (the legacy mode: equations and iffs only).  E.g.          *)
(* SIMP[ONCE red_rel_cases].  ONCE th is |- CAKE_ONCE t for th |- t (a     *)
(* marker).                                                                *)
(* ------------------------------------------------------------------------- *)

let CAKE_ONCE_DEF = new_definition `CAKE_ONCE (p:bool) <=> p`;;

let kit_once_tm = `CAKE_ONCE`;;

let ONCE (th:thm) : thm = EQ_MP (SYM (SPEC (concl th) CAKE_ONCE_DEF)) th;;

let kit_is_once (th:thm) =
  let c = concl th in is_comb c && rator c = kit_once_tm;;

(* the rewrites of the theorem under a ONCE marker, as (key, conversion)   *)
(* pairs sharing a flag: once one of them has rewritten, they all fail     *)
let kit_once_convs (mth:thm) : bool ref * (term * conv) list =
  let th = EQ_MP (SPEC (rand (concl mth)) CAKE_ONCE_DEF) mth in
  let used = ref false in
  let rws = mk_rewrites false th [] in
  let mk rw =
    let cnv = REWR_CONV rw in
    lhs (concl rw),
    (fun tm -> if !used then failwith "ONCE: used" else
               let r = cnv tm in used := true; r) in
  used,map mk rws;;

(* HOL4 mode: the rewrites of ONCE th are HOL4's bounded rewrites: made by  *)
(* the HOL4 rewrite maker (so a conditional th gives conditional rewrites,  *)
(* whose conditions are proved as usual; the release 015 rewrites of ONCE   *)
(* of a conditional theorem were (c ==> l = r) <=> T and never rewrote),    *)
(* all of them sharing one flag, which is set when one of them has          *)
(* rewritten (its condition proved): the strategy commits it (kit_once_hit) *)
let kit_hol4_once_net (prio:int) (mth:thm) (net:gconv net) : bool ref * gconv net =
  let th = EQ_MP (SPEC (rand (concl mth)) CAKE_ONCE_DEF) mth in
  let used = ref false in
  let rws = kit_hol4_mk_rewrites true th [] in
  let entry rw net =
    let c = concl rw in
    let l,cnv = if is_eq c then lhs c,REWR_CONV rw else lhs (rand c),IMP_REWR_CONV rw in
    let cnv' tm = if !used then failwith "ONCE: used" else
                  let r = cnv tm in kit_once_hit := Some used; r in
    enter (freesl (hyp rw)) (l,(prio,cnv')) net in
  used,itlist entry rws net;;

(* ------------------------------------------------------------------------- *)
(* NOT_ss (HOL4 boolSimps.NOT_ss, a part of HOL4's bool_ss and so of its     *)
(* srw_ss, simp, fs, rw and gvs): a marker for the list of a kit             *)
(* simplification tactic.  Negations are moved inwards with NOT_IMP,        *)
(* DE_MORGAN_THM, NOT_FORALL_THM, NOT_EXISTS_THM and                        *)
(* (~p <=> ~q) <=> (p <=> q), so FS[NOT_ss] splits an assumption ~(a \/ b)  *)
(* into ~a and ~b; RW[NOT_ss] also breaks up such assumptions               *)
(* (~(a \/ b), ~(a ==> b), ~(?x. P x), ~(!x. P x)) as HOL4's rw does.      *)
(* Opt-in: of these the default simpset has only NOT_IMP (HOL4 mode); the  *)
(* others would change what the existing proofs see.                       *)
(* ------------------------------------------------------------------------- *)

let NOT_ss = CONJUNCT1 (CONJ TRUTH (CONJ TRUTH TRUTH));;

let kit_not_ss_rewrites =
  [NOT_IMP; DE_MORGAN_THM; NOT_FORALL_THM; NOT_EXISTS_THM;
   TAUT `!p q. (~p <=> ~q) <=> (p <=> q)`];;

(* ------------------------------------------------------------------------- *)
(* RECORD_SELFID_ss (HOL4's rec_fupdselfid theorems of srw_ss): a marker for *)
(* the list of a kit simplification tactic; every record's rules           *)
(* rec_f_fupd (K (rec_f r)) r = r (HOL4 r with f := r.f = r) are added.     *)
(* Not in the default simpset: a full load showed existing                 *)
(* proofs that rely on their absence (word_bignumProof).  cake_record      *)
(* (record.ml) adds the rules of each new record to kit_record_selfids,    *)
(* proved when first used.                                                  *)
(* ------------------------------------------------------------------------- *)

let RECORD_SELFID_ss = CONJUNCT2 (CONJ TRUTH (CONJ TRUTH (CONJ TRUTH TRUTH)));;

let kit_record_selfids = ref ([] : thm Lazy.t list);;

(* ------------------------------------------------------------------------- *)
(* CONGR th (HOL4 Cong th) in the list of a kit simplification tactic: th is *)
(* used as a congruence rule (HOL Light's ss_of_congs), not as a rewrite.   *)
(* th is a1 ==> .. ==> (l = r) with each ai of the form !vs. t = t' or      *)
(* !vs. c ==> t = t' (the context c is assumed while t is simplified to t'), *)
(* e.g. HOL4's MAP_CONG; conjunctive antecedents are curried first, as HOL4 *)
(* does (normCong).  CONGR th is |- CAKE_CONG t for th |- t (a marker).    *)
(* ------------------------------------------------------------------------- *)

let CAKE_CONG_DEF = new_definition `CAKE_CONG (p:bool) <=> p`;;

let kit_cong_tm = `CAKE_CONG`;;

let CONGR (th:thm) : thm = EQ_MP (SYM (SPEC (concl th) CAKE_CONG_DEF)) th;;

let kit_is_cong (th:thm) =
  let c = concl th in is_comb c && rator c = kit_cong_tm;;

let kit_cong_rule (mth:thm) : thm =
  let th = EQ_MP (SPEC (rand (concl mth)) CAKE_CONG_DEF) mth in
  SPEC_ALL (PURE_REWRITE_RULE[GSYM IMP_IMP] (SPEC_ALL th));;

(* ------------------------------------------------------------------------- *)
(* SIMPL t and SIMPR t (HOL4's SimpL and SimpR, boolSimps.sml) in the list   *)
(* of a kit simplification tactic: for every term t x y (t a binary         *)
(* operator, a constant or a variable, e.g. `(/\)`) only x, or only y, is    *)
(* simplified.  A strict congruence rule: when nothing changes in that      *)
(* argument, the term is left as it is (the other argument is not           *)
(* simplified either), as with HOL4's congruences.  SIMPR t is a marker     *)
(* theorem (a fresh copy of T, with its rule in a table).                   *)
(* ------------------------------------------------------------------------- *)

let kit_strict_congs = ref ([] : (thm * thm) list);;

let kit_simp_side (left:bool) (t:term) : thm =
  let ty = type_of t in
  let a,rest = try dest_fun_ty ty with Failure _ -> failwith "SIMPL/SIMPR: not a function" in
  let b,_ = try dest_fun_ty rest with Failure _ -> failwith "SIMPL/SIMPR: not binary" in
  let avoid = frees t in
  let x = variant avoid (mk_var("x",a)) and y = variant avoid (mk_var("y",b)) in
  let rule =
    if left then
      let x' = variant (x::avoid) (mk_var("x'",a)) in
      let eq = mk_eq(x,x') in
      DISCH eq (AP_THM (AP_TERM t (ASSUME eq)) y)
    else
      let y' = variant (y::avoid) (mk_var("y'",b)) in
      let eq = mk_eq(y,y') in
      DISCH eq (AP_TERM (mk_comb(t,x)) (ASSUME eq)) in
  let mark = CONJUNCT1 (CONJ TRUTH TRUTH) in
  kit_strict_congs := (mark,rule) :: !kit_strict_congs;
  mark;;

let SIMPL (t:term) : thm = kit_simp_side true t;;
let SIMPR (t:term) : thm = kit_simp_side false t;;

let kit_is_strict_mark (th:thm) = exists (fun (m,_) -> m == th) !kit_strict_congs;;

(* the net entry of a strict congruence rule a ==> l = r (priority 5) *)
let kit_net_of_strict_cong (rule:thm) (net:gconv net) : gconv net =
  enter [] (lhs (rand (concl rule)),(5,GEN_PART_MATCH (lhand o rand) rule)) net;;

(* ------------------------------------------------------------------------- *)
(* LIST_EQ_SIMP_CONV (HOL4 listSimps.sml; its LIST_EQ_ss is in HOL4's        *)
(* srw_ss): an equation of lists l1 = l2.  Both sides are put into a normal *)
(* form of appends (a chain x1 :: .. :: xn :: l becomes [x1; ..; xn] ++ l,  *)
(* appends left-associated, explicit lists joined, REVERSE pushed in); then *)
(* equal components at the right end and at the left end are cancelled      *)
(* (APPEND_RCANCEL, APPEND_LCANCEL), and explicit lists of different        *)
(* lengths at an end are split, the shorter one equating its elements with  *)
(* part of the longer (APPEND_11_LENGTH); finally APPEND_EQ_NIL,            *)
(* NOT_CONS_NIL and CONS_11.  It fails when nothing changes.  HOL4's SNOC   *)
(* forms are not normalised (SNOC is hol4/vocab.ml's: rewrite with           *)
(* LISTAUX_SNOC_APPEND first).  LIST_EQ_ss (a marker for the list of a kit   *)
(* simplification tactic) adds it to the simpset; it is not in the default  *)
(* simpset.  HOL4's tests: list/src/selftest.sml (scratch tests).            *)
(* ------------------------------------------------------------------------- *)

let KIT_APPEND_11_LENGTH = prove
 (`(!l1 l2 l1' l2':A list. LENGTH l1 = LENGTH l1' ==>
      (APPEND l1 l2 = APPEND l1' l2' <=> l1 = l1' /\ l2 = l2')) /\
   (!l1 l2 l1' l2':A list. LENGTH l2 = LENGTH l2' ==>
      (APPEND l1 l2 = APPEND l1' l2' <=> l1 = l1' /\ l2 = l2'))`,
  let lem = prove
   (`!l1 l2 l1' l2':A list. LENGTH l1 = LENGTH l1' ==>
       (APPEND l1 l2 = APPEND l1' l2' <=> l1 = l1' /\ l2 = l2')`,
    LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN
    STRUCT_CASES_TAC(ISPEC `l1':A list` list_CASES) THEN
    ASM_SIMP_TAC[APPEND; LENGTH; CONS_11; SUC_INJ; NOT_SUC; GSYM NOT_SUC; CONJ_ASSOC]) in
  REWRITE_TAC[lem] THEN REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `LENGTH (l1:A list) = LENGTH (l1':A list)` THEN ASM_SIMP_TAC[lem] THEN
  EQ_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `LENGTH:A list->num`) THEN
    REWRITE_TAC[LENGTH_APPEND] THEN ASM_ARITH_TAC;
    STRIP_TAC THEN ASM_MESON_TAC[]]);;

let LIST_EQ_SIMP_CONV : conv =
  let is_append t = try fst(dest_const(fst(strip_comb t))) = "APPEND" &&
                        length (snd(strip_comb t)) = 2 with Failure _ -> false in
  let dest_append t = if is_append t then (lhand t,rand t) else failwith "dest_append" in
  let rec strip_append t =
    if is_append t then strip_append (lhand t) @ strip_append (rand t) else [t] in
  let is_nil t = try fst(dest_const t) = "NIL" with Failure _ -> false in
  let rec is_list t = is_nil t || (is_cons t && is_list (rand t)) in
  let rec strip_cons t = if is_cons t then let h,r = dest_cons t in
                                           let l,e = strip_cons r in h::l,e
                         else [],t in
  let is_non_empty_list t = is_list t && not (is_nil t) in
  let append_cons = CONJUNCT2 APPEND and append_nil_l = CONJUNCT1 APPEND in
  let APPEND_EVAL_CONV = PURE_REWRITE_CONV [APPEND_NIL; APPEND] in
  (* x1 :: .. :: xn :: l (l not []) as APPEND [x1; ..; xn] l *)
  let NORM_CONS_CONV tt =
    let el,r = strip_cons tt in
    if el = [] || is_nil r then failwith "NORM_CONS_CONV" else
    let ety = type_of (hd el) in
    let t' = mk_binop (mk_const("APPEND",[ety,aty])) (mk_list(el,ety)) r in
    let rec nc t = ((REWR_CONV append_cons THENC RAND_CONV nc) ORELSEC REWR_CONV append_nil_l) t in
    SYM (nc t') in
  let APPEND_SIMPLE_LISTS_CONV t =
    let l1,l2 = dest_append t in
    if is_list l1 && is_list l2 then APPEND_EVAL_CONV t else failwith "APPEND_SIMPLE_LISTS_CONV" in
  let APPEND_SIMPLE_LISTS_ASSOC_CONV t =
    let l1,l2 = dest_append t in
    let _,l12 = dest_append l1 in
    if is_list l2 && is_list l12 then
      (REWR_CONV (GSYM APPEND_ASSOC) THENC RAND_CONV APPEND_EVAL_CONV) t
    else failwith "APPEND_SIMPLE_LISTS_ASSOC_CONV" in
  let NORM_CONS_APPEND_NO_EVAL_CONV =
    TOP_DEPTH_CONV NORM_CONS_CONV THENC
    PURE_REWRITE_CONV [APPEND_NIL; APPEND_ASSOC; REVERSE_APPEND; REVERSE] THENC
    DEPTH_CONV (CHANGED_CONV APPEND_SIMPLE_LISTS_ASSOC_CONV ORELSEC
                CHANGED_CONV APPEND_SIMPLE_LISTS_CONV) in
  let NORM_CONS_APPEND_CONV = NORM_CONS_APPEND_NO_EVAL_CONV THENC APPEND_EVAL_CONV in
  let EQ_CONV c = LAND_CONV c THENC RAND_CONV c in
  let len_conv = REWRITE_CONV [LENGTH; SUC_INJ] in
  let lists_of t = fst (strip_cons t) in
  let split_list n l = let a,b = chop_list n l in a,b in
  let ty_of l = type_of (hd l) in
  let rec right_elim (conv:conv) (l:term) : thm =
    try
      let l1,l2 = dest_eq l in
      let lL1 = strip_append l1 and lL2 = strip_append l2 in
      if length lL1 + length lL2 > 2 && aconv (last lL1) (last lL2) then
        let nil_intro t = if is_append t then REFL t else ISPEC t (GSYM append_nil_l) in
        (EQ_CONV nil_intro THENC REWR_CONV APPEND_RCANCEL THENC right_elim conv) l
      else if is_non_empty_list (last lL1) && is_non_empty_list (last lL2) then
        let a1 = lists_of (last lL1) and a2 = lists_of (last lL2) in
        let turn = length a1 > length a2 in
        let a1,a2 = if turn then a2,a1 else a1,a2 in
        let n1 = length a1 and n2 = length a2 in
        let nil_intro t = if is_append t then REFL t else ISPEC t (GSYM append_nil_l) in
        let thm0 = ((if turn then SYM_CONV else ALL_CONV) THENC EQ_CONV nil_intro) l in
        let thm1 =
          if n1 = n2 then thm0 else
          let l21,l22 = split_list (n2 - n1) a2 in
          let ty = ty_of a2 in
          let split_thm = SYM (APPEND_EVAL_CONV
                            (mk_binop (mk_const("APPEND",[ty,aty])) (mk_list(l21,ty)) (mk_list(l22,ty)))) in
          CONV_RULE (RAND_CONV (RAND_CONV (RAND_CONV (K split_thm) THENC
                                          REWR_CONV APPEND_ASSOC))) thm0 in
        let thm2a = PART_MATCH (lhs o rand) (CONJUNCT2 KIT_APPEND_11_LENGTH) (rand (concl thm1)) in
        let thm2b = CONV_RULE (RATOR_CONV (RAND_CONV len_conv)) thm2a in
        let thm2 = TRANS thm1 (MP thm2b TRUTH) in
        let thm3 = if turn then CONV_RULE (RAND_CONV (RATOR_CONV (RAND_CONV SYM_CONV))) thm2
                   else thm2 in
        CONV_RULE (RAND_CONV (RATOR_CONV (RAND_CONV (right_elim conv)))) thm3
      else conv l
    with Failure _ -> REFL l in
  let rec left_elim (conv:conv) (l:term) : thm =
    try
      let l1,l2 = dest_eq l in
      let lL1 = strip_append l1 and lL2 = strip_append l2 in
      if length lL1 + length lL2 > 2 && aconv (hd lL1) (hd lL2) then
        let nil_intro t = if is_append t then REFL t else ISPEC t (GSYM APPEND_NIL) in
        (EQ_CONV nil_intro THENC REWR_CONV APPEND_LCANCEL THENC left_elim conv) l
      else if is_non_empty_list (hd lL1) && is_non_empty_list (hd lL2) then
        let a1 = lists_of (hd lL1) and a2 = lists_of (hd lL2) in
        let turn = length a1 > length a2 in
        let a1,a2 = if turn then a2,a1 else a1,a2 in
        let n1 = length a1 and n2 = length a2 in
        let nil_intro t = if is_append t then REFL t else ISPEC t (GSYM APPEND_NIL) in
        let thm0 = ((if turn then SYM_CONV else ALL_CONV) THENC EQ_CONV nil_intro) l in
        let thm1 =
          if n1 = n2 then thm0 else
          let l21,l22 = split_list n1 a2 in
          let ty = ty_of a2 in
          let split_thm = SYM (APPEND_EVAL_CONV
                            (mk_binop (mk_const("APPEND",[ty,aty])) (mk_list(l21,ty)) (mk_list(l22,ty)))) in
          CONV_RULE (RAND_CONV (RAND_CONV (LAND_CONV (K split_thm) THENC
                                          REWR_CONV (GSYM APPEND_ASSOC)))) thm0 in
        let thm2a = PART_MATCH (lhs o rand) (CONJUNCT1 KIT_APPEND_11_LENGTH) (rand (concl thm1)) in
        let thm2b = CONV_RULE (RATOR_CONV (RAND_CONV len_conv)) thm2a in
        let thm2 = TRANS thm1 (MP thm2b TRUTH) in
        let thm3 = if turn then CONV_RULE (RAND_CONV (ONCE_DEPTH_CONV SYM_CONV)) thm2 else thm2 in
        CONV_RULE (RAND_CONV (RAND_CONV (left_elim conv))) thm3
      else conv l
    with Failure _ -> REFL l in
  let APPEND_LEFT_ASSOC_CONV = PURE_REWRITE_CONV [GSYM APPEND_ASSOC] in
  let internal t =
    let l1,l2 = dest_eq t in
    if aconv l1 l2 then EQT_INTRO (REFL l1) else
    right_elim (APPEND_LEFT_ASSOC_CONV THENC left_elim NORM_CONS_APPEND_CONV) t in
  let final = REWRITE_CONV [APPEND_EQ_NIL; NOT_CONS_NIL; GSYM NOT_CONS_NIL; CONS_11] in
  fun tm ->
    let l1,_ = try dest_eq tm with Failure _ -> failwith "LIST_EQ_SIMP_CONV" in
    if not (can dest_type (type_of l1) && fst (dest_type (type_of l1)) = "list")
    then failwith "LIST_EQ_SIMP_CONV" else
    CHANGED_CONV (EQ_CONV NORM_CONS_APPEND_NO_EVAL_CONV THENC
                  (fun t -> try internal t with Failure _ -> REFL t) THENC final) tm;;

let LIST_EQ_ss = CONJUNCT1 (CONJ TRUTH TRUTH);;

let kit_list_eq_key = `(l1:A list) = l2`;;

(* the project simpset augmented with thl: CAKE_SIMPLIFY_CONV              *)
(* (CAKE_AUGMENTED_SS thl) l is CAKE_SIMPLIFY_CONV (cake_active_ss())       *)
(* (l @ thl) (AUGMENT_SIMPSET                                                *)
(* works from the right of the list).  Made when the tactic runs, once per  *)
(* call of a tactic that simplifies many assumptions, and kept in a memo    *)
(* like the rewrite nets above (same simpset, same theorems).  The markers  *)
(* ARITH_ss, ELIM_UNCURRY and ONCE th add their conversions; the flags of   *)
(* the ONCE rewrites are reset at each call.                                *)

let cake_ss_memo = ref ([] : ((simpset * thm list) * (simpset * bool ref list)) list);;

let kit_augment ss thl =
  let is_mark th = th == ARITH_ss || th == ELIM_UNCURRY || kit_is_once th ||
                   th == NOT_ss || kit_is_cong th || th == ARITH_LIN_ss ||
                   th == RECORD_SELFID_ss in
  if not (exists is_mark thl) then itlist AUGMENT_SIMPSET thl ss,[] else
  let plain = filter (fun th -> not (is_mark th)) thl in
  let ss = if exists (fun th -> th == NOT_ss) thl then ss_of_thms kit_not_ss_rewrites ss
           else ss in
  let ss = if exists (fun th -> th == RECORD_SELFID_ss) thl
           then ss_of_thms (flat (map (CONJUNCTS o Lazy.force) !kit_record_selfids)) ss
           else ss in
  let congs = filter kit_is_cong thl in
  let ss = if congs = [] then ss else ss_of_congs (map kit_cong_rule congs) ss in
  let ss1 = if exists (fun th -> th == ARITH_LIN_ss) thl then kit_arith_lin_ss ss
            else if exists (fun th -> th == ARITH_ss) thl then kit_arith_ss ss else ss in
  let ss2 = if exists (fun th -> th == ELIM_UNCURRY) thl
            then ss_of_conv `GABS (f:(A->B)->bool)` ELIM_UNCURRY_CONV ss1 else ss1 in
  let ss3,flags =
    itlist (fun mth (ss,fl) ->
              let r,cnvs = kit_once_convs mth in
              itlist (fun (k,c) ss -> ss_of_conv k c ss) cnvs ss, r::fl)
           (filter kit_is_once thl) (ss2,[]) in
  itlist AUGMENT_SIMPSET plain ss3,flags;;

(* HOL4 mode: the markers as above, but ARITH_ss is ARITH_LIN_ss (HOL4's  *)
(* ARITH_ss normalises linear sums), SIMPL/SIMPR add their strict rules,   *)
(* and the theorems of the list (plain and ONCE th) come before the        *)
(* simpset's own rewrites at each key, the first one first (HOL4's order)  *)
let kit_augment_hol4 ss thl =
  let is_mark th = th == ARITH_ss || th == ELIM_UNCURRY || kit_is_once th ||
                   th == NOT_ss || kit_is_cong th || th == ARITH_LIN_ss ||
                   th == RECORD_SELFID_ss || kit_is_strict_mark th || th == LIST_EQ_ss in
  let ss = if exists (fun th -> th == NOT_ss) thl then ss_of_thms kit_not_ss_rewrites ss
           else ss in
  let ss = if exists (fun th -> th == LIST_EQ_ss) thl
           then ss_of_conv kit_list_eq_key LIST_EQ_SIMP_CONV ss else ss in
  let ss = if exists (fun th -> th == RECORD_SELFID_ss) thl
           then ss_of_thms (flat (map (CONJUNCTS o Lazy.force) !kit_record_selfids)) ss
           else ss in
  let congs = filter kit_is_cong thl in
  let ss = if congs = [] then ss else ss_of_congs (map kit_cong_rule congs) ss in
  let stricts = mapfilter (fun th -> snd (find (fun (m,_) -> m == th) !kit_strict_congs)) thl in
  let ss = if stricts = [] then ss else
           let Simpset(net,prover,provers,rewmaker) = ss in
           Simpset(itlist kit_net_of_strict_cong stricts net,prover,provers,rewmaker) in
  let has_lin = exists (fun th -> th == ARITH_LIN_ss) thl
  and has_ar = exists (fun th -> th == ARITH_ss) thl in
  let ss1 = if has_lin || (has_ar && kit_hol4 "A01") then kit_arith_lin_ss ss
            else if has_ar then kit_arith_ss ss else ss in
  let ss2 = if exists (fun th -> th == ELIM_UNCURRY) thl
            then ss_of_conv `GABS (f:(A->B)->bool)` ELIM_UNCURRY_CONV ss1 else ss1 in
  let s01 = kit_hol4 "S01b" and s03 = kit_hol4 "S03" in
  let once_prio = if s01 then 0 else 2 in
  let Simpset(net,prover,provers,rewmaker) = ss2 in
  let items = filter (fun th -> kit_is_once th || not (is_mark th)) thl in
  let net',flags =
    rev_itlist (fun th (net,fl) ->
                  if kit_is_once th then
                    if s03 then let used,net' = kit_hol4_once_net once_prio th net in
                                net',used::fl
                    else let r,cnvs = kit_once_convs th in
                         itlist (fun (k,c) net -> enter [] (k,(once_prio,c)) net) cnvs net,
                         r::fl
                  else if s01 then itlist (kit_net_of_thm_prio 0 true) (rewmaker th []) net,fl
                  else net,fl)
               items (net,[]) in
  let plain = filter (fun th -> not (is_mark th)) thl in
  if s01 then
    let provers' = itlist (fun th prs -> map (C augment [th]) prs) plain provers in
    Simpset(net',prover,provers',rewmaker),flags
  else itlist AUGMENT_SIMPSET plain (Simpset(net',prover,provers,rewmaker)),flags;;

let CAKE_AUGMENTED_SS thl =
  let ss = cake_active_ss() in
  let hol4 = kit_hol4_mode () in
  let ss',flags =
    cake_memo cake_ss_memo (fun (s,l) -> s == ss && cake_same_thms l thl) (ss,thl)
      (fun () -> if hol4 then kit_augment_hol4 ss thl else kit_augment ss thl) in
  do_list (fun r -> r := false) flags;
  kit_current_once_flags := flags;
  ss';;

(* simplify the goal with the assumptions and an augmented simpset *)
let SIMP_SS ss : tactic = ASM (fun l -> CONV_TAC (KIT_ASM_SIMPLIFY_CONV ss l)) [];;

let CAKE_SIMP_CONV thl tm = CAKE_SIMPLIFY_CONV (CAKE_AUGMENTED_SS thl) [] tm;;

let CAKE_SIMP_RULE thl = CONV_RULE (CAKE_SIMP_CONV thl);;

(* HOL4 simp_tac (no assumptions) and simp (= asm_simp_tac) *)

let SIMP_NOASM thl = CONV_TAC (CAKE_SIMP_CONV thl);;

let SIMP thl : tactic = fun gl -> SIMP_SS (CAKE_AUGMENTED_SS thl) gl;;

(* ------------------------------------------------------------------------- *)
(* Putting a simplified assumption back: closes the goal if it is F (or the *)
(* goal itself), drops it if it is T, else strips it in (conjunctions,      *)
(* disjunctions = case splits, existentials).                               *)
(* ------------------------------------------------------------------------- *)

(* T and F, parsed once: a quotation in a function body is parsed at each  *)
(* call, which costs milliseconds in a session with thousands of constants *)

let cake_true_tm = `T` and cake_false_tm = `F`;;

(* stripping that never fails on name clashes: every existential gets a     *)
(* name that is fresh for the whole goal and the theorem (HOL Light's        *)
(* STRIP_ASSUME_TAC can fail with CHOOSE when an inner bound name is free    *)
(* in a later conjunct); the goal's variables include those free only in    *)
(* the hypotheses of an assumption theorem (a variable eliminated by SUBS   *)
(* stays there), and av those of assumptions not put back yet (FS, RFS)     *)

(* the name of a new variable: HOL Light's variant avoids only variables  *)
(* of the same name and type, so a case split can leave x:num beside       *)
(* x:state (the q-tactics and RENAME1 then cannot tell them apart).  As    *)
(* HOL4's variant and HOL Light's own CHOOSE_TAC (mk_primed_var), names in *)
(* use by any free variable can be avoided: in the files that call        *)
(* cake_distinct_names () (or everywhere, kit_distinct_names := true).     *)
(* Not the default: existing proofs use the old names (a full load broke   *)
(* at flat_patternProof compile_pat_bindings_simulation).  Check mode:     *)
(* KITDIFF where a name differs.                                           *)
let kit_distinct_names = ref false;;

(* files that asked for distinct names with cake_distinct_names () (when    *)
(* kit_distinct_names is false): the file being loaded (or the one named by *)
(* cake_begin) is looked up when a name is chosen                           *)
let kit_distinct_files = ref ([] : string list);;

let kit_names_distinct () =
  !kit_distinct_names ||
  (!kit_distinct_files <> [] &&
   (match !cake_loading with
      f::_ -> mem f !kit_distinct_files
    | [] -> (match !cake_context with Some f -> mem f !kit_distinct_files | None -> false)));;

let cake_distinct_names () =
  match !cake_loading with
    f::_ -> kit_distinct_files := f :: !kit_distinct_files
  | [] -> (match !cake_context with
             Some f -> kit_distinct_files := f :: !kit_distinct_files
           | None -> kit_distinct_names := true);;

let kit_fresh_var (avoid:term list) (v:term) : term =
  let old = variant avoid v in
  if !kit_check then
    (let nw = kit_primed_var avoid v in
     if not (nw = old) then kit_diff "names across types";
     old)
  else if kit_names_distinct () then kit_primed_var avoid v else old;;

(* the strip with the tactic leaf for the stripped pieces *)
let rec kit_strip_assume_av (leaf:thm -> tactic) (av:term list) th : tactic =
  fun (asl,w as gl) ->
    let c = concl th in
    if c = cake_true_tm then ALL_TAC gl
    else if c = cake_false_tm then CONTR_TAC th gl
    else if is_conj c then
      let c1,c2 = dest_conj c in
      CONJUNCTS_THEN2 (kit_strip_assume_av leaf (union av (frees c2)))
                      (kit_strip_assume_av leaf av) th gl
    else if is_disj c then
      DISJ_CASES_THEN (kit_strip_assume_av leaf av) th gl
    else if is_exists c then
      let v,_ = dest_exists c in
      let avoid = itlist (union o thm_frees o snd) asl
                    (union av (union (frees w)
                      (union (frees c) (freesl (hyp th))))) in
      let v' = kit_fresh_var avoid v in
      X_CHOOSE_THEN v' (kit_strip_assume_av leaf (v'::av)) th gl
    else leaf th gl;;

(* HOL4's CHECK_ASSUME_TAC (Tactic.sml), the leaf of HOL4's STRIP_TAC,      *)
(* STRIP_ASSUME_TAC and so of rw, `by`, res_tac and imp_res_tac: a theorem  *)
(* F closes the goal (CONTR_TAC), so does one that is the goal (ACCEPT_TAC) *)
(* or whose negation is an assumption, or the negation of an assumption     *)
(* (OPPOSITE_TAC); one that is T or already an assumption is dropped        *)
(* (DISCARD_TAC); any other is assumed                                      *)
let CAKE_CHECK_ASSUME_TAC (th:thm) : tactic = fun (asl,w as g) ->
  let c = concl th in
  if c = cake_false_tm then CONTR_TAC th g
  else if aconv c w then ACCEPT_TAC th g
  else
    let opp = if is_neg c then rand c else mk_neg c in
    match (try Some (snd (find (fun (_,a) -> aconv (concl a) opp) asl))
           with Failure _ -> None) with
      Some a -> CONTR_TAC (if is_neg c then MP (NOT_ELIM th) a else MP (NOT_ELIM a) th) g
    | None ->
        if c = cake_true_tm || exists (fun (_,a) -> aconv (concl a) c) asl then ALL_TAC g
        else ASSUME_TAC th g;;

(* HOL4's caa_tac (simpLib.sml), the leaf of the strips of fs, rfs, gs and  *)
(* gvs: CONTR_TAC, ACCEPT_TAC, ASSUME_TAC (no OPPOSITE_TAC, no DISCARD_TAC) *)
let kit_caa_leaf (th:thm) : tactic = fun (asl,w as g) ->
  if concl th = cake_false_tm then CONTR_TAC th g
  else if aconv (concl th) w then ACCEPT_TAC th g
  else ASSUME_TAC th g;;

(* HOL4's STRIP_ASSUME_TAC (with the kit's fresh names): always HOL4's leaf *)
let CAKE_CHECK_STRIP_ASSUME_TAC th = kit_strip_assume_av CAKE_CHECK_ASSUME_TAC [] th;;

(* the kit's strip; HOL4 mode: HOL4's CHECK_ASSUME_TAC at the leaves (as     *)
(* STRIP_ASSUME_TAC; release 015: ASSUME_TAC)                                *)
let CAKE_STRIP_ASSUME_AV (av:term list) th : tactic = fun gl ->
  kit_strip_assume_av (if kit_hol4 "X01" then CAKE_CHECK_ASSUME_TAC else ASSUME_TAC) av th gl;;

let CAKE_STRIP_ASSUME_TAC th = CAKE_STRIP_ASSUME_AV [] th;;

let CAKE_ASSUME_TAC th =
  let c = concl th in
  if c = cake_true_tm then ALL_TAC
  else if c = cake_false_tm then CONTR_TAC th
  else CAKE_STRIP_ASSUME_TAC th;;

(* putting back a simplified assumption in FS and RFS, also avoiding the    *)
(* variables av (of assumptions to come); HOL4 mode: HOL4's caa_tac at the  *)
(* leaves                                                                   *)
let CAKE_ASSUME_AV (av:term list) th =
  let c = concl th in
  if c = cake_true_tm then ALL_TAC
  else if c = cake_false_tm then CONTR_TAC th
  else fun gl -> kit_strip_assume_av (if kit_hol4 "X01" then kit_caa_leaf else ASSUME_TAC)
                                     av th gl;;

let CAKE_ASSUME_NOSTRIP_TAC th =
  let c = concl th in
  if c = cake_true_tm then ALL_TAC
  else if c = cake_false_tm then CONTR_TAC th
  else ASSUME_TAC th;;

(* t = C x or C x = t, with C a constructor: (t, C x) *)
let kit_cons_eq tm =
  if not (is_eq tm) then failwith "kit_cons_eq" else
  let l,r = dest_eq tm in
  if is_constructor_app r && not (is_numeral r) && not (is_constructor_app l) then l,r
  else if is_constructor_app l && not (is_numeral l) && not (is_constructor_app r)
  then r,l
  else failwith "kit_cons_eq";;

(* After the assumptions of FS or RFS are simplified: two equations of one   *)
(* term t with constructor applications, t = C x and t = D y in either      *)
(* orientation (C x = t), give C x = D y simplified (x = y, or F), unless   *)
(* that is already an assumption.  The simplification of the assumptions in *)
(* one order merges such a pair only when the older one has t on the left   *)
(* (FS) or the newer one (RFS); HOL4's fs has the order of RFS.            *)

let kit_fs_merge (newer_first:bool) ss : tactic = fun (asl,w as g) ->
  let eqs = mapfilter (fun (_,th) -> let t,r = kit_cons_eq (concl th) in t,r,th) asl in
  let rec pairs l = match l with [] -> [] | x::rest -> map (fun y -> x,y) rest @ pairs rest in
  let cands = filter (fun ((t1,r1,_),(t2,r2,_)) -> aconv t1 t2 && not (aconv r1 r2))
                     (pairs eqs) in
  if cands = [] then ALL_TAC g else
  let orient th t = if aconv (lhs(concl th)) t then th else SYM th in
  (* a1 is newer than a2; the result is oriented as the simplification of  *)
  (* the newer (FS) or of the older (RFS) one would give it                 *)
  let facts = mapfilter (fun ((t1,_,a1),(t2,_,a2)) ->
      let eqth = if newer_first then TRANS (SYM (orient a1 t1)) (orient a2 t2)
                 else TRANS (SYM (orient a2 t2)) (orient a1 t1) in
      let fth = CONV_RULE (CAKE_SIMPLIFY_CONV ss []) eqth in
      if concl fth = cake_true_tm ||
         exists (fun (_,a) -> aconv (concl a) (concl fth)) asl
      then fail() else fth) cands in
  if facts = [] then ALL_TAC g else
  (kit_note "FS merge"; MAP_EVERY CAKE_ASSUME_TAC facts g);;

(* ------------------------------------------------------------------------- *)
(* FS: HOL4 full_simp_tac (srw_ss()) thl.                                    *)
(* ------------------------------------------------------------------------- *)

(* HOL4 mode: HOL4's fs and rfs simplify each assumption and the goal with *)
(* a SIMP_RULE of its own, so a ONCE rewrite is used once on each of them   *)
(* (release 015: once per call); gvs, simp and rw: once per call            *)
let kit_fs_once_reset (flags:bool ref list) () =
  if kit_hol4 "S02b" then do_list (fun r -> r := false) flags;;

let FS thl : tactic =
  fun gl ->
   let ss = CAKE_AUGMENTED_SS thl in
   let reset = kit_fs_once_reset !kit_current_once_flags in
   (POP_ASSUM_LIST (fun asms ->
      let simped =
        rev_itlist (fun th acc -> reset ();
                                  CONV_RULE (KIT_ASM_SIMPLIFY_CONV ss acc) th :: acc)
                   (rev asms) [] in
      let av = itlist (union o thm_frees) simped [] in
      MAP_EVERY (CAKE_ASSUME_AV av) (rev simped)) THEN
    kit_fs_merge false ss THEN (fun g -> reset (); SIMP_SS ss g)) gl;;

(* ------------------------------------------------------------------------- *)
(* RFS: FS in the other order: each assumption, newest first, is simplified *)
(* with the newer ones (already simplified), so that old assumptions such   *)
(* as induction hypotheses are instantiated by the facts found after them;  *)
(* then the goal.  Note on HOL4: its full_simp_tac (fs) takes the NEWEST     *)
(* assumption first, like RFS, and rev_full_simp_tac (rfs) the oldest       *)
(* first, like FS (HOL4 simpLib GEN_FULL_SIMP_TAC; its help: each          *)
(* assumption is used to rewrite lower-numbered ones, 0 the oldest).        *)
(* ------------------------------------------------------------------------- *)

let RFS thl : tactic =
  fun gl ->
   let ss = CAKE_AUGMENTED_SS thl in
   let reset = kit_fs_once_reset !kit_current_once_flags in
   (POP_ASSUM_LIST (fun asms ->
      let simped =
        rev_itlist (fun th acc -> reset ();
                                  CONV_RULE (KIT_ASM_SIMPLIFY_CONV ss acc) th :: acc)
                   asms [] in
      let av = itlist (union o thm_frees) simped [] in
      MAP_EVERY (CAKE_ASSUME_AV av) simped) THEN
    kit_fs_merge true ss THEN (fun g -> reset (); SIMP_SS ss g)) gl;;

(* ------------------------------------------------------------------------- *)
(* Variable elimination.  An assumption v = t or t = v with v a variable not *)
(* free in t is used to substitute t for v everywhere and is then dropped.   *)
(* ------------------------------------------------------------------------- *)

let is_eliminable tm =
  is_eq tm &&
  let l,r = dest_eq tm in
  (is_var l && not (free_in l r)) || (is_var r && not (free_in r l));;

(* Clean assumptions (HOL4 mode).  A HOL Light assumption is a theorem, and *)
(* after a substitution it keeps the equation as a hypothesis (SUBS), so     *)
(* the eliminated variable stays free in the hypotheses of the goal; HOL4's *)
(* assumptions are terms.  CAKE_CLEAN_ASM_TAC replaces each assumption by   *)
(* ASSUME of its conclusion (the old theorems discharge them by PROVE_HYP   *)
(* in the justification), so that only visible variables are free in the   *)
(* goal (the names chosen by GEN_TAC, X_GEN_TAC, CHOOSE_TAC and the kit's   *)
(* case splits and patterns then are HOL4's); no change if no assumption    *)
(* has other hypotheses                                                     *)
let kit_has_hidden_hyps (asl:(string * thm) list) =
  exists (fun (_,th) -> let c = concl th in exists (fun h -> not (aconv h c)) (hyp th)) asl;;

let CAKE_CLEAN_ASM_TAC : tactic = fun (asl,w as g) ->
  if not (kit_has_hidden_hyps asl) then ALL_TAC g else
  let asl' = map (fun (l,th) -> (l,ASSUME (concl th))) asl in
  (null_meta,[asl',w],
   fun i ths -> itlist (fun (_,a) th -> PROVE_HYP (INSTANTIATE_ALL i a) th) asl (hd ths));;

(* SUBST_ALL_TAC rth, but SUBS only the assumptions in which the left side  *)
(* of rth occurs free: SUBS leaves the others as they are anyway (and costs  *)
(* a substitution and two beta reductions per assumption); HOL4 mode: the   *)
(* assumptions are made clean afterwards (as HOL4's SUBST_ALL_TAC leaves    *)
(* them)                                                                    *)
let CAKE_SUBST_ALL_TAC rth : tactic =
  fun gl ->
    let l = lhand(concl rth) in
    let tac = SUBST1_TAC rth THEN
              RULE_ASSUM_TAC (fun th -> if free_in l (concl th) then SUBS [rth] th else th) in
    if kit_hol4 "H01c" then (tac THEN CAKE_CLEAN_ASM_TAC) gl else tac gl;;

(* inside GVS, GVS_ASM, GS or RW (the item N04 of their eliminations; N04r *)
(* is that of HOL4_RVEQ_TAC and HOL4_VAR_EQ_TAC; RVEQ_TAC and VAR_EQ_TAC    *)
(* used directly keep the orientation of release 015)                      *)
let kit_in_simp_tac = ref false;;
let kit_hol4_rveq = ref false;;

let kit_with_simp_tac (tac:tactic) : tactic = fun g ->
  let old = !kit_in_simp_tac in
  kit_in_simp_tac := true;
  try let r = tac g in kit_in_simp_tac := old; r
  with e -> (kit_in_simp_tac := old; raise e);;

(* v = t or t = v: replace v by t everywhere.  HOL4 mode: for an equation   *)
(* of two variables the greater one in HOL4's order of terms (the names    *)
(* compared as strings; Tactic.sml's orient) is the one eliminated          *)
let VSUBST_ASM_TAC th : tactic = fun gl ->
  let l,r = dest_eq(concl th) in
  let n04 = if !kit_in_simp_tac then kit_hol4 "N04"
            else !kit_hol4_rveq && kit_hol4 "N04r" in
  let th' =
    if n04 && is_var l && is_var r && not (l = r) then
      (if compare (fst(dest_var l)) (fst(dest_var r)) < 0 then SYM th else th)
    else if is_var l && not (free_in l r) then th else SYM th in
  (* th' : v = t; replace v by t *)
  let v = lhs(concl th') in
  if not (is_var v) then failwith "VSUBST_ASM_TAC" else
  (CAKE_SUBST_ALL_TAC th' THEN
   (* drop the trivial assumption t = t that remains *)
   REPEAT (FIRST_X_ASSUM (fun a -> if is_eq(concl a) &&
                                      lhs(concl a) = rhs(concl a)
                                   then ALL_TAC else failwith "keep"))) gl;;

let VAR_EQ_TAC : tactic =
  FIRST_X_ASSUM (fun th ->
    if is_eliminable (concl th) then VSUBST_ASM_TAC th
    else failwith "VAR_EQ_TAC");;

let RVEQ_TAC = REPEAT VAR_EQ_TAC;;

(* HOL4's rveq and VAR_EQ_TAC with HOL4's orientation of var = var (the    *)
(* greater variable is eliminated; RVEQ_TAC and VAR_EQ_TAC keep the left    *)
(* one, as in release 015, which existing proofs rely on)                   *)
let kit_with_hol4_rveq (tac:tactic) : tactic = fun g ->
  let old = !kit_hol4_rveq in
  kit_hol4_rveq := true;
  try let r = tac g in kit_hol4_rveq := old; r
  with e -> (kit_hol4_rveq := old; raise e);;

let HOL4_VAR_EQ_TAC : tactic = kit_with_hol4_rveq VAR_EQ_TAC;;
let HOL4_RVEQ_TAC : tactic = kit_with_hol4_rveq RVEQ_TAC;;

(* ------------------------------------------------------------------------- *)
(* GVS: HOL4 gvs[thl] = global_simp_tac {droptrues, elimvars, oldestfirst,   *)
(* strip}: repeatedly pop the oldest assumption, simplify it with all the    *)
(* others, eliminate it if it is a var equation, else strip it back in at    *)
(* the end; until nothing changes; then simplify the goal.                   *)
(* ------------------------------------------------------------------------- *)

(* pop the OLDEST assumption (the last of HOL Light's list) *)

let POP_LAST_ASSUM (ttac:thm_tactic) : tactic =
  fun (asl,w) ->
    match rev asl with
      [] -> failwith "POP_LAST_ASSUM"
    | (_,th)::rest -> ttac th (rev rest,w);;

(* the steps with the simpset already augmented with thl *)

(* putting a simplified assumption back in GVS: as CAKE_ASSUME_TAC, but a  *)
(* branch of its case splits is closed at once when it assumes t = C x      *)
(* while an assumption says t = D y, with C and D different constructors    *)
(* (GVS would close it later anyway, after many more steps: the nested case *)
(* equations of an evaluate assumption split into 1395 goals of which a     *)
(* handful survive)                                                         *)

(* |- F from th : t = C x and an assumption t = D y *)
let kit_clash ss (asl:(string * thm) list) (th:thm) : thm =
  let t,r = kit_cons_eq (concl th) in
  let h = fst(strip_comb r) in
  let _,a = find (fun (_,a) ->
              try let t',r' = kit_cons_eq (concl a) in
                  aconv t' t && not (fst(strip_comb r') = h)
              with Failure _ -> false) asl in
  let orient th = if aconv (lhs(concl th)) t then th else SYM th in
  let eqth = TRANS (SYM (orient a)) (orient th) in
  let fth = EQ_MP (CAKE_SIMPLIFY_CONV ss [] (concl eqth)) eqth in
  if concl fth = cake_false_tm then fth else failwith "kit_clash";;

let rec KIT_GVS_STRIP_AV ss (av:term list) th : tactic =
  fun (asl,w as gl) ->
    let c = concl th in
    if c = cake_true_tm then ALL_TAC gl
    else if c = cake_false_tm then CONTR_TAC th gl
    else if is_conj c then
      let c1,c2 = dest_conj c in
      CONJUNCTS_THEN2 (KIT_GVS_STRIP_AV ss (union av (frees c2)))
                      (KIT_GVS_STRIP_AV ss av) th gl
    else if is_disj c then
      DISJ_CASES_THEN (KIT_GVS_STRIP_AV ss av) th gl
    else if is_exists c then
      let v,_ = dest_exists c in
      let avoid = itlist (union o thm_frees o snd) asl
                    (union av (union (frees w)
                      (union (frees c) (freesl (hyp th))))) in
      let v' = kit_fresh_var avoid v in
      X_CHOOSE_THEN v' (KIT_GVS_STRIP_AV ss (v'::av)) th gl
    else (try CONTR_TAC (kit_clash ss asl th) gl
          with Failure _ -> if kit_hol4 "X01" then kit_caa_leaf th gl else ASSUME_TAC th gl);;

let KIT_GVS_ASSUME_TAC ss th =
  let c = concl th in
  if c = cake_true_tm then ALL_TAC
  else if c = cake_false_tm then CONTR_TAC th
  else KIT_GVS_STRIP_AV ss [] th;;

let GVS_STEP_SS ss : tactic =
  POP_LAST_ASSUM (fun th ->
    ASSUM_LIST (fun asms ->
      let th' = CONV_RULE (KIT_ASM_SIMPLIFY_CONV ss asms) th in
      if is_eliminable (concl th') then VSUBST_ASM_TAC th'
      else KIT_GVS_ASSUME_TAC ss th'));;

let GVS_ONE_PASS_SS ss : tactic =
  fun (asl,w as gl) -> EVERY (replicate (GVS_STEP_SS ss) (length asl)) gl;;

let GVS_STEP thl : tactic =
  fun gl -> GVS_STEP_SS (CAKE_AUGMENTED_SS thl) gl;;

let GVS_ONE_PASS thl : tactic =
  fun gl -> GVS_ONE_PASS_SS (CAKE_AUGMENTED_SS thl) gl;;

let GVS thl : tactic =
  fun gl ->
   let ss = CAKE_AUGMENTED_SS thl in
   kit_with_simp_tac (REPEAT (CHANGED_TAC (GVS_ONE_PASS_SS ss)) THEN SIMP_SS ss THEN
                      RVEQ_TAC) gl;;

(* GVS_ASM thl: GVS on the assumptions only: the goal is not simplified    *)
(* (it gets only the substitutions of the eliminated variables), so case    *)
(* expressions of the goal are not expanded when only an assumption (an    *)
(* evaluation) needs splitting (no HOL4 counterpart; gvs splits both).     *)

let GVS_ASM thl : tactic =
  fun gl ->
   let ss = CAKE_AUGMENTED_SS thl in
   kit_with_simp_tac (REPEAT (CHANGED_TAC (GVS_ONE_PASS_SS ss)) THEN RVEQ_TAC) gl;;

(* ------------------------------------------------------------------------- *)
(* GS: HOL4 gs[thl] = global_simp_tac {droptrues, oldestfirst, strip}        *)
(* (simpLib.sml): GVS without the elimination of variables: repeatedly pop   *)
(* the oldest assumption, simplify it with all the others and strip it back  *)
(* in at the end, until nothing changes; then simplify the goal.             *)
(* ------------------------------------------------------------------------- *)

let GS_STEP_SS ss : tactic =
  POP_LAST_ASSUM (fun th ->
    ASSUM_LIST (fun asms ->
      KIT_GVS_ASSUME_TAC ss (CONV_RULE (KIT_ASM_SIMPLIFY_CONV ss asms) th)));;

let GS_ONE_PASS_SS ss : tactic =
  fun (asl,w as gl) -> EVERY (replicate (GS_STEP_SS ss) (length asl)) gl;;

let GS thl : tactic =
  fun gl ->
   let ss = CAKE_AUGMENTED_SS thl in
   kit_with_simp_tac (REPEAT (CHANGED_TAC (GS_ONE_PASS_SS ss)) THEN SIMP_SS ss) gl;;

(* ------------------------------------------------------------------------- *)
(* RW: HOL4 rw[thl] (srw_tac): strip the goal, eliminate var equations,      *)
(* simplify, split the goal's conditionals, strip again, simplify the        *)
(* assumptions that can be broken up or that equate constructors.            *)
(* ------------------------------------------------------------------------- *)

let BOSS_STRIP_TAC : tactic =
  GEN_TAC ORELSE CONJ_TAC ORELSE DISCH_THEN CAKE_ASSUME_TAC;;

let rw_breakable tm =
  is_exists tm || is_conj tm || is_disj tm || tm = cake_true_tm || tm = cake_false_tm ||
  (is_neg tm && is_neg(rand tm)) ||
  can (find_term (fun t -> is_eq t && is_constructor_app (lhs t) &&
                           is_constructor_app (rhs t))) tm;;

(* with NOT_ss also the negations that it moves inwards                    *)
let rw_not_breakable tm =
  is_neg tm && (let t = rand tm in is_disj t || is_imp t || is_exists t || is_forall t);;

let kit_not_true_tm = `~T` and kit_not_false_tm = `~F`;;

let RW thl : tactic =
  fun gl ->
   let ss = CAKE_AUGMENTED_SS thl in
   let breakable0 =
     if exists (fun th -> th == NOT_ss) thl
     then (fun tm -> rw_breakable tm || rw_not_breakable tm) else rw_breakable in
   (* HOL4 mode (NOTT): an assumption ~T (from a split of contradictory     *)
   (* conditionals) or ~F is broken up too (HOL4's breakable): simplified to *)
   (* F, which closes the goal, or to T, which is dropped                    *)
   let breakable tm =
     breakable0 tm ||
     ((tm = kit_not_true_tm || tm = kit_not_false_tm) && kit_hol4 "NOTT" &&
      (kit_hol4_touch "NOTT"; true)) in
   kit_with_simp_tac
   (REPEAT (GEN_TAC ORELSE CONJ_TAC) THEN
    RVEQ_TAC THEN
    SIMP_SS ss THEN
    TRY (COND_CASES_TAC THEN REPEAT COND_CASES_TAC THEN SIMP_SS ss) THEN
    REPEAT BOSS_STRIP_TAC THEN
    REPEAT (CHANGED_TAC
      (VAR_EQ_TAC ORELSE
       FIRST_X_ASSUM (fun th ->
         if breakable (concl th) then
           CAKE_ASSUME_TAC (CONV_RULE (CAKE_SIMPLIFY_CONV ss []) th)
         else failwith "RW") ORELSE
       SIMP_SS ss))) gl;;

(* ========================================================================= *)
(* HOL4's named simpsets (bossLib), as simpsets for CAKE_SIMPLIFY_CONV ss    *)
(* thl and the tactics below (HOL4's simp_tac ss thl and friends):          *)
(*   bool_ss     HOL4 bool_ss: HOL Light's basic rewrites, NOT_ss, EXISTS_REFL *)
(*               (both ways), COND_ID, EXCLUDED_MIDDLE (both ways), the      *)
(*               unwinding of ? and ! (UNWIND_ss)                            *)
(*   std_ss      HOL4 std_ss: bool_ss, pairs, options, sums, K I o (PAIR_ss, *)
(*               OPTION_ss, SUM_ss, COMBIN_ss), numerals (REDUCE_ss) and the *)
(*               arithmetic rewrites (ARITH_RWTS_ss)                         *)
(*   arith_ss    HOL4 arith_ss: std_ss with arithmetic (ARITH_LIN_ss)        *)
(*   list_ss ()  HOL4 list_ss: arith_ss, lists (the kit's list rewrites, the  *)
(*               case theorems of list and, when loaded, the [simp] theorems *)
(*               of hol4/list.ml and hol4/rich_list.ml), IN_INSERT,          *)
(*               NOT_IN_EMPTY, IN_UNION                                       *)
(*   srw_ss ()   HOL4 srw_ss (): the project simpset of the current context  *)
(*   SQI_ss ss   HOL4 ss ++ SQI_ss (simple quantifier instantiation): ss with *)
(*               the unwinding conversions (the simpsets above have them)    *)
(* The markers of the kit's lists (ARITH_ss, ONCE th, ...) work in thl.      *)
(*   SIMP_TAC_SS ss thl           HOL4 simp_tac ss thl (no assumptions)      *)
(*   ASM_SIMP_TAC_SS ss thl       HOL4 asm_simp_tac ss thl                    *)
(*   FULL_SIMP_TAC_SS ss thl      HOL4 full_simp_tac ss thl: each assumption, *)
(*                                newest first, with the newer ones (RFS's   *)
(*                                order), then the goal                      *)
(*   REV_FULL_SIMP_TAC_SS ss thl  HOL4 rev_full_simp_tac ss thl (FS's order) *)
(* ========================================================================= *)

let kit_unwind_ss =
  let fkey = `!x:A. P x` and ekey = `?x:A. P x` in
  fun (ss:simpset) ->
    ss_of_conv fkey kit_hol4_unwind_forall_conv
      (ss_of_conv fkey (CHANGED_CONV FORALL_UNWIND_CONV)
        (ss_of_conv ekey (CHANGED_CONV UNWIND_CONV) ss));;

let SQI_ss (ss:simpset) : simpset = kit_unwind_ss ss;;

let bool_ss : simpset =
  kit_unwind_ss
    (ss_of_thms (kit_not_ss_rewrites @
                 [EXISTS_REFL; GSYM EXISTS_REFL; COND_ID; EXCLUDED_MIDDLE;
                  TAUT `!t. ~t \/ t`; TAUT `!t. ~(t /\ ~t)`; SELECT_REFL;
                  TAUT `!b. (if b then T else F) <=> b`;
                  TAUT `!b. (if b then F else T) <=> ~b`])
      (ss_of_maker (kit_hol4_mk_rewrites false) (cake_basic_ss [])));;

let std_ss : simpset =
  let numconvs =
    [`m + n:num`; `m * n:num`; `m - n:num`; `SUC n`; `m EXP n`;
     `m DIV n`; `m MOD n`; `m < n:num`; `m <= n:num`; `m > n:num`;
     `m >= n:num`; `m:num = n`; `PRE n`; `EVEN n`; `ODD n`] in
  let type_rws =
    flat (map (fun ty -> try let ci = case_info_of_tyname ty in
                             ci.ci_def :: ci.ci_distinct @ ci.ci_inject
                         with Failure _ -> [])
              ["prod"; "num"; "sum"; "option"]) in
  let ss = ss_of_thms ([K_THM; I_THM; o_THM; FST; SND; PAIR; PAIR_EQ] @ type_rws @
                       cake_arith_rewrites @ kit_hol4_arith_rewrites) bool_ss in
  itlist (fun k ss -> ss_of_conv k (CHANGED_CONV NUM_RED_CONV) ss) numconvs ss;;

let arith_ss : simpset = kit_arith_lin_ss std_ss;;

let kit_thy_simps (f:string) : thm list =
  try assoc (file_on_path (!load_path) f) (!cake_simp_buckets) with _ -> [];;

let kit_list_ss_memo = ref ([] : (thm list * simpset) list);;

let list_ss () : simpset =
  let thy = kit_thy_simps "hol4/list.ml" @ kit_thy_simps "hol4/rich_list.ml" in
  match filter (fun (l,_) -> cake_same_thms l thy) !kit_list_ss_memo with
    (_,ss)::_ -> ss
  | [] ->
      let ci = try let ci = case_info_of_tyname "list" in
                   ci.ci_def :: ci.ci_distinct @ ci.ci_inject with Failure _ -> [] in
      let ss = ss_of_thms ([HD; TL; LENGTH; APPEND; APPEND_NIL; MAP; NULL; REVERSE; MEM;
                            ALL; EX; NOT_CONS_NIL; CONS_11; IN_INSERT; NOT_IN_EMPTY;
                            IN_UNION] @ ci @ thy) arith_ss in
      kit_list_ss_memo := [thy,ss]; ss;;

let srw_ss () : simpset = cake_active_ss ();;

(* the simpset ss with the theorems and markers of thl (HOL4 mode's order)  *)
let kit_ss_with (ss:simpset) (thl:thm list) : simpset * bool ref list =
  let ss',flags = kit_augment_hol4 ss thl in
  do_list (fun r -> r := false) flags;
  kit_current_once_flags := flags;
  ss',flags;;

let SIMP_TAC_SS (ss:simpset) (thl:thm list) : tactic = fun g ->
  let ss',_ = kit_ss_with ss thl in CONV_TAC (CAKE_SIMPLIFY_CONV ss' []) g;;

let ASM_SIMP_TAC_SS (ss:simpset) (thl:thm list) : tactic = fun g ->
  let ss',_ = kit_ss_with ss thl in SIMP_SS ss' g;;

let kit_full_simp_tac_ss (newest_first:bool) (ss:simpset) (thl:thm list) : tactic = fun g ->
  let ss',flags = kit_ss_with ss thl in
  let reset () = do_list (fun r -> r := false) flags in
  (POP_ASSUM_LIST (fun asms ->
     let order = if newest_first then asms else rev asms in
     let simped =
       rev_itlist (fun th acc -> reset ();
                                 CONV_RULE (KIT_ASM_SIMPLIFY_CONV ss' acc) th :: acc) order [] in
     let av = itlist (union o thm_frees) simped [] in
     MAP_EVERY (CAKE_ASSUME_AV av) (if newest_first then simped else rev simped)) THEN
   (fun g -> reset (); SIMP_SS ss' g)) g;;

let FULL_SIMP_TAC_SS = kit_full_simp_tac_ss true;;
let REV_FULL_SIMP_TAC_SS = kit_full_simp_tac_ss false;;

(* ------------------------------------------------------------------------- *)
(* COOPER_TAC (HOL4 intLib.COOPER_TAC) for the goals the ports meet: the     *)
(* casts of num to int are moved to num (INT_OF_NUM_ADD .. INT_OF_NUM_EQ),  *)
(* then linear arithmetic with the assumptions (ASM_ARITH_TAC), else integer *)
(* linear arithmetic (ASM_INT_ARITH_TAC).  HOL4's COOPER_TAC decides all of *)
(* Presburger arithmetic, quantifiers too (for those: HOL Light's            *)
(* Examples/cooper.ml, COOPER_RULE).                                          *)
(* ------------------------------------------------------------------------- *)

let COOPER_TAC : tactic =
  let rw = REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_GE; INT_OF_NUM_LE; INT_OF_NUM_LT;
                       INT_OF_NUM_GT; INT_OF_NUM_EQ] in
  fun g -> ((rw THEN ASM_ARITH_TAC) ORELSE ASM_INT_ARITH_TAC) g;;
