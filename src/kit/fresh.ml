(* ========================================================================= *)
(* CakeML kit: deterministic fresh variables, and the item hook (loaded      *)
(* first by kit/kit.ml).                                                     *)
(*                                                                           *)
(* The kit's fresh variables follow the scheme of HOL Light's genvars        *)
(* (HOL Light pull request #219, basics.ml), under kit names, because the    *)
(* project's HOL Light (master 1cd9471) does not have them:                  *)
(*   kit_mk_genvar(n,ty)      the variable _v followed by the number n (a    *)
(*                            form of name that genvar never gives);         *)
(*   kit_genvar_index tms     the least n >= 1 such that no variable named   *)
(*                            _vm with m >= n occurs, free or bound, in the  *)
(*                            terms tms;                                     *)
(*   kit_genvars tms tys      a variable for each type of tys, numbered n,   *)
(*                            n + 1, .. in order (n = kit_genvar_index tms): *)
(*                            distinct from each other and from every        *)
(*                            variable of tms, whatever its type;            *)
(*   kit_gv tms ty            one such variable;                             *)
(*   kit_genvar_index_goal g  the index of the terms of a goal (its          *)
(*                            conclusion, the conclusions and hypotheses of  *)
(*                            its assumptions);                              *)
(*   kit_fresh_abs v bod avoid f   ABS gv (f bod[gv/v]) for a fresh gv apart  *)
(*                            from bod and avoid; if ABS fails (a hypothesis *)
(*                            of the result has a variable named like gv),   *)
(*                            again apart from those hypotheses too (pull    *)
(*                            request #219's via_fresh in the simplifier).   *)
(* Unlike genvar's names (a counter of the session), these depend only on    *)
(* the terms the variables are chosen apart from, so the kit's tactics give  *)
(* the same names in every session and on every toolchain; on a HOL Light    *)
(* with pull request #219 they follow the scheme of HOL Light's own.  The    *)
(* kit uses them wherever it used genvar (every mode: no result changes).    *)
(*                                                                           *)
(* kit_hol4_touch "ID" marks that the code of the HOL4-mode item ID (a       *)
(* kit_hol4 item: cake_with_hol4_off ["ID"] switches it off) ran; it does    *)
(* nothing unless kit_hol4_touch_hook is set (the fallback loads of a kit    *)
(* round record with it which items each proof used).                       *)
(* ========================================================================= *)

let kit_mk_genvar ((n:int),(ty:hol_type)) : term =
  mk_var("_v" ^ string_of_int n,ty);;

let kit_genvar_index : term list -> int =
  let rec number s i l acc =
    if i = l then acc else
    let d = Char.code (String.get s i) - 48 in
    if d < 0 || d > 9 || acc > (max_int - d) / 10 then -1
    else number s (i + 1) l (10 * acc + d) in
  let index s =
    let l = String.length s in
    if l < 3 || String.get s 0 <> '_' || String.get s 1 <> 'v' then -1
    else if String.get s 2 = '0' then (if l = 3 then 0 else -1)
    else number s 2 l 0 in
  let rec scan k tm =
    match tm with
      Var(s,_) -> let i = index s in
                  if i < k then k else if i < max_int then i + 1
                  else failwith "kit_genvar_index: overflow"
    | Const(_,_) -> k
    | Comb(l,r) -> scan (scan k l) r
    | Abs(v,bod) -> scan (scan k v) bod in
  fun tms -> itlist (fun tm k -> scan k tm) tms 1;;

let kit_genvars (tms:term list) (tys:hol_type list) : term list =
  let rec go n l =
    match l with
      [] -> []
    | ty::r -> kit_mk_genvar(n,ty) :: go (n + 1) r in
  if tys = [] then [] else go (kit_genvar_index tms) tys;;

let kit_gv (tms:term list) (ty:hol_type) : term =
  kit_mk_genvar(kit_genvar_index tms,ty);;

let kit_genvar_index_goal ((asl,w):(string * thm) list * term) : int =
  itlist (fun (_,th) n -> max n (kit_genvar_index (concl th :: hyp th)))
         asl (kit_genvar_index [w]);;

let kit_fresh_abs (v:term) (bod:term) (avoid:term list) (f:term -> thm) : thm =
  let attempt avoid =
    let gv = kit_gv (bod :: avoid) (type_of v) in
    gv,f (vsubst [gv,v] bod) in
  let gv,th = attempt avoid in
  try ABS gv th with Failure _ ->
  let gv',th' = attempt (avoid @ hyp th) in
  ABS gv' th';;

let kit_hol4_touch_hook = ref (fun (_:string) -> ());;

let kit_hol4_touch (id:string) : unit = !kit_hol4_touch_hook id;;
