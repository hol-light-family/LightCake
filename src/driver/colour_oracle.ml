(* ========================================================================= *)
(* colour_oracle: register colourings computed outside the logic, for the   *)
(* col_oracle of word_to_word_config.  Not a port of a HOL4 file: HOL4's    *)
(* in-logic compilations get their colourings from reg_allocComputeLib     *)
(* (the IRC allocator run in SML); this one is a greedy colouring, so its   *)
(* code differs from cake's (reg_alg 2, IRC).                               *)
(*                                                                           *)
(* The input is a value of to_livesets (backend.ml),                         *)
(*   ((k,data),c,names,p),                                                   *)
(* data holding, for each function of p, its clash tree, moves, spill costs, *)
(* forced pairs and forced stack variables.  The output is one              *)
(* SOME col : num spt per function, which from_livesets checks              *)
(* (oracle_colour_ok, word_alloc.ml):                                        *)
(* - col is injective on every live set of check_clash_tree: the clash tree *)
(*   is walked here exactly as check_clash_tree walks it, and each live set *)
(*   it builds becomes a clique of an interference graph;                    *)
(* - the forced pairs get different colours;                                 *)
(* - the names that every_stack_var reads (the cutsets of calls, Alloc,      *)
(*   FFI and Install) get stack colours (>= k);                              *)
(* - the physical (even) variables are left out of col (every_even_colour): *)
(*   total_colour maps them to themselves, colour x DIV 2.                   *)
(* A colouring that fails the check is not a soundness issue: from_livesets *)
(* then runs the allocator of the logic for that function.                   *)
(* ========================================================================= *)

module Co_set = Set.Make(struct type t = int let compare = compare end);;

let co_num tm = dest_small_numeral tm;;

(* the components of a right-nested tuple (its last component no pair) *)
let rec co_tuple tm =
  try let a,b = dest_pair tm in a :: co_tuple b with Failure _ -> [tm];;

(* the keys of an sptree: in BN t1 t2, key m of t1 is 2m+2, of t2 2m+1 *)
let co_spt_keys tm =
  let rec go tm f acc =
    match strip_comb tm with
      Const("LN",_),[] -> acc
    | Const("LS",_),[_] -> f 0 :: acc
    | Const("BN",_),[t1;t2] ->
        go t1 (fun m -> f (2 * m + 2)) (go t2 (fun m -> f (2 * m + 1)) acc)
    | Const("BS",_),[t1;_;t2] ->
        f 0 :: go t1 (fun m -> f (2 * m + 2)) (go t2 (fun m -> f (2 * m + 1)) acc)
    | _ -> failwith "co_spt_keys" in
  go tm (fun m -> m) [];;

(* the keys of a cutsets (a pair of sptrees) *)
let co_cutset_keys tm =
  let a,b = dest_pair tm in co_spt_keys a @ co_spt_keys b;;

(* ------------------------------------------------------------------------- *)
(* The interference graph of a clash tree, by check_clash_tree's walk.       *)
(* ------------------------------------------------------------------------- *)

type co_graph = { co_adj : (int, Co_set.t ref) Hashtbl.t };;

let co_node g x =
  try Hashtbl.find g.co_adj x
  with Not_found -> let r = ref Co_set.empty in Hashtbl.add g.co_adj x r; r;;

let co_edge g x y =
  if x <> y then
    (let rx = co_node g x and ry = co_node g y in
     rx := Co_set.add y !rx; ry := Co_set.add x !ry);;

(* check_partial_col: each x of xs not live yet clashes with the live set *)
let co_partial g xs live =
  List.fold_left (fun live x ->
      ignore (co_node g x);
      if Co_set.mem x live then live
      else (Co_set.iter (fun y -> co_edge g x y) live; Co_set.add x live))
    live xs;;

(* check_col: a clique *)
let co_clique g xs = co_partial g xs Co_set.empty;;

let rec co_walk g tree live =
  match strip_comb tree with
    Const("Delta",_),[w;r] ->
      let w = map co_num (dest_list w) and r = map co_num (dest_list r) in
      ignore (co_partial g w live);
      let del_w = List.fold_left (fun s x -> Co_set.remove x s) live w in
      co_partial g r del_w
  | Const("reg_alloc_Set",_),[t] -> co_clique g (co_spt_keys t)
  | Const("reg_alloc_Branch",_),[topt;t1;t2] ->
      let o1 = co_walk g t1 live in
      let o2 = co_walk g t2 live in
      (match strip_comb topt with
         Const("NONE",_),[] -> co_partial g (Co_set.elements (Co_set.diff o2 o1)) o1
       | Const("SOME",_),[t] -> co_clique g (co_spt_keys t)
       | _ -> failwith "co_walk: Branch")
  | Const("reg_alloc_Seq",_),[t1;t2] -> co_walk g t1 (co_walk g t2 live)
  | _ -> failwith "co_walk";;

(* ------------------------------------------------------------------------- *)
(* The names of a program that every_stack_var reads.                        *)
(* ------------------------------------------------------------------------- *)

let rec co_stack_names prog acc =
  match strip_comb prog with
    Const("wl_FFI",_),[_;_;_;_;_;names] -> co_cutset_keys names @ acc
  | Const("wl_Install",_),[_;_;_;_;names] -> co_cutset_keys names @ acc
  | Const("wl_Alloc",_),[_;names] -> co_cutset_keys names @ acc
  | Const("wl_Call",_),[ret;_;_;h] ->
      (match strip_comb ret with
         Const("SOME",_),[r] ->
           (match co_tuple r with
              [_;cutset;rh;_;_] ->
                let acc = co_cutset_keys cutset @ co_stack_names rh acc in
                (match strip_comb h with
                   Const("SOME",_),[hh] ->
                     (match co_tuple hh with
                        [_;hp;_;_] -> co_stack_names hp acc
                      | _ -> failwith "co_stack_names: handler")
                 | _ -> acc)
            | _ -> failwith "co_stack_names: ret")
       | _ -> acc)
  | Const("MustTerminate",_),[s] -> co_stack_names s acc
  | Const("wl_Seq",_),[s1;s2] -> co_stack_names s1 (co_stack_names s2 acc)
  | Const("wl_If",_),[_;_;_;e2;e3] -> co_stack_names e2 (co_stack_names e3 acc)
  | Const("wl_Loop",_),[_;body;_] -> co_stack_names body acc
  | _ -> acc;;

(* ------------------------------------------------------------------------- *)
(* Greedy colouring.  Physical variables (even) have the colour x DIV 2.     *)
(* The others, in increasing order, get the colour of a move partner when   *)
(* it is free, else the least free register colour (< k), else the least    *)
(* free stack colour (>= k); the stack names get only stack colours.         *)
(* ------------------------------------------------------------------------- *)

let co_is_phy x = x mod 2 = 0;;

(* the moves (pri,x,y) of get_prefs, by variable; other shapes are ignored *)
let co_moves heu =
  let tbl = Hashtbl.create 100 in
  (try List.iter (fun m ->
       match co_tuple m with
         [_;x;y] ->
           let x = co_num x and y = co_num y in
           Hashtbl.add tbl x y; Hashtbl.add tbl y x
       | _ -> ()) (dest_list heu)
   with Failure _ -> ());
  tbl;;

let co_colour k tree heu forced prog =
  let g = { co_adj = Hashtbl.create 1000 } in
  ignore (co_walk g tree Co_set.empty);
  List.iter (fun p -> let x,y = dest_pair p in co_edge g (co_num x) (co_num y))
    (dest_list forced);
  let stack = List.fold_left (fun s x -> Co_set.add x s) Co_set.empty
                (co_stack_names prog []) in
  Co_set.iter (fun x -> ignore (co_node g x)) stack;
  let moves = co_moves heu in
  let col = Hashtbl.create 1000 in
  let colour_of x =
    if co_is_phy x then Some (x / 2) else
    try Some (Hashtbl.find col x) with Not_found -> None in
  let vars = List.sort compare
    (Hashtbl.fold (fun x _ l -> if co_is_phy x then l else x :: l) g.co_adj []) in
  List.iter (fun x ->
      let used = Co_set.fold (fun y s ->
          match colour_of y with Some c -> Co_set.add c s | None -> s)
          !(co_node g x) Co_set.empty in
      let on_stack = Co_set.mem x stack in
      let ok c = not (Co_set.mem c used) && (if on_stack then c >= k else true) in
      let pref = List.fold_left (fun r y ->
          match r with Some _ -> r | None ->
            (match colour_of y with Some c when ok c -> Some c | _ -> None))
          None (Hashtbl.find_all moves x) in
      let rec least c = if ok c then c else least (c + 1) in
      let c = match pref with
          Some c -> c
        | None -> let c = least (if on_stack then k else 0) in
                  if c < k || on_stack then c else least k in
      Hashtbl.replace col x c) vars;
  Hashtbl.fold (fun x c l -> (x,c) :: l) col [];;

(* ------------------------------------------------------------------------- *)
(* The oracle as a term: one SOME col : num spt per function.               *)
(* ------------------------------------------------------------------------- *)

type co_spt = Co_ln | Co_ls of int | Co_bn of co_spt * co_spt | Co_bs of co_spt * int * co_spt;;

(* sptree's insert *)
let rec co_insert k a t =
  match t with
    Co_ln -> if k = 0 then Co_ls a
             else if k mod 2 = 0 then Co_bn (co_insert ((k - 1) / 2) a Co_ln, Co_ln)
             else Co_bn (Co_ln, co_insert ((k - 1) / 2) a Co_ln)
  | Co_ls a' -> if k = 0 then Co_ls a
                else if k mod 2 = 0 then Co_bs (co_insert ((k - 1) / 2) a Co_ln, a', Co_ln)
                else Co_bs (Co_ln, a', co_insert ((k - 1) / 2) a Co_ln)
  | Co_bn (t1,t2) -> if k = 0 then Co_bs (t1, a, t2)
                     else if k mod 2 = 0 then Co_bn (co_insert ((k - 1) / 2) a t1, t2)
                     else Co_bn (t1, co_insert ((k - 1) / 2) a t2)
  | Co_bs (t1,a',t2) -> if k = 0 then Co_bs (t1, a, t2)
                        else if k mod 2 = 0 then Co_bs (co_insert ((k - 1) / 2) a t1, a', t2)
                        else Co_bs (t1, a', co_insert ((k - 1) / 2) a t2);;

let co_spt_term =
  let ty = `:num` in
  let ln = mk_const("LN",[ty,`:A`]) and ls = mk_const("LS",[ty,`:A`])
  and bn = mk_const("BN",[ty,`:A`]) and bs = mk_const("BS",[ty,`:A`]) in
  let rec term t =
    match t with
      Co_ln -> ln
    | Co_ls a -> mk_comb(ls, mk_small_numeral a)
    | Co_bn (t1,t2) -> mk_comb(mk_comb(bn, term t1), term t2)
    | Co_bs (t1,a,t2) -> mk_comb(mk_comb(mk_comb(bs, term t1), mk_small_numeral a), term t2) in
  fun l -> term (List.fold_left (fun t (x,c) -> co_insert x c t) Co_ln l);;

let co_oracle_ty = `:((num spt)option)list`;;

let co_mk_some t = mk_comb(mk_const("SOME",[type_of t,`:A`]), t);;

(* the oracle of a value of to_livesets *)
let co_oracle (lv:term) =
  let kd, rest = dest_pair lv in
  let k, data = dest_pair kd in
  let k = co_num k in
  let p = snd (dest_pair (snd (dest_pair rest))) in
  let progs = map (fun f -> el 2 (co_tuple f)) (dest_list p) in
  let data = dest_list data in
  if length data <> length progs then failwith "co_oracle: data and program differ" else
  let cols = map2 (fun d prog ->
      match co_tuple d with
        tree :: heu :: _ :: forced :: _ ->
          co_mk_some (co_spt_term (co_colour k tree heu forced prog))
      | _ -> failwith "co_oracle: data") data progs in
  mk_list (cols, `:(num spt)option`);;
