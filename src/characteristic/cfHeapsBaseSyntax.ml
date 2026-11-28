(* ========================================================================= *)
(* cfHeapsBaseSyntax: port of HOL4 characteristic/cfHeapsBaseSyntax.sml      *)
(* (CakeML v3479), syntax functions for the heap assertions of               *)
(* characteristic/cfHeapsBase.ml, with the star-list functions of HOL4's     *)
(* examples/machine-code/hoare-triple/helperLib.sml that the CF libraries    *)
(* use (list_dest, mk_star, list_mk_star, dest_star).                        *)
(*                                                                           *)
(* As in HOL4, constants are recognised by name (HOL4's same_const ignores   *)
(* the type).  Names: HOL4's, except                                         *)
(* is_cond and mk_cond, which HOL Light binds (cf_is_cond, cf_mk_cond).     *)
(* HOL4's ffi_proj is the closed type                                        *)
(* (FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list) of              *)
(* cfHeapsBase.ml; dest_ffi_proj returns the type standing for FFI.          *)
(* Not ported yet: mk_cell .. mk_IOx and the other constructors, and the    *)
(* POSTf constructor (unported in HOL4 too).  Ported for xlet_auto:          *)
(* dest_post, is_post, mk_post, mk_postvd, mk_posted and                    *)
(* helperLib's mk_sep_exists, dest_sep_exists.                               *)
(* ========================================================================= *)

needs "characteristic/cfHeapsBase.ml";;

type_invention_error := true;;

let heap_part_ty = `:heap_part`;;
let heap_ty = `:heap`;;
let hprop_ty = `:hprop`;;
let res_ty = `:res`;;

let ffi_proj_format = `:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)`;;

let mk_ffi_proj_ty (ty:hol_type) = type_subst [ty,`:FFI`] ffi_proj_format;;

let dest_ffi_proj (ty:hol_type) =
  match type_match ffi_proj_format ty [] with
    [t,_] -> t
  | [] -> `:FFI`
  | _ -> failwith "dest_ffi_proj";;

let is_ffi_proj ty = can dest_ffi_proj ty;;

(* f a b, f the constant of the given name *)
let cfHeapsBaseSyntax_dest_binop name tm =
  match tm with
    Comb(Comb(Const(n,_),l),r) when n = name -> l,r
  | _ -> failwith ("dest " ^ name);;

let dest_sep_imp = cfHeapsBaseSyntax_dest_binop "SEP_IMP";;
let is_sep_imp tm = can dest_sep_imp tm;;
let dest_sep_imppost = cfHeapsBaseSyntax_dest_binop "SEP_IMPPOST";;
let is_sep_imppost tm = can dest_sep_imppost tm;;

let dest_cell = cfHeapsBaseSyntax_dest_binop "cf_cell";;
let dest_REF = cfHeapsBaseSyntax_dest_binop "cf_REF";;
let dest_ARRAY = cfHeapsBaseSyntax_dest_binop "cf_ARRAY";;
let dest_W8ARRAY = cfHeapsBaseSyntax_dest_binop "cf_W8ARRAY";;
let dest_IO tm =
  match tm with
    Comb(Comb(Comb(Const("cf_IO",_),s),u),ns) -> s,u,ns
  | _ -> failwith "dest_IO";;

let is_cell tm = can dest_cell tm;;
let is_REF tm = can dest_REF tm;;
let is_ARRAY tm = can dest_ARRAY tm;;
let is_W8ARRAY tm = can dest_W8ARRAY tm;;
let is_IO tm = can dest_IO tm;;

let cf_is_cond tm =
  match tm with Comb(Const("set_sep_cond",_),_) -> true | _ -> false;;

let cond_tm = `set_sep_cond:bool->hprop`;;
let cf_mk_cond tm = mk_comb(cond_tm,tm);;

let is_sep_exists tm =
  match tm with Comb(Const("SEP_EXISTS",_),_) -> true | _ -> false;;

let emp_tm = `set_sep_emp:hprop`;;

(* POSTv, POSTe, POSTd binders; POSTve, POSTvd, POSTed of two abstractions *)
let cfHeapsBaseSyntax_dest_binder name tm =
  match tm with
    Comb(Const(n,_),Abs(v,b)) when n = name -> v,b
  | _ -> failwith ("dest " ^ name);;

let dest_postv = cfHeapsBaseSyntax_dest_binder "POSTv";;
let is_postv tm = can dest_postv tm;;
let dest_poste = cfHeapsBaseSyntax_dest_binder "POSTe";;
let is_poste tm = can dest_poste tm;;
let dest_postf = cfHeapsBaseSyntax_dest_binder "POSTf";;
let is_postf tm = can dest_postf tm;;
let dest_postd = cfHeapsBaseSyntax_dest_binder "POSTd";;
let is_postd tm = can dest_postd tm;;

let postv_tm = `(POSTv):(v->hprop)->res->hprop`;;
let poste_tm = `(POSTe):(v->hprop)->res->hprop`;;
let postd_tm = `(POSTd):(io_event llist->bool)->res->hprop`;;

let mk_postv (v,c) = mk_comb(postv_tm,mk_abs(v,c));;
let mk_poste (v,c) = mk_comb(poste_tm,mk_abs(v,c));;
let mk_postd (io,c) = mk_comb(postd_tm,mk_abs(io,c));;

let cfHeapsBaseSyntax_dest_post2 name tm =
  match tm with
    Comb(Comb(Const(n,_),Abs(v1,b1)),Abs(v2,b2)) when n = name -> v1,b1,v2,b2
  | _ -> failwith ("dest " ^ name);;

let dest_postve = cfHeapsBaseSyntax_dest_post2 "POSTve";;
let is_postve tm = can dest_postve tm;;
let dest_postvd = cfHeapsBaseSyntax_dest_post2 "POSTvd";;
let is_postvd tm = can dest_postvd tm;;
let dest_posted = cfHeapsBaseSyntax_dest_post2 "POSTed";;
let is_posted tm = can dest_posted tm;;

let postve_tm = `POSTve:(v->hprop)->(v->hprop)->res->hprop`;;
let mk_postve (v,pv,e,pe) =
  mk_comb(mk_comb(postve_tm,mk_abs(v,pv)),mk_abs(e,pe));;

let postvd_tm = `POSTvd:(v->hprop)->((io_event)llist->bool)->res->hprop`;;
let mk_postvd (v,pv,io,pd) =
  mk_comb(mk_comb(postvd_tm,mk_abs(v,pv)),mk_abs(io,pd));;

let posted_tm = `POSTed:(v->hprop)->((io_event)llist->bool)->res->hprop`;;
let mk_posted (e,pe,io,pd) =
  mk_comb(mk_comb(posted_tm,mk_abs(e,pe)),mk_abs(io,pd));;

(* POST Qv Qe Qf Qd: the bound variables and bodies of the four parts       *)
(* (Qf of three variables: name, conf, bytes), in HOL4's order               *)
let post_tm =
  `POST:(v->hprop)->(v->hprop)->(mlstring->((8)word)list->((8)word)list->hprop)->
        ((io_event)llist->bool)->res->hprop`;;

let dest_post tm =
  try
    let c',postd_abs = dest_comb tm in
    let c'',postf_abs = dest_comb c' in
    let c''',poste_abs = dest_comb c'' in
    let ptm,postv_abs = dest_comb c''' in
    match ptm with
      Const("POST",_) ->
        let postv_v,postv_pred = dest_abs postv_abs in
        let poste_v,poste_pred = dest_abs poste_abs in
        let postf_name,postf_abs' = dest_abs postf_abs in
        let postf_conf,postf_abs'' = dest_abs postf_abs' in
        let postf_bytes,postf_pred = dest_abs postf_abs'' in
        let postd_io,postd_pred = dest_abs postd_abs in
        (postv_v,postv_pred,poste_v,poste_pred,
         [postf_name;postf_conf;postf_bytes],postf_pred,postd_io,postd_pred)
    | _ -> failwith ""
  with Failure _ -> failwith "dest_post: Not a POST abstraction";;

let is_post tm =
  try let c',_ = dest_comb tm in
      let c'',_ = dest_comb c' in
      let c''',_ = dest_comb c'' in
      let ptm,_ = dest_comb c''' in
      (match ptm with Const("POST",_) -> true | _ -> false)
  with Failure _ -> false;;

let mk_post (postv_v,postv_abs,poste_v,poste_abs,postf_vl,postf_abs,postd_io,postd_abs) =
  let postv_pred = mk_abs(postv_v,postv_abs)
  and poste_pred = mk_abs(poste_v,poste_abs)
  and postf_pred = itlist (fun v t -> mk_abs(v,t)) postf_vl postf_abs
  and postd_pred = mk_abs(postd_io,postd_abs) in
  List.fold_left (fun f x -> mk_comb(f,x)) post_tm
    [postv_pred; poste_pred; postf_pred; postd_pred];;

(* ------------------------------------------------------------------------- *)
(* helperLib: star lists                                                     *)
(* ------------------------------------------------------------------------- *)

(* HOL4 list_dest f: flatten the tree of f (both sides) *)
let rec list_dest (f:term->term*term) tm =
  try let x,y = f tm in list_dest f x @ list_dest f y with Failure _ -> [tm];;

let dest_star = cfHeapsBaseSyntax_dest_binop "STAR";;

let cfHeapsBaseSyntax_star_tm = `(STAR):hprop->hprop->hprop`;;

let mk_star (x,y) =
  if type_of x = hprop_ty then mk_comb(mk_comb(cfHeapsBaseSyntax_star_tm,x),y)
  else mk_icomb(mk_icomb(`(STAR):((A->bool)->bool)->((A->bool)->bool)->((A->bool)->bool)`,x),y);;

(* left nested, emp for the empty list (HOL4: list_mk_star xs hprop_ty) *)
let list_mk_star xs =
  match xs with
    [] -> emp_tm
  | x::rest -> List.fold_left (fun acc y -> mk_star(acc,y)) x rest;;

(* helperLib mk_sep_exists (v,tm): SEP_EXISTS (\v. tm), the type of         *)
(* SEP_EXISTS instantiated to the abstraction's                              *)
let cfHeapsBaseSyntax_sep_exists_tm = mk_const("SEP_EXISTS",[]);;

let mk_sep_exists (v,tm) =
  let tm2 = mk_abs(v,tm) in
  let t_ty = hd (snd (dest_type (type_of cfHeapsBaseSyntax_sep_exists_tm))) in
  mk_comb(inst (type_match t_ty (type_of tm2) []) cfHeapsBaseSyntax_sep_exists_tm, tm2);;

(* helperLib dest_sep_exists: SEP_EXISTS (\v. tm) as (v,tm) *)
let dest_sep_exists tm =
  try
    let x,z = dest_comb tm in
    if fst (dest_const x) = "SEP_EXISTS" then dest_abs z else failwith ""
  with Failure _ -> failwith "dest_sep_exists";;
