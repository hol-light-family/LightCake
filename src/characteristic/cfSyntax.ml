(* ========================================================================= *)
(* cfSyntax: port of HOL4 characteristic/cfSyntax.sml (CakeML v3479), the    *)
(* syntax functions of the characteristic formulae of cf.ml: for each CF    *)
(* constant cf_X its term cf_X_tm, mk_cf_X, dest_cf_X and is_cf_X, the term  *)
(* being the constant applied to all its arguments, the environment and the  *)
(* pre- and post-condition included (cf_let n F1 F2 env H Q: 6 arguments).   *)
(*                                                                           *)
(* HOL4's functions step by step (HolKernel.syntax_fns): mk_ instantiates    *)
(* the type of the constant (list_mk_icomb), dest_ recognises the constant   *)
(* by name (HOL4's same_const ignores the type) with exactly the given       *)
(* number of arguments, is_ is can dest_.  Names: HOL4's                      *)
(* (the internal make5, dest5, s4, s5, s6, s8 of HOL4's local block take the *)
(* module prefix).                                                           *)
(* ========================================================================= *)

needs "characteristic/cf.ml";;

type_invention_error := true;;

(* HOL4 list_mk_icomb (tm, args): the type of tm instantiated argument by    *)
(* argument                                                                  *)
let cfSyntax_list_mk_icomb (tm:term) (args:term list) =
  rev_itlist (fun a f -> mk_icomb(f,a)) args tm;;

(* HOL4 same_const c t /\ strip_comb with exactly n arguments                *)
let cfSyntax_dest_n (c:term) (n:int) (tm:term) =
  let name = fst (dest_const c) in
  let f,args = strip_comb tm in
  match f with
    Const(m,_) when m = name && length args = n -> args
  | _ -> failwith ("dest_" ^ name);;

let cfSyntax_make5 tm (a,b,c,d,e) = cfSyntax_list_mk_icomb tm [a;b;c;d;e];;

let cfSyntax_dest5 c tm =
  match cfSyntax_dest_n c 5 tm with
    [t1;t2;t3;t4;t5] -> (t1,t2,t3,t4,t5)
  | _ -> failwith "cfSyntax_dest5";;

let make6 tm (a,b,c,d,e,f) = cfSyntax_list_mk_icomb tm [a;b;c;d;e;f];;

let dest6 c tm =
  match cfSyntax_dest_n c 6 tm with
    [t1;t2;t3;t4;t5;t6] -> (t1,t2,t3,t4,t5,t6)
  | _ -> failwith "dest6";;

let make8 tm (a,b,c,d,e,f,g,h) = cfSyntax_list_mk_icomb tm [a;b;c;d;e;f;g;h];;

let dest8 c tm =
  match cfSyntax_dest_n c 8 tm with
    [t1;t2;t3;t4;t5;t6;t7;t8] -> (t1,t2,t3,t4,t5,t6,t7,t8)
  | _ -> failwith "dest8";;

(* HOL4 HolKernel.syntax_fns4 "cf" and syntax_fns with make5/6/8: the        *)
(* constant, the maker, the destructor and the recogniser                    *)
let cfSyntax_s4 (name:string) =
  let tm = mk_const(name,[]) in
  let mk (a,b,c,d) = cfSyntax_list_mk_icomb tm [a;b;c;d] in
  let dest t = match cfSyntax_dest_n tm 4 t with
                 [t1;t2;t3;t4] -> (t1,t2,t3,t4)
               | _ -> failwith ("dest_" ^ name) in
  (tm, mk, dest, can dest);;

let cfSyntax_s5 (name:string) =
  let tm = mk_const(name,[]) in
  (tm, cfSyntax_make5 tm, cfSyntax_dest5 tm, can (cfSyntax_dest5 tm));;

let cfSyntax_s6 (name:string) =
  let tm = mk_const(name,[]) in
  (tm, make6 tm, dest6 tm, can (dest6 tm));;

let cfSyntax_s8 (name:string) =
  let tm = mk_const(name,[]) in
  (tm, make8 tm, dest8 tm, can (dest8 tm));;

let (cf_let_tm, mk_cf_let, dest_cf_let, is_cf_let) = cfSyntax_s6 "cf_let";;
let (cf_lit_tm, mk_cf_lit, dest_cf_lit, is_cf_lit) = cfSyntax_s4 "cf_lit";;
let (cf_con_tm, mk_cf_con, dest_cf_con, is_cf_con) = cfSyntax_s5 "cf_con";;
let (cf_var_tm, mk_cf_var, dest_cf_var, is_cf_var) = cfSyntax_s4 "cf_var";;
let (cf_fun_tm, mk_cf_fun, dest_cf_fun, is_cf_fun) = cfSyntax_s8 "cf_fun";;
let (cf_fun_rec_tm, mk_cf_fun_rec, dest_cf_fun_rec, is_cf_fun_rec) = cfSyntax_s6 "cf_fun_rec";;
let (cf_app_tm, mk_cf_app, dest_cf_app, is_cf_app) = cfSyntax_s6 "cf_app";;
let (cf_log_tm, mk_cf_log, dest_cf_log, is_cf_log) = cfSyntax_s6 "cf_log";;
let (cf_if_tm, mk_cf_if, dest_cf_if, is_cf_if) = cfSyntax_s6 "cf_if";;
let (cf_match_tm, mk_cf_match, dest_cf_match, is_cf_match) = cfSyntax_s5 "cf_match";;
let (cf_handle_tm, mk_cf_handle, dest_cf_handle, is_cf_handle) = cfSyntax_s5 "cf_handle";;
let (cf_raise_tm, mk_cf_raise, dest_cf_raise, is_cf_raise) = cfSyntax_s4 "cf_raise";;
