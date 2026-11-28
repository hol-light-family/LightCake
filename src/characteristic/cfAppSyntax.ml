(* ========================================================================= *)
(* cfAppSyntax: port of HOL4 characteristic/cfAppSyntax.sml (CakeML v3479),  *)
(* the syntax functions of cfApp.ml's app_basic, app and curried (HOL Light  *)
(* constants cfApp_app_basic, cfApp_app and cf_curried): the term, the maker, *)
(* the destructor and the recogniser of the constant applied to all its      *)
(* arguments (app p f xs H Q: 5 arguments; curried p n f: 3).                *)
(*                                                                           *)
(* As cfSyntax.ml: HOL4's syntax_fns step by step (type instantiation in mk_,*)
(* the constant recognised by name with exactly that many arguments).       *)
(* Names: HOL4's (the internal make5,                                        *)
(* dest5, s3, s5 take the module prefix).                                    *)
(* ========================================================================= *)

needs "characteristic/cfApp.ml";;
needs "characteristic/cfSyntax.ml";;

type_invention_error := true;;

let cfAppSyntax_make5 tm (a,b,c,d,e) = cfSyntax_list_mk_icomb tm [a;b;c;d;e];;

let cfAppSyntax_dest5 c tm =
  match cfSyntax_dest_n c 5 tm with
    [t1;t2;t3;t4;t5] -> (t1,t2,t3,t4,t5)
  | _ -> failwith "cfAppSyntax_dest5";;

let cfAppSyntax_s3 (name:string) =
  let tm = mk_const(name,[]) in
  let mk (a,b,c) = cfSyntax_list_mk_icomb tm [a;b;c] in
  let dest t = match cfSyntax_dest_n tm 3 t with
                 [t1;t2;t3] -> (t1,t2,t3)
               | _ -> failwith ("dest_" ^ name) in
  (tm, mk, dest, can dest);;

let cfAppSyntax_s5 (name:string) =
  let tm = mk_const(name,[]) in
  (tm, cfAppSyntax_make5 tm, cfAppSyntax_dest5 tm, can (cfAppSyntax_dest5 tm));;

let (app_basic_tm, mk_app_basic, dest_app_basic, is_app_basic) = cfAppSyntax_s5 "cfApp_app_basic";;
let (app_tm, mk_app, dest_app, is_app) = cfAppSyntax_s5 "cfApp_app";;
let (curried_tm, mk_curried, dest_curried, is_curried) = cfAppSyntax_s3 "cf_curried";;
