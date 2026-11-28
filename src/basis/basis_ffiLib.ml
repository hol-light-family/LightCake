(* ========================================================================= *)
(* basis_ffiLib: port of HOL4 basis/basis_ffiLib.sml (CakeML v3479).        *)
(* Automation for instantiating the FFI oracle with the basis library       *)
(* functions, and removing CF separation logic: prove_sem_thm name          *)
(* code_const_name spec turns a whole-program specification spec of the     *)
(* function name (whole_prog_spec, or one of its variants) of the current    *)
(* program state into the semantics of the whole program with the call of   *)
(* name () at its end, the program defined as the constant code_const_name. *)
(*                                                                           *)
(* HOL4's algorithm step by step: the Decls theorem of the program state     *)
(* (ml_progLib), instantiated with basis_ffi_term and given with spec to    *)
(* whole_prog_spec_IMP (or its variants, in HOL4's order), the main call's  *)
(* name, HOL4's remove_snocs_conv, the definition of the program constant,  *)
(* the lookup of name (nsLookup_conv), and the two evaluations (the FFI     *)
(* state is unchanged, the references are the basis references); each step *)
(* prints its time, as HOL4's does.  Differences, forced by HOL Light:      *)
(* - The times are CPU seconds (Sys.time; HOL4: wall-clock Time.now).       *)
(* - HOL4's EVAL_TAC is evaluation with ml_progLib's compset ml_prog_cs     *)
(*   (ML_PROG_EVAL_CONV; HOL4's EVAL has the abbreviations of the program   *)
(*   state as ml_prog_cs has them).  HOL4's EVAL also unfolds is_refs_basis *)
(*   (every HOL4 Definition is in EVAL's compset): here is_refs_basis_def   *)
(*   is rewritten first.  The last EVAL_TAC, on 2052 <= LENGTH (REPLICATE    *)
(*   2052 (word 0)), needs REPLICATE, which ml_prog_cs lacks: it is          *)
(*   evaluation with the compset of ml_parseLib of the                       *)
(*   definitions of REPLICATE and LENGTH (basis_ffiLib_cs).                  *)
(* - HOL4's REWR_CONV LET_THM THENC BETA_CONV is HOL Light's let_CONV       *)
(*   (which also removes LET_END).                                           *)
(* - HOL4's simp_tac std_ss and SIMP_RULE bool_ss are cfHeapsBaseLib's bool *)
(*   simpset (HOL Light's basic simpset with HOL4's NOT_ss and UNWIND_ss);   *)
(*   HOL4's AND_IMP_INTRO is hol4/basic.ml's, store_v_11 is injectivity     *)
(*   "store_v", listTheory's SNOC_APPEND is hol4/list.ml's                  *)
(*   LISTAUX_SNOC_APPEND.                                                    *)
(* - HOL4's new_definition (code_const_name ^ "_def[compute]") is           *)
(*   new_definition with the theorem added to ml_prog_cs (the [compute]     *)
(*   attribute) and saved in ml_progLib's table under code_const_name ^      *)
(*   "_def" (ml_prog_fetch; HOL4 stores it in the theory).  The program is   *)
(*   big (hello_prog: 98 declarations, about 1.2 million term nodes): a user *)
(*   printer prints it as <the program code_const_name>.                     *)
(* ========================================================================= *)

needs "misc/misc.ml";;
needs "hol4/basic.ml";;
needs "hol4/list.ml";;
needs "hol4/set_sep.ml";;
needs "translator/ml_prog.ml";;
needs "translator/ml_progLib.ml";;
needs "translator/ml_translatorLib.ml";;
needs "translator/ml_parseLib.ml";;
needs "characteristic/cfHeapsBase.ml";;
needs "characteristic/cfHeapsBaseLib.ml";;
needs "basis/CommandLineProof.ml";;
needs "basis/TextIOProof_p1.ml";;
needs "basis/basis_ffi.ml";;

type_invention_error := true;;

(* the FFI state basis_ffi ext cl fs of whole_prog_spec_IMP's Decls *)
let basis_ffi_term =
  whole_prog_spec_IMP
  |> concl |> rator |> rand |> rand
  |> rator |> rator |> rator |> rand |> rand;;

let simple_timer t =
  let new_t = Sys.time () in
  Format.print_string (" " ^ Printf.sprintf "%.1f" (new_t -. t) ^ " seconds\n");
  Format.print_flush ();
  new_t;;

(* the program terms that the printer elides, with their constants' names *)
let basis_ffiLib_elided = ref ([] : (term * string) list);;

install_user_printer ("basis_ffiLib_code", fun fmt tm ->
  match List.filter (fun (t,_) -> t == tm) !basis_ffiLib_elided with
    (_,n)::_ -> Format.pp_print_string fmt ("<the program " ^ n ^ ">")
  | [] -> failwith "basis_ffiLib_code");;

(* HOL4's last EVAL_TAC of prove_sem_thm, on 2052 <= LENGTH (REPLICATE     *)
(* 2052 (word 0)): the compset of ml_parseLib of REPLICATE and               *)
(* LENGTH (ml_prog_cs has no REPLICATE)                                      *)
let basis_ffiLib_cs =
  lazy (mlp_closure_compset [`REPLICATE:num->A->(A)list`; `LENGTH:(A)list->num`]);;

let prove_sem_thm name code_const_name spec =
  let t = Sys.time () in
  let print_pad s =
    Format.print_string (s ^ " " ^ String.make (max 0 (50 - String.length s)) '_');
    Format.print_flush () in
  let () = print_pad "prove_sem_thm: collecting declarations" in
  let decls_lemma =
    get_ml_prog_state ()
    |> ml_prog_get_thm
    |> REWRITE_RULE [ML_code_def; ML_code_env_def] in
  let t = simple_timer t in
  let () = print_pad "prove_sem_thm: instantiating main theorem" in
  let spec = UNDISCH_ALL spec in
  let th1 = CONJ spec (decls_lemma |> GEN_ALL |> ISPEC basis_ffi_term |> SPEC_ALL) in
  let th2 =
    try MATCH_MP whole_prog_spec_IMP th1 with Failure _ ->
    try MATCH_MP whole_prog_spec_SOME_IMP th1 with Failure _ ->
    try MATCH_MP whole_prog_spec_IMP' th1 with Failure _ ->
    try MATCH_MP whole_prog_spec2_IMP th1 with Failure _ ->
    MATCH_MP whole_prog_spec_ffidiv_IMP th1 in
  let t = simple_timer t in
  let () = print_pad "prove_sem_thm: removing snocs from code" in
  let remove_snocs_conv =
    PURE_REWRITE_CONV [LISTAUX_SNOC_APPEND] THENC
    PURE_REWRITE_CONV [GSYM APPEND_ASSOC] THENC
    PURE_REWRITE_CONV [APPEND] in
  let th3 = SPEC (ml_prog_mk_mlstring name) th2
            |> CONV_RULE (RAND_CONV remove_snocs_conv) in
  let code_tm = th3 |> concl |> rand in
  let code_v = mk_var (code_const_name, type_of code_tm) in
  let t = simple_timer t in
  let () = print_pad ("prove_sem_thm: defining " ^ code_const_name) in
  let () = basis_ffiLib_elided := (code_tm, code_const_name) :: !basis_ffiLib_elided in
  let code_def = new_definition (mk_eq (code_v, code_tm)) in
  let () = Compute.add_thms [code_def] ml_prog_cs in
  let _ = ml_prog_save_thm (code_const_name ^ "_def") code_def in
  let th4 = th3 |> CONV_RULE (RAND_CONV (K (SYM code_def)))
                |> CONV_RULE let_CONV in
  let t = simple_timer t in
  let () = print_pad ("prove_sem_thm: using nsLookup for " ^ name ^ " in env") in
  let th5 =
    let g1 = th4 |> concl |> dest_imp |> fst in
    let l = g1 |> dest_eq |> fst |> nsLookup_conv in
    let l1 = prove (g1, REWRITE_TAC [l]) in
    MP th4 l1 in
  let t = simple_timer t in
  let () = print_pad "prove_sem_thm: proving ffi is unchanged" in
  let th6 =
    let g2 = th5 |> concl |> dest_imp |> fst in
    let l2 = prove (g2, CONV_TAC ML_PROG_EVAL_CONV) in
    MP th5 l2 in
  let t = simple_timer t in
  let () = print_pad "prove_sem_thm: checking refs are basis refs" in
  let th7 =
    let g2 = th6 |> concl |> dest_imp |> fst in
    let l2 = prove (g2,
                    REWRITE_TAC [is_refs_basis_def] THEN CONV_TAC ML_PROG_EVAL_CONV
                    THEN REWRITE_TAC [injectivity "store_v"; APPEND; CONS_11; basis_refs_eqs]
                    THEN CONV_TAC (cfHeapsBaseLib_bool_ss_conv [])
                    THEN CONV_TAC (mlp_eval (Lazy.force basis_ffiLib_cs))) in
    MP th6 l2 in
  let th8 = th7 |> DISCH_ALL
                |> CONV_RULE (cfHeapsBaseLib_bool_ss_conv [GSYM CONJ_ASSOC; AND_IMP_INTRO]) in
  let _ = simple_timer t in
  let () = Format.print_string "prove_sem_thm: done\n"; Format.print_flush () in
  th8;;
