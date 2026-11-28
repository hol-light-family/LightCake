(* ========================================================================= *)
(* SexpProg_part2: the specification part of HOL4 basis/SexpProgScript.sml   *)
(* (CakeML v3479), decision D2: the proofs that inputSexp and its helpers,   *)
(* the CakeML code of SexpProg.ml, are equivalent to the definitions of      *)
(* mlsexp (HOL4 lines 216-631: read_string_aux_imp_post, lex_aux_imp_post    *)
(* and the CF specifications read_string_aux_imp_spec .. inputSexp_spec), in *)
(* HOL4's order, with HOL4's statements and steps (the CF tactics of         *)
(* characteristic/cfTacticsLib.ml and cfLetAutoLib.ml).                      *)
(* ========================================================================= *)

needs "basis/SexpProg.ml";;
needs "basis/TextIOProof_p5.ml";;
needs "characteristic/cfHeapsBaseLib.ml";;
needs "characteristic/cfTacticsBaseLib.ml";;
needs "characteristic/xcf_lib.ml";;
needs "characteristic/cfTacticsLib.ml";;
needs "characteristic/cfLetAutoLib.ml";;

type_invention_error := true;;

(* HOL4: val st = get_ml_prog_state () after the code part: the program     *)
(* state of SexpProg, which the CF tactics read                              *)
translation_extends "SexpProg";;

(* ------------------------------------------------------------------------- *)
(* Helpers of the port (prefix BAS8AUX_)                                     *)
(* ------------------------------------------------------------------------- *)

(* Character literals: HOL4's #"c" is CHR n in the mlsexp definitions (as in *)
(* string4.ml), the literals of the CakeML program are HOL Light's character *)
(* literals (ASCII b7 .. b0), and HOL4's simp decides equations of character *)
(* literals where the kit's simp does not. The HOL4                          *)
(* simp steps that compare them have BAS8AUX_CHAR_SIMPS (as the CHR_DEF      *)
(* in TextIOProof_p6; ORD_DEF for isSpace of a literal), and                 *)
(* BAS8AUX_CHAR_TAC decides the conditions of an induction hypothesis that   *)
(* HOL4's xapp simplifies away.                                              *)
let BAS8AUX_CHAR_SIMPS = [CHR_DEF; injectivity "char"; ORD_DEF; BITVAL_CLAUSES];;

let BAS8AUX_CHAR_TAC : tactic =
  CONV_TAC (DEPTH_CONV MLP_CHR_CONV THENC REWRITE_CONV[injectivity "char"]);;

(* HOL4 qmatch_goalsub_abbrev_tac `pat` as BAS6SAUX_MATCH_GOALSUB_ABBREV_TAC *)
(* (TextIOProof_p1), and also for a pattern variable matched to a variable  *)
(* (HOL4's markerLib.ABB on every binding but those of _ variables; the p1  *)
(* helper leaves those, and p1 is frozen)                                    *)
let BAS8AUX_MATCH_GOALSUB_ABBREV_TAC (s:string) : tactic = fun (asl,w as g) ->
  let fr = itlist (fun (_,th) acc -> union (frees (concl th)) acc) asl (frees w) in
  let pat = kit_parse_in fr s in
  let fixed = intersect (frees pat) fr in
  let binds = tryfind (fun (t,bvs) ->
      let ti,_ = BAS6SAUX_FO_MATCH fixed pat t in
      let ti = filter (fun (_,v) -> not (kit_is_uscore v)) ti in
      if exists (fun (t,_) -> exists (fun b -> vfree_in b t) bvs) ti
      then failwith "bound variable" else
      let b = filter (fun (t,v) -> not (t = v)) ti in
      if b = [] then failwith "nothing to abbreviate" else b)
    (kit_rename_places ["sg0"] g) in
  MAP_EVERY (fun (t,v) -> ABBREV_TAC (mk_eq(v,t))) binds g;;

(* HOL4 drule_all_then ttac th: ttac of th with every antecedent discharged *)
(* by the assumptions (the kit has DRULE_ALL, which MP_TACs the result)     *)
let BAS8AUX_DRULE_ALL_THEN (ttac:thm_tactic) (th:thm) : tactic = fun (asl,w as g) ->
  let th' = IMP_CURRY_RULE (GEN_ALL th) in
  if not (is_imp (snd (strip_forall (concl th')))) then failwith "BAS8AUX_DRULE_ALL_THEN"
  else ttac (drule_all_with (map snd asl) th') g;;

(* ------------------------------------------------------------------------- *)
(* Prove equivalence to mlsexp (HOL4 lines 216-631)                          *)
(* ------------------------------------------------------------------------- *)

(* read_string_aux_imp_post (HOL4 lines 222-234)                             *)
let read_string_aux_imp_post_def = cake_def
 `read_string_aux_imp_post s acc fs is fd =
    (match read_string_aux s acc with
       INL (msg,rest) ->
         POSTe exn. SEP_EXISTS k.
           TextIOProof_INSTREAM_STR fd is rest (forwardFD fs fd k) STAR
           set_sep_cond (Fail_exn msg exn)
     | INR (slit,rest) ->
         POSTv slitv. SEP_EXISTS k.
           STDIO (forwardFD fs fd k) STAR
           TextIOProof_INSTREAM_STR fd is rest (forwardFD fs fd k) STAR
           set_sep_cond (STRING_TYPE slit slitv))`;;

(* HOL4 lines 236-240: fun read_string_aux_imp_base_tac k, for the base      *)
(* cases of read_string_aux_imp_spec (k: how far forwardFD moved)            *)
let BAS8AUX_read_string_aux_imp_base_tac (k:string) : tactic =
  SIMP([ARITH_LIN_ss; read_string_aux_imp_post_def; read_string_aux_def] @
       BAS8AUX_CHAR_SIMPS) THEN
  xsimpl THEN QEXISTS_TAC k THEN xsimpl THEN SIMP[ARITH_LIN_ss; mlbasicsProg_Fail_exn_def];;

(* HOL4 lines 242-248: val STDIO_forwardFD_INSTREAM_STR_tac, for the         *)
(* recursive cases: it instantiates k in forwardFD fs fd k                   *)
let BAS8AUX_STDIO_forwardFD_INSTREAM_STR_tac : tactic =
  xsimpl THEN REPEAT STRIP_TAC THEN SIMP[ARITH_LIN_ss; forwardFD_o] THEN
  BAS8AUX_MATCH_GOALSUB_ABBREV_TAC "forwardFD fs fd kpx" THEN
  QEXISTS_TAC "kpx" THEN xsimpl;;

(* read_string_aux_imp_spec (HOL4 lines 250-332, [local]): HOL4's script     *)
(* step by step. HOL4's TL s1 in the xlet postconditions is DROP 1 s1, as in *)
(* input1_spec_str (TextIOProof p5; see the README); HOL4's s and k          *)
(* with subscript 1 are s1 and k1.                                           *)
let read_string_aux_imp_spec = prove
 (`!s acc accv p is fs fd.
     LIST_TYPE ml_CHAR acc accv ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       Sexp_read_string_aux_imp_v [is; accv]
       (STDIO fs STAR TextIOProof_INSTREAM_STR fd is s fs)
       (read_string_aux_imp_post s acc fs is fd)`,
  (* HOL4 ho_match_mp_tac *)
  MATCH_MP_TAC read_string_aux_ind THEN REPEAT STRIP_TAC THEN
  BAS8AUX_MATCH_GOALSUB_ABBREV_TAC "read_string_aux_imp_post s1" THEN
  xcf_with_def (ml_prog_fetch "Sexp_read_string_aux_imp_v_def") THENL
   [(* [] *)
    (xlet ("POSTv chv. SEP_EXISTS k. STDIO (forwardFD fs fd k) STAR " ^
           "TextIOProof_INSTREAM_STR fd is (DROP 1 s1) (forwardFD fs fd k) STAR " ^
           "set_sep_cond (OPTION_TYPE ml_CHAR (oHD s1) chv)") THENL
      [xapp_spec input1_spec_str; ALL_TAC]) THEN
    (* HOL4 unabbrev_all_tac *)
    BAS6SAUX_UNABBREV_TAC ["s1"] THEN GVS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"] THEN
    xmatch THEN xlet_autop THEN xraise THEN
    BAS8AUX_read_string_aux_imp_base_tac "k";
    ALL_TAC] THEN
  (* c::rest *)
  (xlet ("POSTv chv. SEP_EXISTS k. STDIO (forwardFD fs fd k) STAR " ^
         "TextIOProof_INSTREAM_STR fd is (DROP 1 s1) (forwardFD fs fd k) STAR " ^
         "set_sep_cond (OPTION_TYPE ml_CHAR (oHD s1) chv)") THENL
    [xapp_spec input1_spec_str; ALL_TAC]) THEN
  BAS6SAUX_UNABBREV_TAC ["s1"] THEN GVS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"] THEN
  xmatch THEN xlet_autop THEN
  xif THENL
   [(* c is the double quote *)
    xlet_autop THEN xapp THEN xsimpl THEN FIRST_ASSUM (IRULE_AT (Pos hd)) THEN
    REPEAT STRIP_TAC THEN BAS8AUX_read_string_aux_imp_base_tac "k";
    ALL_TAC] THEN
  xlet_autop THEN
  xif THENL
   [(* c is the backslash *)
    RENAME_TAC ["read_string_aux_imp_post (CONS _ s)"] THEN
    (xlet ("POSTv chv. SEP_EXISTS k1. STDIO (forwardFD fs fd (k + k1)) STAR " ^
           "TextIOProof_INSTREAM_STR fd is (DROP 1 s) (forwardFD fs fd (k + k1)) STAR " ^
           "set_sep_cond (OPTION_TYPE ml_CHAR (oHD s) chv)") THENL
      [xapp_spec input1_spec_str THEN
       MAP_EVERY QEXISTS_TAC ["set_sep_emp"; "s"; "forwardFD fs fd k"; "fd"] THEN
       SIMP[ARITH_LIN_ss; forwardFD_o] THEN xsimpl;
       ALL_TAC]) THEN
    NAMED_CASES_ON "s" [""; "h t"] THEN GVS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"] THENL
     [(* nothing after the backslash *)
      xmatch THEN xapp THEN
      (* HOL4's xapp decides the conditions of the induction hypothesis *)
      BAS8AUX_CHAR_TAC THEN
      FIRST_ASSUM (IRULE_AT (Pos hd)) THEN
      (* HOL4: qexistsl [fs, fd, emp]; the kit's IRULE_AT keeps ?H2 fs' fd': *)
      (* the three by name (IRULE_AT's existential order differs)           *)
      EXISTS_INST_TAC [`forwardFD fs fd (k + k1)`,`fs':IO_fs`; `fd:num`,`fd':num`;
                       `set_sep_emp:hprop`,`H2:hprop`] THEN
      SIMP([ARITH_LIN_ss; read_string_aux_imp_post_def; read_string_aux_def] @
           BAS8AUX_CHAR_SIMPS) THEN
      BAS8AUX_STDIO_forwardFD_INSTREAM_STR_tac;
      ALL_TAC] THEN
    xmatch THEN
    (* escape characters *)
    REPLICATE_TAC 6
     (xlet_autop THEN
      xif THENL
       [xlet_autop THEN GVS([ARITH_LIN_ss] @ BAS8AUX_CHAR_SIMPS) THEN
        xapp THEN
        SIMP[ARITH_LIN_ss; LIST_TYPE_def] THEN
        MAP_EVERY QEXISTS_TAC ["set_sep_emp"; "forwardFD fs fd (k + k1)"; "fd"] THEN
        SIMP([ARITH_LIN_ss; read_string_aux_imp_post_def; read_string_aux_def] @
             BAS8AUX_CHAR_SIMPS) THEN
        REPLICATE_TAC 2 CASE_TAC THEN
        BAS8AUX_STDIO_forwardFD_INSTREAM_STR_tac;
        ALL_TAC]) THEN
    (* unrecognised escape *)
    xlet_autop THEN xraise THEN
    BAS8AUX_read_string_aux_imp_base_tac "k + k1";
    ALL_TAC] THEN
  (* simply push c and recurse *)
  xlet_autop THEN GVS([ARITH_LIN_ss] @ BAS8AUX_CHAR_SIMPS) THEN
  xapp THEN
  SIMP[ARITH_LIN_ss; LIST_TYPE_def] THEN
  MAP_EVERY QEXISTS_TAC ["set_sep_emp"; "forwardFD fs fd k"; "fd"] THEN
  SIMP([ARITH_LIN_ss; read_string_aux_imp_post_def; read_string_aux_def] @
       BAS8AUX_CHAR_SIMPS) THEN
  REPLICATE_TAC 2 CASE_TAC THEN
  BAS8AUX_STDIO_forwardFD_INSTREAM_STR_tac);;
let _ = cf_save_local_spec "SexpProg" "read_string_aux_imp_spec" read_string_aux_imp_spec;;

(* read_string_imp_spec (HOL4 lines 334-353): HOL4's script step by step.    *)
let read_string_imp_spec = prove
 (CASE_TERM
  `cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
     Sexp_read_string_imp_v [is]
     (STDIO fs STAR TextIOProof_INSTREAM_STR fd is s fs)
     (match mlsexp_read_string s with
        INL (msg,rest) ->
          POSTe exn. SEP_EXISTS k.
            TextIOProof_INSTREAM_STR fd is rest (forwardFD fs fd k) STAR
            set_sep_cond (Fail_exn msg exn)
      | INR (slit,rest) ->
          POSTv slitv. SEP_EXISTS k.
            STDIO (forwardFD fs fd k) STAR
            TextIOProof_INSTREAM_STR fd is rest (forwardFD fs fd k) STAR
            set_sep_cond (STRING_TYPE slit slitv))`,
  xcf_with_def (ml_prog_fetch "Sexp_read_string_imp_v_def") THEN
  xlet_autop THEN xapp THEN
  SIMP[ARITH_LIN_ss; read_string_aux_imp_post_def; mlsexp_read_string_def] THEN
  MAP_EVERY QEXISTS_TAC ["set_sep_emp"; "s"; "fs"; "fd"; "[]"] THEN
  SIMP[ARITH_LIN_ss; LIST_TYPE_def] THEN xsimpl);;
let _ = cf_save_spec "SexpProg" "read_string_imp_spec" read_string_imp_spec;;

(* read_symbol_imp_spec (HOL4 lines 355-424, [local]): HOL4's script step by *)
(* step. HOL4's #")" is CHR 41; HOL4's Induct is HOL4_INDUCT_TAC, its        *)
(* IF_CASES_TAC COND_CASES_TAC.                                              *)
let read_symbol_imp_spec = prove
 (CASE_TERM
  `!s acc accv p is fs fd.
     LIST_TYPE ml_CHAR acc accv ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       Sexp_read_symbol_imp_v [is; accv]
       (STDIO fs STAR TextIOProof_INSTREAM_STR fd is s fs)
       (match read_symbol s acc with
          (slit,rest) ->
            POSTv slitv. SEP_EXISTS k.
              STDIO (forwardFD fs fd k) STAR
              TextIOProof_INSTREAM_STR fd is rest (forwardFD fs fd k) STAR
              set_sep_cond (STRING_TYPE slit slitv))`,
  HOL4_INDUCT_TAC THEN REPEAT STRIP_TAC THEN
  BAS8AUX_MATCH_GOALSUB_ABBREV_TAC "read_symbol s1" THEN
  xcf_with_def (ml_prog_fetch "Sexp_read_symbol_imp_v_def") THENL
   [(* [] *)
    (xlet ("POSTv chv. SEP_EXISTS k. STDIO (forwardFD fs fd k) STAR " ^
           "TextIOProof_INSTREAM_STR fd is s1 (forwardFD fs fd k) STAR " ^
           "set_sep_cond (OPTION_TYPE ml_CHAR (oHD s1) chv)") THENL
      [xapp_spec peekChar_spec_str; ALL_TAC]) THEN
    (* HOL4 unabbrev_all_tac *)
    BAS6SAUX_UNABBREV_TAC ["s1"] THEN GVS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"] THEN
    xmatch THEN xlet_autop THEN xapp THEN
    FIRST_ASSUM (IRULE_AT (Pos hd)) THEN
    SIMP[ARITH_LIN_ss; read_symbol_def] THEN
    xsimpl THEN REPEAT STRIP_TAC THEN
    QEXISTS_TAC "k" THEN xsimpl;
    ALL_TAC] THEN
  (* c::cs *)
  (xlet ("POSTv chv. SEP_EXISTS k. STDIO (forwardFD fs fd k) STAR " ^
         "TextIOProof_INSTREAM_STR fd is s1 (forwardFD fs fd k) STAR " ^
         "set_sep_cond (OPTION_TYPE ml_CHAR (oHD s1) chv)") THENL
    [xapp_spec peekChar_spec_str; ALL_TAC]) THEN
  BAS6SAUX_UNABBREV_TAC ["s1"] THEN GVS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"] THEN
  xmatch THEN xlet_autop THEN
  RENAME_TAC ["read_symbol (CONS h s)"] THEN
  (xlet ("POSTv b. STDIO (forwardFD fs fd k) STAR " ^
         "TextIOProof_INSTREAM_STR fd is (CONS h s) (forwardFD fs fd k) STAR " ^
         "set_sep_cond (ml_BOOL (h = CHR 41 \\/ isSpace h) b)") THENL
    [xlog THEN
     (* HOL4 IF_CASES_TAC *)
     COND_CASES_TAC THENL
      [xsimpl THEN GVS([ARITH_LIN_ss] @ BAS8AUX_CHAR_SIMPS); ALL_TAC] THEN
     xapp THEN
     FIRST_ASSUM (IRULE_AT (Pos hd)) THEN
     xsimpl THEN
     (* HOL4's xsimpl closes this (character literals: BAS8AUX_CHAR_SIMPS) *)
     SIMP([ARITH_LIN_ss] @ BAS8AUX_CHAR_SIMPS);
     ALL_TAC]) THEN
  SIMP[ARITH_LIN_ss; read_symbol_def] THEN
  xif THENL
   [xlet_autop THEN xapp THEN
    FIRST_ASSUM (IRULE_AT (Pos hd)) THEN
    xsimpl THEN REPEAT STRIP_TAC THEN QEXISTS_TAC "k" THEN xsimpl;
    ALL_TAC] THEN
  (xlet ("POSTv chv. SEP_EXISTS k1. STDIO (forwardFD fs fd (k + k1)) STAR " ^
         "TextIOProof_INSTREAM_STR fd is s (forwardFD fs fd (k + k1)) STAR " ^
         "set_sep_cond (OPTION_TYPE ml_CHAR (SOME h) chv)") THENL
    [xapp_spec input1_spec_str THEN
     MAP_EVERY QEXISTS_TAC ["set_sep_emp"; "CONS h s"; "forwardFD fs fd k"; "fd"] THEN
     xsimpl THEN REPEAT STRIP_TAC THEN SIMP[ARITH_LIN_ss; forwardFD_o] THEN
     BAS8AUX_MATCH_GOALSUB_ABBREV_TAC "forwardFD _ _ (_ + k1)" THEN
     QEXISTS_TAC "k1" THEN xsimpl;
     ALL_TAC]) THEN
  xlet_autop THEN
  xapp THEN
  MAP_EVERY QEXISTS_TAC ["set_sep_emp"; "forwardFD fs fd (k + k1)"; "fd"; "CONS h acc"] THEN
  SIMP[ARITH_LIN_ss; LIST_TYPE_def] THEN
  CASE_TAC THEN
  BAS8AUX_STDIO_forwardFD_INSTREAM_STR_tac);;
let _ = cf_save_local_spec "SexpProg" "read_symbol_imp_spec" read_symbol_imp_spec;;

(* lex_aux_imp_post (HOL4 lines 426-438)                                     *)
let lex_aux_imp_post_def = cake_def
 `lex_aux_imp_post depth s acc fs is fd =
    (match mlsexp_lex_aux depth s acc with
       INL (msg,rest) ->
         POSTe exn. SEP_EXISTS k.
           TextIOProof_INSTREAM_STR fd is rest (forwardFD fs fd k) STAR
           set_sep_cond (Fail_exn msg exn)
     | INR (toks,rest) ->
         POSTv tokvs. SEP_EXISTS k.
           STDIO (forwardFD fs fd k) STAR
           TextIOProof_INSTREAM_STR fd is rest (forwardFD fs fd k) STAR
           set_sep_cond (LIST_TYPE MLSEXP_TOKEN_TYPE toks tokvs))`;;

(* HOL4 line 440: val MLSEXP_TOKEN_TYPE_def = theorem                        *)
(* "MLSEXP_TOKEN_TYPE_def", the translator's refinement invariant of         *)
(* mlsexp_token (SexpProg.ml)                                                *)
let MLSEXP_TOKEN_TYPE_def = tr_fetch "MLSEXP_TOKEN_TYPE_def";;

(* HOL4 lines 442-446: fun lex_aux_imp_base_tac k (analogous to              *)
(* read_string_aux_imp_base_tac)                                             *)
let BAS8AUX_lex_aux_imp_base_tac (k:string) : tactic =
  SIMP([ARITH_LIN_ss; lex_aux_imp_post_def; mlsexp_lex_aux_def] @ BAS8AUX_CHAR_SIMPS) THEN
  xsimpl THEN QEXISTS_TAC k THEN xsimpl THEN
  SIMP[ARITH_LIN_ss; LIST_TYPE_def; MLSEXP_TOKEN_TYPE_def; mlbasicsProg_Fail_exn_def];;

(* lex_aux_imp_spec (HOL4 lines 448-566): HOL4's script step by step. HOL4's *)
(* TL s1 is DROP 1 s1 (as in read_string_aux_imp_spec). Before each xapp of  *)
(* an induction hypothesis, GVS with BAS8AUX_CHAR_SIMPS removes the          *)
(* hypotheses of the other branches (their conditions compare character      *)
(* literals; HOL4's xapp meets only the hypothesis of the branch). HOL4's    *)
(* drule_all_then is BAS8AUX_DRULE_ALL_THEN.                                 *)
let lex_aux_imp_spec = prove
 (`!depth s acc depthv accv p is fs fd.
     ml_NUM depth depthv /\ LIST_TYPE MLSEXP_TOKEN_TYPE acc accv ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       Sexp_lex_aux_imp_v [depthv; is; accv]
       (STDIO fs STAR TextIOProof_INSTREAM_STR fd is s fs)
       (lex_aux_imp_post depth s acc fs is fd)`,
  (* HOL4 ho_match_mp_tac *)
  MATCH_MP_TAC mlsexp_lex_aux_ind THEN REPEAT STRIP_TAC THEN
  BAS8AUX_MATCH_GOALSUB_ABBREV_TAC "lex_aux_imp_post _ s1" THEN
  xcf_with_def (ml_prog_fetch "Sexp_lex_aux_imp_v_def") THENL
   [(* [] *)
    (xlet ("POSTv chv. SEP_EXISTS k. STDIO (forwardFD fs fd k) STAR " ^
           "TextIOProof_INSTREAM_STR fd is (DROP 1 s1) (forwardFD fs fd k) STAR " ^
           "set_sep_cond (OPTION_TYPE ml_CHAR (oHD s1) chv)") THENL
      [xapp_spec input1_spec_str; ALL_TAC]) THEN
    (* HOL4 unabbrev_all_tac *)
    BAS6SAUX_UNABBREV_TAC ["s1"] THEN GVS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"] THEN
    xmatch THEN xlet_autop THEN
    xif THENL [xvar THEN BAS8AUX_lex_aux_imp_base_tac "k"; ALL_TAC] THEN
    xlet_autop THEN
    xraise THEN BAS8AUX_lex_aux_imp_base_tac "k";
    ALL_TAC] THEN
  (* c::cs *)
  (xlet ("POSTv chv. SEP_EXISTS k. STDIO (forwardFD fs fd k) STAR " ^
         "TextIOProof_INSTREAM_STR fd is (DROP 1 s1) (forwardFD fs fd k) STAR " ^
         "set_sep_cond (OPTION_TYPE ml_CHAR (oHD s1) chv)") THENL
    [xapp_spec input1_spec_str; ALL_TAC]) THEN
  BAS6SAUX_UNABBREV_TAC ["s1"] THEN GVS[ARITH_LIN_ss; tr_fetch "OPTION_TYPE_def"] THEN
  RENAME_TAC ["lex_aux_imp_post _ (CONS c s)"] THEN
  xmatch THEN
  xlet_autop THEN
  xif THENL
   [LAST_X_ASSUM (BAS8AUX_DRULE_ALL_THEN ASSUME_TAC) THEN
    xapp THEN
    MAP_EVERY QEXISTS_TAC ["set_sep_emp"; "forwardFD fs fd k"; "fd"] THEN
    SIMP([ARITH_LIN_ss; lex_aux_imp_post_def; mlsexp_lex_aux_def] @ BAS8AUX_CHAR_SIMPS) THEN
    REPLICATE_TAC 2 CASE_TAC THEN
    BAS8AUX_STDIO_forwardFD_INSTREAM_STR_tac;
    ALL_TAC] THEN
  xlet_autop THEN
  xif THENL
   [REPLICATE_TAC 3 xlet_autop THEN
    GVS([ARITH_LIN_ss] @ BAS8AUX_CHAR_SIMPS) THEN
    xapp THEN
    MAP_EVERY QEXISTS_TAC ["set_sep_emp"; "forwardFD fs fd k"; "fd"] THEN
    GVS([ARITH_LIN_ss; lex_aux_imp_post_def; mlsexp_lex_aux_def] @ BAS8AUX_CHAR_SIMPS) THEN
    CONJ_TAC THENL [SIMP[ARITH_LIN_ss; LIST_TYPE_def; MLSEXP_TOKEN_TYPE_def]; ALL_TAC] THEN
    REPLICATE_TAC 2 CASE_TAC THEN
    BAS8AUX_STDIO_forwardFD_INSTREAM_STR_tac;
    ALL_TAC] THEN
  xlet_autop THEN
  xif THENL
   [xlet_autop THEN
    xif THENL [xlet_autop THEN xraise THEN BAS8AUX_lex_aux_imp_base_tac "k"; ALL_TAC] THEN
    xlet_autop THEN
    xif THENL [xlet_autop THEN xcon THEN BAS8AUX_lex_aux_imp_base_tac "k"; ALL_TAC] THEN
    REPLICATE_TAC 3 xlet_autop THEN
    GVS([ARITH_LIN_ss] @ BAS8AUX_CHAR_SIMPS) THEN
    xapp THEN
    MAP_EVERY QEXISTS_TAC ["set_sep_emp"; "forwardFD fs fd k"; "fd"] THEN
    GVS([ARITH_LIN_ss; lex_aux_imp_post_def; mlsexp_lex_aux_def] @ BAS8AUX_CHAR_SIMPS) THEN
    CONJ_TAC THENL [SIMP[ARITH_LIN_ss; LIST_TYPE_def; MLSEXP_TOKEN_TYPE_def]; ALL_TAC] THEN
    REPLICATE_TAC 2 CASE_TAC THEN
    BAS8AUX_STDIO_forwardFD_INSTREAM_STR_tac;
    ALL_TAC] THEN
  xlet_autop THEN
  xif THENL
   [SIMP([ARITH_LIN_ss; lex_aux_imp_post_def; mlsexp_lex_aux_def; isSpace_def] @
         BAS8AUX_CHAR_SIMPS) THEN
    NAMED_CASES_ON "mlsexp_read_string s" ["l"; "r"] THENL
     [NAMED_CASES_ON "l" ["msg rest"] THEN
      (xlet ("POSTe exn. SEP_EXISTS k. " ^
             "TextIOProof_INSTREAM_STR fd is rest (forwardFD fs fd k) STAR " ^
             "set_sep_cond (Fail_exn msg exn)") THENL
        [xapp THEN
         MAP_EVERY QEXISTS_TAC ["set_sep_emp"; "s"; "forwardFD fs fd k"; "fd"] THEN
         SIMP[ARITH_LIN_ss] THEN
         BAS8AUX_STDIO_forwardFD_INSTREAM_STR_tac;
         ALL_TAC]) THEN
      SIMP[ARITH_LIN_ss] THEN xsimpl;
      ALL_TAC] THEN
    NAMED_CASES_ON "r" ["slit rest"] THEN
    (xlet ("POSTv slitv. SEP_EXISTS k. STDIO (forwardFD fs fd k) STAR " ^
           "TextIOProof_INSTREAM_STR fd is rest (forwardFD fs fd k) STAR " ^
           "set_sep_cond (STRING_TYPE slit slitv)") THENL
      [xapp THEN
       MAP_EVERY QEXISTS_TAC ["set_sep_emp"; "s"; "forwardFD fs fd k"; "fd"] THEN
       SIMP[ARITH_LIN_ss] THEN
       BAS8AUX_STDIO_forwardFD_INSTREAM_STR_tac;
       ALL_TAC]) THEN
    xlet_autop THEN
    xif THENL
     [REPLICATE_TAC 2 xlet_autop THEN xcon THEN
      SIMP[ARITH_LIN_ss; LIST_TYPE_def; MLSEXP_TOKEN_TYPE_def] THEN
      BAS8AUX_lex_aux_imp_base_tac "k";
      ALL_TAC] THEN
    REPLICATE_TAC 2 xlet_autop THEN
    GVS([ARITH_LIN_ss] @ BAS8AUX_CHAR_SIMPS) THEN
    xapp THEN
    MAP_EVERY QEXISTS_TAC ["set_sep_emp"; "forwardFD fs fd k"; "fd"] THEN
    SIMP[ARITH_LIN_ss; LIST_TYPE_def; MLSEXP_TOKEN_TYPE_def; lex_aux_imp_post_def] THEN
    REPLICATE_TAC 2 CASE_TAC THEN
    BAS8AUX_STDIO_forwardFD_INSTREAM_STR_tac;
    ALL_TAC] THEN
  SIMP([ARITH_LIN_ss; lex_aux_imp_post_def; mlsexp_lex_aux_def] @ BAS8AUX_CHAR_SIMPS) THEN
  REPLICATE_TAC 2 xlet_autop THEN
  NAMED_CASES_ON "read_symbol s [c]" ["sym rest"] THEN
  (xlet ("POSTv symv. SEP_EXISTS k. STDIO (forwardFD fs fd k) STAR " ^
         "TextIOProof_INSTREAM_STR fd is rest (forwardFD fs fd k) STAR " ^
         "set_sep_cond (STRING_TYPE sym symv)") THENL
    [xapp THEN
     MAP_EVERY QEXISTS_TAC ["set_sep_emp"; "s"; "forwardFD fs fd k"; "fd"; "[c]"] THEN
     SIMP[ARITH_LIN_ss; LIST_TYPE_def] THEN
     BAS8AUX_STDIO_forwardFD_INSTREAM_STR_tac;
     ALL_TAC]) THEN
  xlet_autop THEN
  xif THENL
   [REPLICATE_TAC 2 xlet_autop THEN xcon THEN BAS8AUX_lex_aux_imp_base_tac "k";
    ALL_TAC] THEN
  REPLICATE_TAC 2 xlet_autop THEN
  GVS([ARITH_LIN_ss] @ BAS8AUX_CHAR_SIMPS) THEN
  xapp THEN
  MAP_EVERY QEXISTS_TAC ["set_sep_emp"; "forwardFD fs fd k"; "fd"] THEN
  SIMP[ARITH_LIN_ss; LIST_TYPE_def; MLSEXP_TOKEN_TYPE_def; lex_aux_imp_post_def] THEN
  REPLICATE_TAC 2 CASE_TAC THEN
  BAS8AUX_STDIO_forwardFD_INSTREAM_STR_tac);;
let _ = cf_save_spec "SexpProg" "lex_aux_imp_spec" lex_aux_imp_spec;;

(* lex_imp_spec (HOL4 lines 568-587): HOL4's script step by step.            *)
let lex_imp_spec = prove
 (CASE_TERM
  `cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
     Sexp_lex_imp_v [is]
     (STDIO fs STAR TextIOProof_INSTREAM_STR fd is s fs)
     (match mlsexp_lex s with
        INL (msg,rest) ->
          POSTe exn. SEP_EXISTS k.
            TextIOProof_INSTREAM_STR fd is rest (forwardFD fs fd k) STAR
            set_sep_cond (Fail_exn msg exn)
      | INR (toks,rest) ->
          POSTv tokvs. SEP_EXISTS k.
            STDIO (forwardFD fs fd k) STAR
            TextIOProof_INSTREAM_STR fd is rest (forwardFD fs fd k) STAR
            set_sep_cond (LIST_TYPE MLSEXP_TOKEN_TYPE toks tokvs))`,
  xcf_with_def (ml_prog_fetch "Sexp_lex_imp_v_def") THEN
  xlet_autop THEN xapp THEN
  SIMP[ARITH_LIN_ss; lex_aux_imp_post_def; mlsexp_lex_def] THEN
  MAP_EVERY QEXISTS_TAC ["set_sep_emp"; "s"; "fs"; "fd"; "[]"] THEN
  SIMP[ARITH_LIN_ss; LIST_TYPE_def; MLSEXP_TOKEN_TYPE_def] THEN xsimpl);;
let _ = cf_save_spec "SexpProg" "lex_imp_spec" lex_imp_spec;;

(* inputSexp_spec (HOL4 lines 589-631): HOL4's script step by step.          *)
let inputSexp_spec = prove
 (CASE_TERM
  `cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
     Sexp_inputSexp_v [is]
     (STDIO fs STAR TextIOProof_INSTREAM_STR fd is s fs)
     (match mlsexp_parse s with
        INL (msg,rest) ->
          POSTe exn. SEP_EXISTS k.
            TextIOProof_INSTREAM_STR fd is rest (forwardFD fs fd k) STAR
            set_sep_cond (Fail_exn msg exn)
      | INR (se,rest) ->
          POSTv sev. SEP_EXISTS k.
            STDIO (forwardFD fs fd k) STAR
            TextIOProof_INSTREAM_STR fd is rest (forwardFD fs fd k) STAR
            set_sep_cond (SEXP_TYPE se sev))`,
  xcf_with_def (ml_prog_fetch "Sexp_inputSexp_v_def") THEN
  REPLICATE_TAC 2 xlet_autop THEN
  SIMP[ARITH_LIN_ss; mlsexp_parse_def] THEN
  NAMED_CASES_ON "mlsexp_lex s" ["l"; "r"] THENL
   [NAMED_CASES_ON "l" ["msg rest"] THEN
    (xlet ("POSTe exn. SEP_EXISTS k. " ^
           "TextIOProof_INSTREAM_STR fd is rest (forwardFD fs fd k) STAR " ^
           "set_sep_cond (Fail_exn msg exn)") THENL
      [xapp THEN MAP_EVERY QEXISTS_TAC ["set_sep_emp"; "s"; "fs"; "fd"] THEN
       SIMP[ARITH_LIN_ss] THEN xsimpl;
       ALL_TAC]) THEN
    SIMP[ARITH_LIN_ss] THEN xsimpl;
    ALL_TAC] THEN
  NAMED_CASES_ON "r" ["toks rest"] THEN
  (xlet ("POSTv tokvs. SEP_EXISTS k. STDIO (forwardFD fs fd k) STAR " ^
         "TextIOProof_INSTREAM_STR fd is rest (forwardFD fs fd k) STAR " ^
         "set_sep_cond (LIST_TYPE MLSEXP_TOKEN_TYPE toks tokvs)") THENL
    [xapp THEN MAP_EVERY QEXISTS_TAC ["set_sep_emp"; "s"; "fs"; "fd"] THEN
     SIMP[ARITH_LIN_ss] THEN xsimpl;
     ALL_TAC]) THEN
  (xlet ("POSTv ses. STDIO (forwardFD fs fd k) STAR " ^
         "TextIOProof_INSTREAM_STR fd is rest (forwardFD fs fd k) STAR " ^
         "set_sep_cond (LIST_TYPE SEXP_TYPE (parse_aux toks [] []) ses)") THENL
    [xapp THEN xsimpl THEN MAP_EVERY QEXISTS_TAC ["[]"; "[]"; "toks"] THEN
     SIMP[ARITH_LIN_ss; LIST_TYPE_def];
     ALL_TAC]) THEN
  NAMED_CASES_ON "parse_aux toks [] []" [""; "se ses"] THEN
  GVS[ARITH_LIN_ss; LIST_TYPE_def] THEN
  xmatch THENL
   [xlet_autop THEN xraise THEN xsimpl THEN QEXISTS_TAC "k" THEN xsimpl THEN
    SIMP[ARITH_LIN_ss; mlbasicsProg_Fail_exn_def];
    ALL_TAC] THEN
  xvar THEN
  xsimpl THEN QEXISTS_TAC "k" THEN xsimpl);;
let _ = cf_save_spec "SexpProg" "inputSexp_spec" inputSexp_spec;;
