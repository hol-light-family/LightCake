(* ========================================================================= *)
(* CommandLineProof: port of HOL4 basis/CommandLineProofScript.sml (CakeML  *)
(* v3479).  Proof about the command-line module of the CakeML standard      *)
(* basis library.                                                            *)
(*                                                                           *)
(* Every definition and theorem of the script; the                         *)
(* specifications with the CF tools (cfTacticsLib, xcf_lib, cfLetAutoLib)  *)
(* step by step as in HOL4; the kit steps that differ have a comment at     *)
(* their place (CommandLine_cloop_spec and CommandLine_cline_spec have      *)
(* kit steps up to their FFI calls).  The statements are HOL4's.            *)
(*                                                                          *)
(*                                                                           *)
(*                                                                           *)
(* Notation (as in cfHeapsBase.ml and clFFI.ml): HOL4's star on heap        *)
(* predicates is STAR, its ampersand and cond are set_sep_cond, emp is      *)
(* set_sep_emp, one is set_sep_one; IO and IOx are cf_IO and cf_IOx; the    *)
(* FFI_part constructor is cf_FFI_part; clFFI's encode and decode are       *)
(* clFFI_encode and clFFI_decode; EVERY is ALL; the mlstring literal of     *)
(* HOL4 (French quotes) is implode of the string; HOL4's () is one.         *)
(* Names from doc/names.tsv: name and arguments are                          *)
(* CommandLineProof_name and CommandLineProof_arguments.                     *)
(* - The [hprop_inj] registration of xlet_auto is export_frame_thms after   *)
(*   the theorem.                                                            *)
(* - HOL4's [local] theorems (SUC_SUC_MAX2, two_byte_sum,                    *)
(*   LESS_LENGTH_EXISTS, DROP_SUC_LENGTH_MAP) are global here.               *)
(* - The vals of the script are ported as OCaml values: set_thm, set_tm,    *)
(*   hd_v_thm, mlstring_hd_v_thm, tl_v_thm, mlstring_tl_v_thm and the       *)
(*   tactic prove_hprop_inj_tac.  HOL4's vals eq_v_thm and eq_num_v_thm are *)
(*   not bound here (see the comment at their place).                       *)
(* - Helpers (prefix BASP2AUX_): HOL4's unabbrev_all_tac and GEN_EXISTS_TAC  *)
(*   (the kit has neither) and an instance of HOL4's LENGTH_TL[simp].        *)
(* ========================================================================= *)

needs "misc/misc.ml";;
needs "characteristic/cfLetAuto.ml";;
needs "translator/ml_translator.ml";;
needs "basis/CommandLineProg.ml";;
needs "basis/clFFI.ml";;
needs "translator/monadic/monad_base/ml_monadBase.ml";;
needs "translator/ml_progLib.ml";;
needs "translator/ml_translatorLib.ml";;
needs "characteristic/cfMain.ml";;
needs "basis/Word8ArrayProof.ml";;
needs "translator/monadic/cfMonad.ml";;
needs "characteristic/cfTacticsLib.ml";;
needs "characteristic/xcf_lib.ml";;
needs "characteristic/cfLetAutoLib.ml";;

type_invention_error := true;;

(* HOL4: val _ = translation_extends "CommandLineProg" (the CF tactics of *)
(* the specifications read the program state of CommandLineProg)           *)
translation_extends "CommandLineProg";;

let wfcl_def = cake_def
  `wfcl cl <=> ALL validArg cl /\ LENGTH cl < 256 * 256 /\ ~(cl = [])`;;

let COMMANDLINE_def = cake_def
  `COMMANDLINE cl = cf_IOx cl_ffi_part cl STAR set_sep_cond (wfcl cl)`;;

(* HOL4: val set_thm (COMMANDLINE_def with IOx, cl_ffi_part, IO and one     *)
(* unfolded, then applied to a heap) and val set_tm, its INSERT term        *)
let set_thm =
  let th1 = CAKE_SIMP_RULE [cf_IOx_def; cl_ffi_part_def; cf_IO_def; set_sep_one_def]
              COMMANDLINE_def in
  let th2 = CAKE_SIMP_RULE [ONCE FUN_EQ_THM; SEP_EXISTS_THM; cond_STAR; PULL_EXISTS] th1 in
  SPEC `cl:(mlstring)list` th2;;

let set_tm =
  find_term (fun t -> is_comb t && is_comb (rator t) &&
                      is_const (rator (rator t)) &&
                      fst (dest_const (rator (rator t))) = "INSERT")
    (concl set_thm);;

let COMMANDLINE_precond = UNDISCH (prove
 (`wfcl cl ==>
   COMMANDLINE cl
     {cf_FFI_part (clFFI_encode cl)
        (mk_ffi_next (clFFI_encode,clFFI_decode,
                      [(implode "get_arg_count",ffi_get_arg_count);
                       (implode "get_arg_length",ffi_get_arg_length);
                       (implode "get_arg",ffi_get_arg)]))
        [implode "get_arg_count"; implode "get_arg_length"; implode "get_arg"]
        events}`,
  (* HOL4's rw also closes ?events'. {.. events} = {.. events'} *)
  RW[set_thm] THEN MESON_TAC[]));;

let COMMANDLINE_FFI_part_hprop = prove
 (`FFI_part_hprop (COMMANDLINE x)`,
  RW[COMMANDLINE_def; cf_IO_def; FFI_part_hprop_def; cf_IOx_def; cl_ffi_part_def;
     SEP_CLAUSES; SEP_EXISTS_THM; cond_STAR] THEN
  FS[set_sep_one_def]);;

(* HOL4: val eq_v_thm = fetch "mlbasicsProg" "eq_v_thm" and val             *)
(* eq_num_v_thm = MATCH_MP (DISCH_ALL eq_v_thm) (EqualityType_NUM_BOOL |>  *)
(* CONJUNCT1).  Not bound here: TextIOProof_p2.ml binds the same two       *)
(* theorems at the top level, and a name is bound by one file only         *)
(* (tools/name_clash.py); nothing here uses them, and a proof here that    *)
(* needs them writes tr_fetch "eq_v_thm" inline.                            *)

(* HOL4 lines 48-66; after the case splits HOL4 splits the bytes h and h'   *)
(* into n2w n (Cases_on h) and closes with INT_def and COOPER_TAC; here      *)
(* val h is an atom of the arithmetic: no word case split                    *)
let CommandLine_read16bit = prove
 (`2 <= LENGTH (a:byte list) ==>
   cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
     CommandLine_read16bit_v [av]
     (cf_W8ARRAY av a)
     (POSTv v. cf_W8ARRAY av a STAR
               set_sep_cond (ml_NUM (val (EL 0 a) + 256 * val (EL 1 a)) v))`,
  REPEAT STRIP_TAC THEN
  xcf_with_def (ml_prog_fetch "CommandLine_read16bit_v_def") THEN
  xlet_auto THENL [xsimpl; ALL_TAC] THEN
  xlet_auto THENL [RFS[ARITH_ss] THEN xsimpl; ALL_TAC] THEN
  xlet_auto THENL [RFS[ARITH_ss] THEN xsimpl; ALL_TAC] THEN
  xlet_auto THENL [RFS[ARITH_ss] THEN xsimpl; ALL_TAC] THEN
  xlet_auto THENL [RFS[ARITH_ss] THEN xsimpl; ALL_TAC] THEN
  xapp THEN xsimpl THEN
  QCASES_ON "a" THEN RFS[ARITH_ss] THEN QCASES_ON "a1" THEN RFS[ARITH_ss; ml_NUM_def] THEN
  REPEAT (cfTacticsLib_asm_exists_tac THEN RFS[ARITH_ss]) THEN
  RFS[ARITH_ss; ml_INT_def] THEN REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_EQ] THEN
  ARITH_TAC);;
let _ = cf_save_spec "CommandLineProof" "CommandLine_read16bit" CommandLine_read16bit;;

(* HOL4 lines 68-84; its final EVAL_TAC is REWRITE_TAC [ONE; LUPDATE_def]   *)
let CommandLine_write16bit = prove
 (`ml_NUM n nv /\ 2 <= LENGTH (a:byte list) ==>
   cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
     CommandLine_write16bit_v [av; nv]
     (cf_W8ARRAY av a)
     (POSTv v. cf_W8ARRAY av (CONS (word n) (CONS (word (n DIV 256)) (TL (TL a)))))`,
  REPEAT STRIP_TAC THEN
  xcf_with_def (ml_prog_fetch "CommandLine_write16bit_v_def") THEN
  xlet_auto THENL [xsimpl; ALL_TAC] THEN
  xlet_auto THENL [RFS[ARITH_ss] THEN xsimpl; ALL_TAC] THEN
  xlet_auto THENL [RFS[ARITH_ss] THEN xsimpl; ALL_TAC] THEN
  xlet_auto THENL [RFS[ARITH_ss] THEN xsimpl; ALL_TAC] THEN
  xapp THEN xsimpl THEN
  QCASES_ON "a" THEN RFS[ARITH_ss] THEN QCASES_ON "a1" THEN RFS[ARITH_ss; ml_NUM_def] THEN
  REPEAT (cfTacticsLib_asm_exists_tac THEN RFS[ARITH_ss]) THEN
  REWRITE_TAC[ONE; LUPDATE_def]);;
let _ = cf_save_spec "CommandLineProof" "CommandLine_write16bit" CommandLine_write16bit;;

let SUC_SUC_MAX2 = prove
 (`SUC (SUC (MAX 2 n - 2)) = MAX 2 n`,
  (* HOL4: two case splits on n and MAX_DEF *)
  REWRITE_TAC[MAX] THEN ARITH_TAC);;

let two_byte_sum = prove
 (`k < 65536 ==> k MOD 256 + 256 * ((k DIV 256) MOD 256) = k`,
  DISCH_TAC THEN
  SUBGOAL_THEN `(k DIV 256) MOD 256 = k DIV 256` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN SIMP[RDIV_LT_EQ; ARITH_EQ] THEN
    POP_ASSUM MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(k DIV 256) * 256 + k MOD 256 = k` MP_TAC THENL
   [MESON_TAC[DIVISION; ARITH_RULE `~(256 = 0)`]; ARITH_TAC]);;

let LESS_LENGTH_EXISTS = prove
 (`!(xs:A list) n. n < LENGTH xs ==> ?ys y ts. xs = APPEND ys (CONS y ts) /\ LENGTH ys = n`,
  (* HOL4's simp has ARITH_ss (n < 0); its Cases_on n needs the GEN_TAC *)
  HOL4_INDUCT_TAC THEN FS[ARITH_ss] THEN GEN_TAC THEN QCASES_ON "n" THEN
  FS[ARITH_ss] THEN RW[] THEN RES_TAC THEN FS[] THEN RVEQ_TAC THEN FS[] THEN
  QEXISTS_TAC "CONS h ys" THEN FS[]);;

let DROP_SUC_LENGTH_MAP = prove
 (`DROP (SUC (LENGTH (ys:A list))) (APPEND (MAP (f:A->B) ys) (CONS y ts)) = ts`,
  SUBGOAL_THEN
   `APPEND (MAP (f:A->B) ys) (CONS y ts) = APPEND (APPEND (MAP f ys) [y]) ts /\
    SUC (LENGTH (ys:A list)) = LENGTH (APPEND (MAP f ys) [y])`
   (fun th -> REWRITE_TAC[th; DROP_LENGTH_APPEND]) THEN
  REWRITE_TAC[GSYM APPEND_ASSOC; APPEND; LENGTH_APPEND; LENGTH_MAP; LENGTH] THEN
  ARITH_TAC);;

(* Helpers of the specifications below.                                     *)
(* HOL4 unabbrev_all_tac (the kit has none) for the abbreviations t = v of  *)
(* the kit's ABBREV_TAC and MATCH_GOALSUB_ABBREV_TAC (HOL4: Abbrev (v =    *)
(* t)): v is replaced by t in the goal and the assumptions, and t = v is    *)
(* dropped.  The same tactic is BASP2AUX_RT_UNABBREV_TAC of RuntimeProof.ml  *)
(* (the two files do not need each other)                                    *)
let BASP2AUX_CL_UNABBREV_TAC (names:string list) : tactic =
  REPEAT (FIRST_X_ASSUM (SUBST_ALL_TAC o SYM o
    check (fun th -> let c = concl th in is_eq c && is_var (rhs c) &&
                     mem (fst (dest_var (rhs c))) names)));;

(* HOL4 GEN_EXISTS_TAC v t (bossLib, quantHeuristicsLib.QUANT_TAC; the      *)
(* kit has none): the existential named v of the goal's quantifier prefix  *)
(* gets the witness t (parsed in the goal's context), the others stay       *)
let BASP2AUX_GEN_EXISTS_TAC (v:string) (s:string) : tactic = fun (asl,w as g) ->
  let bvs,_ = strip_exists w in
  let rec idx i l =
    match l with
      [] -> failwith ("BASP2AUX_GEN_EXISTS_TAC: no existential " ^ v)
    | b::r -> if fst (dest_var b) = v then i else idx (i+1) r in
  QREFINEL_TAC (replicate "_" (idx 0 bvs) @ [s]) g;;

(* HOL4's LENGTH_TL[simp] (LENGTH (TL l) = LENGTH l - 1) is false in HOL     *)
(* Light (TL [] is unspecified); its instance for the bytes of cloop         *)
let BASP2AUX_LENGTH_TL_TL_REPLICATE = prove
 (`!n (x:A). 2 <= n ==> LENGTH (TL (TL (REPLICATE n x))) = n - 2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `n = SUC (SUC (n - 2))` SUBST1_TAC THENL
   [POP_ASSUM MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REPLICATE; TL; LENGTH_REPLICATE] THEN ARITH_TAC);;

(* HOL4 lines 120-213.  Kit steps for HOL4's (each also at its place):      *)
(* - qpat_abbrev_tac (Q = $POSTv _) \\ simp [..] \\ xpull \\ qunabbrev_tac *)
(*   Q: the simp on the precondition only, then xpull;                       *)
(* - qabbrev_tac (x = EL n cl) and qmatch_goalsub_abbrev_tac: the kit's     *)
(*   abbreviation equations EL n cl = x and .. = bytes; unabbrev_all_tac is  *)
(*   BASP2AUX_CL_UNABBREV_TAC; the kit's RVEQ_TAC and RW take those          *)
(*   equations as plain ones (HOL4's Abbrev is protected), so at the end x   *)
(*   is written out as EL (LENGTH ys) (APPEND ys (CONS y ts));               *)
(* - in the two xffi branches the fs steps before the oracle is unfolded    *)
(*   are RFS without ARITH_ss: the kit's ARITH_ss decides HOL4's first by    *)
(*   fact (the DIVISION equation of n and 256; HOL4's ARITH_ss has DIV and   *)
(*   MOD as atoms) and would drop it, and the oracle needs it;               *)
(* - qmatch_goalsub_abbrev_tac (W8ARRAY av1 bytes): the kit's               *)
(*   MATCH_GOALSUB_ABBREV_TAC abbreviates no variable (HOL4's does),         *)
(*   so the array is renamed av1 first, the name that                        *)
(*   HOL4's abbreviation gives it and that its later steps use;              *)
(* - qpat_abbrev_tac (new_events = events ++ _) is MATCH_GOALSUB_ABBREV_TAC  *)
(*   on the events of the FFI part;                                          *)
(* - the length of the oracle's bytes needs HOL4's LENGTH_TL[simp]: here    *)
(*   BASP2AUX_LENGTH_TL_TL_REPLICATE;                                        *)
(* - full_simp_tac std_ss [GSYM APPEND_ASSOC, ..] is ASM_SIMP_TAC (GSYM      *)
(*   APPEND_ASSOC loops in the kit's simpset).                               *)
let CommandLine_cloop_spec = prove
 (`!n nv av cv a.
     LIST_TYPE STRING_TYPE (DROP n cl) cv /\
     ml_NUM n nv /\ n <= LENGTH cl /\ LENGTH (a:byte list) = 2 ==>
     cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
       CommandLine_cloop_v [av; nv; cv]
       (COMMANDLINE cl STAR cf_W8ARRAY av a)
       (POSTv v. set_sep_cond (LIST_TYPE STRING_TYPE cl v) STAR COMMANDLINE cl)`,
  RW[] THEN
  CONV_TAC (RATOR_CONV (RAND_CONV
    (CAKE_SIMP_CONV [COMMANDLINE_def; cl_ffi_part_def; cf_IOx_def; cf_IO_def]))) THEN
  xpull THEN
  REPEAT (POP_ASSUM MP_TAC) THEN
  MAP_EVERY (fun v -> SPEC_TAC (v,v))
    [`events:io_event list`; `a:byte list`; `cv:v`; `av:v`; `nv:v`; `n:num`] THEN
  HOL4_INDUCT_TAC THEN RW[] THENL
   [xcf_with_def (ml_prog_fetch "CommandLine_cloop_v_def") THEN
    xlet_auto THENL [xsimpl; ALL_TAC] THEN
    xif THEN cfTacticsLib_asm_exists_tac THEN RFS[ARITH_ss] THEN
    xvar THEN RFS[ARITH_ss; COMMANDLINE_def; cl_ffi_part_def; cf_IOx_def; cf_IO_def] THEN
    xsimpl THEN QEXISTS_TAC "events" THEN xsimpl;
    ALL_TAC] THEN
  xcf_with_def (ml_prog_fetch "CommandLine_cloop_v_def") THEN
  xlet_auto THENL [xsimpl; ALL_TAC] THEN
  xif THEN cfTacticsLib_asm_exists_tac THEN RFS[ARITH_ss] THEN
  REPEAT (cfTacticsLib_THEN1 xlet_auto xsimpl) THEN
  RFS[ADD1; prove(`&(n + 1) - &1 = (&n:int)`,
                  REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC);
      GSYM ml_NUM_def] THEN
  ABBREV_TAC `x:mlstring = EL n (cl:mlstring list)` THEN
  QBY "n DIV 256 * 256 + n MOD 256 = n" (MESON_TAC[DIVISION; ARITH_RULE `~(256 = 0)`]) THEN
  QBY "(n DIV 256) MOD 256 = n DIV 256"
    (MATCH_MP_TAC LESS_MOD THEN RFS[ARITH_ss; DIV_LT_X; wfcl_def]) THEN
  xlet "POSTv v. cf_W8ARRAY av [word (strlen x); word (strlen x DIV 256)] STAR COMMANDLINE cl"
  THENL
   [xffi THEN
    RFS[cf_IOx_def; cl_ffi_part_def; COMMANDLINE_def; cf_IO_def] THEN
    xsimpl THEN
    MATCH_GOALSUB_ABBREV_TAC "cf_FFI_part s u ns" THEN
    MAP_EVERY QEXISTS_TAC ["set_sep_emp"; "s"; "u"; "ns"; "events"] THEN
    xsimpl THEN
    BASP2AUX_CL_UNABBREV_TAC ["s"; "u"; "ns"; "x"] THEN RFS[] THEN
    RFS[mk_ffi_next_def; ffi_get_arg_length_def; GSYM encode_list_def;
        LENGTH_EQ_NUM_compute] THEN
    RFS[ARITH_ss; wfcl_def] THEN xsimpl THEN
    MATCH_GOALSUB_ABBREV_TAC "cf_FFI_part _ _ _ new_events" THEN
    QEXISTS_TAC "new_events" THEN xsimpl;
    ALL_TAC] THEN
  REPEAT (cfTacticsLib_THEN1 xlet_auto xsimpl) THEN
  MATCH_GOALSUB_RENAME_TAC "cf_W8ARRAY av1 _" THEN
  MATCH_GOALSUB_ABBREV_TAC "cf_W8ARRAY av1 bytes" THEN
  QBY "strlen x < 65536"
    (BASP2AUX_CL_UNABBREV_TAC ["x"] THEN RFS[ARITH_ss; wfcl_def] THEN
     QBY "n < LENGTH cl" (RFS[ARITH_ss]) THEN
     RFS[ARITH_ss; EVERY_EL] THEN FIRST_X_ASSUM DRULE THEN
     RFS[ARITH_ss; validArg_def]) THEN
  xlet "POSTv v. cf_W8ARRAY av1 (APPEND (MAP (word o ORD) (explode x)) (DROP (strlen x) bytes)) STAR
                 cf_W8ARRAY av [word (strlen x); word (strlen x DIV 256)] STAR COMMANDLINE cl"
  THENL
   [CONV_TAC (RATOR_CONV (RAND_CONV
      (CAKE_SIMP_CONV [COMMANDLINE_def; cl_ffi_part_def; cf_IOx_def; cf_IO_def]))) THEN
    xpull THEN
    xffi THEN
    RFS[cf_IOx_def; cl_ffi_part_def; COMMANDLINE_def; cf_IO_def] THEN
    ABBREV_TAC `extra = cf_W8ARRAY av [word (strlen x); word (strlen x DIV 256)]` THEN
    xsimpl THEN
    MATCH_GOALSUB_ABBREV_TAC "cf_FFI_part s u ns" THEN
    MAP_EVERY QEXISTS_TAC ["extra"; "s"; "u"; "ns"; "events"] THEN
    xsimpl THEN
    BASP2AUX_CL_UNABBREV_TAC ["s"; "u"; "ns"; "x"; "extra"; "bytes"] THEN RFS[] THEN
    RFS[mk_ffi_next_def; ffi_get_arg_def; GSYM encode_list_def; LENGTH_EQ_NUM_compute] THEN
    RFS[ARITH_ss; wfcl_def; SUC_SUC_MAX2; two_byte_sum; BASP2AUX_LENGTH_TL_TL_REPLICATE] THEN
    xsimpl THEN xsimpl THEN
    MATCH_GOALSUB_ABBREV_TAC "cf_FFI_part _ _ _ new_events" THEN
    QEXISTS_TAC "new_events" THEN xsimpl;
    ALL_TAC] THEN
  xlet_auto THENL [xsimpl THEN RFS[ARITH_ss; two_byte_sum; LENGTH_explode]; ALL_TAC] THEN
  xlet_auto THENL [xcon THEN xsimpl; ALL_TAC] THEN
  CONV_TAC (RATOR_CONV (RAND_CONV
    (CAKE_SIMP_CONV [COMMANDLINE_def; cl_ffi_part_def; cf_IOx_def; cf_IO_def]))) THEN
  xpull THEN
  xapp THEN
  BASP2AUX_GEN_EXISTS_TAC "events'" "events" THEN
  RFS[ARITH_ss; COMMANDLINE_def] THEN xsimpl THEN
  RFS[ARITH_ss; LENGTH_EQ_NUM_compute] THEN
  RVEQ_TAC THEN RFS[ARITH_ss] THEN
  RFS[ARITH_ss; GSYM LESS_EQ; GSYM ADD1] THEN
  DRULE LESS_LENGTH_EXISTS THEN
  STRIP_TAC THEN RW[] THEN RFS[ARITH_ss] THEN
  ASM_REWRITE_TAC[DROP_LENGTH_APPEND] THEN
  RFS[ARITH_ss; LIST_TYPE_def; DROP_SUC_LENGTH_MAP] THEN
  RFS[ARITH_ss; two_byte_sum] THEN
  FS[ARITH_ss; two_byte_sum] THEN
  QPAT_X_ASSUM "_ sv" MP_TAC THEN
  QBY "strlen (EL (LENGTH ys) (APPEND ys (CONS y ts))) =
       LENGTH (MAP ((word:num->byte) o ORD) (explode (EL (LENGTH ys) (APPEND ys (CONS y ts)))))"
    (RFS[LENGTH_explode]) THEN
  ASM_REWRITE_TAC[TAKE_LENGTH_APPEND] THEN
  ASM_SIMP_TAC[GSYM APPEND_ASSOC; APPEND; EL_LENGTH_APPEND; NULL; HD] THEN
  RFS[ARITH_ss; MAP_MAP_o; CHR_w2n_n2w_ORD] THEN
  RFS[ARITH_ss; DROP_APPEND; DROP_LENGTH_TOO_LONG]);;
let _ = cf_save_spec "CommandLineProof" "CommandLine_cloop_spec" CommandLine_cloop_spec;;

(* HOL4 lines 215-263.  Kit steps for HOL4's: the simp on the precondition  *)
(* only for qpat_abbrev_tac (Q = $POSTv _) \\ simp; fs [EVAL (REPLICATE 2   *)
(* x)] is REWRITE_TAC with REPLICATE; the                                   *)
(* abbreviations and new_events as in CommandLine_cloop_spec.              *)
let CommandLine_cline_spec = prove
 (`UNIT_TYPE u uv ==>
   cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
     CommandLine_cline_v [uv]
     (COMMANDLINE cl)
     (POSTv v. set_sep_cond (LIST_TYPE STRING_TYPE cl v) STAR COMMANDLINE cl)`,
  RW[] THEN
  CONV_TAC (RATOR_CONV (RAND_CONV
    (CAKE_SIMP_CONV [COMMANDLINE_def; cl_ffi_part_def; cf_IOx_def; cf_IO_def]))) THEN
  xpull THEN
  xcf_with_def (ml_prog_fetch "CommandLine_cline_v_def") THEN
  RFS[ARITH_ss; UNIT_TYPE_def] THEN RVEQ_TAC THEN
  xmatch THEN
  xlet_auto THENL [xsimpl; ALL_TAC] THEN
  xlet_auto THENL [xsimpl; ALL_TAC] THEN
  MATCH_GOALSUB_RENAME_TAC "cf_W8ARRAY av _" THEN
  REWRITE_TAC[num_CONV `2`; num_CONV `1`; REPLICATE] THEN
  RFS[ARITH_ss; COMMANDLINE_def] THEN
  xlet "POSTv v. cf_W8ARRAY av [word (LENGTH cl); word (LENGTH cl DIV 256)] STAR
                 cf_IOx cl_ffi_part cl" THENL
   [xffi THEN
    RFS[cf_IOx_def; cl_ffi_part_def; cf_IO_def] THEN
    xsimpl THEN
    MATCH_GOALSUB_ABBREV_TAC "cf_FFI_part s u ns" THEN
    MAP_EVERY QEXISTS_TAC ["set_sep_emp"; "s"; "u"; "ns"; "events"] THEN
    xsimpl THEN
    BASP2AUX_CL_UNABBREV_TAC ["s"; "u"; "ns"] THEN RFS[ARITH_ss] THEN
    RFS[ARITH_ss; mk_ffi_next_def; ffi_get_arg_count_def; GSYM encode_list_def] THEN
    RFS[ARITH_ss; wfcl_def] THEN xsimpl THEN
    MATCH_GOALSUB_ABBREV_TAC "cf_FFI_part _ _ _ new_events" THEN
    QEXISTS_TAC "new_events" THEN xsimpl;
    ALL_TAC] THEN
  xlet_auto THENL [xsimpl; ALL_TAC] THEN
  xlet_auto THENL [xcon THEN xsimpl; ALL_TAC] THEN
  CONV_TAC (RATOR_CONV (RAND_CONV
    (CAKE_SIMP_CONV [cl_ffi_part_def; cf_IOx_def; cf_IO_def]))) THEN
  xpull THEN
  xapp THEN
  RFS[ARITH_ss; COMMANDLINE_def; cl_ffi_part_def; cf_IOx_def; cf_IO_def] THEN
  xsimpl THEN RFS[ARITH_ss; PULL_EXISTS] THEN
  BASP2AUX_GEN_EXISTS_TAC "x" "events" THEN xsimpl THEN
  QBY "LENGTH (cl:mlstring list) <= LENGTH cl" (RFS[ARITH_ss]) THEN
  cfTacticsLib_asm_exists_tac THEN RFS[ARITH_ss] THEN xsimpl THEN
  QBY "DROP (LENGTH cl) (cl:mlstring list) = []" (RFS[ARITH_ss; DROP_NIL]) THEN
  ASM_REWRITE_TAC[] THEN
  RFS[ARITH_ss; LIST_TYPE_def] THEN
  RFS[ARITH_ss; wfcl_def] THEN FS[ARITH_ss; two_byte_sum] THEN
  RW[] THEN QEXISTS_TAC "x" THEN xsimpl);;
let _ = cf_save_spec "CommandLineProof" "CommandLine_cline_spec" CommandLine_cline_spec;;

(* HOL4: the vals hd_v_thm and mlstring_hd_v_thm (ListProg's certificate of *)
(* HD, at the type mlstring)                                                 *)
let hd_v_thm = tr_fetch "hd_v_thm";;
let mlstring_hd_v_thm = INST_TYPE [`:mlstring`,`:A`] hd_v_thm;;

(* HOL4 lines 268-281; the kit's simpset does not rewrite values of type :1 *)
(* to one (HOL4's one[simp]): ?u. UNIT_TYPE u uv,                           *)
(* which HOL4's rw [] \\ fs [] closes, is closed from the assumption        *)
let CommandLine_name_spec = prove
 (`UNIT_TYPE u uv ==>
   cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
     CommandLine_name_v [uv]
     (COMMANDLINE cl)
     (POSTv namev. set_sep_cond (STRING_TYPE (HD cl) namev) STAR COMMANDLINE cl)`,
  REPEAT STRIP_TAC THEN
  xcf_with_def (ml_prog_fetch "CommandLine_name_v_def") THEN
  xlet "POSTv cs. set_sep_cond (LIST_TYPE STRING_TYPE cl cs) STAR COMMANDLINE cl" THENL
   [xapp THEN RW[] THEN RFS[ARITH_ss] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  QCASES_ON "cl = []" THENL
   [RFS[ARITH_ss; COMMANDLINE_def] THEN xpull THEN RFS[ARITH_ss; wfcl_def]; ALL_TAC] THEN
  xapp_spec mlstring_hd_v_thm THEN
  xsimpl THEN cf_instantiate THEN QCASES_ON "cl" THEN RW[]);;
let _ = cf_save_spec "CommandLineProof" "CommandLine_name_spec" CommandLine_name_spec;;

(* HOL4: the vals tl_v_thm and mlstring_tl_v_thm *)
let tl_v_thm = tr_fetch "tl_v_thm";;
let mlstring_tl_v_thm = INST_TYPE [`:mlstring`,`:A`] tl_v_thm;;

(* HOL4: name (polymorphic in HOL4: the type of cl is not constrained) *)
let CommandLineProof_name_def = cake_def
  `CommandLineProof_name one = (\cl:A list. ((M_success (HD cl):(A,B)exc), cl))`;;

(* HOL4 lines 290-300; HOL4's rw [name_def] has FORALL_ONE and one in its   *)
(* simpset: here FORALL_ONE_THM first, so that the definition's left side   *)
(* CommandLineProof_name one matches                                         *)
let EvalM_name = prove
 (`ml_Eval env exp (UNIT_TYPE u) /\
   nsLookup (sem_env_v env) (Long (implode "CommandLine") (Short (implode "name"))) =
     SOME CommandLine_name_v ==>
   EvalM F env st
     (App Opapp [Var (Long (implode "CommandLine") (Short (implode "name"))); exp])
     (MONAD STRING_TYPE (exc_ty:B->v->bool) (CommandLineProof_name u))
     (COMMANDLINE, (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)))`,
  MATCH_MP_TAC EvalM_from_app THEN
  REWRITE_TAC[FORALL_ONE_THM] THEN RW[CommandLineProof_name_def] THEN
  ASM_MESON_TAC[CommandLine_name_spec]);;

(* HOL4 lines 302-316; ?u. UNIT_TYPE u uv as in CommandLine_name_spec;      *)
(* HOL4's rw [TL_DEF] needs tl_side_def here too: TL [] is unspecified in   *)
(* HOL Light, so ListProg's tl_v_thm has the side condition tl_side          *)
let CommandLine_arguments_spec = prove
 (`UNIT_TYPE u uv ==>
   cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
     CommandLine_arguments_v [uv]
     (COMMANDLINE cl)
     (POSTv argv. set_sep_cond (LIST_TYPE STRING_TYPE (TL cl) argv) STAR COMMANDLINE cl)`,
  REPEAT STRIP_TAC THEN
  xcf_with_def (ml_prog_fetch "CommandLine_arguments_v_def") THEN
  xlet "POSTv cs. set_sep_cond (LIST_TYPE STRING_TYPE cl cs) STAR COMMANDLINE cl" THENL
   [xapp THEN RW[] THEN RFS[ARITH_ss] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  QCASES_ON "cl = []" THENL
   [RFS[ARITH_ss; COMMANDLINE_def] THEN xpull THEN RFS[ARITH_ss; wfcl_def]; ALL_TAC] THEN
  xapp_spec mlstring_tl_v_thm THEN xsimpl THEN cf_instantiate THEN
  QCASES_ON "cl" THEN RW[TL; tr_fetch "tl_side_def"]);;
let _ = cf_save_spec "CommandLineProof" "CommandLine_arguments_spec" CommandLine_arguments_spec;;

(* HOL4: arguments (polymorphic in HOL4, as name) *)
let CommandLineProof_arguments_def = cake_def
  `CommandLineProof_arguments one = (\cl:A list. ((M_success (TL cl):(A list,B)exc), cl))`;;

(* HOL4 lines 322-332; FORALL_ONE_THM as in EvalM_name *)
let EvalM_arguments = prove
 (`ml_Eval env exp (UNIT_TYPE u) /\
   nsLookup (sem_env_v env) (Long (implode "CommandLine") (Short (implode "arguments"))) =
     SOME CommandLine_arguments_v ==>
   EvalM F env st
     (App Opapp [Var (Long (implode "CommandLine") (Short (implode "arguments"))); exp])
     (MONAD (LIST_TYPE STRING_TYPE) (exc_ty:B->v->bool) (CommandLineProof_arguments u))
     (COMMANDLINE, (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)))`,
  MATCH_MP_TAC EvalM_from_app THEN
  REWRITE_TAC[FORALL_ONE_THM] THEN RW[CommandLineProof_arguments_def] THEN
  ASM_MESON_TAC[CommandLine_arguments_spec]);;

(* HOL4: fun prove_hprop_inj_tac thm *)
let prove_hprop_inj_tac thm =
  RW[HPROP_INJ_def; GSYM STAR_ASSOC; SEP_CLAUSES; SEP_EXISTS_THM; cf_HCOND_EXTRACT] THEN
  EQ_TAC THENL [DISCH_TAC THEN IMP_RES_TAC thm THEN RW[]; ALL_TAC] THEN
  RW[];;

let UNIQUE_COMMANDLINE = prove
 (`!s cl1 cl2 H1 H2. VALID_HEAP s ==>
     (COMMANDLINE cl1 STAR H1) s /\ (COMMANDLINE cl2 STAR H2) s ==> cl2 = cl1`,
  RW[COMMANDLINE_def; cf_IOx_def; cl_ffi_part_def; GSYM STAR_ASSOC] THEN
  IMP_RES_TAC FRAME_UNIQUE_IO THEN
  (* HOL4's simp proves ?pn. MEM pn l /\ MEM pn l; here EXISTS_OR_THM *)
  FS[EXISTS_OR_THM] THEN RW[] THEN
  ASM_MESON_TAC[clFFI_decode_encode; SOME_11]);;

let COMMANDLINE_HPROP_INJ = prove
 (`!cl1 cl2. HPROP_INJ (COMMANDLINE cl1) (COMMANDLINE cl2) (cl2 = cl1)`,
  prove_hprop_inj_tac UNIQUE_COMMANDLINE);;
(* HOL4 [hprop_inj] *)
let _ = export_frame_thms [COMMANDLINE_HPROP_INJ];;
