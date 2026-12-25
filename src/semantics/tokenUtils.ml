(* ========================================================================= *)
(* tokenUtils: port of HOL4 semantics/tokenUtilsScript.sml (CakeML v3479).   *)
(* Utility functions over tokens.                                            *)
(*                                                                           *)
(* Notes on the rendering:                                                   *)
(* - All definitions are HOL4 [simp]: they are registered with              *)
(*   cake_add_simps.                                                         *)
(* - HOL4 writes them as clauses with a catch-all (isInt (IntT i) = T,      *)
(*   isInt _ = F), which HOL4's TFL completes into one clause per           *)
(*   constructor.  The kit's completion over the 68 constructors of token   *)
(*   takes about 150 s per definition, so each function is defined by the   *)
(*   equivalent match (first match wins, as in HOL4) and NAME_def is the     *)
(*   completed clause form, derived by cake_case_clauses (the same           *)
(*   theorem as HOL4's NAME_def, clauses in constructor order).             *)
(* - IntT, WordT and CharT are tokens_IntT, tokens_WordT and tokens_CharT    *)
(*   (names.tsv); grammar's Lf and TOK are those of src/hol4/grammar.ml.     *)
(* ========================================================================= *)

needs "misc/misc.ml";;
needs "semantics/tokens.ml";;
needs "hol4/grammar.ml";;

type_invention_error := true;;

let isInt_def = cake_case_clauses (cake_def
  `isInt t <=> match t with tokens_IntT i -> T | _ -> F`);;
let _ = cake_add_simps [isInt_def];;

let isString_def = cake_case_clauses (cake_def
  `isString t <=> match t with StringT _ -> T | _ -> F`);;
let _ = cake_add_simps [isString_def];;

let isAlphaT_def = cake_case_clauses (cake_def
  `isAlphaT t <=> match t with AlphaT s -> T | _ -> F`);;
let _ = cake_add_simps [isAlphaT_def];;

let isSymbolT_def = cake_case_clauses (cake_def
  `isSymbolT t <=> match t with SymbolT s -> T | _ -> F`);;
let _ = cake_add_simps [isSymbolT_def];;

let isAlphaSym_def = cake_case_clauses (cake_def
  `isAlphaSym t <=> match t with AlphaT _ -> T | SymbolT _ -> T | _ -> F`);;
let _ = cake_add_simps [isAlphaSym_def];;

let isTyvarT_def = cake_case_clauses (cake_def
  `isTyvarT t <=> match t with TyvarT _ -> T | _ -> F`);;
let _ = cake_add_simps [isTyvarT_def];;

let isWhitespaceT_def = cake_case_clauses (cake_def
  `isWhitespaceT t <=> match t with WhitespaceT _ -> T | _ -> F`);;
let _ = cake_add_simps [isWhitespaceT_def];;

let isCharT_def = cake_case_clauses (cake_def
  `isCharT t <=> match t with tokens_CharT _ -> T | _ -> F`);;
let _ = cake_add_simps [isCharT_def];;

let isWordT_def = cake_case_clauses (cake_def
  `isWordT t <=> match t with tokens_WordT _ -> T | _ -> F`);;
let _ = cake_add_simps [isWordT_def];;

let isLongidT_def = cake_case_clauses (cake_def
  `isLongidT t <=> match t with LongidT _ _ -> T | _ -> F`);;
let _ = cake_add_simps [isLongidT_def];;

let destLongidT_def = cake_case_clauses (cake_def
  `destLongidT t = match t with LongidT str s -> SOME (str,s) | _ -> NONE`);;
let _ = cake_add_simps [destLongidT_def];;

let destLongidT_EQ_SOME = prove
 (`!t strs. destLongidT t = SOME strs <=>
            ?str s. t = LongidT str s /\ strs = (str,s)`,
  GEN_TAC THEN CASES_ON `t:token` THEN SIMP[] THEN SMT_TAC[]);;
let _ = cake_add_simps [destLongidT_EQ_SOME];;

let destTyvarPT_def = cake_case_clauses (cake_def
  `destTyvarPT (p:(token,B,C)parsetree) =
     match p with grammar_Lf (grammar_TOK (TyvarT s),_) -> SOME s | _ -> NONE`);;
let _ = cake_add_simps [destTyvarPT_def];;

let destLf_def = cake_case_clauses (cake_def
  `destLf (p:(A,B,C)parsetree) = match p with grammar_Lf (x,_) -> SOME x | _ -> NONE`);;
let _ = cake_add_simps [destLf_def];;

let destTOK_def = cake_case_clauses (cake_def
  `destTOK (sym:(A,B)symbol) = match sym with grammar_TOK t -> SOME t | _ -> NONE`);;
let _ = cake_add_simps [destTOK_def];;

let destAlphaT_def = cake_case_clauses (cake_def
  `destAlphaT t = match t with AlphaT s -> SOME s | _ -> NONE`);;
let _ = cake_add_simps [destAlphaT_def];;

let destAlphaT_EQ_SOME = prove
 (`!t s. destAlphaT t = SOME s <=> t = AlphaT s`,
  GEN_TAC THEN CASES_ON `t:token` THEN SIMP[]);;
let _ = cake_add_simps [destAlphaT_EQ_SOME];;

let destSymbolT_def = cake_case_clauses (cake_def
  `destSymbolT t = match t with SymbolT s -> SOME s | _ -> NONE`);;
let _ = cake_add_simps [destSymbolT_def];;

let destSymbolT_EQ_SOME = prove
 (`!t s. destSymbolT t = SOME s <=> t = SymbolT s`,
  GEN_TAC THEN CASES_ON `t:token` THEN SIMP[]);;
let _ = cake_add_simps [destSymbolT_EQ_SOME];;

let destIntT_def = cake_case_clauses (cake_def
  `destIntT t = match t with tokens_IntT i -> SOME i | _ -> NONE`);;
let _ = cake_add_simps [destIntT_def];;

let destCharT_def = cake_case_clauses (cake_def
  `destCharT t = match t with tokens_CharT c -> SOME c | _ -> NONE`);;
let _ = cake_add_simps [destCharT_def];;

let destStringT_def = cake_case_clauses (cake_def
  `destStringT t = match t with StringT s -> SOME s | _ -> NONE`);;
let _ = cake_add_simps [destStringT_def];;

let destWordT_def = cake_case_clauses (cake_def
  `destWordT t = match t with tokens_WordT w -> SOME w | _ -> NONE`);;
let _ = cake_add_simps [destWordT_def];;

let destFFIT_def = cake_case_clauses (cake_def
  `destFFIT t = match t with FFIT s -> SOME s | _ -> NONE`);;
let _ = cake_add_simps [destFFIT_def];;

let destREPLIDT_def = cake_case_clauses (cake_def
  `destREPLIDT t = match t with REPLIDT s -> SOME s | _ -> NONE`);;
let _ = cake_add_simps [destREPLIDT_def];;
