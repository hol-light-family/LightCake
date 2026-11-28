(* ========================================================================= *)
(* splitwords: port of HOL4 examples/splitwordsScript.sml (CakeML v3479).    *)
(* A high-level specification of words and frequencies.                     *)
(*                                                                           *)
(* Notation: HOL4's s1 ^ s2 (the Overload of strcat, left associative) is   *)
(* strcat s1 s2, so s1 ^ toString sp ^ s2 is strcat (strcat s1 (chr_to_str  *)
(* sp)) s2 (toString of a character is chr_to_str); the mlstring literal is *)
(* implode of the string, so HOL4's two forms of the empty string, implode   *)
(* "" and the literal, are the same term here and splitwords_nil_lit is     *)
(* splitwords_nil (frequency_nil_lit is frequency_nil); HOL4's lines_of is   *)
(* fsFFIProps_lines_of, frequency is splitwords_frequency (names.tsv).       *)
(* ========================================================================= *)

needs "misc/misc.ml";;
needs "hol4/string4.ml";;
needs "hol4/list.ml";;
needs "hol4/rich_list.ml";;
needs "basis/pure/mlstring.ml";;
needs "basis/fsFFIProps.ml";;

type_invention_error := true;;

let splitwords_def = cake_def
  `splitwords s = tokens isSpace s`;;

(* HOL4: EVAL_TAC; here rewriting with the definitions (tokens of the empty *)
(* string)                                                                   *)
let splitwords_nil = prove
 (`splitwords (implode "") = []`,
  REWRITE_TAC[splitwords_def; tokens_def; strlen_implode; LENGTH; tokens_aux_def]);;
let _ = cake_add_simps [splitwords_nil];;

(* HOL4's literal form (the same term here) *)
let splitwords_nil_lit = prove
 (`splitwords (implode "") = []`,
  REWRITE_TAC[splitwords_nil]);;
let _ = cake_add_simps [splitwords_nil_lit];;

let splitwords_concat = prove
 (`isSpace sp ==>
   splitwords (strcat (strcat s1 (chr_to_str sp)) s2) =
   APPEND (splitwords s1) (splitwords s2)`,
  REWRITE_TAC[GSYM strcat_assoc] THEN
  RW[splitwords_def; tokens_append; strcat_assoc]);;

let splitwords_concat_space = prove
 (`isSpace sp ==> splitwords (strcat s1 (chr_to_str sp)) = splitwords s1`,
  RW[] THEN QSPEC_THEN "implode \"\"" MP_TAC (GEN `s2:mlstring` splitwords_concat) THEN
  RFS[strcat_thm]);;

(* HOL4's steps; renderings: isSpace #"\n" by EVAL_TAC is a computation of  *)
(* ORD (CHR 10) (the newline of lines_of is CHR 10 here); srw_tac[ETA_ss]   *)
(* [GSYM o_DEF, GSYM MAP_MAP_o] is REWRITE_TAC with those (HOL Light's      *)
(* matching takes the lambda as f o g directly), followed by SIMP's MAP of  *)
(* the identity; impl_tac is ANTS_TAC; Abbr l is EXPAND_TAC in the branch   *)
(* that ends, else the abbreviation substituted back and removed; the       *)
(* EVAL_TAC inside the by-proof is the rewriting with TOKENS_def (TOKENS    *)
(* of the empty list); the EVAL_TACs after the last two rw[] have no goal   *)
(* left (rw[] uses the assumption isSpace (CHR 10))                          *)
let splitwords_lines_of = prove
 (`FLAT (MAP splitwords (fsFFIProps_lines_of content)) = splitwords content`,
  QBY "isSpace (CHR 10)"
    (REWRITE_TAC[isSpace_def; EQ_MP (SPEC `10` ORD_CHR) (ARITH_RULE `10 < 256`)] THEN
     CONV_TAC NUM_REDUCE_CONV) THEN
  RW[all_lines_file_def; fsFFIProps_lines_of_def; MAP_MAP_o; o_DEF; GSYM chr_to_str_def;
     splitwords_concat_space] THEN
  RW[splitwords_def; TOKENS_eq_tokens_sym] THEN
  REWRITE_TAC[GSYM o_DEF; GSYM MAP_MAP_o] THEN
  SIMP[GSYM MAP_FLAT] THEN AP_TERM_TAC THEN
  MATCH_GOALSUB_RENAME_TAC "splitlines ls" THEN
  RW[splitlines_def] THENL
   [MATCH_ASMSUB_ABBREV_TAC "NULL (LAST l)" THEN
    QSPEC_THEN "l" MP_TAC APPEND_FRONT_LAST THEN
    ANTS_TAC THENL [EXPAND_TAC "l" THEN RW[]; ALL_TAC] THEN
    RFS[NULL_EQ] THEN STRIP_TAC THEN
    QBY "FLAT (MAP (TOKENS isSpace) (BUTLAST l)) = FLAT (MAP (TOKENS isSpace) l)"
      (POP_ASSUM (fun th -> CONV_TAC (RAND_CONV (DEPTH_CONV (REWR_CONV (SYM th))))) THEN
       SIMP[] THEN REWRITE_TAC[TOKENS_def; APPEND_NIL]) THEN
    QPAT_X_ASSUM "FIELDS _ _ = l" (SUBST_ALL_TAC o SYM) THEN SIMP[] THEN
    MATCH_MP_TAC FLAT_MAP_TOKENS_FIELDS THEN RW[];
    ALL_TAC] THEN
  MATCH_MP_TAC FLAT_MAP_TOKENS_FIELDS THEN RW[]);;

let splitwords_frequency_def = cake_def
  `splitwords_frequency s w = LENGTH (FILTER ((=) w) (splitwords s))`;;

(* HOL4: EVAL_TAC; here rewriting with the definitions *)
let frequency_nil = prove
 (`splitwords_frequency (implode "") w = 0`,
  REWRITE_TAC[splitwords_frequency_def; splitwords_nil; FILTER; LENGTH]);;
let _ = cake_add_simps [frequency_nil];;

(* HOL4's literal form (the same term here) *)
let frequency_nil_lit = prove
 (`splitwords_frequency (implode "") w = 0`,
  REWRITE_TAC[frequency_nil]);;
let _ = cake_add_simps [frequency_nil_lit];;

let frequency_concat = prove
 (`isSpace sp ==>
   splitwords_frequency (strcat (strcat s1 (chr_to_str sp)) s2) w =
   splitwords_frequency s1 w + splitwords_frequency s2 w`,
  RW[splitwords_frequency_def; splitwords_concat; FILTER_APPEND]);;

let frequency_concat_space = prove
 (`isSpace sp ==>
   splitwords_frequency (strcat s1 (chr_to_str sp)) = splitwords_frequency s1`,
  RW[FUN_EQ_THM; splitwords_frequency_def; splitwords_concat_space]);;
