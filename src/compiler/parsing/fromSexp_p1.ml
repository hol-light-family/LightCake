(* ========================================================================= *)
(* fromSexp_p1: port of HOL4 compiler/parsing/fromSexpScript.sml (CakeML     *)
(* v3479), part 1 of 3: the fromSexp half up to the translator-friendly      *)
(* versions (fromSexp_alt.ml); the toSexp half is fromSexp.ml.               *)
(* Definitions of functions for conversion between an S-expression encoding *)
(* of the CakeML abstract syntax and the abstract syntax type itself.       *)
(*                                                                           *)
(* Notes on the rendering:                                                   *)
(* - The s-expressions are simpleSexp_sexp (hol4/simpleSexp.ml): HOL4's      *)
(*   sexp_size is simpleSexp_sexp_size, nil is SX_SYM "nil", the list form   *)
(*   of a; b is SX_CONS a (SX_CONS b nil), and the numeral form is SX_NUM.  *)
(* - The option monad syntax of HOL4 is written out (comment below).        *)
(* - names.tsv: decode_test is fromSexp_decode_test, mem_size_lemma is      *)
(*   fromSexp_mem_size_lemma; HOL4's dec1_size is the kit's dec_size_aux1.  *)
(* - listsexp_def is eta-expanded (FOLDR f e l is ITLIST f l e).             *)
(* - opsexp and expsexp are made with sem1aux_def (many clauses); the        *)
(*   induction theorem of the six-function sexpexp_alt comes from            *)
(*   FSEXPAUX_MUTUAL_IND (the kit makes none for three or more functions).  *)
(* - Helpers that are not HOL4 theorems have the prefix FSEXPAUX_ (HOL4's   *)
(*   ML values type_ind, pat_ind, exp_ind, dec_ind are FSEXPAUX_type_ind,    *)
(*   FSEXPAUX_pat_ind, FSEXPAUX_exp_ind, FSEXPAUX_dec_ind).                  *)
(* ========================================================================= *)

needs "misc/misc.ml";;
needs "hol4/simpleSexp.ml";;
needs "hol4/location.ml";;
needs "hol4/ASCIInumbers.ml";;
needs "hol4/numposrep.ml";;
needs "basis/pure/mlstring.ml";;
needs "semantics/ast.ml";;
needs "semantics/fpSem.ml";;
needs "semantics/sem1aux_tfl.ml";;

type_invention_error := true;;

(* HOL4 option_monadsyntax: do x <- m; r od is OPTION_BIND m (\x. r),     *)
(* do (a,b) <- m; r od is OPTION_BIND m (\p. match p with (a,b) -> r),    *)
(* assert b is OPTION_GUARD b, monad_unitbind (do m; r od) is            *)
(* OPTION_IGNORE_BIND, return is SOME, fail is NONE, ++ is OPTION_CHOICE  *)
(* (left associative), the applicative infix of HOL4 is OPTION_APPLY;    *)
(* the local overloads lift and guard b m are OPTION_MAP and              *)
(* OPTION_IGNORE_BIND (OPTION_GUARD b) m; lift2 (an overload of           *)
(* OPTION_MAP2 in HOL4) is OPTION_MAP2.  HOL4 nil is SX_SYM "nil", the     *)
(* mlstring literal of NONE is implode "NONE", a character literal is     *)
(* CHR n (#"\\" is CHR 92), Num is num_of_int, n2w is word, w2n is val.    *)

(* HOL4's srw_ss decides equations between string literals; the kit's     *)
(* simpset needs the injectivity of the character constructor for that    *)
(* when the strings have the same length                                   *)

let FSEXPAUX_ASCII_11 = injectivity "char";;
let _ = cake_add_simps [FSEXPAUX_ASCII_11];;

(* case splits on the free variables of the given types in the goal *)

let FSEXPAUX_SPLIT_TYPES_TAC (tys:hol_type list) : tactic =
  REPEAT (W(fun (asl,w) ->
    match filter (fun v -> mem (type_of v) tys) (frees w) with
      v::_ -> CASES_ON v
    | [] -> failwith "FSEXPAUX_SPLIT_TYPES_TAC"));;


(* TODO: this is duplicated in parserProgTheory *)

let monad_unitbind_assert = prove
 (`!b (x:A option). OPTION_IGNORE_BIND (OPTION_GUARD b) x =
                    if b then x else NONE`,
  GEN_TAC THEN CASES_ON `b:bool` THEN SIMP[]);;

(* TODO: move *)

let OPTION_APPLY_MAP3 = prove
 (`OPTION_APPLY (OPTION_APPLY (OPTION_MAP (f:A->B->C->D) x) y) z = SOME r <=>
   ?a b c. x = SOME a /\ y = SOME b /\ z = SOME c /\ f a b c = r`,
  CASES_ON `x:A option` THEN SIMP[] THEN
  CASES_ON `y:B option` THEN SIMP[] THEN
  CASES_ON `z:C option` THEN SIMP[] THEN SMT_TAC[]);;

let OPTION_APPLY_MAP4 = prove
 (`OPTION_APPLY (OPTION_APPLY (OPTION_APPLY (OPTION_MAP (f:A->B->C->D->E) x)
     y) z) t = SOME r <=>
   ?a b c d. x = SOME a /\ y = SOME b /\ z = SOME c /\ t = SOME d /\
             f a b c d = r`,
  CASES_ON `x:A option` THEN SIMP[] THEN
  CASES_ON `y:B option` THEN SIMP[] THEN
  CASES_ON `z:C option` THEN SIMP[] THEN
  CASES_ON `t:D option` THEN SIMP[] THEN SMT_TAC[]);;

(* HOL4 nil (an overload of SX_SYM "nil"), FOLDR f e l is ITLIST f l e *)

let FOLDR_SX_CONS_INJ = prove
 (`!l1 l2. ITLIST SX_CONS l1 (SX_SYM "nil") = ITLIST SX_CONS l2 (SX_SYM "nil")
           <=> l1 = l2`,
  LIST_INDUCT_TAC THENL
   [LIST_INDUCT_TAC THEN SIMP[ITLIST];
    LIST_INDUCT_TAC THEN SIMP[ITLIST]]);;

let strip_sxcons_11 = prove
 (`!s1 s2 x. strip_sxcons s1 = SOME x /\ strip_sxcons s2 = SOME x ==> s1 = s2`,
  MATCH_MP_TAC simpleSexp_sexp_INDUCT THEN REPEAT STRIP_TAC THEN
  CASES_ON `s2:simpleSexp_sexp` THEN GVS[] THEN
  REPEAT (FIRST_X_ASSUM (MP_TAC o check (is_cond o rand o lhand o concl))) THEN
  REPEAT COND_CASES_TAC THEN SIMP[] THEN ASM_MESON_TAC[]);;

let dstrip_sexp_size = prove
 (`!s sym args. dstrip_sexp s = SOME (sym,args) ==>
                !e. MEM e args ==> simpleSexp_sexp_size e < simpleSexp_sexp_size s`,
  GEN_TAC THEN CASES_ON `s:simpleSexp_sexp` THEN SIMP[dstrip_sexp_def] THEN
  CASES_ON `a0:simpleSexp_sexp` THEN SIMP[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `sxMEM e a1` (MP_TAC o MATCH_MP sxMEM_sizelt) THENL
   [REWRITE_TAC[sxMEM_def] THEN ASM_MESON_TAC[]; ARITH_TAC]);;

let dstrip_sexp_SOME = prove
 (`dstrip_sexp s = SOME x <=>
   ?sym sa args. s = SX_CONS (SX_SYM sym) sa /\ strip_sxcons sa = SOME args /\
                 x = (sym,args)`,
  CASES_ON `s:simpleSexp_sexp` THEN SIMP[dstrip_sexp_def] THEN
  CASES_ON `a0:simpleSexp_sexp` THEN SIMP[] THEN MESON_TAC[]);;

let strip_sxcons_SOME_NIL = prove
 (`strip_sxcons s = SOME [] <=> s = SX_SYM "nil"`,
  CASES_ON `s:simpleSexp_sexp` THEN SIMP[] THEN COND_CASES_TAC THEN SIMP[]);;
let _ = cake_add_simps [strip_sxcons_SOME_NIL];;

let strip_sxcons_EQ_CONS = prove
 (`strip_sxcons s = SOME (CONS h t) <=>
   ?s0. s = SX_CONS h s0 /\ strip_sxcons s0 = SOME t`,
  CASES_ON `s:simpleSexp_sexp` THEN SIMP[] THEN TRY COND_CASES_TAC THEN
  SIMP[] THEN SMT_TAC[]);;
let _ = cake_add_simps [strip_sxcons_EQ_CONS];;

(* HOL4 type_ind, pat_ind, exp_ind, dec_ind (ML values: the induction      *)
(* theorems of ast_t, pat, exp and dec with the list predicates EVERY P)   *)

let FSEXPAUX_type_ind = prove
 (`!P. (!s. P (Atvar s)) /\ (!a a'. P a /\ P a' ==> P (Atfun a a')) /\
       (!l. ALL P l ==> P (Attup l)) /\ (!l i. ALL P l ==> P (Atapp l i))
       ==> !a. P a`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (ISPECL [`P:ast_t->bool`; `ALL (P:ast_t->bool)`] ast_t_INDUCT) THEN
  ASM_SIMP_TAC[ALL]);;

let FSEXPAUX_pat_ind = prove
 (`!P. P Pany /\ (!s. P (Pvar s)) /\ (!l. P (Plit l)) /\
       (!cn ps. ALL P ps ==> P (Pcon cn ps)) /\ (!p. P p ==> P (Pref p)) /\
       (!p i. P p ==> P (Pas p i)) /\ (!p t. P p ==> P (Ptannot p t))
       ==> !p. P p`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (ISPECL [`P:pat->bool`; `ALL (P:pat->bool)`] pat_INDUCT) THEN
  ASM_SIMP_TAC[ALL]);;

let FSEXPAUX_exp_ind = prove
 (`!P. (!e. P e ==> P (Raise e)) /\
       (!e pes. P e /\ ALL (P o SND) pes ==> P (Handle e pes)) /\
       (!l. P (Lit l)) /\
       (!cn es. ALL P es ==> P (Con cn es)) /\
       (!v. P (Var v)) /\
       (!x e. P e ==> P (Fun x e)) /\
       (!op es. ALL P es ==> P (App op es)) /\
       (!lop e1 e2. P e1 /\ P e2 ==> P (Log lop e1 e2)) /\
       (!e1 e2 e3. P e1 /\ P e2 /\ P e3 ==> P (If e1 e2 e3)) /\
       (!e pes. P e /\ ALL (P o SND) pes ==> P (Mat e pes)) /\
       (!so e1 e2. P e1 /\ P e2 ==> P (Let so e1 e2)) /\
       (!funs e. ALL (P o SND o SND) funs /\ P e ==> P (Letrec funs e)) /\
       (!e t. P e ==> P (Tannot e t)) /\
       (!e l. P e ==> P (Lannot e l))
       ==> !e. P e`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (ISPECL [`P:exp->bool`;
                  `ALL ((P:exp->bool) o SND o SND):(varN#varN#exp)list->bool`;
                  `((P:exp->bool) o SND o SND):varN#varN#exp->bool`;
                  `((P:exp->bool) o SND):varN#exp->bool`;
                  `ALL ((P:exp->bool) o SND):(pat#exp)list->bool`;
                  `((P:exp->bool) o SND):pat#exp->bool`;
                  `ALL (P:exp->bool)`] exp_INDUCT) THEN
  ASM_SIMP_TAC[ALL; o_THM]);;

let FSEXPAUX_dec_ind = prove
 (`!P. (!l p e. P (Dlet l p e)) /\ (!l funs. P (Dletrec l funs)) /\
       (!l td. P (Dtype l td)) /\ (!l ns x t. P (Dtabbrev l ns x t)) /\
       (!l x ts. P (Dexn l x ts)) /\ (!n ds. ALL P ds ==> P (Dmod n ds)) /\
       (!ds1 ds2. ALL P ds1 /\ ALL P ds2 ==> P (Dlocal ds1 ds2)) /\
       (!n. P (Denv n))
       ==> !d. P d`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (ISPECL [`P:dec->bool`; `ALL (P:dec->bool)`] dec_INDUCT) THEN
  ASM_SIMP_TAC[ALL]);;

(* end TODO *)

(* character literals: #"\\" is CHR 92 (backslash); "0" is the string    *)
(* literal of HOL Light                                                    *)

let encode_control_def = cake_def
  `(encode_control "" = "") /\
   (encode_control (CONS c cs) =
      if c = CHR 92 then CONS c (CONS c (encode_control cs))
      else if isPrint c then CONS c (encode_control cs)
      else APPEND (CONS (CHR 92) (APPEND (if ORD c < 16 then "0" else "")
                                         (num_to_hex_string (ORD c))))
                  (encode_control cs))`;;

let decode_control_def = cake_def
  `(decode_control "" = SOME "") /\
   (decode_control (CONS c cs) =
      if c = CHR 92 then
        match cs with
          CONS (CHR 92) cs -> OPTION_MAP (CONS c) (decode_control cs)
        | CONS d1 (CONS d2 cs) ->
            OPTION_IGNORE_BIND
              (OPTION_GUARD
                 (isHexDigit d1 /\ isHexDigit d2 /\
                  (isAlpha d1 ==> isUpper d1) /\
                  (isAlpha d2 ==> isUpper d2) /\
                  ~isPrint (CHR (num_from_hex_string [d1; d2]))))
              (OPTION_MAP (CONS (CHR (num_from_hex_string [d1; d2])))
                          (decode_control cs))
        | _ -> NONE
      else OPTION_IGNORE_BIND (OPTION_GUARD (isPrint c))
             (OPTION_MAP (CONS c) (decode_control cs)))`;;

let decode_control_ind = cake_ind "decode_control";;

(* the string literal "0" is the character CHR 48 *)

let FSEXPAUX_STR0 = prove
 (`"0" = [CHR 48]`,
  REWRITE_TAC[CHR_DEF; CONS_11] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[ARITH]);;

(* the characters of a hexadecimal numeral *)

let FSEXPAUX_hex_string_lt16 = prove
 (`!n. n < 16 ==> num_to_hex_string n = [HEX n]`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[num_to_hex_string_def; n2s_def] THEN
  ONCE_REWRITE_TAC[n2l_def] THEN ASM_SIMP_TAC[MOD_LT; REVERSE; MAP; APPEND]);;

let FSEXPAUX_hex_string_lt256 = prove
 (`!n. 16 <= n /\ n < 256 ==>
       num_to_hex_string n = [HEX (n DIV 16); HEX (n MOD 16)]`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[num_to_hex_string_def; n2s_def] THEN
  ONCE_REWRITE_TAC[n2l_def] THEN
  SUBGOAL_THEN `n DIV 16 < 16` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RDIV_LT_EQ; ARITH_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[ARITH_RULE `16 <= n ==> ~(n < 16)`; ARITH_RULE `~(16 < 2)`] THEN
  ONCE_REWRITE_TAC[n2l_def] THEN ASM_SIMP_TAC[MOD_LT; REVERSE; MAP; APPEND]);;

let FSEXPAUX_num_from_hex_string2 = prove
 (`!d1 d2. num_from_hex_string [d1; d2] = 16 * (UNHEX d1 MOD 16) + UNHEX d2 MOD 16`,
  REWRITE_TAC[num_from_hex_string_def; s2n_def; REVERSE; APPEND; MAP; l2n_def] THEN
  ARITH_TAC);;

(* a hexadecimal digit that is not a lower case letter is HEX of its value *)

let FSEXPAUX_HEX_UNHEX = prove
 (`!c. isHexDigit c /\ (isAlpha c ==> isUpper c) ==> HEX (UNHEX c) = c`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[HEX_UNHEX; toUpper_def] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  POP_ASSUM MP_TAC THEN UNDISCH_TAC `isAlpha c ==> isUpper c` THEN
  REWRITE_TAC[isAlpha_def; isUpper_def; isLower_def] THEN ARITH_TAC);;

let FSEXPAUX_isHexDigit_not_backslash = prove
 (`!c. isHexDigit c ==> ~(c = CHR 92)`,
  GEN_TAC THEN REWRITE_TAC[isHexDigit_def] THEN
  DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  POP_ASSUM MP_TAC THEN SIMP_TAC[ORD_CHR_RWT; ARITH]);;

let FSEXPAUX_hex_encode = prove
 (`!n. n < 256 ==>
       ?d1 d2. APPEND (if n < 16 then "0" else "") (num_to_hex_string n) = [d1; d2] /\
               isHexDigit d1 /\ isHexDigit d2 /\
               (isAlpha d1 ==> isUpper d1) /\ (isAlpha d2 ==> isUpper d2) /\
               num_from_hex_string [d1; d2] = n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FSEXPAUX_num_from_hex_string2] THEN
  ASM_CASES_TAC `n < 16` THEN ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[FSEXPAUX_STR0] THEN
    ASM_SIMP_TAC[FSEXPAUX_hex_string_lt16; APPEND] THEN
    MAP_EVERY EXISTS_TAC [`CHR 48`; `HEX n`] THEN
    ASM_SIMP_TAC[isHexDigit_HEX; UNHEX_HEX; UNHEX_def; MOD_LT] THEN
    SIMP_TAC[isHexDigit_def; isAlpha_def; isLower_def; isUpper_def;
             ORD_CHR_RWT; ARITH] THEN ARITH_TAC;
    SUBGOAL_THEN `16 <= n /\ n < 256` (fun th -> REWRITE_TAC[MATCH_MP
      FSEXPAUX_hex_string_lt256 th]) THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[APPEND] THEN
    MAP_EVERY EXISTS_TAC [`HEX (n DIV 16)`; `HEX (n MOD 16)`] THEN
    SUBGOAL_THEN `n DIV 16 < 16 /\ n MOD 16 < 16` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RDIV_LT_EQ; ARITH_EQ; MOD_LT_EQ] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[isHexDigit_HEX; UNHEX_HEX; MOD_LT] THEN
    MP_TAC(SPECL [`n:num`; `16`] DIVISION) THEN ARITH_TAC]);;

let EVERY_isPrint_encode_control = prove
 (`!ls. ALL isPrint (encode_control ls)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[encode_control_def; ALL] THEN
  REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[ALL; ALL_APPEND] THEN
  SIMP_TAC[isPrint_def; ORD_CHR_RWT; ORD_DEF; BITVAL_CLAUSES; ARITH] THEN
  MP_TAC(SPEC `ORD h` EVERY_isHexDigit_num_to_hex_string) THEN
  MATCH_MP_TAC MONO_ALL THEN SIMP_TAC[isHexDigit_isPrint]);;

let decode_encode_control = prove
 (`!ls. decode_control (encode_control ls) = SOME ls`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[encode_control_def; decode_control_def] THEN
  ASM_CASES_TAC `h = CHR 92` THEN ASM_REWRITE_TAC[] THENL
   [SIMP[decode_control_def]; ALL_TAC] THEN
  ASM_CASES_TAC `isPrint h` THEN ASM_REWRITE_TAC[] THENL
   [SIMP[decode_control_def]; ALL_TAC] THEN
  MP_TAC(MATCH_MP FSEXPAUX_hex_encode (SPEC `h:char` ORD_BOUND)) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`d1:char`; `d2:char`] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[APPEND; decode_control_def] THEN
  SIMP[FSEXPAUX_isHexDigit_not_backslash; CHR_ORD]);;
let _ = cake_add_simps [decode_encode_control];;

let isHexDigit_alt = prove
 (`isHexDigit c <=> c IN set_of_list "0123456789abcdefABCDEF"`,
  REWRITE_TAC[IN_SET_OF_LIST; MEM; isHexDigit_def] THEN
  ONCE_REWRITE_TAC[CHAR_EQ_THM] THEN
  REWRITE_TAC[ORD_DEF; BITVAL_CLAUSES] THEN CONV_TAC NUM_REDUCE_CONV THEN
  SPEC_TAC(`ORD c`,`n:num`) THEN GEN_TAC THEN
  ASM_CASES_TAC `n < 103` THENL
   [POP_ASSUM MP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
    CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV;
    EQ_TAC THEN STRIP_TAC THEN MATCH_MP_TAC(TAUT `F ==> p`) THEN
    ASM_ARITH_TAC]);;

let UNHEX_lt16 = prove
 (`isHexDigit c ==> UNHEX c < 16`,
  REWRITE_TAC[isHexDigit_def; UNHEX] THEN
  REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC);;

let isAlpha_isUpper_isLower = prove
 (`isAlpha c ==> ~(isUpper c <=> isLower c)`,
  REWRITE_TAC[isAlpha_def; isUpper_def; isLower_def] THEN ARITH_TAC);;

let isLower_isAlpha = prove
 (`isLower c ==> isAlpha c`,
  SIMP_TAC[isLower_def; isAlpha_def]);;

let FSEXPAUX_hex_decode = prove
 (`!d1 d2. isHexDigit d1 /\ isHexDigit d2 /\
           (isAlpha d1 ==> isUpper d1) /\ (isAlpha d2 ==> isUpper d2)
           ==> APPEND (if num_from_hex_string [d1; d2] < 16 then "0" else "")
                      (num_to_hex_string (num_from_hex_string [d1; d2])) =
               [d1; d2]`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FSEXPAUX_num_from_hex_string2] THEN
  MAP_EVERY (fun c -> MP_TAC(INST [c,`c:char`] UNHEX_lt16) THEN
                      ASM_REWRITE_TAC[] THEN DISCH_TAC) [`d1:char`; `d2:char`] THEN
  ASM_SIMP_TAC[MOD_LT] THEN
  ASM_CASES_TAC `UNHEX d1 = 0` THEN ASM_REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES] THENL
   [REWRITE_TAC[FSEXPAUX_STR0] THEN
    ASM_SIMP_TAC[FSEXPAUX_hex_string_lt16; APPEND; FSEXPAUX_HEX_UNHEX; CONS_11] THEN
    SUBGOAL_THEN `HEX (UNHEX d1) = d1` (SUBST1_TAC o SYM) THENL
     [ASM_SIMP_TAC[FSEXPAUX_HEX_UNHEX]; ASM_REWRITE_TAC[HEX_def]];
    ABBREV_TAC `m = 16 * UNHEX d1 + UNHEX d2` THEN
    SUBGOAL_THEN `16 <= m /\ m < 256` ASSUME_TAC THENL
     [EXPAND_TAC "m" THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[FSEXPAUX_hex_string_lt256;
                 ARITH_RULE `16 <= m ==> ~(m < 16)`; APPEND] THEN
    SUBGOAL_THEN `m DIV 16 = UNHEX d1 /\ m MOD 16 = UNHEX d2`
      (fun th -> REWRITE_TAC[th]) THENL
     [EXPAND_TAC "m" THEN CONJ_TAC THENL
       [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `UNHEX d2`;
        MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `UNHEX d1`] THEN
      ASM_ARITH_TAC;
      ASM_SIMP_TAC[FSEXPAUX_HEX_UNHEX]]]);;

let encode_decode_control = prove
 (`!ls r. decode_control ls = SOME r ==> ls = encode_control r`,
  MATCH_MP_TAC decode_control_ind THEN CONJ_TAC THENL
   [SIMP[decode_control_def; encode_control_def]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`c:char`; `cs:string`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih1")
    (CONJUNCTS_THEN2 (LABEL_TAC "ih2") (LABEL_TAC "ih3"))) THEN
  X_GEN_TAC `r:string` THEN
  ASM_CASES_TAC `c = CHR 92` THENL
   [POP_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[decode_control_def] THEN
    CASES_ON `cs:string` THEN SIMP_NOASM[] THEN
    ASM_CASES_TAC `a0 = CHR 92` THENL
     [POP_ASSUM SUBST_ALL_TAC THEN SIMP_NOASM[] THEN STRIP_TAC THEN
      REMOVE_THEN "ih2" (MP_TAC o SPEC `a1:string`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `z:string`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      SIMP_NOASM[encode_control_def];
      ALL_TAC] THEN
    CASES_ON `a1:string` THEN SIMP_NOASM[ASSUME `~(a0 = CHR 92)`] THEN
    REWRITE_TAC[EXISTS_ONE_THM; OPTION_GUARD_EQ_THM] THEN STRIP_TAC THEN
    REMOVE_THEN "ih1" (MP_TAC o SPECL [`a0:char`; `a0':char`; `a1':string`]) THEN
    ASM_REWRITE_TAC[EXISTS_ONE_THM; OPTION_GUARD_EQ_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `z:string`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[encode_control_def] THEN
    SUBGOAL_THEN `~(CHR (num_from_hex_string [a0; a0']) = CHR 92)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `~isPrint (CHR 92)` THEN
      SIMP_TAC[isPrint_def; ORD_CHR_RWT; ARITH]; ALL_TAC] THEN
    MP_TAC(INST [`a0:char`,`d1:char`; `a0':char`,`d2:char`]
                num_from_hex_string_length_2) THEN
    SIMP_TAC[ORD_CHR_RWT] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`a0:char`; `a0':char`] FSEXPAUX_hex_decode) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN SIMP_NOASM[APPEND];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[decode_control_def] THEN
  SIMP_NOASM[EXISTS_ONE_THM; OPTION_GUARD_EQ_THM] THEN STRIP_TAC THEN
  REMOVE_THEN "ih3" MP_TAC THEN
  ASM_REWRITE_TAC[EXISTS_ONE_THM; OPTION_GUARD_EQ_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `z:string`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[encode_control_def]);;

let SEXSTR_def = cake_def
  `SEXSTR s = SX_STR (encode_control s)`;;

let SEXSTR_11 = prove
 (`SEXSTR s1 = SEXSTR s2 <=> s1 = s2`,
  REWRITE_TAC[SEXSTR_def; injectivity "simpleSexp_sexp"] THEN
  SMT_TAC[decode_encode_control; option_INJ]);;
let _ = cake_add_simps [SEXSTR_11];;

let SEXSTR_distinct = prove
 (`~(SEXSTR s = SX_SYM sym) /\
   ~(SEXSTR s = SX_NUM num) /\
   ~(SEXSTR s = SX_CONS a d) /\
   (SEXSTR s = SX_STR s' <=> s' = encode_control s)`,
  REWRITE_TAC[SEXSTR_def] THEN SIMP[] THEN SMT_TAC[]);;
let _ = cake_add_simps [SEXSTR_distinct];;

let odestSEXSTR_def = cake_def
  `(odestSEXSTR (SX_STR s) = OPTION_MAP implode (decode_control s)) /\
   (odestSEXSTR _ = NONE)`;;
let _ = cake_add_simps [odestSEXSTR_def];;

let encode_control_remove = prove
 (`!s. ALL isPrint s /\ ~(CHR 92 IN set_of_list s) ==> encode_control s = s`,
  LIST_INDUCT_TAC THEN
  SIMP[encode_control_def; ALL; set_of_list; IN_INSERT; DE_MORGAN_THM] THEN
  MESON_TAC[]);;

let SEXSTR_remove = prove
 (`ALL isPrint s /\ ~(CHR 92 IN set_of_list s) ==> SEXSTR s = SX_STR s`,
  SIMP_TAC[SEXSTR_def; encode_control_remove]);;

let odestSXSTR_def = cake_def
  `(odestSXSTR (SX_STR s) = SOME (implode s)) /\
   (odestSXSTR _ = NONE)`;;
let _ = cake_add_simps [odestSXSTR_def];;

let odestSXSYM_def = cake_def
  `(odestSXSYM (SX_SYM s) = SOME (implode s)) /\
   (odestSXSYM _ = NONE)`;;
let _ = cake_add_simps [odestSXSYM_def];;

let odestSXNUM_def = cake_def
  `(odestSXNUM (SX_NUM n) = SOME n) /\
   (odestSXNUM _ = NONE)`;;
let _ = cake_add_simps [odestSXNUM_def];;

let odestSXNUM_SEXSTR = prove
 (`odestSXNUM (SEXSTR str) = NONE`,
  SIMP[SEXSTR_def]);;
let _ = cake_add_simps [odestSXNUM_SEXSTR];;

(* the mlstring literal of NONE is implode "NONE" *)

let sexpopt_def = cake_def
  `sexpopt (p:simpleSexp_sexp->A option) s =
     OPTION_CHOICE
       (OPTION_BIND (odestSXSYM s)
          (\nm. OPTION_IGNORE_BIND (OPTION_GUARD (nm = implode "NONE"))
                  (SOME NONE)))
       (OPTION_BIND (dstrip_sexp s)
          (\na. match na with
                  (nm,args) ->
                    OPTION_IGNORE_BIND
                      (OPTION_GUARD (nm = "SOME" /\ LENGTH args = 1))
                      (OPTION_MAP SOME (p (HD args)))))`;;

let sexplist_def = cake_def
  `sexplist (p:simpleSexp_sexp->A option) s =
     match s with
       SX_CONS h t ->
         OPTION_BIND (p h)
           (\ph. OPTION_BIND (sexplist p t) (\pt. SOME (CONS ph pt)))
     | SX_SYM s -> if s = "nil" then SOME [] else NONE
     | _ -> NONE`;;

let sexplist_thm = prove
 (`sexplist (p:simpleSexp_sexp->A option) (SX_CONS h t) =
     OPTION_BIND (p h)
       (\ph. OPTION_BIND (sexplist p t) (\pt. SOME (CONS ph pt))) /\
   (sexplist p (SX_SYM s) = if s = "nil" then SOME [] else NONE) /\
   sexplist p (SX_NUM n) = NONE /\
   sexplist p (SX_STR str) = NONE`,
  REPEAT CONJ_TAC THEN GEN_REWRITE_TAC LAND_CONV [sexplist_def] THEN
  CAKE_REWRITE_TAC[]);;
let _ = cake_add_simps [sexplist_thm];;

let sexppair_def = cake_def
  `sexppair (p1:simpleSexp_sexp->A option) (p2:simpleSexp_sexp->B option) s =
     match s with
       SX_CONS s1 s2 -> OPTION_MAP2 (,) (p1 s1) (p2 s2)
     | _ -> NONE`;;

let sexppair_CONG = prove
 (`!s1 s2 (p1:simpleSexp_sexp->A option) p1' (p2:simpleSexp_sexp->B option) p2'.
     s1 = s2 /\
     (!s. (?s'. s2 = SX_CONS s s') ==> p1 s = p1' s) /\
     (!s. (?s'. s2 = SX_CONS s' s) ==> p2 s = p2' s)
     ==> sexppair p1 p2 s1 = sexppair p1' p2' s2`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC MP_TAC) THEN
  CASES_ON `s2:simpleSexp_sexp` THEN REWRITE_TAC[sexppair_def] THEN
  CAKE_REWRITE_TAC[] THEN SMT_TAC[]);;

let strip_sxcons_FAIL_sexplist_FAIL = prove
 (`!s. strip_sxcons s = NONE ==> sexplist (p:simpleSexp_sexp->A option) s = NONE`,
  MATCH_MP_TAC simpleSexp_sexp_INDUCT THEN SIMP[] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `(p:simpleSexp_sexp->A option) a0` option_CASES) THEN
  STRIP_TAC THEN SIMP[] THEN COND_CASES_TAC THEN SIMP[]);;

let monad_bind_FAIL = prove
 (`OPTION_BIND (m1:A option) (\x. NONE:B option) = NONE`,
  CASES_ON `m1:A option` THEN SIMP[]);;

let monad_unitbind_CONG = prove
 (`!m11 (m21:A option) m12 m22.
     m11 = m12 /\ (m12 = SOME one ==> m21 = m22)
     ==> OPTION_IGNORE_BIND m11 m21 = OPTION_IGNORE_BIND m12 m22`,
  REPEAT GEN_TAC THEN CASES_ON `m12:1 option` THEN SIMP[] THEN
  ONCE_REWRITE_TAC[one] THEN SIMP[]);;

let strip_sxcons_thm = prove
 (`strip_sxcons (SX_CONS h t) = OPTION_MAP (CONS h) (strip_sxcons t) /\
   strip_sxcons (SX_NUM n) = NONE /\
   strip_sxcons (SX_STR str) = NONE /\
   strip_sxcons (SX_SYM s) = (if s = "nil" then SOME [] else NONE)`,
  REWRITE_TAC[simpleSexp_strip_sxcons_thm]);;
let _ = cake_add_simps [strip_sxcons_thm];;

let sexplist_CONG = prove
 (`!s1 s2 (p1:simpleSexp_sexp->A option) p2.
     s1 = s2 /\ (!e. sxMEM e s2 ==> p1 e = p2 e)
     ==> sexplist p1 s1 = sexplist p2 s2`,
  REWRITE_TAC[sxMEM_def; LEFT_IMP_EXISTS_THM] THEN
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC MP_TAC) THEN
  SPEC_TAC(`s2:simpleSexp_sexp`,`s2:simpleSexp_sexp`) THEN
  MATCH_MP_TAC simpleSexp_sexp_INDUCT THEN SIMP[] THEN
  MAP_EVERY X_GEN_TAC [`a0:simpleSexp_sexp`; `a1:simpleSexp_sexp`] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `strip_sxcons a1` option_CASES) THEN STRIP_TAC THENL
   [SUBGOAL_THEN `(p1:simpleSexp_sexp->A option) a0 = p2 a0`
      (fun th -> REWRITE_TAC[th]) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    EXISTS_TAC `CONS (a0:simpleSexp_sexp) x` THEN
    REWRITE_TAC[MEM] THEN ASM_SMT_TAC[];
    ASM_SIMP_TAC[strip_sxcons_FAIL_sexplist_FAIL; OPTION_BIND_DEF;
                 monad_bind_FAIL]]);;

(* HOL4 [defncong] sexplist_CONG, sexppair_CONG and monad_unitbind_CONG:   *)
(* the admissibility rules of the kit's recursion package (a recursive     *)
(* call in the parser argument of sexplist gets the context sxMEM y l, in  *)
(* an argument of sexppair the context l = SX_CONS y s' or SX_CONS s' y;   *)
(* OPTION_IGNORE_BIND has its rule in hol4/vocab.ml)                       *)

let FSEXPAUX_ADMISSIBLE_sexplist = prove
 (`!(<<) (p:(A->B)->P->bool) (s:P->A)
         (h:(A->B)->P->simpleSexp_sexp->C option) l.
        admissible(<<) p s l /\
        admissible (<<) (\f (y,x). p f x /\ sxMEM y (l f x))
                        (\(y,x). s x) (\f (y,x). h f x y)
        ==> admissible (<<) p s (\f x. sexplist (h f x) (l f x))`,
  REWRITE_TAC[admissible; FORALL_PAIR_THM] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(l:(A->B)->P->simpleSexp_sexp) g a = l f a` SUBST1_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC sexplist_CONG THEN REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[]);;

cake_register_admissible "sexplist" FSEXPAUX_ADMISSIBLE_sexplist;;

let FSEXPAUX_ADMISSIBLE_sexppair = prove
 (`!(<<) (p:(A->B)->P->bool) (s:P->A)
         (h1:(A->B)->P->simpleSexp_sexp->C option)
         (h2:(A->B)->P->simpleSexp_sexp->D option) l.
        admissible(<<) p s l /\
        admissible (<<) (\f (y,x). p f x /\ ?s'. l f x = SX_CONS y s')
                        (\(y,x). s x) (\f (y,x). h1 f x y) /\
        admissible (<<) (\f (y,x). p f x /\ ?s'. l f x = SX_CONS s' y)
                        (\(y,x). s x) (\f (y,x). h2 f x y)
        ==> admissible (<<) p s (\f x. sexppair (h1 f x) (h2 f x) (l f x))`,
  REWRITE_TAC[admissible; FORALL_PAIR_THM] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(l:(A->B)->P->simpleSexp_sexp) g a = l f a` SUBST1_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC sexppair_CONG THEN REWRITE_TAC[] THEN
  CONJ_TAC THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SMT_TAC[]);;

cake_register_admissible "sexppair" FSEXPAUX_ADMISSIBLE_sexppair;;

(* termination of the s-expression parsers: the arguments EL k args of a   *)
(* dstrip_sexp s = SOME (nm,args) (with LENGTH args known from the guard)  *)
(* are parts of s, an sxMEM y t makes y smaller than t                     *)

let FSEXPAUX_TC_TAC : tactic =
  REWRITE_TAC(WF_REL_THMS @ [o_THM; FST; SND; sum_CASE]) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  GVS[EXISTS_ONE_THM; OPTION_GUARD_EQ_THM; dstrip_sexp_SOME;
      LENGTH_EQ_NUM_compute] THEN
  REPEAT (FIRST_X_ASSUM (MP_TAC o MATCH_MP sxMEM_sizelt)) THEN
  SIMP[simpleSexp_sexp_size_def] THEN ARITH_TAC;;


let sexpid_def = cake_def_wf
  `MEASURE ((simpleSexp_sexp_size o SND):
              (simpleSexp_sexp->A option)#simpleSexp_sexp->num)`
  FSEXPAUX_TC_TAC
  `sexpid (p:simpleSexp_sexp->A option) s =
     OPTION_BIND (dstrip_sexp s)
       (\na. match na with
               (nm,args) ->
                 OPTION_CHOICE
                   (OPTION_IGNORE_BIND
                      (OPTION_GUARD (nm = "Short" /\ LENGTH args = 1))
                      (OPTION_MAP Short (p (EL 0 args))))
                   (OPTION_IGNORE_BIND
                      (OPTION_GUARD (nm = "Long" /\ LENGTH args = 2))
                      (OPTION_MAP2 Long (odestSEXSTR (EL 0 args))
                                        (sexpid p (EL 1 args)))))`;;

let sexpid_ind = cake_ind "sexpid";;

let sexptype_def = cake_def_wf
  `MEASURE simpleSexp_sexp_size`
  FSEXPAUX_TC_TAC
  `sexptype s =
     OPTION_BIND (dstrip_sexp s)
       (\na. match na with
               (s,args) ->
                 OPTION_CHOICE
                   (OPTION_CHOICE
                      (OPTION_CHOICE
                         (OPTION_IGNORE_BIND
                            (OPTION_GUARD (s = "Atvar" /\ LENGTH args = 1))
                            (OPTION_MAP Atvar (odestSEXSTR (EL 0 args))))
                         (OPTION_IGNORE_BIND
                            (OPTION_GUARD (s = "Atfun" /\ LENGTH args = 2))
                            (OPTION_MAP2 Atfun (sexptype (EL 0 args))
                                               (sexptype (EL 1 args)))))
                      (OPTION_IGNORE_BIND
                         (OPTION_GUARD (s = "Attup" /\ LENGTH args = 1))
                         (OPTION_MAP Attup (sexplist sexptype (EL 0 args)))))
                   (OPTION_IGNORE_BIND
                      (OPTION_GUARD (s = "Atapp" /\ LENGTH args = 2))
                      (OPTION_MAP2 Atapp (sexplist sexptype (EL 0 args))
                                         (sexpid odestSEXSTR (EL 1 args)))))`;;

let sexptype_ind = cake_ind "sexptype";;

let sexplit_def = cake_def
  `sexplit s =
     OPTION_CHOICE
       (OPTION_CHOICE (OPTION_MAP (IntLit o (&)) (odestSXNUM s))
                      (OPTION_MAP StrLit (odestSEXSTR s)))
       (OPTION_BIND (dstrip_sexp s)
          (\na. match na with
             (nm,args) ->
               OPTION_IGNORE_BIND (OPTION_GUARD (LENGTH args = 1))
                 (OPTION_CHOICE
                    (OPTION_CHOICE
                       (OPTION_CHOICE
                          (OPTION_CHOICE
                             (OPTION_IGNORE_BIND (OPTION_GUARD (nm = "-"))
                                (OPTION_BIND (odestSXNUM (HD args))
                                   (\n. if n = 0 then NONE
                                        else SOME (IntLit (-- &n)))))
                             (OPTION_IGNORE_BIND (OPTION_GUARD (nm = "char"))
                                (OPTION_BIND (odestSEXSTR (HD args))
                                   (\cs. OPTION_IGNORE_BIND
                                           (OPTION_GUARD (strlen cs = 1))
                                           (SOME (Char (strsub cs 0)))))))
                          (OPTION_IGNORE_BIND (OPTION_GUARD (nm = "word8"))
                             (OPTION_BIND (odestSXNUM (HD args))
                                (\n. OPTION_IGNORE_BIND (OPTION_GUARD (n < 256))
                                       (SOME (Word8 (word n)))))))
                       (OPTION_IGNORE_BIND (OPTION_GUARD (nm = "word64"))
                          (OPTION_BIND (odestSXNUM (HD args))
                             (\n. OPTION_IGNORE_BIND
                                    (OPTION_GUARD (n < 2 EXP 64))
                                    (SOME (Word64 (word n)))))))
                    (OPTION_IGNORE_BIND (OPTION_GUARD (nm = "float64"))
                       (OPTION_BIND (odestSXNUM (HD args))
                          (\n. OPTION_IGNORE_BIND (OPTION_GUARD (n < 2 EXP 64))
                                 (SOME (Float64 (word n)))))))))`;;

(* don't require Pvar constructors; bare strings can be pattern variables.
   Unclear if this sort of special-casing is ever likely to be helpful *)

let sexppat_def = cake_def_wf
  `MEASURE simpleSexp_sexp_size`
  FSEXPAUX_TC_TAC
  `sexppat s =
     OPTION_CHOICE
       (OPTION_MAP Pvar (odestSEXSTR s))
       (OPTION_BIND (dstrip_sexp s)
          (\na. match na with
             (nm,args) ->
               OPTION_CHOICE
                 (OPTION_CHOICE
                    (OPTION_CHOICE
                       (OPTION_CHOICE
                          (OPTION_CHOICE
                             (OPTION_IGNORE_BIND
                                (OPTION_GUARD (nm = "Pany" /\ LENGTH args = 0))
                                (SOME Pany))
                             (OPTION_IGNORE_BIND
                                (OPTION_GUARD (nm = "Plit" /\ LENGTH args = 1))
                                (OPTION_MAP Plit (sexplit (EL 0 args)))))
                          (OPTION_IGNORE_BIND
                             (OPTION_GUARD (nm = "Pcon" /\ LENGTH args = 2))
                             (OPTION_MAP2 Pcon
                                (sexpopt (sexpid odestSEXSTR) (EL 0 args))
                                (sexplist sexppat (EL 1 args)))))
                       (OPTION_IGNORE_BIND
                          (OPTION_GUARD (nm = "Pas" /\ LENGTH args = 2))
                          (OPTION_MAP2 Pas (sexppat (EL 0 args))
                                           (odestSEXSTR (EL 1 args)))))
                    (OPTION_IGNORE_BIND
                       (OPTION_GUARD (nm = "Pref" /\ LENGTH args = 1))
                       (OPTION_MAP Pref (sexppat (EL 0 args)))))
                 (OPTION_IGNORE_BIND
                    (OPTION_GUARD (nm = "Ptannot" /\ LENGTH args = 2))
                    (OPTION_MAP2 Ptannot (sexppat (EL 0 args))
                                         (sexptype (EL 1 args))))))`;;

let sexppat_ind = cake_ind "sexppat";;

let decode_thunk_mode_def = cake_def
  `decode_thunk_mode s =
     if s = "Evaluated" then SOME Evaluated
     else if s = "NotEvaluated" then SOME NotEvaluated
     else NONE`;;

let encode_thunk_mode_def = cake_def
  `(encode_thunk_mode Evaluated = "Evaluated") /\
   (encode_thunk_mode NotEvaluated = "NotEvaluated")`;;

(* HOL4: decode_test, decode_test_def *)

let fromSexp_decode_test_def = cake_def
  `(fromSexp_decode_test (SX_SYM s) =
      if s = "Equal" then SOME Equal else
      if s = "Less" then SOME (Compare Lt) else
      if s = "LessEq" then SOME (Compare Leq) else
      if s = "Greater" then SOME (Compare Gt) else
      if s = "GreaterEq" then SOME (Compare Geq) else
      if s = "AltLess" then SOME (AltCompare Lt) else
      if s = "AltLessEq" then SOME (AltCompare Leq) else
      if s = "AltGreater" then SOME (AltCompare Gt) else
      if s = "AltGreaterEq" then SOME (AltCompare Geq) else NONE) /\
   (fromSexp_decode_test _ = NONE)`;;

let decode_prim_type_def = cake_def
  `(decode_prim_type (SX_SYM s) =
      if s = "BoolT" then SOME BoolT else
      if s = "IntT" then SOME IntT else
      if s = "CharT" then SOME CharT else
      if s = "StrT" then SOME StrT else
      if s = "Word8T" then SOME (WordT W8) else
      if s = "Word64T" then SOME (WordT W64) else
      if s = "Float64T" then SOME Float64T else NONE) /\
   (decode_prim_type _ = NONE)`;;

let sexparith_def = cake_def
  `(sexparith (SX_SYM s) =
      if s = "Add" then SOME Add else
      if s = "Sub" then SOME Sub else
      if s = "Mul" then SOME Mul else
      if s = "Div" then SOME Div else
      if s = "Mod" then SOME Mod else
      if s = "Neg" then SOME Neg else
      if s = "Abs" then SOME Abs else
      if s = "And" then SOME And else
      if s = "Xor" then SOME Xor else
      if s = "Or" then SOME Or else
      if s = "Not" then SOME Not else
      if s = "Sqrt" then SOME Sqrt else
      if s = "FMA" then SOME FMA else NONE) /\
   (sexparith _ = NONE)`;;

let sexplog_def = cake_def
  `(sexplog (SX_SYM s) =
      if s = "Andalso" then SOME Andalso else
      if s = "Orelse" then SOME Orelse else NONE) /\
   (sexplog _ = NONE)`;;

let sexpop_def = cake_def
  `(sexpop (SX_SYM s) =
      if s = "Equality" then SOME Equality else
      if s = "Opapp" then SOME Opapp else
      if s = "Opassign" then SOME Opassign else
      if s = "Opref" then SOME Opref else
      if s = "Opderef" then SOME Opderef else
      if s = "Aw8alloc" then SOME Aw8alloc else
      if s = "Aw8sub" then SOME Aw8sub else
      if s = "Aw8length" then SOME Aw8length else
      if s = "Aw8update" then SOME Aw8update else
      if s = "Aw8subunsafe" then SOME Aw8sub_unsafe else
      if s = "Aw8updateunsafe" then SOME Aw8update_unsafe else
      if s = "CopyStrStr" then SOME CopyStrStr else
      if s = "CopyStrAw8" then SOME CopyStrAw8 else
      if s = "CopyAw8Str" then SOME CopyAw8Str else
      if s = "CopyAw8Aw8" then SOME CopyAw8Aw8 else
      if s = "XorAw8Strunsafe" then SOME XorAw8Str_unsafe else
      if s = "Implode" then SOME Implode else
      if s = "Explode" then SOME Explode else
      if s = "Strsub" then SOME Strsub else
      if s = "Strlen" then SOME Strlen else
      if s = "Strcat" then SOME Strcat else
      if s = "VfromList" then SOME VfromList else
      if s = "Vsub" then SOME Vsub else
      if s = "Vsubunsafe" then SOME Vsub_unsafe else
      if s = "Vlength" then SOME Vlength else
      if s = "ListAppend" then SOME ListAppend else
      if s = "Aalloc" then SOME Aalloc else
      if s = "AallocEmpty" then SOME AallocEmpty else
      if s = "AallocFixed" then SOME AallocFixed else
      if s = "Asub" then SOME Asub else
      if s = "Alength" then SOME Alength else
      if s = "Aupdate" then SOME Aupdate else
      if s = "Asubunsafe" then SOME Asub_unsafe else
      if s = "Aupdateunsafe" then SOME Aupdate_unsafe else
      if s = "ForceThunk" then SOME (ThunkOp ForceThunk) else
      if s = "ConfigGC" then SOME ConfigGC else
      if s = "Eval" then SOME Eval else
      if s = "Envid" then SOME Env_id else NONE) /\
   (sexpop (SX_CONS (SX_SYM s) (SX_STR s')) =
      if s = "FFI" then OPTION_MAP (FFI o implode) (decode_control s')
      else NONE) /\
   (sexpop (SX_CONS (SX_SYM s) (SX_SYM t)) =
      match decode_thunk_mode t with
        NONE -> NONE
      | SOME m ->
          if s = "AllocThunk" then SOME (ThunkOp (AllocThunk m)) else
          if s = "UpdateThunk" then SOME (ThunkOp (UpdateThunk m)) else NONE) /\
   (sexpop (SX_CONS (SX_SYM s) (SX_NUM n)) =
      if s = "Shift8Lsl" then SOME (Shift W8 Lsl n) else
      if s = "Shift8Lsr" then SOME (Shift W8 Lsr n) else
      if s = "Shift8Asr" then SOME (Shift W8 Asr n) else
      if s = "Shift8Ror" then SOME (Shift W8 Ror n) else
      if s = "Shift64Lsl" then SOME (Shift W64 Lsl n) else
      if s = "Shift64Lsr" then SOME (Shift W64 Lsr n) else
      if s = "Shift64Asr" then SOME (Shift W64 Asr n) else
      if s = "Shift64Ror" then SOME (Shift W64 Ror n) else NONE) /\
   (sexpop (SX_CONS (SX_SYM s) (SX_CONS x y)) =
      if s = "Arith" then
        (match (sexparith x, decode_prim_type y) with
           (SOME a, SOME prim_type) -> SOME (Arith a prim_type)
         | _ -> NONE)
      else if s = "FromTo" then
        (match (decode_prim_type x, decode_prim_type y) with
           (SOME ty1, SOME ty2) -> SOME (FromTo ty1 ty2)
         | _ -> NONE)
      else if s = "Test" then
        (match (fromSexp_decode_test x, decode_prim_type y) with
           (SOME test, SOME prim_type) -> SOME (Test test prim_type)
         | _ -> NONE)
      else NONE) /\
   (sexpop _ = NONE)`;;

let sexplocpt_def = cake_def_clauses
  [`sexplocpt (SX_SYM s) =
      if s = "unk" then SOME UNKNOWNpt
      else if s = "eof" then SOME EOFpt
      else NONE`;
   `sexplocpt s =
      OPTION_BIND (strip_sxcons s)
        (\ls. OPTION_IGNORE_BIND (OPTION_GUARD (LENGTH ls = 2))
                (OPTION_MAP2 POSN (odestSXNUM (EL 0 ls))
                                  (odestSXNUM (EL 1 ls))))`];;

let sexplocn_def = cake_def
  `sexplocn s =
     OPTION_BIND (strip_sxcons s)
       (\ls. OPTION_IGNORE_BIND (OPTION_GUARD (LENGTH ls = 2))
               (OPTION_MAP2 Locs (sexplocpt (EL 0 ls))
                                 (sexplocpt (EL 1 ls))))`;;

let sexpexp_def = cake_def_wf
  `MEASURE simpleSexp_sexp_size`
  FSEXPAUX_TC_TAC
  `sexpexp s =
     OPTION_BIND (dstrip_sexp s)
       (\na. match na with
          (nm,args) ->
             OPTION_CHOICE (OPTION_CHOICE (OPTION_CHOICE (OPTION_CHOICE (OPTION_CHOICE
             (OPTION_CHOICE (OPTION_CHOICE (OPTION_CHOICE (OPTION_CHOICE (OPTION_CHOICE
             (OPTION_CHOICE (OPTION_CHOICE (OPTION_CHOICE
               (OPTION_IGNORE_BIND (OPTION_GUARD (nm = "Raise" /\ LENGTH args = 1))
                  (OPTION_MAP Raise (sexpexp (EL 0 args))))
               (OPTION_IGNORE_BIND (OPTION_GUARD (nm = "Handle" /\ LENGTH args = 2))
                  (OPTION_MAP2 Handle (sexpexp (EL 0 args))
                      (sexplist (sexppair sexppat sexpexp) (EL 1 args)))))
               (OPTION_IGNORE_BIND (OPTION_GUARD (nm = "Lit" /\ LENGTH args = 1))
                  (OPTION_MAP Lit (sexplit (EL 0 args)))))
               (OPTION_IGNORE_BIND (OPTION_GUARD (nm = "Con" /\ LENGTH args = 2))
                  (OPTION_MAP2 Con (sexpopt (sexpid odestSEXSTR) (EL 0 args))
                      (sexplist sexpexp (EL 1 args)))))
               (OPTION_IGNORE_BIND (OPTION_GUARD (nm = "Var" /\ LENGTH args = 1))
                  (OPTION_MAP Var (sexpid odestSEXSTR (EL 0 args)))))
               (OPTION_IGNORE_BIND (OPTION_GUARD (nm = "Fun" /\ LENGTH args = 2))
                  (OPTION_MAP2 Fun (odestSEXSTR (EL 0 args)) (sexpexp (EL 1 args)))))
               (OPTION_IGNORE_BIND (OPTION_GUARD (nm = "App" /\ LENGTH args = 2))
                  (OPTION_MAP2 App (sexpop (EL 0 args)) (sexplist sexpexp (EL 1 args)))))
               (OPTION_IGNORE_BIND (OPTION_GUARD (nm = "Log" /\ LENGTH args = 3))
                  (OPTION_APPLY (OPTION_APPLY (OPTION_MAP Log (sexplog (EL 0 args)))
                      (sexpexp (EL 1 args))) (sexpexp (EL 2 args)))))
               (OPTION_IGNORE_BIND (OPTION_GUARD (nm = "If" /\ LENGTH args = 3))
                  (OPTION_APPLY (OPTION_APPLY (OPTION_MAP If (sexpexp (EL 0 args)))
                      (sexpexp (EL 1 args))) (sexpexp (EL 2 args)))))
               (OPTION_IGNORE_BIND (OPTION_GUARD (nm = "Mat" /\ LENGTH args = 2))
                  (OPTION_MAP2 Mat (sexpexp (EL 0 args))
                      (sexplist (sexppair sexppat sexpexp) (EL 1 args)))))
               (OPTION_IGNORE_BIND (OPTION_GUARD (nm = "Let" /\ LENGTH args = 3))
                  (OPTION_APPLY (OPTION_APPLY (OPTION_MAP Let (sexpopt odestSEXSTR (EL 0 args)))
                      (sexpexp (EL 1 args))) (sexpexp (EL 2 args)))))
               (OPTION_IGNORE_BIND (OPTION_GUARD (nm = "Letrec" /\ LENGTH args = 2))
                  (OPTION_MAP2 Letrec
                      (sexplist (sexppair odestSEXSTR (sexppair odestSEXSTR sexpexp)) (EL 0 args))
                      (sexpexp (EL 1 args)))))
               (OPTION_IGNORE_BIND (OPTION_GUARD (nm = "Tannot" /\ LENGTH args = 2))
                  (OPTION_MAP2 Tannot (sexpexp (EL 0 args)) (sexptype (EL 1 args)))))
               (OPTION_IGNORE_BIND (OPTION_GUARD (nm = "Lannot" /\ LENGTH args = 2))
                  (OPTION_MAP2 Lannot (sexpexp (EL 0 args)) (sexplocn (EL 1 args))))
          )`;;

let sexpexp_ind = cake_ind "sexpexp";;

let sexptype_def_def = cake_def
  `sexptype_def =
     sexplist
       (sexppair (sexplist odestSEXSTR)
          (sexppair odestSEXSTR
             (sexplist (sexppair odestSEXSTR (sexplist sexptype)))))`;;

let sexpdec_def = cake_def_wf
  `MEASURE simpleSexp_sexp_size`
  FSEXPAUX_TC_TAC
  `sexpdec s =
     OPTION_BIND (dstrip_sexp s)
       (\na. match na with
          (nm,args) ->
             OPTION_CHOICE (OPTION_CHOICE (OPTION_CHOICE (OPTION_CHOICE (OPTION_CHOICE
             (OPTION_CHOICE (OPTION_CHOICE
               (OPTION_IGNORE_BIND (OPTION_GUARD (nm = "Dlet" /\ LENGTH args = 3))
                  (OPTION_APPLY (OPTION_APPLY (OPTION_MAP Dlet (sexplocn (HD args)))
                      (sexppat (EL 1 args))) (sexpexp (EL 2 args))))
               (OPTION_IGNORE_BIND (OPTION_GUARD (nm = "Dletrec" /\ LENGTH args = 2))
                  (OPTION_MAP2 Dletrec (sexplocn (HD args))
                      (sexplist (sexppair odestSEXSTR (sexppair odestSEXSTR sexpexp))
                         (EL 1 args)))))
               (OPTION_IGNORE_BIND (OPTION_GUARD (nm = "Dtype" /\ LENGTH args = 2))
                  (OPTION_MAP2 Dtype (sexplocn (HD args)) (sexptype_def (EL 1 args)))))
               (OPTION_IGNORE_BIND (OPTION_GUARD (nm = "Dtabbrev" /\ LENGTH args = 4))
                  (OPTION_APPLY (OPTION_APPLY (OPTION_APPLY
                      (OPTION_MAP Dtabbrev (sexplocn (EL 0 args)))
                      (sexplist odestSEXSTR (EL 1 args))) (odestSEXSTR (EL 2 args)))
                      (sexptype (EL 3 args)))))
               (OPTION_IGNORE_BIND (OPTION_GUARD (nm = "Denv" /\ LENGTH args = 1))
                  (OPTION_MAP Denv (odestSEXSTR (EL 0 args)))))
               (OPTION_IGNORE_BIND (OPTION_GUARD (nm = "Dexn" /\ LENGTH args = 3))
                  (OPTION_APPLY (OPTION_APPLY (OPTION_MAP Dexn (sexplocn (EL 0 args)))
                      (odestSEXSTR (EL 1 args))) (sexplist sexptype (EL 2 args)))))
               (OPTION_IGNORE_BIND (OPTION_GUARD (nm = "Dmod" /\ LENGTH args = 2))
                  (OPTION_MAP2 Dmod (odestSEXSTR (EL 0 args)) (sexplist sexpdec (EL 1 args)))))
               (OPTION_IGNORE_BIND (OPTION_GUARD (nm = "Dlocal" /\ LENGTH args = 2))
                  (OPTION_MAP2 Dlocal (sexplist sexpdec (EL 0 args))
                      (sexplist sexpdec (EL 1 args))))
          )`;;

let sexpdec_ind = cake_ind "sexpdec";;
