(* ========================================================================= *)
(* fromSexp: port of HOL4 compiler/parsing/fromSexpScript.sml (CakeML        *)
(* v3479), part 3 of 3: the toSexp half; the fromSexp half is fromSexp_p1.ml *)
(* and fromSexp_alt.ml (the translator-friendly versions).                   *)
(* ========================================================================= *)

needs "compiler/parsing/fromSexp_p1.ml";;

type_invention_error := true;;

(* now the reverse: toSexp *)

(* HOL4: listsexp = FOLDR SX_CONS nil (eta-expanded: FOLDR f e l is      *)
(* ITLIST f l e)                                                          *)

let listsexp_def = cake_def
  `listsexp l = ITLIST SX_CONS l (SX_SYM "nil")`;;

let listsexp_thm = prove
 (`listsexp [] = SX_SYM "nil" /\
   listsexp (CONS h t) = SX_CONS h (listsexp t)`,
  REWRITE_TAC[listsexp_def; ITLIST]);;
let _ = cake_add_simps [listsexp_thm];;

let listsexp_11 = prove
 (`!l1 l2. listsexp l1 = listsexp l2 <=> l1 = l2`,
  REWRITE_TAC[listsexp_def; FOLDR_SX_CONS_INJ]);;
let _ = cake_add_simps [listsexp_11];;

let optsexp_def = cake_def
  `(optsexp NONE = SX_SYM "NONE") /\
   (optsexp (SOME x) = listsexp [SX_SYM "SOME"; x])`;;

let optsexp_11 = prove
 (`optsexp o1 = optsexp o2 <=> o1 = o2`,
  CASES_ON `o1:simpleSexp_sexp option` THEN
  CASES_ON `o2:simpleSexp_sexp option` THEN SIMP[optsexp_def]);;
let _ = cake_add_simps [optsexp_11];;

let idsexp_def = cake_def_clauses
  [`idsexp (Short n:(mlstring,mlstring)id) = listsexp [SX_SYM "Short"; SEXSTR (explode n)]`;
   `idsexp (Long ns (n:(mlstring,mlstring)id)) =
      listsexp [SX_SYM "Long"; SEXSTR (explode ns); idsexp n]`];;

let idsexp_11 = prove
 (`!i1 i2. idsexp i1 = idsexp i2 <=> i1 = i2`,
  MATCH_MP_TAC id_INDUCT THEN REPEAT STRIP_TAC THEN
  CASES_ON `i2:(mlstring,mlstring)id` THEN SIMP[idsexp_def]);;
let _ = cake_add_simps [idsexp_11];;

let typesexp_def = cake_def
  `(typesexp (Atvar s) = listsexp [SX_SYM "Atvar"; SEXSTR (explode s)]) /\
   (typesexp (Atfun t1 t2) = listsexp [SX_SYM "Atfun"; typesexp t1; typesexp t2]) /\
   (typesexp (Attup ts) =
      listsexp [SX_SYM "Attup"; listsexp (MAP typesexp ts)]) /\
   (typesexp (Atapp ts tc) =
      listsexp [SX_SYM "Atapp"; listsexp (MAP typesexp ts); idsexp tc])`;;

let typesexp_ind = cake_ind "typesexp";;

(* a MAP of a function injective on the list *)

let FSEXPAUX_MAP_11 = prove
 (`!(f:A->B) xs ys. (!x y. MEM x xs ==> (f x = f y <=> x = y))
                    ==> (MAP f xs = MAP f ys <=> xs = ys)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[MAP; MEM; NOT_CONS_NIL; CONS_11] THEN ASM_SMT_TAC[]);;

let typesexp_11 = prove
 (`!t1 t2. typesexp t1 = typesexp t2 <=> t1 = t2`,
  MATCH_MP_TAC typesexp_ind THEN REPEAT STRIP_TAC THEN
  W(fun (asl,w) -> CASES_ON (rand(rhs(lhand w)))) THEN
  SIMP[typesexp_def; FSEXPAUX_MAP_11]);;
let _ = cake_add_simps [typesexp_11];;

(* HOL4 Num is num_of_int, w2n is val *)

let litsexp_def = cake_def_clauses
  [`litsexp (IntLit i) =
      if i < &0 then listsexp [SX_SYM "-"; SX_NUM (num_of_int (--i))]
      else SX_NUM (num_of_int i)`;
   `litsexp (Char c) = listsexp [SX_SYM "char"; SEXSTR [c]]`;
   `litsexp (StrLit s) = SEXSTR (explode s)`;
   `litsexp (Word8 w) = listsexp [SX_SYM "word8"; SX_NUM (val w)]`;
   `litsexp (Word64 w) = listsexp [SX_SYM "word64"; SX_NUM (val w)]`;
   `litsexp (Float64 w) = listsexp [SX_SYM "float64"; SX_NUM (val w)]`];;

let FSEXPAUX_num_of_int_11 = prove
 (`!a b. &0 <= a /\ &0 <= b ==> (num_of_int a = num_of_int b <=> a = b)`,
  SMT_TAC[INT_OF_NUM_OF_INT]);;

let litsexp_11 = prove
 (`!l1 l2. litsexp l1 = litsexp l2 <=> l1 = l2`,
  GEN_TAC THEN CASES_ON `l1:lit` THEN GEN_TAC THEN CASES_ON `l2:lit` THEN
  SIMP[litsexp_def] THEN REPEAT COND_CASES_TAC THEN SIMP[VAL_EQ] THEN
  TRY ASM_INT_ARITH_TAC THENL
   [MP_TAC(SPECL [`--a:int`; `--a':int`] FSEXPAUX_num_of_int_11);
    MP_TAC(SPECL [`a:int`; `a':int`] FSEXPAUX_num_of_int_11)] THEN
  ANTS_TAC THEN TRY ASM_INT_ARITH_TAC THEN DISCH_THEN SUBST1_TAC THEN
  INT_ARITH_TAC);;
let _ = cake_add_simps [litsexp_11];;

let patsexp_def = cake_def
  `(patsexp Pany = listsexp [SX_SYM "Pany"]) /\
   (patsexp (Pvar s) = SEXSTR (explode s)) /\
   (patsexp (Plit l) = listsexp [SX_SYM "Plit"; litsexp l]) /\
   (patsexp (Pcon cn ps) =
      listsexp [SX_SYM "Pcon"; optsexp (OPTION_MAP idsexp cn);
                listsexp (MAP patsexp ps)]) /\
   (patsexp (Pas p i) = listsexp [SX_SYM "Pas"; patsexp p; SEXSTR (explode i)]) /\
   (patsexp (Pref p) = listsexp [SX_SYM "Pref"; patsexp p]) /\
   (patsexp (Ptannot p t) = listsexp [SX_SYM "Ptannot"; patsexp p; typesexp t])`;;

let patsexp_ind = cake_ind "patsexp";;

let patsexp_11 = prove
 (`!p1 p2. patsexp p1 = patsexp p2 <=> p1 = p2`,
  MATCH_MP_TAC patsexp_ind THEN REPEAT STRIP_TAC THEN
  W(fun (asl,w) -> CASES_ON (rand(rhs(lhand w)))) THEN
  SIMP[patsexp_def; FSEXPAUX_MAP_11] THEN
  MAP_EVERY CASES_ON
    [`cn:((mlstring,mlstring)id)option`; `a0:((mlstring,mlstring)id)option`] THEN
  SIMP[]);;
let _ = cake_add_simps [patsexp_11];;

let testsexp_def = cake_def
  `(testsexp Equal = SX_SYM "Equal") /\
   (testsexp (Compare Lt) = SX_SYM "Less") /\
   (testsexp (Compare Leq) = SX_SYM "LessEq") /\
   (testsexp (Compare Gt) = SX_SYM "Greater") /\
   (testsexp (Compare Geq) = SX_SYM "GreaterEq") /\
   (testsexp (AltCompare Lt) = SX_SYM "AltLess") /\
   (testsexp (AltCompare Leq) = SX_SYM "AltLessEq") /\
   (testsexp (AltCompare Gt) = SX_SYM "AltGreater") /\
   (testsexp (AltCompare Geq) = SX_SYM "AltGreaterEq")`;;

(* the inverse first (HOL4 proves this theorem by cases on both sides) *)

let testsexp_11 = prove
 (`!l1 l2. testsexp l1 = testsexp l2 <=> l1 = l2`,
  SUBGOAL_THEN `!x. fromSexp_decode_test (testsexp x) = SOME x` MP_TAC THENL
   [GEN_TAC THEN CASES_ON `x:test` THEN FSEXPAUX_SPLIT_TYPES_TAC [`:opb`] THEN
    REWRITE_TAC[testsexp_def; fromSexp_decode_test_def] THEN
    CONV_TAC(DEPTH_CONV STRING_EQ_CONV) THEN REWRITE_TAC[];
    SMT_TAC[option_INJ]]);;
let _ = cake_add_simps [testsexp_11];;

let sexptest_testsexp = prove
 (`!x. fromSexp_decode_test (testsexp x) = SOME x`,
  GEN_TAC THEN CASES_ON `x:test` THEN FSEXPAUX_SPLIT_TYPES_TAC [`:opb`] THEN
  REWRITE_TAC[testsexp_def; fromSexp_decode_test_def] THEN
  CONV_TAC(DEPTH_CONV STRING_EQ_CONV) THEN REWRITE_TAC[]);;
let _ = cake_add_simps [sexptest_testsexp];;

let arithsexp_def = cake_def
  `(arithsexp Add = SX_SYM "Add") /\
   (arithsexp Sub = SX_SYM "Sub") /\
   (arithsexp Mul = SX_SYM "Mul") /\
   (arithsexp Div = SX_SYM "Div") /\
   (arithsexp Mod = SX_SYM "Mod") /\
   (arithsexp And = SX_SYM "And") /\
   (arithsexp Xor = SX_SYM "Xor") /\
   (arithsexp Or = SX_SYM "Or") /\
   (arithsexp Not = SX_SYM "Not") /\
   (arithsexp Neg = SX_SYM "Neg") /\
   (arithsexp Abs = SX_SYM "Abs") /\
   (arithsexp Sqrt = SX_SYM "Sqrt") /\
   (arithsexp FMA = SX_SYM "FMA")`;;

let arithsexp_11 = prove
 (`!l1 l2. arithsexp l1 = arithsexp l2 <=> l1 = l2`,
  SUBGOAL_THEN `!x. sexparith (arithsexp x) = SOME x` MP_TAC THENL
   [GEN_TAC THEN CASES_ON `x:arith` THEN
    REWRITE_TAC[arithsexp_def; sexparith_def] THEN
    CONV_TAC(DEPTH_CONV STRING_EQ_CONV) THEN REWRITE_TAC[];
    SMT_TAC[option_INJ]]);;
let _ = cake_add_simps [arithsexp_11];;

let arithsexp_sexparith = prove
 (`!x. sexparith (arithsexp x) = SOME x`,
  GEN_TAC THEN CASES_ON `x:arith` THEN
  REWRITE_TAC[arithsexp_def; sexparith_def] THEN
  CONV_TAC(DEPTH_CONV STRING_EQ_CONV) THEN REWRITE_TAC[]);;
let _ = cake_add_simps [arithsexp_sexparith];;

let prim_typesexp_def = cake_def
  `(prim_typesexp BoolT = SX_SYM "BoolT") /\
   (prim_typesexp IntT = SX_SYM "IntT") /\
   (prim_typesexp CharT = SX_SYM "CharT") /\
   (prim_typesexp StrT = SX_SYM "StrT") /\
   (prim_typesexp (WordT W8) = SX_SYM "Word8T") /\
   (prim_typesexp (WordT W64) = SX_SYM "Word64T") /\
   (prim_typesexp Float64T = SX_SYM "Float64T")`;;

let sexplist_listsexp_matchable = prove
 (`!g gl. (!x. MEM x l ==> (f:simpleSexp_sexp->A option) (g x) = SOME x) /\
          gl = MAP g l
          ==> sexplist f (listsexp gl) = SOME l`,
  SPEC_TAC(`l:A list`,`l:A list`) THEN LIST_INDUCT_TAC THEN
  SIMP[MAP; MEM] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:A->simpleSexp_sexp`) THEN SIMP[]);;

let dstrip_sexp_SX_STR = prove
 (`dstrip_sexp (SX_STR s) = NONE`,
  REWRITE_TAC[dstrip_sexp_def]);;
let _ = cake_add_simps [dstrip_sexp_SX_STR];;

let dstrip_sexp_SEXSTR = prove
 (`dstrip_sexp (SEXSTR s) = NONE`,
  REWRITE_TAC[SEXSTR_def; dstrip_sexp_def]);;
let _ = cake_add_simps [dstrip_sexp_SEXSTR];;

let odestSXSTR_SOME = prove
 (`(odestSXSTR s = SOME y <=> s = SX_STR (explode y)) /\
   (SOME y = odestSXSTR s <=> s = SX_STR (explode y))`,
  CASES_ON `s:simpleSexp_sexp` THEN SIMP[] THEN SMT_TAC[explode_implode;
    implode_explode]);;
let _ = cake_add_simps [odestSXSTR_SOME];;

let odestSEXSTR_SOME = prove
 (`(odestSEXSTR s = SOME y <=> s = SEXSTR (explode y)) /\
   (SOME y = odestSEXSTR s <=> s = SEXSTR (explode y))`,
  MATCH_MP_TAC(TAUT `(a <=> c) /\ (b <=> a) ==> (a <=> c) /\ (b <=> c)`) THEN
  CONJ_TAC THENL [ALL_TAC; SMT_TAC[]] THEN
  CASES_ON `s:simpleSexp_sexp` THEN SIMP[SEXSTR_def] THEN
  SMT_TAC[decode_encode_control; encode_decode_control; explode_implode;
            implode_explode; option_INJ]);;
let _ = cake_add_simps [odestSEXSTR_SOME];;

let odestSXNUM_SOME = prove
 (`(odestSXNUM s = SOME n <=> s = SX_NUM n) /\
   (SOME n = odestSXNUM s <=> s = SX_NUM n)`,
  CASES_ON `s:simpleSexp_sexp` THEN SIMP[] THEN SMT_TAC[]);;
let _ = cake_add_simps [odestSXNUM_SOME];;

let odestSXSTR_SX_STR = prove
 (`odestSXSTR (SX_STR s) = SOME (implode s)`,
  SIMP[]);;
let _ = cake_add_simps [odestSXSTR_SX_STR];;

let odestSEXSTR_SEXSTR = prove
 (`odestSEXSTR (SEXSTR s) = SOME (implode s)`,
  SIMP[SEXSTR_def]);;
let _ = cake_add_simps [odestSEXSTR_SEXSTR];;

let odestSXNUM_SX_NUM = prove
 (`odestSXNUM (SX_NUM n) = SOME n`,
  SIMP[]);;
let _ = cake_add_simps [odestSXNUM_SX_NUM];;

let odestSXSYM_SX_SYM = prove
 (`odestSXSYM (SX_SYM s) = SOME (implode s)`,
  SIMP[]);;
let _ = cake_add_simps [odestSXSYM_SX_SYM];;

let odestSXSTR_listsexp = prove
 (`odestSXSTR (listsexp l) = NONE`,
  CASES_ON `l:simpleSexp_sexp list` THEN SIMP[]);;
let _ = cake_add_simps [odestSXSTR_listsexp];;

let odestSEXSTR_listsexp = prove
 (`odestSEXSTR (listsexp l) = NONE`,
  CASES_ON `l:simpleSexp_sexp list` THEN SIMP[]);;
let _ = cake_add_simps [odestSEXSTR_listsexp];;

let odestSXNUM_listsexp = prove
 (`odestSXNUM (listsexp l) = NONE`,
  CASES_ON `l:simpleSexp_sexp list` THEN SIMP[]);;
let _ = cake_add_simps [odestSXNUM_listsexp];;

let strip_sxcons_listsexp = prove
 (`strip_sxcons (listsexp ls) = SOME ls`,
  SPEC_TAC(`ls:simpleSexp_sexp list`,`ls:simpleSexp_sexp list`) THEN
  LIST_INDUCT_TAC THEN SIMP[]);;
let _ = cake_add_simps [strip_sxcons_listsexp];;

let dstrip_sexp_listsexp = prove
 (CASE_TERM
  `dstrip_sexp (listsexp ls) =
     match ls with CONS (SX_SYM x) xs -> SOME (x,xs) | _ -> NONE`,
  CASES_ON `ls:simpleSexp_sexp list` THEN SIMP[dstrip_sexp_def] THEN
  CASES_ON `a0:simpleSexp_sexp` THEN SIMP[dstrip_sexp_def]);;
let _ = cake_add_simps [dstrip_sexp_listsexp];;

let sexplist_listsexp_rwt = prove
 (`(!x. MEM x l ==> (f:simpleSexp_sexp->A option) (g x) = SOME x)
   ==> sexplist f (listsexp (MAP g l)) = SOME l`,
  SMT_TAC[sexplist_listsexp_matchable]);;
let _ = cake_add_simps [sexplist_listsexp_rwt];;

let sexplist_listsexp_imp = prove
 (`sexplist (f:simpleSexp_sexp->A option) (listsexp l1) = SOME l2
   ==> !n. n < LENGTH l1 ==> f (EL n l1) = SOME (EL n l2)`,
  SPEC_TAC(`l2:A list`,`l2:A list`) THEN
  SPEC_TAC(`l1:simpleSexp_sexp list`,`l1:simpleSexp_sexp list`) THEN
  LIST_INDUCT_TAC THEN SIMP[PULL_EXISTS; arithmetic_LT_SUC; DISJ_IMP_THM]);;

let sexpopt_optsexp = prove
 (`(!y. x = SOME y ==> (f:simpleSexp_sexp->A option) (g y) = x)
   ==> sexpopt f (optsexp (OPTION_MAP g x)) = SOME x`,
  CASES_ON `x:A option` THEN
  SIMP[sexpopt_def; optsexp_def; dstrip_sexp_def] THEN
  CONV_TAC(DEPTH_CONV STRING_EQ_CONV) THEN SIMP[]);;
let _ = cake_add_simps [sexpopt_optsexp];;

let sexpid_odestSEXSTR_idsexp = prove
 (`sexpid odestSEXSTR (idsexp i) = SOME i`,
  SPEC_TAC(`i:(mlstring,mlstring)id`,`i:(mlstring,mlstring)id`) THEN
  MATCH_MP_TAC id_INDUCT THEN REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [sexpid_def] THEN SIMP[idsexp_def; dstrip_sexp_def] THEN
  CONV_TAC(DEPTH_CONV STRING_EQ_CONV) THEN SIMP[]);;
let _ = cake_add_simps [sexpid_odestSEXSTR_idsexp];;

let dstrip_sexp_thm = prove
 (`dstrip_sexp (SX_CONS (SX_SYM s) args) =
     OPTION_MAP (\t. (s,t)) (strip_sxcons args) /\
   dstrip_sexp (SX_CONS (SX_NUM n) args) = NONE /\
   dstrip_sexp (SX_CONS (SX_STR str) args) = NONE /\
   dstrip_sexp (SX_CONS (SX_CONS s1 s2) args) = NONE /\
   dstrip_sexp (SX_NUM n) = NONE /\
   dstrip_sexp (SX_SYM s) = NONE /\
   dstrip_sexp (SX_STR str) = NONE`,
  SIMP[dstrip_sexp_def]);;
let _ = cake_add_simps [dstrip_sexp_thm];;

let sexptype_typesexp = prove
 (`sexptype (typesexp t) = SOME t`,
  SPEC_TAC(`t:ast_t`,`t:ast_t`) THEN MATCH_MP_TAC FSEXPAUX_type_ind THEN
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC LAND_CONV [sexptype_def] THEN
  SIMP[typesexp_def] THEN CONV_TAC(DEPTH_CONV STRING_EQ_CONV) THEN
  SIMP[] THEN MATCH_MP_TAC sexplist_listsexp_rwt THEN
  ASM_SMT_TAC[ALL_MEM]);;
let _ = cake_add_simps [sexptype_typesexp];;

let sexpprim_type_testsexp = prove
 (`!x. decode_prim_type (prim_typesexp x) = SOME x`,
  GEN_TAC THEN CASES_ON `x:prim_type` THEN FSEXPAUX_SPLIT_TYPES_TAC [`:word_size`] THEN
  REWRITE_TAC[prim_typesexp_def; decode_prim_type_def] THEN
  CONV_TAC(DEPTH_CONV STRING_EQ_CONV) THEN REWRITE_TAC[]);;
let _ = cake_add_simps [sexpprim_type_testsexp];;

let prim_typesexp_11 = prove
 (`!l1 l2. prim_typesexp l1 = prim_typesexp l2 <=> l1 = l2`,
  SMT_TAC[sexpprim_type_testsexp; option_INJ]);;
let _ = cake_add_simps [prim_typesexp_11];;

let opsexp_def = sem1aux_def
  `(opsexp (Shift W8 Lsl n) = SX_CONS (SX_SYM "Shift8Lsl") (SX_NUM n)) /\
   (opsexp (Shift W8 Lsr n) = SX_CONS (SX_SYM "Shift8Lsr") (SX_NUM n)) /\
   (opsexp (Shift W8 Asr n) = SX_CONS (SX_SYM "Shift8Asr") (SX_NUM n)) /\
   (opsexp (Shift W8 Ror n) = SX_CONS (SX_SYM "Shift8Ror") (SX_NUM n)) /\
   (opsexp (Shift W64 Lsl n) = SX_CONS (SX_SYM "Shift64Lsl") (SX_NUM n)) /\
   (opsexp (Shift W64 Lsr n) = SX_CONS (SX_SYM "Shift64Lsr") (SX_NUM n)) /\
   (opsexp (Shift W64 Asr n) = SX_CONS (SX_SYM "Shift64Asr") (SX_NUM n)) /\
   (opsexp (Shift W64 Ror n) = SX_CONS (SX_SYM "Shift64Ror") (SX_NUM n)) /\
   (opsexp Equality = SX_SYM "Equality") /\
   (opsexp Opapp = SX_SYM "Opapp") /\
   (opsexp Opassign = SX_SYM "Opassign") /\
   (opsexp Opref = SX_SYM "Opref") /\
   (opsexp Opderef = SX_SYM "Opderef") /\
   (opsexp Aw8alloc = SX_SYM "Aw8alloc") /\
   (opsexp Aw8sub = SX_SYM "Aw8sub") /\
   (opsexp Aw8length = SX_SYM "Aw8length") /\
   (opsexp Aw8update = SX_SYM "Aw8update") /\
   (opsexp Aw8sub_unsafe = SX_SYM "Aw8subunsafe") /\
   (opsexp Aw8update_unsafe = SX_SYM "Aw8updateunsafe") /\
   (opsexp CopyStrStr = SX_SYM "CopyStrStr") /\
   (opsexp CopyStrAw8 = SX_SYM "CopyStrAw8") /\
   (opsexp CopyAw8Str = SX_SYM "CopyAw8Str") /\
   (opsexp CopyAw8Aw8 = SX_SYM "CopyAw8Aw8") /\
   (opsexp XorAw8Str_unsafe = SX_SYM "XorAw8Strunsafe") /\
   (opsexp Implode = SX_SYM "Implode") /\
   (opsexp Explode = SX_SYM "Explode") /\
   (opsexp Strsub = SX_SYM "Strsub") /\
   (opsexp Strlen = SX_SYM "Strlen") /\
   (opsexp Strcat = SX_SYM "Strcat") /\
   (opsexp VfromList = SX_SYM "VfromList") /\
   (opsexp Vsub = SX_SYM "Vsub") /\
   (opsexp Vsub_unsafe = SX_SYM "Vsubunsafe") /\
   (opsexp Vlength = SX_SYM "Vlength") /\
   (opsexp ListAppend = SX_SYM "ListAppend") /\
   (opsexp Aalloc = SX_SYM "Aalloc") /\
   (opsexp AallocEmpty = SX_SYM "AallocEmpty") /\
   (opsexp AallocFixed = SX_SYM "AallocFixed") /\
   (opsexp Asub = SX_SYM "Asub") /\
   (opsexp Alength = SX_SYM "Alength") /\
   (opsexp Aupdate = SX_SYM "Aupdate") /\
   (opsexp Asub_unsafe = SX_SYM "Asubunsafe") /\
   (opsexp Aupdate_unsafe = SX_SYM "Aupdateunsafe") /\
   (opsexp ConfigGC = SX_SYM "ConfigGC") /\
   (opsexp Eval = SX_SYM "Eval") /\
   (opsexp Env_id = SX_SYM "Envid") /\
   (opsexp (FFI s) = SX_CONS (SX_SYM "FFI") (SEXSTR (explode s))) /\
   (opsexp (ThunkOp ForceThunk) = SX_SYM "ForceThunk") /\
   (opsexp (ThunkOp (AllocThunk m)) =
      SX_CONS (SX_SYM "AllocThunk") (SX_SYM (encode_thunk_mode m))) /\
   (opsexp (ThunkOp (UpdateThunk m)) =
      SX_CONS (SX_SYM "UpdateThunk") (SX_SYM (encode_thunk_mode m))) /\
   (opsexp (Arith a prim_type) =
      SX_CONS (SX_SYM "Arith") (SX_CONS (arithsexp a) (prim_typesexp prim_type))) /\
   (opsexp (FromTo ty1 ty2) =
      SX_CONS (SX_SYM "FromTo") (SX_CONS (prim_typesexp ty1) (prim_typesexp ty2))) /\
   (opsexp (Test test prim_type) =
      SX_CONS (SX_SYM "Test") (SX_CONS (testsexp test) (prim_typesexp prim_type)))`;;

let sexpop_opsexp = prove
 (`sexpop (opsexp op) = SOME op`,
  CASES_ON `op:op` THEN
  FSEXPAUX_SPLIT_TYPES_TAC [`:word_size`; `:shift`; `:thunk_op`; `:thunk_mode`] THEN
  REWRITE_TAC[opsexp_def; sexpop_def; encode_thunk_mode_def;
              decode_thunk_mode_def; SEXSTR_def] THEN
  CONV_TAC(DEPTH_CONV STRING_EQ_CONV) THEN
  REWRITE_TAC[COND_CLAUSES; option_CASE; sexptest_testsexp;
              arithsexp_sexparith; sexpprim_type_testsexp;
              decode_encode_control; OPTION_MAP_DEF; o_THM; implode_explode]);;
let _ = cake_add_simps [sexpop_opsexp];;

let opsexp_11 = prove
 (`!o1 o2. opsexp o1 = opsexp o2 <=> o1 = o2`,
  REPEAT GEN_TAC THEN EQ_TAC THEN SIMP[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `sexpop`) THEN SIMP[]);;
let _ = cake_add_simps [opsexp_11];;

let logsexp_def = cake_def
  `(logsexp Andalso = SX_SYM "Andalso") /\
   (logsexp Orelse = SX_SYM "Orelse")`;;

let logsexp_11 = prove
 (`!l1 l2. logsexp l1 = logsexp l2 <=> l1 = l2`,
  REPEAT GEN_TAC THEN CASES_ON `l1:lop` THEN CASES_ON `l2:lop` THEN
  SIMP[logsexp_def]);;
let _ = cake_add_simps [logsexp_11];;

let locnsexp_def = cake_def
  `(locnsexp (POSN n1 n2) = listsexp (MAP SX_NUM [n1; n2])) /\
   (locnsexp UNKNOWNpt = SX_SYM "unk") /\
   (locnsexp EOFpt = SX_SYM "eof")`;;

let locnsexp_11 = prove
 (`locnsexp p1 = locnsexp p2 <=> p1 = p2`,
  CASES_ON `p1:locn` THEN CASES_ON `p2:locn` THEN SIMP[locnsexp_def]);;
let _ = cake_add_simps [locnsexp_11];;

let locssexp_def = cake_def
  `locssexp (Locs p1 p2) = listsexp (MAP locnsexp [p1; p2])`;;

let locssexp_11 = prove
 (`!l1 l2. locssexp l1 = locssexp l2 <=> l1 = l2`,
  REPEAT GEN_TAC THEN CASES_ON `l1:locs` THEN CASES_ON `l2:locs` THEN
  SIMP[locssexp_def]);;
let _ = cake_add_simps [locssexp_11];;

(* HOL4's list form <<a; b; c>> of simpleSexp is SX_CONS a (SX_CONS b       *)
(* (SX_CONS c nil)), written out; the paired lambdas (\(p,e). t) are       *)
(* (\pe. match pe with (p,e) -> t)                                         *)

let expsexp_def = sem1aux_def
  `(expsexp (Raise e) = SX_CONS (SX_SYM "Raise") (SX_CONS (expsexp e) (SX_SYM "nil"))) /\
   (expsexp (Handle e pes) =
      SX_CONS (SX_SYM "Handle") (SX_CONS (expsexp e) (SX_CONS
        (listsexp (MAP (\pe. match pe with (p,e) -> SX_CONS (patsexp p) (expsexp e)) pes))
        (SX_SYM "nil")))) /\
   (expsexp (Lit l) = listsexp [SX_SYM "Lit"; litsexp l]) /\
   (expsexp (Con cn es) =
      listsexp [SX_SYM "Con"; optsexp (OPTION_MAP idsexp cn);
                listsexp (MAP expsexp es)]) /\
   (expsexp (Var id) = listsexp [SX_SYM "Var"; idsexp id]) /\
   (expsexp (Fun x e) = listsexp [SX_SYM "Fun"; SEXSTR (explode x); expsexp e]) /\
   (expsexp (App op es) =
      listsexp [SX_SYM "App"; opsexp op; listsexp (MAP expsexp es)]) /\
   (expsexp (Log lop e1 e2) =
      SX_CONS (SX_SYM "Log") (SX_CONS (logsexp lop) (SX_CONS (expsexp e1)
        (SX_CONS (expsexp e2) (SX_SYM "nil"))))) /\
   (expsexp (If e1 e2 e3) =
      SX_CONS (SX_SYM "If") (SX_CONS (expsexp e1) (SX_CONS (expsexp e2)
        (SX_CONS (expsexp e3) (SX_SYM "nil"))))) /\
   (expsexp (Mat e pes) =
      SX_CONS (SX_SYM "Mat") (SX_CONS (expsexp e) (SX_CONS
        (listsexp (MAP (\pe. match pe with (p,e) -> SX_CONS (patsexp p) (expsexp e)) pes))
        (SX_SYM "nil")))) /\
   (expsexp (Let so e1 e2) =
      SX_CONS (SX_SYM "Let") (SX_CONS (optsexp (OPTION_MAP (SEXSTR o explode) so))
        (SX_CONS (expsexp e1) (SX_CONS (expsexp e2) (SX_SYM "nil"))))) /\
   (expsexp (Letrec funs e) =
      SX_CONS (SX_SYM "Letrec") (SX_CONS
        (listsexp (MAP (\xyz. match xyz with
                         (x,y,z) -> SX_CONS (SEXSTR (explode x))
                                      (SX_CONS (SEXSTR (explode y)) (expsexp z)))
                       funs))
        (SX_CONS (expsexp e) (SX_SYM "nil")))) /\
   (expsexp (Tannot e t) =
      SX_CONS (SX_SYM "Tannot") (SX_CONS (expsexp e) (SX_CONS (typesexp t)
        (SX_SYM "nil")))) /\
   (expsexp (Lannot e loc) =
      SX_CONS (SX_SYM "Lannot") (SX_CONS (expsexp e) (SX_CONS (locssexp loc)
        (SX_SYM "nil"))))`;;

let expsexp_ind = cake_ind "expsexp";;

let SEXSTR_explode_11 = prove
 (`(SEXSTR o explode) s1 = (SEXSTR o explode) s2 ==> s1 = s2`,
  SIMP[o_THM]);;

(* from an assumption MAP f xs = MAP f ys, xs = ys (MAP_EQ_MAP_IMP, with   *)
(* inj_tac for the injectivity of f on the elements)                       *)

let FSEXPAUX_MAP_EQ_TAC (inj_tac:tactic) : tactic = fun (asl,w as g) ->
  let is_map t = try fst(dest_const(fst(strip_comb t))) = "MAP"
                 with Failure _ -> false in
  let th = find (fun th -> is_eq(concl th) && is_map(lhs(concl th)) &&
                           is_map(rhs(concl th))) (map snd asl) in
  let l,r = dest_eq(concl th) in
  let f,xs = dest_comb l in
  let ys = rand r in
  let f = rand f in
  (UNDISCH_THEN (concl th) (fun th ->
     MP_TAC (ISPECL [xs; ys; f] MAP_EQ_MAP_IMP) THEN ANTS_TAC THENL
      [inj_tac; DISCH_THEN (fun imp -> ASSUME_TAC (MP imp th))])) g;;

let expsexp_11 = prove
 (`!e1 e2. expsexp e1 = expsexp e2 ==> e1 = e2`,
  MATCH_MP_TAC expsexp_ind THEN REPEAT STRIP_TAC THEN
  W(fun (asl,w) -> CASES_ON (rhs w)) THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[expsexp_def] THEN SIMP_NOASM[] THEN
  STRIP_TAC THEN
  REPEAT (FSEXPAUX_MAP_EQ_TAC
    (REWRITE_TAC[FORALL_PAIR_THM] THEN SIMP_NOASM[] THEN ASM_SMT_TAC[])) THEN
  ASM_SMT_TAC[OPTION_MAP_INJ; idsexp_11; SEXSTR_explode_11]);;

let type_defsexp_def = cake_def
  `type_defsexp =
     listsexp o
     MAP (\xxl. match xxl with
            (xs,x,ls) ->
              SX_CONS (listsexp (MAP (SEXSTR o explode) xs))
                (SX_CONS (SEXSTR (explode x))
                   (listsexp (MAP (\yts. match yts with
                                     (y,ts) -> SX_CONS (SEXSTR (explode y))
                                                 (listsexp (MAP typesexp ts)))
                                  ls))))`;;

(* a MAP of an injective function (as a conditional rewrite) *)

let FSEXPAUX_MAP_INJ_EQ = prove
 (`!(f:A->B). (!x y. f x = f y <=> x = y)
              ==> !xs ys. MAP f xs = MAP f ys <=> xs = ys`,
  SMT_TAC[FSEXPAUX_MAP_11]);;

let type_defsexp_11 = prove
 (`!t1 t2. type_defsexp t1 = type_defsexp t2 <=> t1 = t2`,
  SIMP[type_defsexp_def; o_THM; FSEXPAUX_MAP_INJ_EQ; FORALL_PAIR_THM]);;
let _ = cake_add_simps [type_defsexp_11];;

(* HOL4 dec1_size is the kit's dec_size_aux1 *)

let dec1_size_eq = prove
 (`dec_size_aux1 xs = list_size dec_size xs`,
  REWRITE_TAC(size_aux_eqs "dec"));;

(* HOL4: mem_size_lemma *)

let fromSexp_mem_size_lemma = prove
 (`list_size (sz:A->num) xs < N ==> (MEM x xs ==> sz x < N)`,
  SPEC_TAC(`xs:A list`,`xs:A list`) THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[list_size_def; MEM] THEN DISCH_TAC THEN
  DISCH_THEN(DISJ_CASES_THEN ASSUME_TAC) THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_ARITH_TAC;
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THEN ASM_ARITH_TAC]);;

let decsexp_def = cake_def
  `(decsexp (Dlet locs p e) =
      SX_CONS (SX_SYM "Dlet") (SX_CONS (locssexp locs) (SX_CONS (patsexp p)
        (SX_CONS (expsexp e) (SX_SYM "nil"))))) /\
   (decsexp (Dletrec locs funs) =
      listsexp [SX_SYM "Dletrec"; locssexp locs;
                listsexp (MAP (\fxe. match fxe with
                                 (f,x,e) -> SX_CONS (SEXSTR (explode f))
                                              (SX_CONS (SEXSTR (explode x))
                                                 (expsexp e)))
                              funs)]) /\
   (decsexp (Dtype locs td) =
      SX_CONS (SX_SYM "Dtype") (SX_CONS (locssexp locs)
        (SX_CONS (type_defsexp td) (SX_SYM "nil")))) /\
   (decsexp (Dtabbrev locs ns x t) =
      SX_CONS (SX_SYM "Dtabbrev") (SX_CONS (locssexp locs)
        (SX_CONS (listsexp (MAP (SEXSTR o explode) ns))
           (SX_CONS (SEXSTR (explode x)) (SX_CONS (typesexp t) (SX_SYM "nil")))))) /\
   (decsexp (Denv name) =
      SX_CONS (SX_SYM "Denv") (SX_CONS (SEXSTR (explode name)) (SX_SYM "nil"))) /\
   (decsexp (Dexn locs x ts) =
      SX_CONS (SX_SYM "Dexn") (SX_CONS (locssexp locs)
        (SX_CONS (SEXSTR (explode x))
           (SX_CONS (listsexp (MAP typesexp ts)) (SX_SYM "nil"))))) /\
   (decsexp (Dmod name decs) =
      SX_CONS (SX_SYM "Dmod") (SX_CONS (SEXSTR (explode name))
        (SX_CONS (listsexp (MAP decsexp decs)) (SX_SYM "nil")))) /\
   (decsexp (Dlocal ldecs decs) =
      listsexp [SX_SYM "Dlocal"; listsexp (MAP decsexp ldecs);
                listsexp (MAP decsexp decs)])`;;

let decsexp_ind = cake_ind "decsexp";;

let decsexp_11 = prove
 (`!d1 d2. decsexp d1 = decsexp d2 <=> d1 = d2`,
  MATCH_MP_TAC decsexp_ind THEN REPEAT STRIP_TAC THEN
  EQ_TAC THEN SIMP_NOASM[] THEN
  W(fun (asl,w) -> CASES_ON (rhs(rand w))) THEN
  REWRITE_TAC[decsexp_def] THEN SIMP_NOASM[] THEN
  STRIP_TAC THEN
  REPEAT (FSEXPAUX_MAP_EQ_TAC
    (REWRITE_TAC[FORALL_PAIR_THM] THEN SIMP_NOASM[o_THM] THEN
     ASM_SMT_TAC[expsexp_11])) THEN
  ASM_SMT_TAC[expsexp_11]);;
let _ = cake_add_simps [decsexp_11];;

(* round trip *)

(* HOL4's exists_g_tac (an ML tactic) is not needed: sexplist_listsexp_rwt *)
(* is used instead of sexplist_listsexp_matchable with its existential     *)

let sexptype_def_type_defsexp = prove
 (`sexptype_def (type_defsexp l) = SOME l`,
  REWRITE_TAC[type_defsexp_def; sexptype_def_def; o_THM] THEN
  MATCH_MP_TAC sexplist_listsexp_rwt THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN SIMP[sexppair_def] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC sexplist_listsexp_rwt THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN SIMP[sexppair_def; o_THM]);;
let _ = cake_add_simps [sexptype_def_type_defsexp];;

let sexplit_litsexp = prove
 (`sexplit (litsexp l) = SOME l`,
  CASES_ON `l:lit` THEN REWRITE_TAC[litsexp_def] THEN TRY COND_CASES_TAC THEN
  SIMP[sexplit_def; dstrip_sexp_def] THEN
  CONV_TAC(DEPTH_CONV STRING_EQ_CONV) THEN SIMP[] THEN
  REWRITE_TAC[EXISTS_ONE_THM; OPTION_GUARD_EQ_THM] THENL
   [SUBGOAL_THEN `&(num_of_int (--a)) = --a` ASSUME_TAC THENL
     [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
    ONCE_REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN ASM_REWRITE_TAC[] THEN
    ASM_INT_ARITH_TAC;
    ASM_INT_ARITH_TAC;
    ALL_TAC; ALL_TAC; ALL_TAC] THEN
  W(fun (asl,w) -> MP_TAC (ISPEC (rand(lhand w)) VAL_BOUND)) THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV);;
let _ = cake_add_simps [sexplit_litsexp];;

let sexppat_patsexp = prove
 (`sexppat (patsexp p) = SOME p`,
  SPEC_TAC(`p:pat`,`p:pat`) THEN MATCH_MP_TAC FSEXPAUX_pat_ind THEN
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC LAND_CONV [sexppat_def] THEN
  SIMP[patsexp_def; dstrip_sexp_def] THEN
  CONV_TAC(DEPTH_CONV STRING_EQ_CONV) THEN SIMP[] THEN
  MATCH_MP_TAC sexplist_listsexp_rwt THEN ASM_SMT_TAC[ALL_MEM]);;
let _ = cake_add_simps [sexppat_patsexp];;

let sexplocpt_locnsexp = prove
 (`sexplocpt (locnsexp p) = SOME p`,
  CASES_ON `p:locn` THEN SIMP[sexplocpt_def; locnsexp_def; MAP]);;
let _ = cake_add_simps [sexplocpt_locnsexp];;

let sexplocn_locnsexp = prove
 (`sexplocn (locssexp l) = SOME l`,
  CASES_ON `l:locs` THEN SIMP[sexplocn_def; locssexp_def; MAP]);;
let _ = cake_add_simps [sexplocn_locnsexp];;

let sexplog_logsexp = prove
 (`sexplog (logsexp l) = SOME l`,
  CASES_ON `l:lop` THEN SIMP[sexplog_def; logsexp_def] THEN
  CONV_TAC(DEPTH_CONV STRING_EQ_CONV) THEN SIMP[]);;
let _ = cake_add_simps [sexplog_logsexp];;

let sexpexp_expsexp = prove
 (`sexpexp (expsexp e) = SOME e`,
  SPEC_TAC(`e:exp`,`e:exp`) THEN MATCH_MP_TAC FSEXPAUX_exp_ind THEN
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC LAND_CONV [sexpexp_def] THEN
  SIMP[expsexp_def; dstrip_sexp_def] THEN
  CONV_TAC(DEPTH_CONV STRING_EQ_CONV) THEN SIMP[] THEN
  MATCH_MP_TAC sexplist_listsexp_rwt THEN
  RULE_ASSUM_TAC(BETA_RULE o REWRITE_RULE[GSYM ALL_MEM; o_THM]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[FORALL_PAIR_THM]) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN SIMP[sexppair_def] THEN ASM_SMT_TAC[]);;
let _ = cake_add_simps [sexpexp_expsexp];;

let sexpdec_decsexp = prove
 (`!d. sexpdec (decsexp d) = SOME d`,
  MATCH_MP_TAC FSEXPAUX_dec_ind THEN
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC LAND_CONV [sexpdec_def] THEN
  SIMP[decsexp_def; dstrip_sexp_def] THEN
  CONV_TAC(DEPTH_CONV STRING_EQ_CONV) THEN SIMP[] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC sexplist_listsexp_rwt THEN
  RULE_ASSUM_TAC(BETA_RULE o REWRITE_RULE[GSYM ALL_MEM; o_THM]) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN SIMP[sexppair_def; o_THM] THEN
  ASM_MESON_TAC[]);;
let _ = cake_add_simps [sexpdec_decsexp];;

let odestSXSYM_EQ_SOME = prove
 (`(odestSXSYM s = SOME str <=> s = SX_SYM (explode str)) /\
   (SOME str = odestSXSYM s <=> s = SX_SYM (explode str))`,
  CASES_ON `s:simpleSexp_sexp` THEN SIMP[odestSXSYM_def] THEN
  SMT_TAC[implode_explode; explode_implode]);;
let _ = cake_add_simps [odestSXSYM_EQ_SOME];;

let sexpopt_SOME = prove
 (`sexpopt (f:simpleSexp_sexp->A option) s = SOME opt <=>
   opt = NONE /\ s = SX_SYM "NONE" \/
   ?x s0. opt = SOME x /\ f s0 = SOME x /\ s = listsexp [SX_SYM "SOME"; s0]`,
  REWRITE_TAC[sexpopt_def] THEN CASES_ON `s:simpleSexp_sexp` THEN
  SIMP[dstrip_sexp_def; OPTION_CHOICE_EQUALS_OPTION] THENL
   [CASES_ON `a0:simpleSexp_sexp` THEN
    SIMP[EXISTS_ONE_THM; OPTION_GUARD_EQ_THM; LENGTH_EQ_NUM_compute] THEN
    EQ_TAC THEN REPEAT STRIP_TAC THEN GVS[EXISTS_ONE_THM; OPTION_GUARD_EQ_THM];
    SIMP[EXISTS_ONE_THM; OPTION_GUARD_EQ_THM] THEN SMT_TAC[]]);;

let listsexp_MAP_EQ_f = prove
 (`(!x. MEM x ls ==> (f1:A->simpleSexp_sexp) x = f2 x)
   ==> listsexp (MAP f1 ls) = listsexp (MAP f2 ls)`,
  DISCH_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC MAP_EQ THEN
  ASM_SIMP_TAC[GSYM ALL_MEM]);;

let sexplist_SOME = prove
 (`sexplist (f:simpleSexp_sexp->A option) s = SOME ls <=>
   ?l. s = listsexp l /\ MAP f l = MAP SOME ls`,
  MAP_EVERY (fun t -> SPEC_TAC(t,t)) [`s:simpleSexp_sexp`; `ls:A list`] THEN
  LIST_INDUCT_TAC THEN GEN_TAC THEN CASES_ON `s:simpleSexp_sexp` THEN
  SIMP[MAP_EQ_NIL; MAP_EQ_CONS; RIGHT_AND_EXISTS_THM] THEN SMT_TAC[]);;

let sexppair_SOME = prove
 (`sexppair (f1:simpleSexp_sexp->A option) (f2:simpleSexp_sexp->B option) s =
     SOME p <=>
   ?x y a b. f1 x = SOME a /\ f2 y = SOME b /\ s = SX_CONS x y /\ p = (a,b)`,
  CASES_ON `s:simpleSexp_sexp` THEN SIMP[sexppair_def] THEN MESON_TAC[]);;

let OPTION_CHOICE_EQ_SOME = OPTION_CHOICE_EQUALS_OPTION;;

let odestSXNUM_EQ_SOME = prove
 (`(odestSXNUM s = SOME n <=> s = SX_NUM n) /\
   (SOME n = odestSXNUM s <=> s = SX_NUM n)`,
  CASES_ON `s:simpleSexp_sexp` THEN SIMP[odestSXNUM_def] THEN MESON_TAC[]);;
let _ = cake_add_simps [odestSXNUM_EQ_SOME];;

let FSEXPAUX_litsexp_sexplit0 = prove
 (`sexplit s = SOME l ==> litsexp l = s`,
  CASES_ON `s:simpleSexp_sexp` THEN SIMP[sexplit_def; dstrip_sexp_def] THENL
   [CASES_ON `a0:simpleSexp_sexp` THEN SIMP[] THEN STRIP_TAC THEN
    GVS[EXISTS_ONE_THM; OPTION_GUARD_EQ_THM; LENGTH_EQ_NUM_compute;
        OPTION_CHOICE_EQUALS_OPTION] THEN
    FSEXPAUX_SPLIT_TYPES_TAC [`:mlstring`] THEN
    GVS[litsexp_def; VAL_WORD; DIMINDEX_8; DIMINDEX_64; MOD_LT;
        LENGTH_EQ_NUM_compute; INT_NEG_NEG; NUM_OF_INT_OF_NUM] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN POP_ASSUM MP_TAC THEN
    REWRITE_TAC[INT_ARITH `~(-- &x < &0) <=> &x <= &0`; INT_OF_NUM_LE] THEN
    ASM_ARITH_TAC;
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    SIMP[litsexp_def; INT_OF_NUM_LT; NUM_OF_INT_OF_NUM] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_ARITH_TAC;
    STRIP_TAC THEN RVEQ_TAC THEN
    IMP_RES_TAC encode_decode_control THEN SIMP[litsexp_def; SEXSTR_def]]);;

let litsexp_sexplit = prove
 (`(sexplit s = SOME l <=> litsexp l = s) /\
   (SOME l = sexplit s <=> litsexp l = s)`,
  SMT_TAC[FSEXPAUX_litsexp_sexplit0; sexplit_litsexp]);;

let idsexp_sexpid_odestSEXSTR = prove
 (`!y x. sexpid odestSEXSTR x = SOME y <=> x = idsexp y`,
  MATCH_MP_TAC id_INDUCT THEN REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [sexpid_def] THEN
  SIMP[OPTION_BIND_EQUALS_OPTION; dstrip_sexp_SOME; PULL_EXISTS; idsexp_def;
       OPTION_CHOICE_EQUALS_OPTION; LENGTH_EQ_NUM_compute; EXISTS_ONE_THM;
       OPTION_GUARD_EQ_THM; RIGHT_AND_EXISTS_THM] THEN
  MESON_TAC[]);;

let idsexp_sexpid_odestSEXSTR' = prove
 (`(sexpid odestSEXSTR x = SOME y <=> x = idsexp y) /\
   (SOME y = sexpid odestSEXSTR x <=> x = idsexp y)`,
  SMT_TAC[idsexp_sexpid_odestSEXSTR]);;
let _ = cake_add_simps [idsexp_sexpid_odestSEXSTR'];;

(* the elements of a list parsed by f, with g a left inverse of f on them *)

let FSEXPAUX_MAP_SOME_INV = prove
 (`!(f:B->A option) (g:A->B) l ls.
     MAP f l = MAP SOME ls /\ (!e t. MEM e l /\ f e = SOME t ==> g t = e)
     ==> MAP g ls = l`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[MAP; NOT_CONS_NIL; CONS_11; MEM] THEN ASM_SMT_TAC[]);;

let FSEXPAUX_sxMEM_listsexp = prove
 (`sxMEM e (listsexp l) <=> MEM e l`,
  REWRITE_TAC[sxMEM_def; strip_sxcons_listsexp; option_INJ] THEN SMT_TAC[]);;

(* the induction hypotheses of the inverse theorems: kept in the goal (as  *)
(* an antecedent) while the parser's equation is simplified, so that the   *)
(* simplifier never uses them as rewrites                                   *)

let FSEXPAUX_IH_ANT_TAC (def:thm) (ths:thm list) : tactic =
  GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN POP_ASSUM MP_TAC THEN
  ONCE_REWRITE_TAC[TAUT `a ==> b ==> c <=> b ==> a ==> c`] THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [def] THEN DISCH_TAC THEN
  GVS([OPTION_BIND_EQUALS_OPTION; OPTION_CHOICE_EQUALS_OPTION; dstrip_sexp_SOME;
       EXISTS_ONE_THM; OPTION_GUARD_EQ_THM; LENGTH_EQ_NUM_compute; sexplist_SOME;
       FSEXPAUX_sxMEM_listsexp] @ ths);;

let FSEXPAUX_typesexp_sexptype0 = prove
 (`!s t. sexptype s = SOME t ==> typesexp t = s`,
  MATCH_MP_TAC sexptype_ind THEN FSEXPAUX_IH_ANT_TAC sexptype_def [] THEN
  SIMP[typesexp_def] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC FSEXPAUX_MAP_SOME_INV THEN EXISTS_TAC `sexptype` THEN
  ASM_SMT_TAC[]);;

let typesexp_sexptype = prove
 (`!s t. (sexptype s = SOME t <=> typesexp t = s) /\
         (SOME t = sexptype s <=> typesexp t = s)`,
  SMT_TAC[FSEXPAUX_typesexp_sexptype0; sexptype_typesexp]);;

let patsexp_sexppat0 = prove
 (`!s p. sexppat s = SOME p ==> patsexp p = s`,
  MATCH_MP_TAC sexppat_ind THEN
  FSEXPAUX_IH_ANT_TAC sexppat_def
    [litsexp_sexplit; sexpopt_SOME; typesexp_sexptype] THEN
  SIMP[patsexp_def; optsexp_def] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC FSEXPAUX_MAP_SOME_INV THEN EXISTS_TAC `sexppat` THEN
  ASM_SMT_TAC[]);;

let patsexp_sexppat = prove
 (`(sexppat s = SOME p <=> patsexp p = s) /\
   (SOME p = sexppat s <=> patsexp p = s)`,
  SMT_TAC[patsexp_sexppat0; sexppat_patsexp]);;

let decode_test_testsexp = prove
 (`fromSexp_decode_test s = SOME test ==> testsexp test = s`,
  CASES_ON `s:simpleSexp_sexp` THEN REWRITE_TAC[fromSexp_decode_test_def] THEN
  REPEAT COND_CASES_TAC THEN
  REWRITE_TAC[option_DISTINCT; option_INJ] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[testsexp_def]);;

let sexparith_arithsexp = prove
 (`sexparith s = SOME arith ==> arithsexp arith = s`,
  CASES_ON `s:simpleSexp_sexp` THEN REWRITE_TAC[sexparith_def] THEN
  REPEAT COND_CASES_TAC THEN
  REWRITE_TAC[option_DISTINCT; option_INJ] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[arithsexp_def]);;

let decode_prim_type_prim_typesexp = prove
 (`decode_prim_type s0 = SOME prim_type ==> prim_typesexp prim_type = s0`,
  CASES_ON `s0:simpleSexp_sexp` THEN REWRITE_TAC[decode_prim_type_def] THEN
  REPEAT COND_CASES_TAC THEN
  REWRITE_TAC[option_DISTINCT; option_INJ] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[prim_typesexp_def]);;

let FSEXPAUX_decode_thunk_mode = prove
 (`decode_thunk_mode t = SOME m ==> encode_thunk_mode m = t`,
  REWRITE_TAC[decode_thunk_mode_def] THEN REPEAT COND_CASES_TAC THEN
  REWRITE_TAC[option_DISTINCT; option_INJ] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[encode_thunk_mode_def]);;

(* a case split on the string literals that a string variable of the goal  *)
(* is compared with (each case decided by string literal comparison)       *)

let FSEXPAUX_LIT_CASES_TAC (fin:tactic) : tactic = fun (asl,w as g) ->
  let is_lit t = try (ignore(dest_string t); true) with Failure _ -> false in
  let eqs = find_terms (fun t -> is_eq t && is_var (lhs t) &&
                                 type_of (lhs t) = `:string` && is_lit (rhs t)) w in
  if eqs = [] then fin g else
  let v = lhs (hd eqs) in
  let lits = setify (map rhs (filter (fun t -> lhs t = v) eqs)) in
  let rec go ls = match ls with
      [] -> ASM_REWRITE_TAC[] THEN fin
    | l::ls -> ASM_CASES_TAC (mk_eq(v,l)) THENL
         [FIRST_X_ASSUM SUBST_ALL_TAC THEN CONV_TAC(DEPTH_CONV STRING_EQ_CONV) THEN
          REWRITE_TAC[] THEN fin;
          go ls] in
  go lits g;;

let opsexp_sexpop = prove
 (`sexpop s = SOME p ==> opsexp p = s`,
  CASES_ON `s:simpleSexp_sexp` THENL
   [CASES_ON `a0:simpleSexp_sexp` THEN CASES_ON `a1:simpleSexp_sexp`;
    ALL_TAC; ALL_TAC; ALL_TAC] THEN
  REWRITE_TAC[sexpop_def; option_DISTINCT] THEN
  FSEXPAUX_LIT_CASES_TAC
   (REWRITE_TAC[option_DISTINCT] THEN DISCH_TAC THEN
    GVS[option_case_eq; o_THM] THEN
    TRY (IMP_RES_TAC encode_decode_control) THEN
    TRY (IMP_RES_TAC FSEXPAUX_decode_thunk_mode) THEN
    TRY (IMP_RES_TAC decode_test_testsexp) THEN
    TRY (IMP_RES_TAC sexparith_arithsexp) THEN
    TRY (IMP_RES_TAC decode_prim_type_prim_typesexp) THEN
    ASM_REWRITE_TAC[opsexp_def; SEXSTR_def; o_THM; explode_implode]));;

let locnsexp_sexplocpt0 = prove
 (`sexplocpt s = SOME z ==> locnsexp z = s`,
  CASES_ON `s:simpleSexp_sexp` THEN REWRITE_TAC[sexplocpt_def] THENL
   [SIMP[OPTION_BIND_EQUALS_OPTION; EXISTS_ONE_THM; OPTION_GUARD_EQ_THM;
         LENGTH_EQ_NUM_compute] THEN
    DISCH_TAC THEN GVS[] THEN SIMP[locnsexp_def; MAP];
    REPEAT COND_CASES_TAC THEN
    REWRITE_TAC[option_DISTINCT; option_INJ] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[locnsexp_def];
    SIMP[];
    SIMP[]]);;

let locnsexp_sexplocpt = prove
 (`(sexplocpt s = SOME z <=> locnsexp z = s) /\
   (SOME z = sexplocpt s <=> locnsexp z = s)`,
  SMT_TAC[locnsexp_sexplocpt0; sexplocpt_locnsexp]);;
let _ = cake_add_simps [locnsexp_sexplocpt];;

let locnsexp_sexplocn = prove
 (`(sexplocn s = SOME z <=> locssexp z = s) /\
   (SOME z = sexplocn s <=> locssexp z = s)`,
  MATCH_MP_TAC(TAUT `(a <=> c) /\ (b <=> a) ==> (a <=> c) /\ (b <=> c)`) THEN
  CONJ_TAC THENL [ALL_TAC; SMT_TAC[]] THEN
  EQ_TAC THENL [ALL_TAC; DISCH_THEN(SUBST1_TAC o SYM) THEN
                REWRITE_TAC[sexplocn_locnsexp]] THEN
  REWRITE_TAC[sexplocn_def] THEN
  SIMP[OPTION_BIND_EQUALS_OPTION; EXISTS_ONE_THM; OPTION_GUARD_EQ_THM;
       LENGTH_EQ_NUM_compute] THEN
  DISCH_TAC THEN GVS[] THEN SIMP[locssexp_def; MAP]);;

let logsexp_sexplog = prove
 (`(sexplog s = SOME z <=> logsexp z = s) /\
   (SOME z = sexplog s <=> logsexp z = s)`,
  MATCH_MP_TAC(TAUT `(a <=> c) /\ (b <=> a) ==> (a <=> c) /\ (b <=> c)`) THEN
  CONJ_TAC THENL [ALL_TAC; SMT_TAC[]] THEN
  EQ_TAC THENL [ALL_TAC; DISCH_THEN(SUBST1_TAC o SYM) THEN
                REWRITE_TAC[sexplog_logsexp]] THEN
  CASES_ON `s:simpleSexp_sexp` THEN REWRITE_TAC[sexplog_def] THEN
  REPEAT COND_CASES_TAC THEN REWRITE_TAC[option_DISTINCT; option_INJ] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[logsexp_def]);;

(* the inverse theorems of the long parsers: after the case split on the   *)
(* symbol, the guards reduce to one alternative; the induction hypotheses  *)
(* are simplified with the facts of the case (FSEXPAUX_IH_SIMP_TAC) and     *)
(* kept in the goal while the parser's equation is decomposed               *)

let FSEXPAUX_GUARD_RWS = [COND_CLAUSES; AND_CLAUSES; OPTION_CHOICE_DEF;
  OPTION_CHOICE_NONE; OPTION_GUARD_def; OPTION_IGNORE_BIND_thm];;

let FSEXPAUX_IH_SIMP_TAC : tactic = fun (asl,w as g) ->
  let ths = map snd asl in
  let simple = filter (fun th -> not (is_forall (concl th)) &&
                                 not (is_imp (concl th))) ths in
  let rule th = if is_forall (concl th) then
                  CAKE_SIMP_RULE (simple @ [EXISTS_ONE_THM; OPTION_GUARD_EQ_THM]) th
                else th in
  RULE_ASSUM_TAC rule g;;

let FSEXPAUX_IH_TO_GOAL_TAC : tactic =
  REPEAT (FIRST_X_ASSUM (MP_TAC o check (fun th -> is_forall (concl th))));;

let FSEXPAUX_MAP_SOME_INV' = prove
 (`!(f:B->A option) (g:A->B) l ls.
     MAP f l = MAP SOME ls
     ==> (!e t. MEM e l /\ f e = SOME t ==> g t = e)
     ==> MAP g ls = l`,
  SMT_TAC[FSEXPAUX_MAP_SOME_INV]);;

(* the parse of dstrip_sexp s = SOME (nm,args) by the guards, then fin *)

let FSEXPAUX_PARSE_CASES_TAC (def:thm) (ths:thm list) (fin:tactic) : tactic =
  GEN_TAC THEN
  DISCH_THEN (fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN GEN_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [def] THEN
  MP_TAC (ISPEC `dstrip_sexp s` option_CASES) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[OPTION_BIND_DEF; option_DISTINCT] THEN
  MP_TAC (ISPEC `x:string#simpleSexp_sexp list` PAIR_SURJECTIVE) THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[pair_CASE] THEN
  FSEXPAUX_LIT_CASES_TAC
   (REWRITE_TAC FSEXPAUX_GUARD_RWS THEN
    REWRITE_TAC[OPTION_IGNORE_BIND_EQUALS_OPTION; EXISTS_ONE_THM;
                OPTION_GUARD_EQ_THM; option_DISTINCT] THEN
    STRIP_TAC THEN FSEXPAUX_IH_SIMP_TAC THEN FSEXPAUX_IH_TO_GOAL_TAC THEN
    GVS([dstrip_sexp_SOME; LENGTH_EQ_NUM_compute; sexplist_SOME;
         FSEXPAUX_sxMEM_listsexp; litsexp_sexplit; typesexp_sexptype;
         locnsexp_sexplocn; logsexp_sexplog; sexpopt_SOME; sexppair_SOME;
         OPTION_APPLY_MAP3; OPTION_APPLY_MAP4] @ ths) THEN
    fin);;

(* the encoding of the parts: the inverse lemmas, the induction            *)
(* hypotheses, and for lists FSEXPAUX_MAP_SOME_INV'                        *)

let FSEXPAUX_ENC_FIN_TAC (defs:thm list) (ths:thm list) : tactic =
  REPEAT DISCH_TAC THEN TRY (IMP_RES_TAC opsexp_sexpop) THEN RVEQ_TAC THEN
  SIMP_NOASM(defs @ [optsexp_def; o_THM]) THEN
  REPEAT CONJ_TAC THEN
  TRY (FIRST_ASSUM (MATCH_MP_TAC o MATCH_MP FSEXPAUX_MAP_SOME_INV') THEN
       REWRITE_TAC[sexppair_SOME; FORALL_PAIR_THM; PAIR_EQ] THEN
       REPEAT STRIP_TAC THEN RVEQ_TAC THEN
       RULE_ASSUM_TAC (REWRITE_RULE[odestSEXSTR_SOME; PAIR_EQ]) THEN
       REPEAT (FIRST_X_ASSUM (STRIP_ASSUME_TAC o check (is_conj o concl))) THEN
       RVEQ_TAC THEN SIMP_NOASM[] THEN REPEAT CONJ_TAC THEN
       ASM_SMT_TAC ths);;

let FSEXPAUX_expsexp_sexpexp0 = prove
 (`!s e. sexpexp s = SOME e ==> expsexp e = s`,
  MATCH_MP_TAC sexpexp_ind THEN
  FSEXPAUX_PARSE_CASES_TAC sexpexp_def []
    (FSEXPAUX_ENC_FIN_TAC [expsexp_def] [patsexp_sexppat]));;

let expsexp_sexpexp = prove
 (`(sexpexp s = SOME e <=> expsexp e = s) /\
   (SOME e = sexpexp s <=> expsexp e = s)`,
  SMT_TAC[FSEXPAUX_expsexp_sexpexp0; sexpexp_expsexp]);;

(* one level of a list-of-tuples inverse: the element parsers decomposed  *)

let FSEXPAUX_LIST_INV_TAC : tactic =
  FIRST_ASSUM (MATCH_MP_TAC o MATCH_MP FSEXPAUX_MAP_SOME_INV') THEN
  REWRITE_TAC[sexppair_SOME; sexplist_SOME; FORALL_PAIR_THM; PAIR_EQ] THEN
  REPEAT STRIP_TAC THEN RVEQ_TAC THEN
  RULE_ASSUM_TAC (REWRITE_RULE[odestSEXSTR_SOME; PAIR_EQ]) THEN
  REPEAT (FIRST_X_ASSUM (STRIP_ASSUME_TAC o check (is_conj o concl))) THEN
  RVEQ_TAC THEN SIMP_NOASM[o_THM];;

let FSEXPAUX_type_defsexp_sexptype_def0 = prove
 (`sexptype_def s = SOME x ==> type_defsexp x = s`,
  REWRITE_TAC[sexptype_def_def; type_defsexp_def; o_THM; sexplist_SOME] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[listsexp_11] THEN
  FSEXPAUX_LIST_INV_TAC THEN CONJ_TAC THEN FSEXPAUX_LIST_INV_TAC THEN
  FSEXPAUX_LIST_INV_TAC THEN ASM_SMT_TAC[typesexp_sexptype]);;

let type_defsexp_sexptype_def = prove
 (`(sexptype_def s = SOME x <=> type_defsexp x = s) /\
   (SOME x = sexptype_def s <=> type_defsexp x = s)`,
  SMT_TAC[FSEXPAUX_type_defsexp_sexptype_def0; sexptype_def_type_defsexp]);;

let FSEXPAUX_decsexp_sexpdec0 = prove
 (`!s d. sexpdec s = SOME d ==> decsexp d = s`,
  MATCH_MP_TAC sexpdec_ind THEN
  FSEXPAUX_PARSE_CASES_TAC sexpdec_def
    [expsexp_sexpexp; patsexp_sexppat; type_defsexp_sexptype_def]
    (FSEXPAUX_ENC_FIN_TAC [decsexp_def]
       [expsexp_sexpexp; typesexp_sexptype]));;

let decsexp_sexpdec = prove
 (`(sexpdec s = SOME d <=> decsexp d = s) /\
   (SOME d = sexpdec s <=> decsexp d = s)`,
  SMT_TAC[FSEXPAUX_decsexp_sexpdec0; sexpdec_decsexp]);;

(* valid sexps *)

(* the validity of a symbol literal, by evaluation (HOL4: EVAL_TAC) *)

let FSEXPAUX_VALID_SYM_CONV : conv = fun tm ->
  let is_lit t = try (ignore(dest_string t); true) with Failure _ -> false in
  let ok = (try let f,x = dest_comb tm in
                (fst(dest_const f) = "valid_symbol" && is_lit x) ||
                (fst(dest_const f) = "valid_sexp" &&
                 (let g,y = dest_comb x in fst(dest_const g) = "SX_SYM" && is_lit y))
            with Failure _ -> false) in
  if not ok then failwith "FSEXPAUX_VALID_SYM_CONV" else
  let th = (REWRITE_CONV[valid_sexp_def; valid_symbol_def; ALL;
              valid_first_symchar_def; valid_symchar_def; isGraph_def;
              isPrint_def; isSpace_def; isDigit_def; IN_INSERT; NOT_IN_EMPTY;
              CHAR_EQ_THM; ORD_DEF; BITVAL_CLAUSES; LSTRAUX_ORD_CHR_MOD] THENC
            NUM_REDUCE_CONV THENC REWRITE_CONV[]) tm in
  if rhs(concl th) = `T` || rhs(concl th) = `F` then th
  else failwith "FSEXPAUX_VALID_SYM_CONV";;

let FSEXPAUX_VALID_SYM_TAC : tactic =
  CONV_TAC(DEPTH_CONV FSEXPAUX_VALID_SYM_CONV) THEN REWRITE_TAC[];;

let SEXSTR_valid = prove
 (`valid_sexp (SEXSTR s)`,
  REWRITE_TAC[SEXSTR_def; valid_sexp_def; EVERY_isPrint_encode_control]);;
let _ = cake_add_simps [SEXSTR_valid];;

let listsexp_valid = prove
 (`!ls. ALL valid_sexp ls ==> valid_sexp (listsexp ls)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[listsexp_thm; ALL] THEN
  FSEXPAUX_VALID_SYM_TAC THEN SIMP[]);;

(* the same as an equation, for rewriting *)

let FSEXPAUX_valid_listsexp = prove
 (`!ls. valid_sexp (listsexp ls) <=> ALL valid_sexp ls`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[listsexp_thm; ALL] THEN
  FSEXPAUX_VALID_SYM_TAC THEN ASM_REWRITE_TAC[valid_sexp_def]);;

let idsexp_valid = prove
 (`!i. valid_sexp (idsexp i)`,
  MATCH_MP_TAC id_INDUCT THEN
  REWRITE_TAC[idsexp_def; FSEXPAUX_valid_listsexp; ALL] THEN
  FSEXPAUX_VALID_SYM_TAC THEN SIMP[]);;
let _ = cake_add_simps [idsexp_valid];;

let typesexp_valid = prove
 (`!t. valid_sexp (typesexp t)`,
  MATCH_MP_TAC typesexp_ind THEN
  REWRITE_TAC[typesexp_def; FSEXPAUX_valid_listsexp; ALL] THEN
  FSEXPAUX_VALID_SYM_TAC THEN
  SIMP[ALL_MAP; GSYM ALL_MEM] THEN ASM_SIMP_TAC[]);;
let _ = cake_add_simps [typesexp_valid];;

let litsexp_valid = prove
 (`!l. valid_sexp (litsexp l)`,
  GEN_TAC THEN CASES_ON `l:lit` THEN REWRITE_TAC[litsexp_def] THEN
  TRY COND_CASES_TAC THEN
  REWRITE_TAC[FSEXPAUX_valid_listsexp; ALL] THEN FSEXPAUX_VALID_SYM_TAC THEN
  SIMP[]);;
let _ = cake_add_simps [litsexp_valid];;

let optsexp_valid = prove
 (`!x. (!y. x = SOME y ==> valid_sexp y) ==> valid_sexp (optsexp x)`,
  GEN_TAC THEN CASES_ON `x:simpleSexp_sexp option` THEN
  REWRITE_TAC[optsexp_def; FSEXPAUX_valid_listsexp; ALL] THEN
  FSEXPAUX_VALID_SYM_TAC THEN SIMP[]);;

let patsexp_valid = prove
 (`!p. valid_sexp (patsexp p)`,
  MATCH_MP_TAC patsexp_ind THEN
  REWRITE_TAC[patsexp_def; FSEXPAUX_valid_listsexp; ALL] THEN
  FSEXPAUX_VALID_SYM_TAC THEN
  SIMP[ALL_MAP; GSYM ALL_MEM] THEN REPEAT STRIP_TAC THEN
  TRY (MATCH_MP_TAC optsexp_valid THEN SIMP[] THEN REPEAT STRIP_TAC THEN
       RVEQ_TAC THEN SIMP[] THEN NO_TAC) THEN
  ASM_SIMP_TAC[]);;
let _ = cake_add_simps [patsexp_valid];;

let type_defsexp_valid = prove
 (`!t. valid_sexp (type_defsexp t)`,
  REWRITE_TAC[type_defsexp_def; o_THM; FSEXPAUX_valid_listsexp; ALL_MAP;
              GSYM ALL_MEM; FORALL_PAIR_THM] THEN
  SIMP[o_THM; FSEXPAUX_valid_listsexp; ALL_MAP; GSYM ALL_MEM; FORALL_PAIR_THM]);;
let _ = cake_add_simps [type_defsexp_valid];;

let valid_sexp_prim_typesexp = prove
 (`!t. valid_sexp (prim_typesexp t)`,
  GEN_TAC THEN CASES_ON `t:prim_type` THEN
  FSEXPAUX_SPLIT_TYPES_TAC [`:word_size`] THEN
  REWRITE_TAC[prim_typesexp_def] THEN FSEXPAUX_VALID_SYM_TAC);;
let _ = cake_add_simps [valid_sexp_prim_typesexp];;

let valid_sexp_arithsexp = prove
 (`valid_sexp (arithsexp a)`,
  CASES_ON `a:arith` THEN REWRITE_TAC[arithsexp_def] THEN FSEXPAUX_VALID_SYM_TAC);;
let _ = cake_add_simps [valid_sexp_arithsexp];;

let valid_sexp_logsexp = prove
 (`valid_sexp (logsexp a)`,
  CASES_ON `a:lop` THEN REWRITE_TAC[logsexp_def] THEN FSEXPAUX_VALID_SYM_TAC);;
let _ = cake_add_simps [valid_sexp_logsexp];;

let FSEXPAUX_valid_testsexp = prove
 (`valid_sexp (testsexp t)`,
  CASES_ON `t:test` THEN FSEXPAUX_SPLIT_TYPES_TAC [`:opb`] THEN
  REWRITE_TAC[testsexp_def] THEN FSEXPAUX_VALID_SYM_TAC);;

let opsexp_valid = prove
 (`!op. valid_sexp (opsexp op)`,
  GEN_TAC THEN CASES_ON `op:op` THEN
  FSEXPAUX_SPLIT_TYPES_TAC [`:word_size`; `:shift`; `:thunk_op`; `:thunk_mode`] THEN
  REWRITE_TAC[opsexp_def; encode_thunk_mode_def; valid_sexp_def] THEN
  FSEXPAUX_VALID_SYM_TAC THEN
  REWRITE_TAC[SEXSTR_valid; valid_sexp_arithsexp; valid_sexp_prim_typesexp;
              FSEXPAUX_valid_testsexp]);;
let _ = cake_add_simps [opsexp_valid];;

let locnsexp_valid = prove
 (`!p. valid_sexp (locnsexp p)`,
  GEN_TAC THEN CASES_ON `p:locn` THEN
  REWRITE_TAC[locnsexp_def; FSEXPAUX_valid_listsexp; MAP; ALL] THEN
  FSEXPAUX_VALID_SYM_TAC THEN REWRITE_TAC[valid_sexp_def]);;
let _ = cake_add_simps [locnsexp_valid];;

let locssexp_valid = prove
 (`!l. valid_sexp (locssexp l)`,
  GEN_TAC THEN CASES_ON `l:locs` THEN
  REWRITE_TAC[locssexp_def; FSEXPAUX_valid_listsexp; MAP; ALL; locnsexp_valid]);;
let _ = cake_add_simps [locssexp_valid];;

let expsexp_valid = prove
 (`!e. valid_sexp (expsexp e)`,
  MATCH_MP_TAC expsexp_ind THEN
  REWRITE_TAC[expsexp_def; FSEXPAUX_valid_listsexp; ALL; valid_sexp_def] THEN
  FSEXPAUX_VALID_SYM_TAC THEN
  SIMP[ALL_MAP; GSYM ALL_MEM; FORALL_PAIR_THM; o_THM] THEN REPEAT STRIP_TAC THEN
  TRY (MATCH_MP_TAC optsexp_valid THEN SIMP[] THEN REPEAT STRIP_TAC THEN
       RVEQ_TAC THEN SIMP[o_THM] THEN NO_TAC) THEN
  ASM_MESON_TAC[]);;
let _ = cake_add_simps [expsexp_valid];;

let decsexp_valid = prove
 (`!d. valid_sexp (decsexp d)`,
  MATCH_MP_TAC decsexp_ind THEN
  REWRITE_TAC[decsexp_def; FSEXPAUX_valid_listsexp; ALL; valid_sexp_def] THEN
  FSEXPAUX_VALID_SYM_TAC THEN
  SIMP[ALL_MAP; GSYM ALL_MEM; FORALL_PAIR_THM; o_THM]);;
let _ = cake_add_simps [decsexp_valid];;
