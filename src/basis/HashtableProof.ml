(* ========================================================================= *)
(* HashtableProof: port of HOL4 basis/HashtableProofScript.sml (CakeML      *)
(* v3479).  Proof of the hashtable module: the invariant of a hash table    *)
(* (an array of mlmap buckets, each holding the keys that hash to its       *)
(* index) and the specifications of initBuckets, empty, staticInsert,       *)
(* insertList, toAscList, doubleCapacity, insert, lookup, delete and clear. *)
(*                                                                           *)
(* Every definition and theorem of the script, in its order, with HOL4's    *)
(* statements; the specifications with the CF tools (cfTacticsLib, xcf_lib, *)
(* cfLetAutoLib) step by step as in HOL4.                                    *)
(* Notation: HOL4's star on heap predicates is STAR, its ampersand and cond *)
(* are set_sep_cond, emp is set_sep_emp; REF and ARRAY are cf_REF (infix    *)
(* ~~>) and cf_ARRAY; NUM, BOOL, INT are ml_NUM, ml_BOOL, ml_INT; EVERY is  *)
(* ALL, LIST_REL is ALL2, FOLDR f e l is ITLIST f l e, ++ is APPEND, () is   *)
(* one, f |+ (k,v), f |++ l and f \\ k are FUPDATE, FUPDATE_LIST and         *)
(* fdomsub (infixes), FUNION is prefix.  The mlmap functions are mlmap_lookup *)
(* mlmap_insert, mlmap_delete, mlmap_union, mlmap_empty, mlmap_null,        *)
(* mlmap_toAscList, mlmap_to_fmap (doc/names.tsv); map_ok and cmp_of keep   *)
(* their names.  HOL4's REF_NUM, REF_ARRAY and HASHTABLE are                *)
(* HashtableProof_REF_NUM, HashtableProof_REF_ARRAY and                     *)
(* HashtableProof_HASHTABLE (TextIOProof has its own REF_NUM).              *)
(* HOL4's case names (cake_hol4_case_names).  Each specification is        *)
(* registered for xapp with cf_save_spec (HOL4's theory and name).          *)
(* Local workarounds, each commented at its place (differences              *)
(* from HOL4): K1 QCASES_ON of a bound variable after X_GEN_TAC; K2 the     *)
(* terms of QCASES_ON and QBY annotated where HOL4 finds the subterm in the *)
(* goal; K3 MULT_SYM for HOL4's MUL_CANON_CONV; K4 MapProg's certificates   *)
(* have the type variables K and A (HOL4: the goal's 'a and 'b):            *)
(* HASH1AUX_map_spec instantiates them for xapp_spec, and the invariant     *)
(* witnesses follow the kit's existential order; K5 the two witnesses of   *)
(* the Int mod certificate swapped; K6 vacuous binders of tactic           *)
(* quotations typed.  Documented differences of the kit: NOT_ss opt-in,     *)
(* GENLIST_NUMERALS (LISTAUX_list_of_seq_1), HOL4's integer srw_ss fragment *)
(* (INT_OF_NUM_MUL), EVAL_TAC as simplification (INT_MOD), ASSUME_TAC of a  *)
(* theorem with free variables (MP_TAC THEN DISCH_TAC), fs keeping T       *)
(* assumptions (the pops of list_union_empty_maps).  The variables that    *)
(* HOL4's goals name size' and length' are size and length here.  Helpers: *)
(* HASH1AUX_map_spec, HASH1AUX_sort_vars (HOL4's sort_vars).                 *)
(* ========================================================================= *)

needs "misc/misc.ml";;
needs "hol4/comparison.ml";;
needs "basis/pure/mlmap.ml";;
needs "translator/ml_translator.ml";;
needs "basis/mlbasicsProg.ml";;
needs "basis/mlbasicsProg_part2.ml";;
needs "basis/ArrayProg.ml";;
needs "basis/ArrayProof.ml";;
needs "basis/ListProg.ml";;
needs "basis/ListProg_part2.ml";;
needs "basis/MapProg.ml";;
needs "basis/HashtableProg.ml";;
needs "translator/ml_translatorLib.ml";;
needs "translator/ml_progLib.ml";;
needs "characteristic/cfHeapsBase.ml";;
needs "characteristic/cfHeaps.ml";;
needs "characteristic/cfTacticsBaseLib.ml";;
needs "characteristic/cfTacticsLib.ml";;
needs "characteristic/cfLetAuto.ml";;
needs "characteristic/cfLetAutoLib.ml";;
needs "characteristic/cfMain.ml";;
needs "characteristic/xcf_lib.ml";;

type_invention_error := true;;

cake_hol4_case_names ();;

translation_extends "HashtableProg";;

(* HOL4: val hashtable_st = get_ml_prog_state() *)
let hashtable_st = get_ml_prog_state ();;

(* ------------------------------------------------------------------------- *)
(* The invariant (HOL4 comments: the union of each bucket is the heap; the   *)
(* vlv list contains the buckets; each bucket only contains keys that hash   *)
(* there)                                                                    *)
(* ------------------------------------------------------------------------- *)

let hash_key_set_def = cake_def
  `hash_key_set (hf:A->num) length idx = {k' | hf k' MOD length = idx}`;;

let bucket_ok_def = cake_def
  `bucket_ok (b:(A,B)map) hf idx length <=>
     !k v. mlmap_lookup b k = SOME v ==> k IN hash_key_set hf length idx`;;

let buckets_empty_def = cake_def
  `buckets_empty (bs:((A,B)map)list) <=>
     MAP mlmap_to_fmap bs = REPLICATE (LENGTH bs) FEMPTY`;;

let buckets_to_fmap_def = cake_def
  `buckets_to_fmap (xs:((A,B)map)list) =
     alist_to_fmap (FLAT (MAP mlmap_toAscList xs))`;;

let list_union_def = cake_def
  `(list_union [x:(A,B)map] = x) /\
   (list_union (CONS x xs) = mlmap_union x (list_union xs))`;;

let buckets_ok_def = cake_def
  `buckets_ok (bs:((A,B)map)list) hf <=>
     !i. i < LENGTH bs ==> bucket_ok (EL i bs) hf i (LENGTH bs)`;;

let hashtable_inv_def = cake_def
  `hashtable_inv (a:A->v->bool) (b:B->v->bool) (hf:A->num) cmp (h:(A,B)fmap) vlv <=>
     ?buckets.
       h = mlmap_to_fmap (list_union buckets) /\
       buckets_ok buckets hf /\
       ~(0 = LENGTH vlv) /\
       ALL2 (MAP_TYPE a b) buckets vlv /\
       ALL map_ok buckets /\
       ALL (\t. cmp_of t = cmp) buckets`;;

let HashtableProof_REF_NUM_def = cake_def
  `HashtableProof_REF_NUM loc n =
     SEP_EXISTS v. cf_REF loc v STAR set_sep_cond (ml_NUM n v)`;;

let HashtableProof_REF_ARRAY_def = cake_def
  `HashtableProof_REF_ARRAY loc arr content =
     cf_REF loc arr STAR cf_ARRAY arr content`;;

let HashtableProof_HASHTABLE_def = cake_def
  `HashtableProof_HASHTABLE (a:A->v->bool) (b:B->v->bool) hf cmp (h:(A,B)fmap) v =
     SEP_EXISTS ur ar hfv vlv arr cmpv heuristic_size.
       set_sep_cond (v = Conv hashtable_con_stamp [ur; ar; hfv; cmpv] /\
                     (a --> ml_NUM) hf hfv /\
                     (a --> a --> ORDERING_TYPE) cmp cmpv /\
                     TotOrd cmp /\
                     hashtable_inv a b hf cmp h vlv) STAR
       HashtableProof_REF_NUM ur heuristic_size STAR
       HashtableProof_REF_ARRAY ar arr vlv`;;

(* ------------------------------------------------------------------------- *)
(* Specifications and lemmas (HOL4's order)                                  *)
(* ------------------------------------------------------------------------- *)

let hashtable_initBuckets_spec = prove
 (`!(a:A->v->bool) (b:B->v->bool) n nv cmp cmpv.
    (a --> a --> ORDERING_TYPE) cmp cmpv /\
    ml_NUM n nv ==>
      cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
        Hashtable_initBuckets_v [nv; cmpv]
        set_sep_emp
        (POSTv ar. SEP_EXISTS mpv. set_sep_cond (MAP_TYPE a b (mlmap_empty cmp) mpv) STAR
                                   cf_ARRAY ar (REPLICATE n mpv))`,
  REPEAT STRIP_TAC THEN
  xcf_with_def (ml_prog_fetch "Hashtable_initBuckets_v_def") THEN
  xlet "POSTv r1. set_sep_cond (MAP_TYPE a b (mlmap_empty cmp) r1)" THENL
   [xapp THEN SIMP[ARITH_ss]; ALL_TAC] THEN
  xapp_spec array_alloc_spec THEN
  xsimpl THEN
  ASM_EXISTS_TAC THEN
  SIMP[ARITH_ss] THEN
  ASM_EXISTS_TAC THEN
  SIMP[ARITH_ss]);;
let _ = cf_save_spec "HashtableProof" "hashtable_initBuckets_spec" hashtable_initBuckets_spec;;

let buckets_ok_empty = prove
 (`!n (cmp:A->A->ordering) (hf:A->num). TotOrd cmp ==>
     buckets_ok (REPLICATE n (mlmap_empty cmp:(A,B)map)) hf`,
  REPEAT STRIP_TAC THEN
  RFS[ARITH_ss; EL_REPLICATE; TotOrder_imp_good_cmp; buckets_ok_def; bucket_ok_def;
      mlmap_empty_thm; empty_thm; mlmap_lookup_thm; lookup_thm; flookup_thm]);;

let list_union_cmp_of = prove
 (`!(cmp:A->A->ordering) (h:(A,B)map) t.
    ALL (\t. cmp_of t = cmp) (CONS h t) /\
    ALL map_ok (CONS h t) ==>
      cmp_of (list_union (CONS h t)) = cmp`,
  REPEAT STRIP_TAC THEN
  QINDUCT_ON_TERM "CONS h t" THENL
   [SIMP[ARITH_ss];
    REPEAT STRIP_TAC THEN QCASES_ON "t" THENL
     [RFS[ARITH_ss; list_union_def];
      RFS[ARITH_ss; list_union_def] THEN
      QCASES_ON "h'" THEN
      QCASES_ON "list_union (CONS h'' t')" THEN
      RFS[ARITH_ss; ALL; mlmap_union_def; cmp_of_def]]]);;

let list_union_map_ok = prove
 (`!(cmp:A->A->ordering) (h:(A,B)map) t.
    ALL (\t. cmp_of t = cmp) (CONS h t) /\
    ALL map_ok (CONS h t) ==>
      map_ok (list_union (CONS h t))`,
  REPEAT STRIP_TAC THEN
  QINDUCT_ON_TERM "CONS h t" THENL
   [SIMP[ARITH_ss];
    REPEAT STRIP_TAC THEN
    QCASES_ON "t = []" THEN
    RW[ARITH_ss] THEN
    RFS[ARITH_ss; ALL; list_union_def] THEN
    QCASES_ON "t" THENL
     [RFS[ARITH_ss];
      SIMP[ARITH_ss; list_union_def] THEN
      IMP_RES_TAC list_union_cmp_of THEN
      FS[ARITH_ss] THEN
      IMP_RES_TAC mlmap_union_thm THEN
      FS[ARITH_ss]]]);;
let list_union_thm = prove
 (`!(cmp:A->A->ordering).
    ALL (\t. cmp_of t = cmp) (CONS (h:(A,B)map) t) /\
    ALL map_ok (CONS h t) ==>
      map_ok (list_union (CONS h t)) /\
      cmp_of (list_union (CONS h t)) = cmp /\
      (t = [] ==> mlmap_to_fmap (list_union (CONS h t)) = mlmap_to_fmap h) /\
      (~(t = []) ==> mlmap_to_fmap (list_union (CONS h t)) =
                     FUNION (mlmap_to_fmap h) (mlmap_to_fmap (list_union t)))`,
  REPEAT STRIP_TAC THENL
   [RFS[ARITH_ss; ALL; list_union_map_ok];
    RFS[ARITH_ss; ALL; list_union_cmp_of];
    RW[ARITH_ss] THEN RFS[ARITH_ss; list_union_def];
    QCASES_ON "t" THENL
     [RFS[ARITH_ss];
      SIMP[ARITH_ss; list_union_def] THEN
      QBY "ALL map_ok (CONS h' t')" (IMP_RES_TAC ALL THEN FS[ARITH_ss]) THEN
      QBY "ALL (\\t. cmp_of t = cmp) (CONS h' t')" (IMP_RES_TAC ALL THEN FS[ARITH_ss]) THEN
      IMP_RES_TAC list_union_cmp_of THEN
      IMP_RES_TAC list_union_map_ok THEN
      IMP_RES_TAC mlmap_union_thm THEN
      FS[ARITH_ss]]]);;

let list_union_empty_maps = prove
 (`!(cmp:A->A->ordering).
    ALL ((=) (mlmap_empty cmp)) (CONS (h:(A,B)map) t) /\
    ALL (\t. cmp_of t = cmp) (CONS h t) /\
    ALL map_ok (CONS h t) ==>
      mlmap_to_fmap (list_union (CONS h t)) = FEMPTY`,
  REPEAT STRIP_TAC THEN
  QINDUCT_ON_TERM "CONS h t" THENL
   [SIMP[ARITH_ss];
    REPEAT STRIP_TAC THEN
    QCASES_ON "t = []" THENL
     [RW[ARITH_ss] THEN
      RFS[ARITH_ss; ALL; list_union_def] THEN
      REPLICATE_TAC 2 (POP_ASSUM (K ALL_TAC)) THEN
      HOL4_RVEQ_TAC THEN
      SIMP[ARITH_ss; mlmap_empty_thm];
      IMP_RES_TAC list_union_thm THEN
      FS[ARITH_ss] THEN
      QCASES_ON "t" THENL
       [RFS[ARITH_ss];
        FS[ARITH_ss] THEN
        RFS[ARITH_ss; ALL] THEN
        (* kit: HOL4 pops 12 assumptions here (ntac 12 (pop_assum kall_tac)); *)
        (* the kit drops the T assumptions that HOL4's fs keeps, so its count  *)
        (* differs: 7 pops leave the facts that rveq and simp use              *)
        REPLICATE_TAC 7 (POP_ASSUM (K ALL_TAC)) THEN
        HOL4_RVEQ_TAC THEN
        SIMP[ARITH_ss; mlmap_empty_thm]]]]);;

let lookup_union_left_none = prove
 (`!(m1:(A,B)map) m2.
    map_ok m1 /\
    map_ok m2 /\
    cmp_of m1 = cmp_of m2 /\
    mlmap_lookup m1 k = NONE ==>
      mlmap_lookup m2 k = mlmap_lookup (mlmap_union m1 m2) k`,
  (* kit K1: QCASES_ON takes no bound variable (HOL4's Cases_on frees it) *)
  X_GEN_TAC `m1:(A,B)map` THEN QCASES_ON "m1" THEN
  X_GEN_TAC `m2:(A,B)map` THEN QCASES_ON "m2" THEN
  STRIP_TAC THEN
  IMP_RES_TAC mlmap_union_thm THEN
  IMP_RES_TAC mlmap_lookup_thm THEN
  RES_TAC THEN
  RFS[ARITH_ss; mlmap_lookup_thm] THEN
  RFS[ARITH_ss; FLOOKUP_FUNION]);;

let lookup_union_right_none = prove
 (`!(m1:(A,B)map) m2.
    map_ok m1 /\
    map_ok m2 /\
    cmp_of m1 = cmp_of m2 /\
    mlmap_lookup m2 k = NONE ==>
      mlmap_lookup m1 k = mlmap_lookup (mlmap_union m1 m2) k`,
  (* kit K1: QCASES_ON takes no bound variable (HOL4's Cases_on frees it) *)
  REPEAT GEN_TAC THEN
  QCASES_ON "m2" THEN
  QCASES_ON "m1" THEN
  STRIP_TAC THEN
  QBY "map_ok (mlmap_union (Map f' b') (Map f b))" (IMP_RES_TAC mlmap_union_thm) THEN
  QBY "mlmap_to_fmap (mlmap_union (Map f' b') (Map f b)) =
       FUNION (mlmap_to_fmap (Map f' b')) (mlmap_to_fmap (Map f b))"
    (IMP_RES_TAC mlmap_union_thm THEN RFS[ARITH_ss]) THEN
  RFS[ARITH_ss; mlmap_lookup_thm] THEN
  RFS[ARITH_ss; FLOOKUP_FUNION] THEN
  CASE_TAC THEN
  IMP_RES_TAC mlmap_lookup_thm THEN
  RES_TAC THEN
  RFS[ARITH_ss]);;
let lookup_list_union_none = prove
 (`!(xs:((A,B)map)list).
    ALL (\m. mlmap_lookup m k = NONE) xs /\ ~(xs = []) /\
    ALL map_ok xs /\
    ALL (\t. cmp_of t = cmp) xs ==>
      mlmap_lookup (list_union xs) k = NONE`,
  HOL4_INDUCT_TAC THENL
   [RFS[ARITH_ss];
    REPEAT STRIP_TAC THEN
    IMP_RES_TAC list_union_thm THEN
    SIMP[ARITH_ss; mlmap_lookup_thm] THEN
    QCASES_ON "xs = []" THENL
     [FS[ARITH_ss] THEN
      RFS[ARITH_ss; mlmap_lookup_thm];
      FS[ARITH_ss] THEN
      RES_TAC THEN
      QCASES_ON "xs" THENL
       [RFS[ARITH_ss];
        QBY "map_ok (list_union (CONS h' t))"
          (RW[ARITH_ss] THEN IMP_RES_TAC list_union_thm THEN FS[ARITH_ss; LENGTH_NIL]) THEN
        IMP_RES_TAC mlmap_lookup_thm THEN
        SIMP[ARITH_ss; FLOOKUP_FUNION] THEN
        QCASES_ON "FLOOKUP (mlmap_to_fmap h) k = NONE" THENL
         [RFS[ARITH_ss];
          RFS[ARITH_ss]]]]]);;
let to_fmap_list_union_APPEND = prove
 (`!(xs:((A,B)map)list) ys. ~(xs = []) /\ ~(ys = []) /\
    ALL map_ok (APPEND xs ys) /\
    ALL (\t. cmp_of t = cmp) (APPEND xs ys) ==>
      mlmap_to_fmap (list_union (APPEND xs ys)) =
      FUNION (mlmap_to_fmap (list_union xs)) (mlmap_to_fmap (list_union ys))`,
  HOL4_INDUCT_TAC THENL [RFS[ARITH_ss]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  QCASES_ON "xs" THEN
  RFS[ARITH_ss] THENL
   [QCASES_ON "ys" THENL
     [RFS[ARITH_ss];
      QBY "map_ok (list_union (CONS h' t))" (RFS[ARITH_ss; list_union_map_ok]) THEN
      QBY "cmp_of (list_union (CONS h' t)) = cmp" (RFS[ARITH_ss; list_union_cmp_of]) THEN
      RFS[ARITH_ss; list_union_def; mlmap_union_thm]];
    RFS[ARITH_ss; list_union_def] THEN
    QBY "map_ok (list_union (CONS h' t))" (RFS[ARITH_ss; list_union_map_ok]) THEN
    QBY "cmp_of (list_union (CONS h' t)) = cmp" (RFS[ARITH_ss; list_union_cmp_of]) THEN
    QBY "map_ok (list_union (CONS h' (APPEND t ys)))" (RFS[ARITH_ss; list_union_map_ok]) THEN
    QBY "cmp_of (list_union (CONS h' (APPEND t ys))) = cmp" (RFS[ARITH_ss; list_union_cmp_of]) THEN
    RFS[ARITH_ss; mlmap_union_thm; FUNION_ASSOC]]);;
let lookup_list_union_append_eq_right = prove
 (`!(xs:((A,B)map)list) ys (cmp:A->A->ordering).
    ALL map_ok (APPEND xs ys) /\
    ALL (\t. cmp_of t = cmp) (APPEND xs ys) /\
    ALL (\m. mlmap_lookup m k = NONE) xs /\ ~(ys = []) ==>
    mlmap_lookup (list_union (APPEND xs ys)) k = mlmap_lookup (list_union ys) k`,
  HOL4_INDUCT_TAC THEN
  REPEAT STRIP_TAC THENL [SIMP[ARITH_ss]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  RFS[ARITH_ss; list_union_def] THEN
  QCASES_ON "xs" THENL
   [RES_TAC THEN
    RFS[ARITH_ss] THEN RW[ARITH_ss] THEN
    QCASES_ON "ys" THENL
     [RFS[ARITH_ss];
      RFS[ARITH_ss; list_union_def] THEN
      RW[ARITH_ss] THEN
      QBY "ALL (\\t. cmp_of t = cmp_of h) (CONS h' t)" (IMP_RES_TAC ALL THEN RFS[ARITH_ss]) THEN
      QBY "ALL map_ok (CONS h' t)" (IMP_RES_TAC ALL) THEN
      QBY "cmp_of (list_union (CONS h' t)) = cmp_of h"
        (IMP_RES_TAC list_union_cmp_of THEN RFS[ARITH_ss]) THEN
      QBY "map_ok (list_union (CONS h' t))" (IMP_RES_TAC list_union_map_ok THEN RFS[ARITH_ss]) THEN
      RFS[ARITH_ss; lookup_union_left_none]];
    RFS[ARITH_ss; list_union_def] THEN
    RW[ARITH_ss] THEN
    QCASES_ON "ys" THENL
     [RFS[ARITH_ss];
      QBY "mlmap_lookup (list_union (CONS h' (APPEND t (CONS h'' t')))) k =
           mlmap_lookup (list_union (CONS h'' t')) k" RES_TAC THEN
      RW[ARITH_ss] THEN
      QBY "ALL (\\t. cmp_of t = cmp_of h) (CONS h' (APPEND t (CONS h'' t')))"
        (IMP_RES_TAC ALL THEN RFS[ARITH_ss; ALL_APPEND]) THEN
      QBY "ALL map_ok (CONS h' (APPEND t (CONS h'' t')))"
        (IMP_RES_TAC ALL THEN RFS[ARITH_ss; ALL_APPEND]) THEN
      QBY "cmp_of (list_union (CONS h' (APPEND t (CONS h'' t')))) = cmp_of h"
        (IMP_RES_TAC list_union_cmp_of THEN RFS[ARITH_ss]) THEN
      QBY "map_ok (list_union (CONS h' (APPEND t (CONS h'' t'))))"
        (IMP_RES_TAC list_union_map_ok THEN RFS[ARITH_ss]) THEN
      QCASES_ON "list_union (CONS h' (APPEND t (CONS h'' t')))" THEN
      IMP_RES_TAC lookup_union_left_none THEN
      FS[ARITH_ss]]]);;

let lookup_list_union_append_eq_left = prove
 (`!(xs:((A,B)map)list) ys (cmp:A->A->ordering).
    ALL map_ok (APPEND xs ys) /\
    ALL (\t. cmp_of t = cmp) (APPEND xs ys) /\
    ALL (\m. mlmap_lookup m k = NONE) ys /\ ~(xs = []) ==>
    mlmap_lookup (list_union (APPEND xs ys)) k = mlmap_lookup (list_union xs) k`,
  REPEAT STRIP_TAC THEN
  RFS[ARITH_ss] THEN
  QBY "ALL (\\t. cmp_of t = cmp) (APPEND xs ys)" (RFS[ARITH_ss; ALL_APPEND]) THEN
  QBY "ALL map_ok (APPEND xs ys)" (RFS[ARITH_ss; ALL_APPEND]) THEN
  QBY "map_ok (list_union xs)"
    (QCASES_ON "xs" THENL [RFS[ARITH_ss]; RFS[ARITH_ss; list_union_map_ok]]) THEN
  QBY "cmp_of (list_union xs) = cmp"
    (QCASES_ON "xs" THENL [RFS[ARITH_ss]; RFS[ARITH_ss; list_union_cmp_of]]) THEN
  QBY "map_ok (list_union (APPEND xs ys))"
    (QCASES_ON "APPEND xs ys" THENL
      [RFS[ARITH_ss]; IMP_RES_TAC list_union_map_ok THEN RFS[ARITH_ss]]) THEN
  RFS[ARITH_ss; mlmap_lookup_thm] THEN RW[ARITH_ss] THEN
  QCASES_ON "ys" THENL
   [RFS[ARITH_ss];
    RFS[ARITH_ss; to_fmap_list_union_APPEND] THEN
    QCASES_ON "FLOOKUP (mlmap_to_fmap (list_union xs)) k" THENL
     [RFS[ARITH_ss; FLOOKUP_FUNION] THEN
      QBY "map_ok (list_union (CONS h t))" (RFS[ARITH_ss; list_union_map_ok]) THEN
      RFS[ARITH_ss; GSYM mlmap_lookup_thm] THEN
      RFS[ARITH_ss; lookup_list_union_none];
      RFS[ARITH_ss; FLOOKUP_FUNION]]]);;

let lookup_list_union_append_eq_mid = prove
 (`!(xs:((A,B)map)list) ys (cmp:A->A->ordering).
    ALL map_ok (APPEND (APPEND xs [b]) ys) /\
    ALL (\t. cmp_of t = cmp) (APPEND (APPEND xs [b]) ys) /\
    ALL (\m. mlmap_lookup m k = NONE) ys /\
    ALL (\m. mlmap_lookup m k = NONE) xs ==>
    mlmap_lookup (list_union (APPEND (APPEND xs [b]) ys)) k = mlmap_lookup b k`,
  RFS[ARITH_ss; lookup_list_union_append_eq_left; lookup_list_union_append_eq_right;
      list_union_def]);;

let lookup_wrong_hash_none = prove
 (`!(bs:((A,B)map)list) i.
    ~(i = hf k MOD LENGTH bs) /\
    buckets_ok bs hf /\
    i < LENGTH bs ==>
      mlmap_lookup (EL i bs) k = NONE`,
  REPEAT STRIP_TAC THEN
  QCASES_ON "mlmap_lookup (EL i bs) k" THENL
   [RFS[ARITH_ss];
    RFS[ARITH_ss; buckets_ok_def; hash_key_set_def; bucket_ok_def] THEN
    RES_TAC THEN
    RFS[ARITH_ss]]);;

let lookup_left_right_none = prove
 (`!(bs:((A,B)map)list).
    0 < LENGTH bs /\
    i = hf k MOD LENGTH bs /\
    buckets_ok bs hf ==>
      ALL (\m. mlmap_lookup m k = NONE) (TAKE i bs) /\
      ALL (\m. mlmap_lookup m k = NONE) (DROP (i + 1) bs)`,
  STRIP_TAC THEN STRIP_TAC THEN
  QBY "i < LENGTH bs" (RFS[ARITH_ss; MOD_LESS]) THEN
  (* HOL4's assume_tac of the lemma: MP_TAC THEN DISCH_TAC (its variables  *)
  (* hf and k stay fixed, as in a HOL4 assumption)                          *)
  QBY "!j. j < (i:num) ==> mlmap_lookup (EL j (TAKE i bs)) (k:A) = NONE"
    (SIMP[ARITH_ss; EL_TAKE] THEN
     MP_TAC lookup_wrong_hash_none THEN DISCH_TAC THEN
     RES_TAC THEN
     RFS[ARITH_ss]) THEN
  QBY "!j. j < LENGTH bs - (i + 1) ==> mlmap_lookup (EL j (DROP (i + 1) bs)) (k:A) = NONE"
    (RFS[ARITH_ss; EL_DROP] THEN MP_TAC lookup_wrong_hash_none THEN DISCH_TAC THEN
     RFS[ARITH_ss]) THEN
  SIMP[ARITH_ss; EVERY_EL]);;

let lookup_list_union = prove
 (`!(bs:((A,B)map)list) k i (cmp:A->A->ordering) hf.
    ~(bs = []) /\
    i = hf k MOD LENGTH bs /\
    buckets_ok bs hf /\
    ALL map_ok bs /\
    ALL (\b. cmp_of b = cmp) bs ==>
      mlmap_lookup (list_union bs) k = mlmap_lookup (EL i bs) k`,
  REPEAT STRIP_TAC THEN
  QBY "0 < LENGTH bs" (RFS[ARITH_ss; NOT_NIL_EQ_LENGTH_NOT_0]) THEN
  QBY "i < LENGTH bs" (RFS[ARITH_ss; MOD_LESS]) THEN
  QBY "i + 1 <= LENGTH bs" (RFS[ARITH_ss; MOD_LESS]) THEN
  QBY "?xs ys.
         APPEND (APPEND xs [EL i bs]) ys = bs /\\
         ALL map_ok (APPEND (APPEND xs [EL i bs]) ys) /\\
         ALL (\\m. cmp_of m = cmp) (APPEND (APPEND xs [EL i bs]) ys) /\\
         ALL (\\m. mlmap_lookup m k = NONE) xs /\\
         ALL (\\m. mlmap_lookup m k = NONE) ys"
    (QEXISTS_TAC "TAKE i bs" THEN
     QEXISTS_TAC "DROP (i+1) bs" THEN
     CONJ_TAC THENL [IMP_RES_TAC TAKE_SEG_DROP THEN FS[ARITH_ss; SEG1]; ALL_TAC] THEN
     IMP_RES_TAC lookup_left_right_none THEN
     SIMP[ARITH_ss] THEN
     SIMP[ARITH_ss; EVERY_EL; ALL; EVERY_TAKE; EVERY_DROP; ALL_APPEND] THEN
     FS[ARITH_ss; EVERY_EL]) THEN
  QBY "bs = APPEND (APPEND xs [EL i bs]) ys" (SIMP[ARITH_ss]) THEN
  QBY "mlmap_lookup (list_union (APPEND (APPEND xs [EL i bs]) ys)) k = mlmap_lookup (EL i bs) k"
    (IMP_RES_TAC lookup_list_union_append_eq_mid) THEN
  FS[ARITH_ss]);;

let replicate_every_same = prove
 (`REPLICATE n (e:A) = xs ==> ALL ((=) e) xs`,
  STRIP_TAC THEN
  RW[ARITH_ss] THEN
  RFS[ARITH_ss; EVERY_REPLICATE]);;

let replicate_empty_map_thm = prove
 (`!(cmp:A->A->ordering).
    TotOrd cmp /\
    REPLICATE n (mlmap_empty cmp:(A,B)map) = xs ==>
      ALL ((=) (mlmap_empty cmp)) xs /\
      ALL map_ok xs /\
      ALL (\t. cmp_of t = cmp) xs`,
  REPEAT STRIP_TAC THENL
   [IMP_RES_TAC replicate_every_same;
    IMP_RES_TAC replicate_every_same THEN
    RW[ARITH_ss] THEN
    RFS[ARITH_ss; EVERY_REPLICATE; mlmap_empty_thm];
    IMP_RES_TAC replicate_every_same THEN
    RW[ARITH_ss] THEN
    RFS[ARITH_ss; EVERY_REPLICATE; cmp_of_def]]);;

let hashtable_empty_spec = prove
 (`!(a:A->v->bool) (b:B->v->bool) hf hfv cmp cmpv size sizev (ar:C).
      ml_NUM size sizev /\
      (a --> ml_NUM) hf hfv /\
      (a --> a --> ORDERING_TYPE) cmp cmpv /\
      TotOrd cmp ==>
      cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
        Hashtable_empty_v [sizev; hfv; cmpv]
        set_sep_emp
        (POSTv htv. HashtableProof_HASHTABLE a b hf cmp FEMPTY htv)`,
  REPEAT STRIP_TAC THEN
  xcf_with_def (ml_prog_fetch "Hashtable_empty_v_def") THEN
  xlet_auto THENL [xsimpl; ALL_TAC] THEN
  (* HOL4's size' is size here *)
  xlet "POSTv v. set_sep_cond (ml_NUM 1 v \\/ (ml_NUM size v /\\ ml_BOOL F bv))" THENL
   [xif THEN
    xlit THEN
    xsimpl THEN
    RFS[ARITH_ss; ml_BOOL_def];
    (* the buckets array of length 1 *)
    xlet "POSTv ar. SEP_EXISTS mpv. set_sep_cond (MAP_TYPE a b (mlmap_empty cmp) mpv) STAR
                    cf_ARRAY ar (REPLICATE 1 mpv)" THENL
     [xapp THEN SIMP[ARITH_ss]; ALL_TAC] THEN
    xlet "POSTv loc. SEP_EXISTS addr arr. set_sep_cond (addr = loc) STAR
                     HashtableProof_REF_ARRAY loc arr (REPLICATE 1 mpv)" THENL
     [xref THEN
      RFS[ARITH_ss; HashtableProof_REF_ARRAY_def; HashtableProof_REF_NUM_def] THEN
      xsimpl;
      ALL_TAC] THEN
    xlet "POSTv loc. SEP_EXISTS arr. HashtableProof_REF_NUM loc 0 STAR
                     HashtableProof_REF_ARRAY addr arr (REPLICATE 1 mpv)" THENL
     [xref THEN
      RFS[ARITH_ss; HashtableProof_REF_ARRAY_def; HashtableProof_REF_NUM_def] THEN
      xsimpl;
      ALL_TAC] THEN
    xcon THEN
    RFS[ARITH_ss; HashtableProof_HASHTABLE_def; hashtable_con_stamp_def] THEN
    xsimpl THEN
    QEXISTS_TAC "REPLICATE 1 mpv" THEN
    QEXISTS_TAC "arr" THEN
    QEXISTS_TAC "0" THEN
    xsimpl THEN
    RFS[ARITH_ss; hashtable_inv_def] THEN
    QEXISTS_TAC "REPLICATE 1 (mlmap_empty cmp)" THEN
    (* kit: HOL4's simpset expands GENLIST f 1 (GENLIST_NUMERALS, not in the *)
    (* kit's simpset): LISTAUX_list_of_seq_1 is given                        *)
    REPEAT CONJ_TAC THENL
     [SIMP[ARITH_ss; REPLICATE_GENLIST; GENLIST_CONS; list_union_def; mlmap_empty_thm;
           LISTAUX_list_of_seq_1];
      SIMP[ARITH_ss; buckets_ok_empty];
      SIMP[ARITH_ss; LIST_REL_REPLICATE_same];
      RFS[ARITH_ss; EVERY_EL; HD; REPLICATE_GENLIST; GENLIST_CONS; mlmap_empty_thm; empty_thm;
          LISTAUX_list_of_seq_1];
      RFS[ARITH_ss; EVERY_EL; HD; REPLICATE_GENLIST; GENLIST_CONS; cmp_of_def;
          LISTAUX_list_of_seq_1]];
    ALL_TAC] THEN
  (* the buckets array of length size *)
  xlet "POSTv ar. SEP_EXISTS mpv. set_sep_cond (MAP_TYPE a b (mlmap_empty cmp) mpv) STAR
                  cf_ARRAY ar (REPLICATE size mpv)" THENL
   [xapp THEN SIMP[ARITH_ss]; ALL_TAC] THEN
  xlet "POSTv loc. SEP_EXISTS addr arr. set_sep_cond (addr = loc) STAR
                   HashtableProof_REF_ARRAY loc arr (REPLICATE size mpv)" THENL
   [xref THEN
    RFS[ARITH_ss; HashtableProof_REF_ARRAY_def; HashtableProof_REF_NUM_def] THEN
    xsimpl;
    ALL_TAC] THEN
  xlet "POSTv loc. SEP_EXISTS arr. HashtableProof_REF_NUM loc 0 STAR
                   HashtableProof_REF_ARRAY addr arr (REPLICATE size mpv)" THENL
   [xref THEN
    RFS[ARITH_ss; HashtableProof_REF_ARRAY_def; HashtableProof_REF_NUM_def] THEN
    xsimpl;
    ALL_TAC] THEN
  xcon THEN
  RFS[ARITH_ss; HashtableProof_HASHTABLE_def; hashtable_con_stamp_def] THEN
  xsimpl THEN
  QEXISTS_TAC "REPLICATE size mpv" THEN
  QEXISTS_TAC "arr" THEN
  QEXISTS_TAC "0" THEN
  xsimpl THEN
  RFS[ARITH_ss; hashtable_inv_def] THEN
  QEXISTS_TAC "REPLICATE size (mlmap_empty cmp)" THEN
  (* kit K2: QCASES_ON parses its term alone: the map's value type annotated *)
  REPEAT CONJ_TAC THENL
   [QCASES_ON "REPLICATE size (mlmap_empty cmp:(A,B)map)" THENL
     [RFS[ARITH_ss; ml_BOOL_def; REPLICATE_NIL]; ALL_TAC] THEN
    IMP_RES_TAC replicate_empty_map_thm THEN
    RFS[ARITH_ss; list_union_empty_maps];
    SIMP[ARITH_ss; buckets_ok_empty];
    RFS[ARITH_ss; ml_BOOL_def; REPLICATE_NIL];
    SIMP[ARITH_ss; LIST_REL_REPLICATE_same];
    QCASES_ON "REPLICATE size (mlmap_empty cmp:(A,B)map)" THENL
     [RFS[ARITH_ss; ml_BOOL_def; REPLICATE_NIL]; ALL_TAC] THEN
    IMP_RES_TAC replicate_empty_map_thm;
    QCASES_ON "REPLICATE size (mlmap_empty cmp:(A,B)map)" THENL
     [RFS[ARITH_ss; ml_BOOL_def; REPLICATE_NIL]; ALL_TAC] THEN
    IMP_RES_TAC replicate_empty_map_thm]);;
let _ = cf_save_spec "HashtableProof" "hashtable_empty_spec" hashtable_empty_spec;;

let buckets_ok_insert = prove
 (`!(buckets:((A,B)map)list) hf idx k v.
      ALL map_ok buckets /\
      buckets_ok buckets hf /\
      idx = hf k MOD LENGTH buckets ==>
        buckets_ok
          (LUPDATE (mlmap_insert (EL idx buckets) k v) idx buckets) hf`,
  REPEAT STRIP_TAC THEN
  RFS[ARITH_ss; EVERY_EL; EL_LUPDATE; buckets_ok_def; bucket_ok_def; hash_key_set_def] THEN
  REPLICATE_TAC 4 STRIP_TAC THEN
  QCASES_ON "i = hf k MOD LENGTH buckets" THEN
  RFS[ARITH_ss; mlmap_lookup_insert] THEN
  QCASES_ON "k = k'" THEN
  REPLICATE_TAC 3 (SIMP[ARITH_ss]));;

let buckets_ok_delete = prove
 (`!(buckets:((A,B)map)list) hf idx k (v:C).
      ALL map_ok buckets /\
      buckets_ok buckets hf /\
      idx = hf k MOD LENGTH buckets ==>
        buckets_ok
          (LUPDATE (mlmap_delete (EL idx buckets) k) idx buckets) hf`,
  REPEAT STRIP_TAC THEN
  RFS[ARITH_ss; EVERY_EL; EL_LUPDATE; buckets_ok_def; bucket_ok_def; hash_key_set_def] THEN
  REPLICATE_TAC 4 STRIP_TAC THEN
  QCASES_ON "i = hf k MOD LENGTH buckets" THEN
  RFS[ARITH_ss; mlmap_lookup_delete] THEN
  QCASES_ON "k = k'" THEN
  REPLICATE_TAC 3 (SIMP[ARITH_ss]));;

(* HOL4's FEMPTY_FUPDATE_EQ (not in the port's finite_map) is not needed:   *)
(* the default simpset has NOT_EQ_FEMPTY_FUPDATE                            *)
let insert_not_empty = prove
 (`!(a:C) (b:D) (mp:(A,B)map) k v.
      map_ok mp ==>
        ~(mlmap_to_fmap (mlmap_insert mp k v) = FEMPTY)`,
  RFS[ARITH_ss; mlmap_insert_thm; mlmap_to_fmap_def; insert_thm; to_fmap_def]);;

let list_rel_insert = prove
 (`ALL2 (MAP_TYPE (a:A->v->bool) (b:B->v->bool)) buckets vlv /\
   MAP_TYPE a b (mlmap_insert (EL idx buckets) k v) updMap /\
   ALL map_ok buckets /\
   idx < LENGTH buckets ==>
     ALL2 (MAP_TYPE a b)
       (LUPDATE (mlmap_insert (EL idx buckets) k v) idx buckets)
       (LUPDATE updMap idx vlv)`,
  REPEAT STRIP_TAC THEN
  RFS[ARITH_ss; EVERY_EL; LIST_REL_EL_EQN; EL_LUPDATE] THEN
  STRIP_TAC THEN
  STRIP_TAC THEN
  QCASES_ON "n = idx" THEN
  RFS[ARITH_ss; mlmap_insert_thm] THEN
  SIMP[ARITH_ss]);;

let list_rel_delete = prove
 (`ALL2 (MAP_TYPE (a:A->v->bool) (b:B->v->bool)) buckets vlv /\
   MAP_TYPE a b (mlmap_delete (EL idx buckets) k) updMap /\
   ALL map_ok buckets /\
   idx < LENGTH buckets ==>
     ALL2 (MAP_TYPE a b)
       (LUPDATE (mlmap_delete (EL idx buckets) k) idx buckets)
       (LUPDATE updMap idx vlv)`,
  REPEAT STRIP_TAC THEN
  RFS[ARITH_ss; EVERY_EL; LIST_REL_EL_EQN; EL_LUPDATE] THEN
  STRIP_TAC THEN
  STRIP_TAC THEN
  QCASES_ON "n = idx" THEN
  RFS[ARITH_ss; mlmap_delete_thm] THEN
  SIMP[ARITH_ss]);;

let every_map_ok_insert = prove
 (`!(buckets:((A,B)map)list) idx k v.
      ALL map_ok buckets /\
      idx < LENGTH buckets ==>
        ALL map_ok (LUPDATE (mlmap_insert (EL idx buckets) k v) idx buckets)`,
  REPEAT STRIP_TAC THEN
  RFS[ARITH_ss; EVERY_EL; EL_LUPDATE] THEN
  STRIP_TAC THEN
  STRIP_TAC THEN
  QCASES_ON "n = idx" THEN
  RFS[ARITH_ss; mlmap_insert_thm] THEN
  SIMP[ARITH_ss]);;

let every_map_ok_delete = prove
 (`!(buckets:((A,B)map)list) idx k (v:C).
      ALL map_ok buckets /\
      idx < LENGTH buckets ==>
        ALL map_ok (LUPDATE (mlmap_delete (EL idx buckets) k) idx buckets)`,
  REPEAT STRIP_TAC THEN
  RFS[ARITH_ss; EVERY_EL; EL_LUPDATE] THEN
  STRIP_TAC THEN
  STRIP_TAC THEN
  QCASES_ON "n = idx" THEN
  RFS[ARITH_ss; mlmap_delete_thm] THEN
  SIMP[ARITH_ss]);;

let list_union_lupdate_insert = prove
 (`~(bs = []) /\
   buckets_ok bs (hf:A->num) /\
   ALL map_ok (bs:((A,B)map)list) /\
   ALL (\m. cmp_of m = cmp) bs ==>
    mlmap_to_fmap (list_union bs) |+ (k,v) =
      mlmap_to_fmap (list_union (LUPDATE (mlmap_insert (EL (hf k MOD LENGTH bs) bs) k v)
                                         (hf k MOD LENGTH bs) bs))`,
  REPEAT STRIP_TAC THEN
  FS[ARITH_ss; fmap_eq_flookup] THEN STRIP_TAC THEN
  QBY "?i. i = hf k MOD LENGTH bs" (SIMP[ARITH_ss]) THEN
  QBY "?j. j = hf x MOD LENGTH bs" (SIMP[ARITH_ss]) THEN
  QBY "0 < LENGTH bs" (RFS[ARITH_ss; NOT_NIL_EQ_LENGTH_NOT_0]) THEN
  QBY "i < LENGTH bs" (RFS[ARITH_ss; MOD_LESS]) THEN
  QBY "map_ok (list_union bs)"
    (QCASES_ON "bs" THENL [RFS[ARITH_ss]; IMP_RES_TAC list_union_map_ok]) THEN
  QBY "map_ok (EL i bs) /\\ cmp_of (EL i bs) = cmp" (RFS[ARITH_ss; EVERY_EL]) THEN
  QBY "map_ok (mlmap_insert (EL i bs) k v)" (RFS[ARITH_ss; mlmap_insert_thm]) THEN
  QBY "cmp_of (mlmap_insert (EL i bs) k v) = cmp" (RFS[ARITH_ss; cmp_of_insert]) THEN
  QBY "ALL map_ok (LUPDATE (mlmap_insert (EL i bs) k v) i bs) /\\
       ALL (\\m. cmp_of m = cmp) (LUPDATE (mlmap_insert (EL i bs) k v) i bs)"
    (RFS[ARITH_ss; IMP_EVERY_LUPDATE]) THEN
  QBY "map_ok (list_union (LUPDATE (mlmap_insert (EL i bs) k v) i bs))"
    (QCASES_ON "LUPDATE (mlmap_insert (EL i bs) k v) i bs" THENL
      [RFS[ARITH_ss]; IMP_RES_TAC list_union_map_ok THEN RFS[ARITH_ss]]) THEN
  QBY "buckets_ok (LUPDATE (mlmap_insert (EL i bs) k v) i bs) hf"
    (RFS[ARITH_ss; buckets_ok_insert]) THEN
  QBY "mlmap_lookup (list_union (LUPDATE (mlmap_insert (EL i bs) k v) i bs)) x =
       mlmap_lookup (EL j (LUPDATE (mlmap_insert (EL i bs) k v) i (bs:((A,B)map)list))) x"
    (QBY "~(LUPDATE (mlmap_insert (EL i bs) k v) i bs = [])"
       (RFS[ARITH_ss; LENGTH_LUPDATE; NOT_NIL_EQ_LENGTH_NOT_0]) THEN
     QBY "j = hf (x:A) MOD (LENGTH (LUPDATE (mlmap_insert (EL i bs) k v) i bs))"
       (RFS[ARITH_ss; LENGTH_LUPDATE]) THEN
     IMP_RES_TAC lookup_list_union) THEN
  FS[ARITH_ss; GSYM mlmap_lookup_thm] THEN
  QCASES_ON "x = k" THENL
   [RFS[ARITH_ss; EL_LUPDATE; mlmap_lookup_insert; FLOOKUP_UPDATE];
    RFS[ARITH_ss; FLOOKUP_UPDATE] THEN
    SIMP[ARITH_ss; GSYM mlmap_lookup_thm; EL_LUPDATE] THEN
    CASE_TAC THENL
     [SIMP[ARITH_ss; mlmap_lookup_insert] THEN
      QBY "?j'. j' = hf x MOD LENGTH bs" (SIMP[ARITH_ss]) THEN
      IMP_RES_TAC lookup_list_union THEN
      SIMP[ARITH_ss];
      IMP_RES_TAC lookup_list_union THEN SIMP[ARITH_ss]]]);;

let list_union_lupdate_delete = prove
 (`~(bs = []) /\
   buckets_ok bs (hf:A->num) /\
   ALL map_ok (bs:((A,B)map)list) /\
   ALL (\m. cmp_of m = cmp) bs ==>
    mlmap_to_fmap (list_union bs) \\ k =
      mlmap_to_fmap (list_union (LUPDATE (mlmap_delete (EL (hf k MOD LENGTH bs) bs) k)
                                         (hf k MOD LENGTH bs) bs))`,
  REPEAT STRIP_TAC THEN
  FS[ARITH_ss; fmap_eq_flookup] THEN STRIP_TAC THEN
  QBY "?i. i = hf k MOD LENGTH bs" (SIMP[ARITH_ss]) THEN
  QBY "?j. j = hf x MOD LENGTH bs" (SIMP[ARITH_ss]) THEN
  QBY "0 < LENGTH bs" (RFS[ARITH_ss; NOT_NIL_EQ_LENGTH_NOT_0]) THEN
  QBY "i < LENGTH bs" (RFS[ARITH_ss; MOD_LESS]) THEN
  QBY "map_ok (list_union bs)"
    (QCASES_ON "bs" THENL [RFS[ARITH_ss]; IMP_RES_TAC list_union_map_ok]) THEN
  QBY "map_ok (EL i bs) /\\ cmp_of (EL i bs) = cmp" (RFS[ARITH_ss; EVERY_EL]) THEN
  QBY "map_ok (mlmap_delete (EL i bs) k)" (RFS[ARITH_ss; mlmap_delete_thm]) THEN
  QBY "cmp_of (mlmap_delete (EL i bs) k) = cmp" (RFS[ARITH_ss; cmp_of_delete]) THEN
  QBY "ALL map_ok (LUPDATE (mlmap_delete (EL i bs) k) i bs) /\\
       ALL (\\m. cmp_of m = cmp) (LUPDATE (mlmap_delete (EL i bs) k) i bs)"
    (RFS[ARITH_ss; IMP_EVERY_LUPDATE]) THEN
  QBY "map_ok (list_union (LUPDATE (mlmap_delete (EL i bs) k) i bs))"
    (QCASES_ON "LUPDATE (mlmap_delete (EL i bs) k) i bs" THENL
      [RFS[ARITH_ss]; IMP_RES_TAC list_union_map_ok THEN RFS[ARITH_ss]]) THEN
  QBY "buckets_ok (LUPDATE (mlmap_delete (EL i bs) k) i bs) hf"
    (RFS[ARITH_ss; buckets_ok_delete]) THEN
  QBY "mlmap_lookup (list_union (LUPDATE (mlmap_delete (EL i bs) k) i bs)) x =
       mlmap_lookup (EL j (LUPDATE (mlmap_delete (EL i bs) k) i (bs:((A,B)map)list))) x"
    (QBY "~(LUPDATE (mlmap_delete (EL i bs) k) i bs = [])"
       (RFS[ARITH_ss; LENGTH_LUPDATE; NOT_NIL_EQ_LENGTH_NOT_0]) THEN
     QBY "j = hf (x:A) MOD (LENGTH (LUPDATE (mlmap_delete (EL i bs) k) i bs))"
       (RFS[ARITH_ss; LENGTH_LUPDATE]) THEN
     IMP_RES_TAC lookup_list_union) THEN
  FS[ARITH_ss; GSYM mlmap_lookup_thm] THEN
  QCASES_ON "x = k" THENL
   [RFS[ARITH_ss; EL_LUPDATE; mlmap_lookup_delete; DOMSUB_FLOOKUP_THM];
    RFS[ARITH_ss; DOMSUB_FLOOKUP_THM] THEN
    SIMP[ARITH_ss; GSYM mlmap_lookup_thm; EL_LUPDATE] THEN
    CASE_TAC THENL
     [SIMP[ARITH_ss; mlmap_lookup_delete] THEN
      QBY "?j'. j' = hf x MOD LENGTH bs" (SIMP[ARITH_ss]) THEN
      IMP_RES_TAC lookup_list_union THEN
      SIMP[ARITH_ss];
      IMP_RES_TAC lookup_list_union THEN SIMP[ARITH_ss]]]);;

let every_cmp_of_insert = prove
 (`!(buckets:((A,B)map)list) idx k v.
      ALL (\t. cmp_of t = cmp) buckets /\
      idx < LENGTH buckets ==>
        ALL (\t. cmp_of t = cmp) (LUPDATE (mlmap_insert (EL idx buckets) k v) idx buckets)`,
  REPEAT STRIP_TAC THEN
  RFS[ARITH_ss; EVERY_EL; EL_LUPDATE] THEN
  STRIP_TAC THEN
  STRIP_TAC THEN
  QCASES_ON "n = idx" THEN
  RFS[ARITH_ss; mlmap_insert_thm] THEN
  SIMP[ARITH_ss]);;

let every_cmp_of_delete = prove
 (`!(buckets:((A,B)map)list) idx k (v:C).
    ALL (\t. cmp_of t = cmp) buckets /\
    idx < LENGTH buckets ==>
    ALL (\t. cmp_of t = cmp)
      (LUPDATE (mlmap_delete (EL idx buckets) k) idx buckets)`,
  REPEAT STRIP_TAC THEN
  RFS[ARITH_ss; EVERY_EL; EL_LUPDATE] THEN
  STRIP_TAC THEN
  STRIP_TAC THEN
  QCASES_ON "n = idx" THEN
  RFS[ARITH_ss; mlmap_delete_thm] THEN
  SIMP[ARITH_ss]);;
(* Map's translator certificates (basis/MapProg.ml) have the type variables  *)
(* K and A (HOL4's 'a and 'b, which are this file's A and B): xapp_spec with *)
(* their instance at A and B, HASH1AUX_map_spec NAME, where HOL4's xapp      *)
(* finds the certificate at the goal's types; the invariants of the          *)
(* existentials then come in the kit's order (keys first), HOL4's values     *)
(* first: the witnesses for them are given in that order                     *)
let HASH1AUX_map_spec (name:string) =
  INST_TYPE [`:A`,`:K`; `:B`,`:A`] (tr_fetch_thy "MapProg" name);;

let hashtable_staticInsert_spec = prove
 (`!(a:A->v->bool) (b:B->v->bool) hf cmp k kv v vv htv.
      a k kv /\
      b v vv ==>
      cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
        Hashtable_staticInsert_v [htv; kv; vv]
        (HashtableProof_HASHTABLE a b hf cmp h htv)
        (POSTv uv. set_sep_cond (UNIT_TYPE one uv) STAR
                   HashtableProof_HASHTABLE a b hf cmp (h |+ (k,v)) htv)`,
  REPEAT STRIP_TAC THEN
  xcf_with_def (ml_prog_fetch "Hashtable_staticInsert_v_def") THEN
  RFS[ARITH_ss; HashtableProof_HASHTABLE_def; hashtable_con_stamp_def] THEN
  xpull THEN
  xmatch THEN
  RFS[ARITH_ss; hashtable_inv_def] THEN
  xlet "POSTv arr. SEP_EXISTS aRef arr2 avl uRef uv uvv.
          set_sep_cond (aRef = ar /\\ arr2 = arr /\\ avl = vlv /\\ uRef = ur /\\ uv = heuristic_size) STAR
          HashtableProof_REF_ARRAY ar arr vlv STAR ur ~~> uvv STAR
          set_sep_cond (ml_NUM heuristic_size uvv)" THENL
   [xapp THEN
    QEXISTS_TAC "cf_ARRAY arr vlv STAR HashtableProof_REF_NUM ur heuristic_size" THEN
    QEXISTS_TAC "arr" THEN
    RFS[ARITH_ss; HashtableProof_REF_ARRAY_def; HashtableProof_REF_NUM_def] THEN
    xsimpl;
    ALL_TAC] THEN
  (* HOL4's length' is length here *)
  xlet "POSTv v. SEP_EXISTS length. set_sep_cond (length = LENGTH vlv /\\ ml_NUM length v) STAR
          HashtableProof_REF_ARRAY aRef arr2 avl STAR HashtableProof_REF_NUM uRef uv" THENL
   [xapp THEN
    QEXISTS_TAC "aRef ~~> arr2 STAR HashtableProof_REF_NUM uRef uv" THEN
    QEXISTS_TAC "avl" THEN
    RFS[ARITH_ss; HashtableProof_REF_ARRAY_def; HashtableProof_REF_NUM_def] THEN
    xsimpl;
    ALL_TAC] THEN
  xlet "POSTv v. SEP_EXISTS hashval. set_sep_cond (hashval = hf k /\\ ml_NUM hashval v) STAR
          HashtableProof_REF_ARRAY aRef arr2 avl STAR HashtableProof_REF_NUM uRef uv" THENL
   [xapp THEN
    QEXISTS_TAC "HashtableProof_REF_ARRAY aRef arr2 avl STAR HashtableProof_REF_NUM uRef uv" THEN
    QEXISTS_TAC "k" THEN
    QEXISTS_TAC "hf" THEN
    CONJ_TAC THENL [QEXISTS_TAC "a" THEN SIMP[ARITH_ss]; ALL_TAC] THEN
    xsimpl;
    ALL_TAC] THEN
  xlet "POSTv v. SEP_EXISTS idx. set_sep_cond (idx = hashval MOD length /\\ ml_NUM idx v /\\
          idx < LENGTH avl /\\ idx < LENGTH buckets /\\ LENGTH buckets = LENGTH avl) STAR
          HashtableProof_REF_ARRAY aRef arr2 avl STAR HashtableProof_REF_NUM uRef uv" THENL
   [xapp THEN
    QEXISTS_TAC "HashtableProof_REF_ARRAY aRef arr2 avl STAR HashtableProof_REF_NUM uRef uv" THEN
    (* kit K5: the existentials of the mod certificate come dividend first   *)
    (* (HOL4: divisor first, qexists_tac &length' then &hashval)              *)
    QEXISTS_TAC "&hashval" THEN
    QEXISTS_TAC "&length" THEN
    RFS[ARITH_ss; NOT_NIL_EQ_LENGTH_NOT_0; X_MOD_Y_EQ_X; LENGTH_NIL_SYM; ml_NUM_def;
        hashtable_inv_def; LIST_REL_LENGTH] THEN
    xsimpl THEN
    (* HOL4's EVAL_TAC (the integer mod of two numbers): INT_MOD in the fs   *)
    RFS[ARITH_ss; INT_MOD; LIST_REL_LENGTH; NOT_NIL_EQ_LENGTH_NOT_0; LIST_REL_EL_EQN;
        X_MOD_Y_EQ_X];
    ALL_TAC] THEN
  xlet "POSTv mp. SEP_EXISTS oldMap. set_sep_cond (oldMap = mp /\\ MAP_TYPE a b (EL idx buckets) mp) STAR
          HashtableProof_REF_ARRAY aRef arr2 avl STAR HashtableProof_REF_NUM uRef uv" THENL
   [xapp THEN
    QEXISTS_TAC "aRef ~~> arr2 STAR HashtableProof_REF_NUM uRef uv" THEN
    QEXISTS_TAC "idx" THEN
    QEXISTS_TAC "vlv" THEN
    RFS[ARITH_ss; hashtable_inv_def; NOT_NIL_EQ_LENGTH_NOT_0; LIST_REL_EL_EQN; X_MOD_Y_EQ_X;
        HashtableProof_REF_ARRAY_def] THEN
    xsimpl;
    ALL_TAC] THEN
  xlet "POSTv retv. SEP_EXISTS newMp.
          set_sep_cond (newMp = retv /\\ MAP_TYPE a b (mlmap_insert (EL idx buckets) k v) retv) STAR
          HashtableProof_REF_ARRAY aRef arr2 avl STAR HashtableProof_REF_NUM uRef uv" THENL
   [(* kit K4: MapProg certificate at A, B (HASH1AUX_map_spec) *)
    xapp_spec (HASH1AUX_map_spec "mlmap_insert_v_thm") THEN
    QEXISTS_TAC "HashtableProof_REF_ARRAY aRef arr2 avl STAR HashtableProof_REF_NUM uRef uv" THEN
    QEXISTS_TAC "v" THEN
    QEXISTS_TAC "k" THEN
    QEXISTS_TAC "EL idx buckets" THEN
    QEXISTS_TAC "a" THEN
    QEXISTS_TAC "b" THEN
    RFS[ARITH_ss; LIST_REL_EL_EQN] THEN
    xsimpl;
    ALL_TAC] THEN
  xlet "POSTv unitv. SEP_EXISTS newBuckets.
          set_sep_cond (UNIT_TYPE one unitv /\\ newBuckets = LUPDATE newMp idx avl) STAR
          HashtableProof_REF_ARRAY aRef arr2 newBuckets STAR HashtableProof_REF_NUM uRef uv" THENL
   [xapp THEN
    QEXISTS_TAC "aRef ~~> arr2 STAR HashtableProof_REF_NUM uRef uv" THEN
    QEXISTS_TAC "idx" THEN
    QEXISTS_TAC "vlv" THEN
    RFS[ARITH_ss; HashtableProof_REF_ARRAY_def] THEN
    xsimpl THEN GVS[ARITH_ss];
    ALL_TAC] THEN
  xlet "POSTv b. set_sep_cond (ml_BOOL (mlmap_null (EL idx buckets)) b) STAR
          HashtableProof_REF_ARRAY aRef arr2 newBuckets STAR HashtableProof_REF_NUM uRef uv" THENL
   [(* kit K4: MapProg certificate at A, B (HASH1AUX_map_spec) *)
    xapp_spec (HASH1AUX_map_spec "mlmap_null_v_thm") THEN
    QEXISTS_TAC "HashtableProof_REF_ARRAY aRef arr2 newBuckets STAR HashtableProof_REF_NUM uRef uv" THEN
    QEXISTS_TAC "EL idx buckets" THEN
    xsimpl THEN
    QEXISTS_TAC "b" THEN
    QEXISTS_TAC "a" THEN
    GVS[ARITH_ss];
    ALL_TAC] THEN
  xif THENL
   [xlet "POSTv usedv. set_sep_cond (ml_NUM uv usedv) STAR
            HashtableProof_REF_ARRAY aRef arr2 newBuckets STAR HashtableProof_REF_NUM uRef uv" THENL
     [xapp THEN
      QEXISTS_TAC "HashtableProof_REF_ARRAY aRef arr2 newBuckets" THEN
      QEXISTS_TAC "uvv" THEN
      RFS[ARITH_ss; HashtableProof_REF_NUM_def; ml_NUM_def; ml_INT_def] THEN
      xsimpl;
      ALL_TAC] THEN
    xlet_auto THENL
     [QEXISTS_TAC "HashtableProof_REF_ARRAY aRef arr2 newBuckets STAR HashtableProof_REF_NUM uRef uv" THEN
      xsimpl;
      xapp THEN
      QEXISTS_TAC "HashtableProof_REF_ARRAY aRef arr2 newBuckets" THEN
      QEXISTS_TAC "usedv" THEN
      RFS[ARITH_ss; HashtableProof_REF_NUM_def; ml_NUM_def; ml_INT_def] THEN
      xsimpl THEN
      STRIP_TAC THEN
      STRIP_TAC THEN
      QEXISTS_TAC "uRef" THEN
      QEXISTS_TAC "aRef" THEN
      QEXISTS_TAC "hfv" THEN
      QEXISTS_TAC "newBuckets" THEN
      QEXISTS_TAC "arr2" THEN
      QEXISTS_TAC "cmpv" THEN
      QEXISTS_TAC "heuristic_size + 1" THEN
      xsimpl THEN
      QEXISTS_TAC "LUPDATE (mlmap_insert (EL (hf k MOD LENGTH buckets) buckets) k v)
                     (hf k MOD LENGTH buckets) buckets" THEN
      QBY "~(buckets = [])" (GVS[ARITH_ss; NOT_NIL_EQ_LENGTH_NOT_0]) THEN
      IMP_RES_TAC list_union_lupdate_insert THEN
      GVS[ARITH_ss; every_cmp_of_insert; buckets_ok_insert; list_rel_insert; every_map_ok_insert]];
    xcon THEN
    xsimpl THEN
    QEXISTS_TAC "uRef" THEN
    QEXISTS_TAC "aRef" THEN
    QEXISTS_TAC "hfv" THEN
    QEXISTS_TAC "newBuckets" THEN
    QEXISTS_TAC "arr2" THEN
    QEXISTS_TAC "cmpv" THEN
    QEXISTS_TAC "heuristic_size" THEN
    xsimpl THEN
    QEXISTS_TAC "LUPDATE (mlmap_insert (EL (hf k MOD LENGTH buckets) buckets) k v)
                   (hf k MOD LENGTH buckets) buckets" THEN
    QBY "~(buckets = [])" (GVS[ARITH_ss; NOT_NIL_EQ_LENGTH_NOT_0]) THEN
    IMP_RES_TAC list_union_lupdate_insert THEN
    GVS[ARITH_ss; every_cmp_of_insert; buckets_ok_insert; list_rel_insert; every_map_ok_insert]]);;
let _ = cf_save_spec "HashtableProof" "hashtable_staticInsert_spec" hashtable_staticInsert_spec;;
(* HOL4 HolKernel sort_vars names: the variables named in names first, in    *)
(* that order, then the others in their order (Portable.pull_prefix); the    *)
(* kit has no sort_vars                                                       *)
let HASH1AUX_sort_vars (names:string list) (vs:term list) : term list =
  let rec pull ns rest =
    match ns with
      [] -> rest
    | n::ns' ->
        (match filter (fun v -> fst (dest_var v) = n) rest with
           v::_ -> v :: pull ns' (filter (fun u -> not (u = v)) rest)
         | [] -> pull ns' rest) in
  pull names vs;;

let list_app_pairs_spec = prove
 (`!(a:A->v->bool) (b:B->v->bool) l start lv.
    LIST_TYPE (PAIR_TYPE a b) l lv /\
    (!n xv. n < LENGTH l /\ PAIR_TYPE a b (EL n l) xv ==>
      cfApp_app p fv [xv] (eff (start + n))
        (POSTv v. set_sep_cond (UNIT_TYPE one v) STAR eff ((start + n) + 1)))
    ==>
    cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
      List_app_v [fv; lv] (eff start)
      (POSTv v. set_sep_cond (UNIT_TYPE one v) STAR eff (start + LENGTH l))`,
  HOL4_INDUCT_ON "l" THEN RW[ARITH_ss; LIST_TYPE_def] THEN REPEAT STRIP_TAC THENL
   [xcf_with_def (ml_prog_fetch "List_app_v_def") THEN xmatch THEN xcon THEN xsimpl;
    ALL_TAC] THEN
  xcf_with_def (ml_prog_fetch "List_app_v_def") THEN
  xmatch THEN
  xlet "POSTv v. set_sep_cond (UNIT_TYPE one v) STAR eff (start + 1)" THENL
   [xapp THEN
    CONV_TAC (RESORT_EXISTS_CONV (HASH1AUX_sort_vars ["n"])) THEN
    QEXISTS_TAC "0" THEN xsimpl;
    ALL_TAC] THEN
  FIRST_X_ASSUM DRULE THEN
  DISCH_THEN (QSPEC_THEN "start + 1" MP_TAC) THEN
  SIMP[ARITH_ss; ADD1] THEN
  ANTS_TAC THENL
   [RW[ARITH_ss] THEN
    FIRST_X_ASSUM (QSPEC_THEN "n + 1" MP_TAC) THEN
    SIMP[ARITH_ss; rich_list_EL_CONS; PRE_SUB1];
    ALL_TAC] THEN
  STRIP_TAC THEN xapp);;
let _ = cf_save_spec "HashtableProof" "list_app_pairs_spec" list_app_pairs_spec;;
let fupdate_list_take_el = prove
 (`n < LENGTH l ==>
    (fm:(A,B)fmap) |++ TAKE (n + 1) l = (fm |++ TAKE n l) |+ EL n l`,
  STRIP_TAC THEN
  RFS[ARITH_ss; TAKE_EL_SNOC] THEN
  RFS[ARITH_ss; SNOC_APPEND] THEN
  RFS[ARITH_ss; FUPDATE_LIST_APPEND] THEN
  RFS[ARITH_ss; FUPDATE_LIST_THM]);;
let hashtable_insertList_spec = prove
 (`!(a:A->v->bool) (b:B->v->bool) hf cmp htv l lv.
      LIST_TYPE (PAIR_TYPE a b) l lv ==>
      cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
        Hashtable_insertList_v [htv; lv]
        (HashtableProof_HASHTABLE a b hf cmp h htv)
        (POSTv uv. set_sep_cond (UNIT_TYPE one uv) STAR
                   HashtableProof_HASHTABLE a b hf cmp (h |++ l) htv)`,
  REPEAT STRIP_TAC THEN
  xcf_with_def (ml_prog_fetch "Hashtable_insertList_v_def") THEN
  (* kit K6: the vacuous binders k and v of HOL4's spec get the types C, D *)
  (* (HOL4 invents type variables, the kit's quotations may not)            *)
  xfun_spec "f" "!(k:C) (v:D) pv h' n.
      n < LENGTH l /\\
      PAIR_TYPE a b (EL n l) pv ==>
      cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list)) f [pv]
        (HashtableProof_HASHTABLE a b hf cmp (h' |++ TAKE n l) htv)
        (POSTv uv. set_sep_cond (UNIT_TYPE one uv) STAR
          HashtableProof_HASHTABLE a b hf cmp ((h' |++ TAKE n l) |+ EL n l) htv)" THENL
   [REPEAT STRIP_TAC THEN
    QCASES_ON "EL n l" THEN
    RFS[ARITH_ss; PAIR_TYPE_def] THEN
    xapp THEN
    xmatch THEN
    RW[ARITH_ss; PAIR_TYPE_def] THEN
    xapp THEN
    FS[ARITH_ss];
    xapp_spec list_app_pairs_spec THEN
    CONV_TAC (RESORT_EXISTS_CONV (HASH1AUX_sort_vars ["l'"; "start"; "eff"])) THEN
    QEXISTS_TAC "l" THEN
    QEXISTS_TAC "0" THEN
    QEXISTS_TAC "\\n1. HashtableProof_HASHTABLE a b hf cmp (h |++ TAKE n1 l) htv" THEN
    xsimpl THEN
    CONV_TAC (RESORT_EXISTS_CONV rev) THEN
    xsimpl THEN
    QEXISTS_TAC "b" THEN
    QEXISTS_TAC "a" THEN
    SIMP[ARITH_ss; FUPDATE_LIST_THM] THEN
    xsimpl THEN
    REPEAT STRIP_TAC THEN
    xapp THEN
    CONV_TAC (RESORT_EXISTS_CONV (HASH1AUX_sort_vars ["n'"; "h'"])) THEN
    QEXISTS_TAC "n" THEN
    QEXISTS_TAC "h" THEN
    xsimpl THEN
    RFS[ARITH_ss; fupdate_list_take_el] THEN
    xsimpl]);;
let _ = cf_save_spec "HashtableProof" "hashtable_insertList_spec" hashtable_insertList_spec;;
let foldr_list_union_eq = prove
 (`!(bs:((A,B)map)list).
    ~(bs = []) ==>
     ITLIST mlmap_union bs (mlmap_empty cmp) = list_union bs`,
  HOL4_INDUCT_TAC THEN STRIP_TAC THENL [RFS[ARITH_ss]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  QCASES_ON "bs" THENL
   [(* kit K2: QCASES_ON parses its term alone: the map's value type annotated *)
    QCASES_ON "h" THEN
    QCASES_ON "mlmap_empty cmp:(A,B)map" THEN
    QCASES_ON "b'" THEN
    QCASES_ON "b" THENL
     [RFS[ARITH_ss; list_union_def; mlmap_union_def; balanced_map_union_def];
      RFS[ARITH_ss; list_union_def; mlmap_union_def; balanced_map_union_def];
      RFS[ARITH_ss; mlmap_empty_def; balanced_map_empty_def];
      RFS[ARITH_ss; mlmap_empty_def; balanced_map_empty_def]];
    ALL_TAC] THEN
  RFS[ARITH_ss; list_union_def]);;
let fupdate_list_fempty_toAsclist_eq_to_fmap = prove
 (`!(m:(A,B)map).
    map_ok m ==>
      FEMPTY |++ mlmap_toAscList m = mlmap_to_fmap m`,
  REPEAT STRIP_TAC THEN
  RFS[ARITH_ss; EQ_FDOM_SUBMAP] THEN
  RFS[ARITH_ss; FDOM_FUPDATE_LIST] THEN
  RFS[ARITH_ss; mlmap_MAP_FST_toAscList] THEN
  RFS[ARITH_ss; SUBMAP_DEF] THEN
  REPEAT STRIP_TAC THENL
   [RFS[ARITH_ss; FUPDATE_LIST_alist_to_fmap] THEN
    IMP_RES_TAC mlmap_MAP_FST_toAscList THEN
    (* HOL4's MEM_MAP is list_MEM_MAP (HOL Light's MEM_MAP is another form) *)
    RFS[ARITH_ss; list_MEM_MAP] THEN
    QEXISTS_TAC "y" THEN
    QCASES_ON "y" THEN
    RFS[ARITH_ss; FDOM_FLOOKUP];
    QBY "MEM x (MAP FST (REVERSE (mlmap_toAscList m)))"
      (RFS[ARITH_ss; FUPDATE_LIST_alist_to_fmap]) THEN
    RFS[ARITH_ss; list_MEM_MAP] THEN
    QBY "ALL_DISTINCT (MAP FST (mlmap_toAscList m))"
      (IMP_RES_TAC mlmap_MAP_FST_toAscList) THEN
    QCASES_ON "y" THEN
    IMP_RES_TAC mlmap_MEM_toAscList THEN
    IMP_RES_TAC ALOOKUP_ALL_DISTINCT_MEM THEN
    IMP_RES_TAC FLOOKUP_FUPDATE_LIST_ALOOKUP_SOME THEN
    RW[ARITH_ss] THEN
    FS[ARITH_ss; FUPDATE_LIST_ALL_DISTINCT_REVERSE] THEN
    RFS[ARITH_ss; FLOOKUP_DEF]]);;
let hashtable_toAscList_spec = prove
 (`!(a:A->v->bool) (b:B->v->bool) hf cmp h htv.
    cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
      Hashtable_toAscList_v [htv]
      (HashtableProof_HASHTABLE a b hf cmp h htv)
      (POSTv listv. SEP_EXISTS bsalist (asclist:C).
        set_sep_cond (LIST_TYPE (PAIR_TYPE a b) bsalist listv /\
                      FEMPTY |++ bsalist = h) STAR
        HashtableProof_HASHTABLE a b hf cmp h htv)`,
  REPEAT STRIP_TAC THEN
  xcf_with_def (ml_prog_fetch "Hashtable_toAscList_v_def") THEN
  RFS[ARITH_ss; HashtableProof_HASHTABLE_def; hashtable_con_stamp_def] THEN
  xpull THEN
  RFS[ARITH_ss; hashtable_inv_def] THEN
  xmatch THEN
  xlet "POSTv bsv. HashtableProof_REF_ARRAY ar bsv vlv STAR HashtableProof_REF_NUM ur heuristic_size" THENL
   [xapp THEN
    QEXISTS_TAC "cf_ARRAY arr vlv STAR HashtableProof_REF_NUM ur heuristic_size" THEN
    QEXISTS_TAC "arr" THEN
    RFS[ARITH_ss; HashtableProof_REF_ARRAY_def; HashtableProof_REF_NUM_def] THEN
    xsimpl;
    ALL_TAC] THEN
  xlet "POSTv ackv. SEP_EXISTS ack. set_sep_cond (MAP_TYPE a b ack ackv /\\ ack = mlmap_empty cmp) STAR
          HashtableProof_REF_ARRAY ar bsv vlv STAR HashtableProof_REF_NUM ur heuristic_size" THENL
   [(* kit K4: MapProg certificate at A, B (HASH1AUX_map_spec) *)
    xapp_spec (HASH1AUX_map_spec "mlmap_empty_v_thm") THEN
    QEXISTS_TAC "HashtableProof_REF_ARRAY ar bsv vlv STAR HashtableProof_REF_NUM ur heuristic_size" THEN
    ASM_EXISTS_TAC THEN
    QEXISTS_TAC "b" THEN
    RFS[ARITH_ss; HashtableProof_REF_ARRAY_def; HashtableProof_REF_NUM_def] THEN
    xsimpl;
    ALL_TAC] THEN
  xlet "POSTv bigmapv. set_sep_cond (MAP_TYPE a b (ITLIST mlmap_union buckets ack) bigmapv) STAR
          HashtableProof_REF_ARRAY ar bsv vlv STAR HashtableProof_REF_NUM ur heuristic_size" THENL
   [xapp_spec (INST_TYPE [`:(A,B)map`,`:A`; `:(A,B)map`,`:B`] array_foldr_spec) THEN
    QEXISTS_TAC "ar ~~> bsv STAR HashtableProof_REF_NUM ur heuristic_size" THEN
    QEXISTS_TAC "vlv" THEN
    ASM_EXISTS_TAC THEN
    QEXISTS_TAC "mlmap_union" THEN
    QEXISTS_TAC "buckets" THEN
    xsimpl THEN
    QEXISTS_TAC "MAP_TYPE a b" THEN
    (* HOL4's union_1_v_thm is MapProg's mlmap_union_v_thm; kit K4: at A, B *)
    RFS[ARITH_ss; HashtableProof_REF_ARRAY_def; HashtableProof_REF_NUM_def;
        HASH1AUX_map_spec "mlmap_union_v_thm"] THEN
    xsimpl;
    ALL_TAC] THEN
  (* kit K4: MapProg certificate at A, B (HASH1AUX_map_spec) *)
  xapp_spec (HASH1AUX_map_spec "mlmap_toasclist_v_thm") THEN
  QEXISTS_TAC "HashtableProof_REF_ARRAY ar bsv vlv STAR HashtableProof_REF_NUM ur heuristic_size" THEN
  ASM_EXISTS_TAC THEN
  xsimpl THEN
  REPEAT STRIP_TAC THEN
  QEXISTS_TAC "mlmap_toAscList (ITLIST mlmap_union buckets (mlmap_empty cmp))" THEN
  MAP_EVERY QEXISTS_TAC ["ur"; "ar"; "hfv"; "vlv"; "bsv"; "cmpv"; "heuristic_size"] THEN
  xsimpl THEN
  QEXISTS_TAC "buckets" THEN
  xsimpl THEN
  IMP_RES_TAC LIST_REL_LENGTH THEN
  QBY "~(buckets = [])" (RFS[ARITH_ss; LIST_REL_LENGTH; NOT_NIL_EQ_LENGTH_NOT_0]) THEN
  RFS[ARITH_ss; foldr_list_union_eq; LIST_REL_LENGTH] THEN
  QCASES_ON "buckets" THENL
   [RFS[ARITH_ss];
    QBY "map_ok (list_union (CONS h' t))" (IMP_RES_TAC list_union_map_ok) THEN
    RFS[ARITH_ss; fupdate_list_fempty_toAsclist_eq_to_fmap]]);;
let _ = cf_save_spec "HashtableProof" "hashtable_toAscList_spec" hashtable_toAscList_spec;;
let hashtable_doubleCapacity_spec = prove
 (`!(a:A->v->bool) (b:B->v->bool) hf cmp htv.
      cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
        Hashtable_doubleCapacity_v [htv]
        (HashtableProof_HASHTABLE a b hf cmp h htv)
        (POSTv uv. set_sep_cond (UNIT_TYPE one uv) STAR
                   HashtableProof_HASHTABLE a b hf cmp h htv)`,
  REPEAT STRIP_TAC THEN
  xcf_with_def (ml_prog_fetch "Hashtable_doubleCapacity_v_def") THEN
  RFS[ARITH_ss; HashtableProof_HASHTABLE_def; hashtable_con_stamp_def] THEN
  xpull THEN
  xmatch THEN
  xlet "POSTv oldArr. set_sep_cond (oldArr = arr) STAR
          HashtableProof_REF_ARRAY ar arr vlv STAR HashtableProof_REF_NUM ur heuristic_size" THENL
   [xapp THEN
    QEXISTS_TAC "cf_ARRAY arr vlv STAR HashtableProof_REF_NUM ur heuristic_size" THEN
    QEXISTS_TAC "arr" THEN
    RFS[ARITH_ss; HashtableProof_REF_ARRAY_def] THEN
    xsimpl;
    ALL_TAC] THEN
  xlet "POSTv av. set_sep_cond (ml_NUM (LENGTH vlv) av) STAR
          HashtableProof_REF_ARRAY ar arr vlv STAR HashtableProof_REF_NUM ur heuristic_size" THENL
   [xapp THEN RFS[ARITH_ss; HashtableProof_REF_ARRAY_def] THEN xsimpl; ALL_TAC] THEN
  xlet_auto THENL [xsimpl; ALL_TAC] THEN
  xlet "POSTv listv. SEP_EXISTS l. set_sep_cond (LIST_TYPE (PAIR_TYPE a b) l listv /\\
          FEMPTY |++ l = h) STAR HashtableProof_HASHTABLE a b hf cmp h htv" THENL
   [xapp THEN
    MAP_EVERY QEXISTS_TAC ["set_sep_emp"; "hf"; "h"; "cmp"; "b"; "a"] THEN
    xsimpl THEN
    RFS[ARITH_ss; HashtableProof_HASHTABLE_def; hashtable_con_stamp_def] THEN
    xsimpl THEN
    MAP_EVERY QEXISTS_TAC ["vlv"; "arr"; "heuristic_size"] THEN
    xsimpl;
    ALL_TAC] THEN
  RFS[ARITH_ss; HashtableProof_HASHTABLE_def; hashtable_con_stamp_def; HashtableProof_REF_NUM_def] THEN
  xpull THEN
  RENAME_TAC ["HashtableProof_REF_ARRAY ar arr1 vlv1"] THEN
  HOL4_RVEQ_TAC THEN
  xlet_auto THENL [xsimpl; ALL_TAC] THEN
  (* kit K6: HOL4's unused binder buckets2 gets the type C (HOL4 invents a *)
  (* type variable for it, the kit's quotations may not)                    *)
  xlet "POSTv ar1. SEP_EXISTS mpv (buckets2:C).
          ur ~~> Litv (IntLit (&0)) STAR
          set_sep_cond (MAP_TYPE a b (mlmap_empty cmp) mpv) STAR
          ar ~~> arr1 STAR cf_ARRAY ar1 (REPLICATE (2 * LENGTH vlv) mpv)" THENL
   [xapp THEN
    xsimpl THEN
    REPEAT (ASM_EXISTS_TAC THEN RFS[ARITH_ss]) THEN
    QEXISTS_TAC "b" THEN RFS[ARITH_ss] THEN
    RW[ARITH_ss] THEN
    REPEAT (ASM_EXISTS_TAC THEN RFS[ARITH_ss]) THEN
    (* kit K3: HOL4's ARITH_ss puts products in a canonical order            *)
    (* (MUL_CANON_CONV): MULT_SYM (ordered rewriting) is given               *)
    RFS[ARITH_ss; HashtableProof_REF_ARRAY_def; MULT_SYM] THEN xsimpl;
    ALL_TAC] THEN
  xlet_auto THENL [xsimpl; ALL_TAC] THEN
  xapp THEN
  ASM_EXISTS_TAC THEN RFS[ARITH_ss] THEN
  RFS[ARITH_ss; HashtableProof_HASHTABLE_def; hashtable_con_stamp_def; HashtableProof_REF_NUM_def;
      HashtableProof_REF_ARRAY_def] THEN
  xsimpl THEN
  RFS[ARITH_ss; PULL_EXISTS] THEN
  REPEAT (ASM_EXISTS_TAC THEN RFS[ARITH_ss]) THEN
  QEXISTS_TAC "FEMPTY" THEN
  CONJ_TAC THENL
   [RFS[ARITH_ss; hashtable_inv_def] THEN
    QEXISTS_TAC "REPLICATE (2 * LENGTH vlv) (mlmap_empty cmp)" THEN
    RFS[ARITH_ss; buckets_ok_empty; REPLICATE_NIL; LIST_REL_REPLICATE_same] THEN
    (* kit K2: QCASES_ON and QBY parse their terms alone: the map's value    *)
    (* type is annotated                                                     *)
    QBY "ALL ((=) (mlmap_empty cmp)) (REPLICATE (2 * LENGTH vlv) (mlmap_empty cmp:(A,B)map))"
      (IMP_RES_TAC replicate_empty_map_thm THEN RFS[ARITH_ss; ALL]) THEN
    QBY "ALL map_ok (REPLICATE (2 * LENGTH vlv) (mlmap_empty cmp:(A,B)map))"
      (IMP_RES_TAC replicate_empty_map_thm THEN RFS[ARITH_ss; ALL]) THEN
    QBY "ALL (\\t. cmp_of t = cmp) (REPLICATE (2 * LENGTH vlv) (mlmap_empty cmp:(A,B)map))"
      (IMP_RES_TAC replicate_empty_map_thm THEN RFS[ARITH_ss; ALL]) THEN
    QCASES_ON "REPLICATE (2 * LENGTH vlv) (mlmap_empty cmp:(A,B)map)" THENL
     [RFS[ARITH_ss; REPLICATE_NIL];
      RFS[ARITH_ss; list_union_empty_maps]];
    ALL_TAC] THEN
  RW[ARITH_ss] THEN
  ASM_EXISTS_TAC THEN RFS[ARITH_ss]);;
let _ = cf_save_spec "HashtableProof" "hashtable_doubleCapacity_spec" hashtable_doubleCapacity_spec;;
let hashtable_insert_spec = prove
 (`!(a:A->v->bool) (b:B->v->bool) hf cmp htv k v kv vv.
      a k kv /\ b v vv ==>
      cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
        Hashtable_insert_v [htv; kv; vv]
        (HashtableProof_HASHTABLE a b hf cmp h htv)
        (POSTv uv. set_sep_cond (UNIT_TYPE one uv) STAR
                   HashtableProof_HASHTABLE a b hf cmp (h |+ (k,v)) htv)`,
  REPEAT STRIP_TAC THEN
  xcf_with_def (ml_prog_fetch "Hashtable_insert_v_def") THEN
  RFS[ARITH_ss; HashtableProof_HASHTABLE_def; hashtable_con_stamp_def] THEN
  RFS[ARITH_ss; HashtableProof_REF_ARRAY_def] THEN
  xpull THEN
  xmatch THEN
  xlet_auto THENL
   [CONV_TAC (RESORT_EXISTS_CONV rev) THEN
    QEXISTS_TAC "arr" THEN xsimpl;
    ALL_TAC] THEN
  xlet "POSTv dv. set_sep_cond (ml_NUM (LENGTH vlv) dv) STAR
          HashtableProof_REF_ARRAY ar arr vlv STAR HashtableProof_REF_NUM ur heuristic_size" THENL
   [RFS[ARITH_ss; HashtableProof_REF_ARRAY_def] THEN
    xapp THEN
    CONV_TAC (RESORT_EXISTS_CONV rev) THEN
    QEXISTS_TAC "vlv" THEN xsimpl;
    ALL_TAC] THEN
  xlet_auto THENL [xsimpl; ALL_TAC] THEN
  RFS[ARITH_ss; HashtableProof_REF_NUM_def] THEN
  xpull THEN
  xlet_auto THENL [xsimpl; ALL_TAC] THEN
  RFS[ARITH_ss; HashtableProof_REF_NUM_def] THEN
  xlet "POSTv bv. set_sep_cond (ml_NUM (4 * heuristic_size) bv) STAR
          HashtableProof_REF_ARRAY ar arr vlv STAR HashtableProof_REF_NUM ur heuristic_size" THENL
   [RFS[ARITH_ss; HashtableProof_REF_NUM_def] THEN
    xapp THEN xsimpl THEN
    RFS[ARITH_ss; ml_NUM_def] THEN
    ASM_EXISTS_TAC THEN
    (* kit: HOL4's srw_ss multiplies integer casts of numbers (its integer *)
    (* fragment is not in the kit's simpset): INT_OF_NUM_MUL is given        *)
    RFS[ARITH_ss; INT_OF_NUM_MUL];
    ALL_TAC] THEN
  xlet_auto THENL [xsimpl; ALL_TAC] THEN
  RFS[ARITH_ss; HashtableProof_REF_NUM_def] THEN
  xpull THEN
  xif THENL
   [RFS[ARITH_ss; HashtableProof_REF_ARRAY_def] THEN
    xapp THEN
    RFS[ARITH_ss; HashtableProof_HASHTABLE_def; hashtable_con_stamp_def; HashtableProof_REF_NUM_def] THEN
    xsimpl THEN
    RFS[ARITH_ss; PULL_EXISTS] THEN
    CONV_TAC (RESORT_EXISTS_CONV rev) THEN
    REPEAT (ASM_EXISTS_TAC THEN RFS[ARITH_ss]) THEN xsimpl THEN
    RFS[ARITH_ss; HashtableProof_REF_ARRAY_def] THEN xsimpl THEN
    REPEAT STRIP_TAC THEN
    ASM_EXISTS_TAC THEN RFS[ARITH_ss];
    RFS[ARITH_ss; HashtableProof_REF_ARRAY_def] THEN
    xlet "POSTv uv. HashtableProof_HASHTABLE a b hf cmp h htv" THENL
     [xapp THEN xsimpl THEN
      RFS[ARITH_ss; HashtableProof_HASHTABLE_def; hashtable_con_stamp_def;
          HashtableProof_REF_ARRAY_def; HashtableProof_REF_NUM_def] THEN
      xsimpl THEN
      RFS[ARITH_ss; PULL_EXISTS] THEN
      REPEAT (ASM_EXISTS_TAC THEN RFS[ARITH_ss]) THEN xsimpl THEN
      REPEAT STRIP_TAC THEN
      ASM_EXISTS_TAC THEN RFS[ARITH_ss];
      RFS[ARITH_ss; HashtableProof_HASHTABLE_def; hashtable_con_stamp_def;
          HashtableProof_REF_NUM_def; HashtableProof_REF_ARRAY_def] THEN
      xpull THEN
      xapp THEN
      RFS[ARITH_ss; HashtableProof_HASHTABLE_def; hashtable_con_stamp_def;
          HashtableProof_REF_ARRAY_def; HashtableProof_REF_NUM_def] THEN
      xsimpl THEN
      RFS[ARITH_ss; PULL_EXISTS] THEN
      REPEAT (ASM_EXISTS_TAC THEN RFS[ARITH_ss]) THEN xsimpl THEN
      REPEAT STRIP_TAC THEN
      ASM_EXISTS_TAC THEN RFS[ARITH_ss]]]);;
let _ = cf_save_spec "HashtableProof" "hashtable_insert_spec" hashtable_insert_spec;;
let hashtable_lookup_spec = prove
 (`!(a:A->v->bool) (b:B->v->bool) hf cmp htv k kv.
      a k kv ==>
      cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
        Hashtable_lookup_v [htv; kv]
        (HashtableProof_HASHTABLE a b hf cmp h htv)
        (POSTv v. set_sep_cond (OPTION_TYPE b (FLOOKUP h k) v) STAR
                  HashtableProof_HASHTABLE a b hf cmp h htv)`,
  REPEAT STRIP_TAC THEN
  xcf_with_def (ml_prog_fetch "Hashtable_lookup_v_def") THEN
  RFS[ARITH_ss; HashtableProof_HASHTABLE_def; hashtable_con_stamp_def; HashtableProof_REF_ARRAY_def] THEN
  xpull THEN
  xmatch THEN
  xlet_auto THENL
   [CONV_TAC (RESORT_EXISTS_CONV rev) THEN
    QEXISTS_TAC "arr" THEN xsimpl;
    ALL_TAC] THEN
  xsimpl THEN
  xlet_auto THENL [xsimpl; ALL_TAC] THEN
  xlet_auto THENL [xsimpl; ALL_TAC] THEN
  xlet_auto THENL [RFS[ARITH_ss; hashtable_inv_def] THEN xsimpl; ALL_TAC] THEN
  RFS[ARITH_ss; hashtable_inv_def] THEN
  xlet_auto THENL
   [xsimpl THEN RFS[ARITH_ss; NOT_NIL_EQ_LENGTH_NOT_0; MOD_LESS];
    (* HOL4's lookup_1_v_thm at its swapped types is MapProg's               *)
    (* mlmap_lookup_v_thm at A and B (see HASH1AUX_map_spec)                 *)
    xapp_spec (HASH1AUX_map_spec "mlmap_lookup_v_thm") THEN
    RFS[ARITH_ss; PULL_EXISTS] THEN
    CONV_TAC (RESORT_EXISTS_CONV rev) THEN
    MAP_EVERY QEXISTS_TAC ["a"; "b"; "EL (hf k MOD LENGTH vlv) buckets"; "k"] THEN
    xsimpl THEN
    QBY "LENGTH buckets = LENGTH vlv" (IMP_RES_TAC LIST_REL_LENGTH) THEN
    QBY "hf k MOD LENGTH vlv < LENGTH buckets"
      (RFS[ARITH_ss; LENGTH_NIL; NOT_NIL_EQ_LENGTH_NOT_0; MOD_LESS]) THEN
    QBY "MAP_TYPE a b (EL (hf k MOD LENGTH vlv) buckets) (EL (hf k MOD LENGTH vlv) vlv)"
      (RFS[ARITH_ss; LIST_REL_EL_EQN]) THEN
    SIMP[ARITH_ss] THEN
    REPLICATE_TAC 2 STRIP_TAC THEN
    MAP_EVERY QEXISTS_TAC ["ur"; "ar"; "hfv"; "vlv"; "arr"; "cmpv"; "heuristic_size"] THEN
    QBY "~(buckets = [])"
      (IMP_RES_TAC LIST_REL_LENGTH THEN RFS[ARITH_ss; NOT_NIL_EQ_LENGTH_NOT_0]) THEN
    QBY "map_ok (list_union buckets)"
      (QCASES_ON "buckets" THENL [RFS[ARITH_ss]; IMP_RES_TAC list_union_map_ok]) THEN
    QBY "mlmap_lookup (EL (hf k MOD LENGTH vlv) buckets) k =
         FLOOKUP (mlmap_to_fmap (list_union buckets)) k"
      (IMP_RES_TAC lookup_list_union THEN FS[ARITH_ss; mlmap_lookup_thm]) THEN
    RFS[ARITH_ss] THEN
    xsimpl THEN
    QEXISTS_TAC "buckets" THEN
    RFS[ARITH_ss; LIST_REL_EL_EQN]]);;
let _ = cf_save_spec "HashtableProof" "hashtable_lookup_spec" hashtable_lookup_spec;;
let hashtable_delete_spec = prove
 (`!(a:A->v->bool) (b:B->v->bool) hf cmp k kv htv.
      a k kv ==>
      cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
        Hashtable_delete_v [htv; kv]
        (HashtableProof_HASHTABLE a b hf cmp h htv)
        (POSTv uv. set_sep_cond (UNIT_TYPE one uv) STAR
                   HashtableProof_HASHTABLE a b hf cmp (h \\ k) htv)`,
  REPEAT STRIP_TAC THEN
  xcf_with_def (ml_prog_fetch "Hashtable_delete_v_def") THEN
  RFS[ARITH_ss; HashtableProof_HASHTABLE_def; hashtable_con_stamp_def; HashtableProof_REF_ARRAY_def;
      hashtable_inv_def] THEN
  xpull THEN
  xmatch THEN
  xlet_auto THENL [xsimpl; ALL_TAC] THEN
  xlet "POSTv bv. set_sep_cond (ml_NUM (LENGTH vlv) bv) STAR
          ar ~~> arr STAR cf_ARRAY arr vlv STAR HashtableProof_REF_NUM ur heuristic_size" THENL
   [xapp THEN xsimpl; ALL_TAC] THEN
  xlet_auto THENL [xsimpl; ALL_TAC] THEN
  xlet_auto THENL [xsimpl; ALL_TAC] THEN
  IMP_RES_TAC LIST_REL_LENGTH THEN
  QBY "hf k MOD LENGTH vlv < LENGTH buckets"
    (RFS[ARITH_ss; LENGTH_NIL; NOT_NIL_EQ_LENGTH_NOT_0; MOD_LESS]) THEN
  QBY "MAP_TYPE a b (EL (hf k MOD LENGTH vlv) buckets) (EL (hf k MOD LENGTH vlv) vlv)"
    (RFS[ARITH_ss; LIST_REL_EL_EQN]) THEN
  SIMP[ARITH_ss] THEN
  xlet_auto THENL [xsimpl; ALL_TAC] THEN
  xlet_auto THENL [xsimpl; ALL_TAC] THEN
  xlet_auto THENL [xsimpl; ALL_TAC] THEN
  xlet_auto THENL [xsimpl; ALL_TAC] THEN
  xlet_auto THENL [xsimpl; ALL_TAC] THEN
  xlet "POSTv fv. set_sep_cond (ml_BOOL (~(mlmap_null (EL (hf k MOD LENGTH vlv) buckets)) /\\
                    mlmap_null (mlmap_delete (EL (hf k MOD LENGTH vlv) buckets) k)) fv) STAR
          cf_ARRAY yv (LUPDATE v' (hf k MOD LENGTH vlv) vlv) STAR ar ~~> yv STAR
          HashtableProof_REF_NUM ur heuristic_size" THENL
   [xlog THEN
    CASE_TAC THEN xsimpl THEN
    (* kit K4: MapProg certificate at A, B (HASH1AUX_map_spec) *)
    xapp_spec (HASH1AUX_map_spec "mlmap_null_v_thm") THEN
    xsimpl THEN
    (* HOL4's goal_assum (first_assum o mp_then Any mp_tac) *)
    FIRST_ASSUM (IRULE_AT Any) THEN
    RW[ARITH_ss];
    ALL_TAC] THEN
  xlet "POSTv jv. set_sep_cond (ml_BOOL (~(mlmap_null (EL (hf k MOD LENGTH vlv) buckets)) /\\
                    mlmap_null (mlmap_delete (EL (hf k MOD LENGTH vlv) buckets) k) /\\
                    0 < heuristic_size) jv) STAR
          cf_ARRAY yv (LUPDATE v' (hf k MOD LENGTH vlv) vlv) STAR ar ~~> yv STAR
          HashtableProof_REF_NUM ur heuristic_size" THENL
   [xlog THEN
    RFS[ARITH_ss; HashtableProof_REF_NUM_def; ml_NUM_def] THEN
    (* kit: NOT_ss (HOL4's bool_ss De Morgan) is opt-in in the kit *)
    CASE_TAC THEN xsimpl THEN RFS[ARITH_ss; NOT_ss] THEN
    xpull THEN
    xlet_auto THENL [xsimpl; ALL_TAC] THEN
    xapp THEN
    xsimpl THEN RFS[ARITH_ss] THEN
    ASM_EXISTS_TAC THEN RW[ARITH_ss];
    ALL_TAC] THEN
  RFS[ARITH_ss; HashtableProof_REF_NUM_def; ml_NUM_def] THEN
  xpull THEN
  xif THENL
   [xlet_auto THENL [xsimpl; ALL_TAC] THEN
    RFS[ARITH_ss] THEN
    xlet_auto THENL [xsimpl; ALL_TAC] THEN
    xapp THEN
    xsimpl THEN RW[ARITH_ss] THEN
    MAP_EVERY QEXISTS_TAC ["ur"; "ar"; "hfv"; "LUPDATE v' (hf k MOD LENGTH vlv) vlv"; "arr";
                           "cmpv"; "heuristic_size - 1"; "nv2"] THEN
    xsimpl THEN
    QEXISTS_TAC "LUPDATE (mlmap_delete (EL (hf k MOD LENGTH vlv) buckets) k)
                   (hf k MOD LENGTH vlv) buckets" THEN
    IMP_RES_TAC list_union_lupdate_delete THEN FS[ARITH_ss] THEN
    (* HOL4's INT_NUM_SUB (int_arith) is not needed: the fact here is      *)
    (* ml_NUM (heuristic_size - 1) nv2                                     *)
    RFS[ARITH_ss; buckets_ok_delete; every_map_ok_delete; every_cmp_of_delete; list_rel_delete;
        NOT_NIL_EQ_LENGTH_NOT_0; ml_NUM_def; ml_INT_def];
    ALL_TAC] THEN
  xcon THEN
  xsimpl THEN
  xsimpl THEN
  (* HOL4's goal_assum (first_assum o mp_then Any mp_tac) *)
  FIRST_ASSUM (IRULE_AT Any) THEN
  QEXISTS_TAC "LUPDATE (mlmap_delete (EL (hf k MOD LENGTH vlv) buckets) k)
                 (hf k MOD LENGTH vlv) buckets" THEN
  IMP_RES_TAC list_union_lupdate_delete THEN FS[ARITH_ss] THEN
  RFS[ARITH_ss; buckets_ok_delete; every_map_ok_delete; every_cmp_of_delete; list_rel_delete;
      NOT_NIL_EQ_LENGTH_NOT_0]);;
let _ = cf_save_spec "HashtableProof" "hashtable_delete_spec" hashtable_delete_spec;;
let hashtable_clear_spec = prove
 (`!(a:A->v->bool) (b:B->v->bool) hf cmp htv.
      cfApp_app (p:(FFI->(mlstring,ffi)fmap)#(((mlstring)list#ffi_next)list))
        Hashtable_clear_v [htv]
        (HashtableProof_HASHTABLE a b hf cmp h htv)
        (POSTv uv. set_sep_cond (UNIT_TYPE one uv) STAR
                   HashtableProof_HASHTABLE a b hf cmp FEMPTY htv)`,
  REPEAT STRIP_TAC THEN
  xcf_with_def (ml_prog_fetch "Hashtable_clear_v_def") THEN
  RFS[ARITH_ss; HashtableProof_HASHTABLE_def; hashtable_con_stamp_def; HashtableProof_REF_ARRAY_def;
      hashtable_inv_def] THEN
  xpull THEN
  xmatch THEN
  xlet_auto THENL
   [CONV_TAC (RESORT_EXISTS_CONV rev) THEN
    QEXISTS_TAC "arr" THEN xsimpl;
    ALL_TAC] THEN
  xlet "POSTv bv. set_sep_cond (ml_NUM (LENGTH vlv) bv) STAR
          HashtableProof_REF_ARRAY ar arr vlv STAR HashtableProof_REF_NUM ur heuristic_size" THENL
   [RFS[ARITH_ss; HashtableProof_REF_ARRAY_def] THEN
    xapp THEN
    CONV_TAC (RESORT_EXISTS_CONV rev) THEN
    QEXISTS_TAC "vlv" THEN xsimpl;
    ALL_TAC] THEN
  RFS[ARITH_ss; HashtableProof_REF_NUM_def] THEN xpull THEN
  xlet "POSTv cv. SEP_EXISTS em. set_sep_cond (MAP_TYPE a b (mlmap_empty cmp) em) STAR
          HashtableProof_REF_ARRAY ar arr vlv STAR
          cf_ARRAY cv (REPLICATE (LENGTH vlv) em) STAR
          HashtableProof_REF_NUM ur heuristic_size" THENL
   [RFS[ARITH_ss; HashtableProof_REF_ARRAY_def; HashtableProof_REF_NUM_def] THEN
    xapp THEN
    ASM_EXISTS_TAC THEN
    CONV_TAC (RESORT_EXISTS_CONV rev) THEN
    MAP_EVERY QEXISTS_TAC ["a"; "b"; "cmp"] THEN xsimpl THEN
    REPEAT STRIP_TAC THEN QEXISTS_TAC "x" THEN RFS[ARITH_ss];
    ALL_TAC] THEN
  RFS[ARITH_ss; HashtableProof_REF_ARRAY_def; HashtableProof_REF_NUM_def] THEN xpull THEN
  xlet_auto THENL [xsimpl; ALL_TAC] THEN
  xlet_auto THENL [xsimpl; ALL_TAC] THEN
  RFS[ARITH_ss; ml_NUM_def] THEN
  xlet_auto THENL
   [xsimpl;
    xapp THEN
    CONV_TAC (RESORT_EXISTS_CONV rev) THEN
    QEXISTS_TAC "v'" THEN xsimpl THEN
    REPLICATE_TAC 2 STRIP_TAC THEN
    (* HOL4's &0 for the heuristic size: the number 0 here *)
    MAP_EVERY QEXISTS_TAC ["ur"; "ar"; "hfv"; "REPLICATE (LENGTH vlv) em"; "cv"; "cmpv"; "0"; "nv"] THEN
    RFS[ARITH_ss; ml_NUM_def] THEN xsimpl THEN
    QEXISTS_TAC "REPLICATE (LENGTH vlv) (mlmap_empty cmp)" THEN
    IMP_RES_TAC replicate_empty_map_thm THEN
    RFS[ARITH_ss; buckets_ok_empty; LIST_REL_REPLICATE_same; NOT_NIL_EQ_LENGTH_NOT_0] THEN
    (* kit K2: QCASES_ON parses its term alone: the map's value type annotated *)
    QCASES_ON "REPLICATE (LENGTH vlv) (mlmap_empty cmp:(A,B)map)" THENL
     [RFS[ARITH_ss; REPLICATE_NIL];
      QBY "~(CONS h' t = [])" (RFS[ARITH_ss; NOT_NIL_EQ_LENGTH_NOT_0]) THEN
      IMP_RES_TAC replicate_empty_map_thm THEN
      RFS[ARITH_ss; list_union_empty_maps]]]);;
let _ = cf_save_spec "HashtableProof" "hashtable_clear_spec" hashtable_clear_spec;;
