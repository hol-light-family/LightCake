(* ========================================================================= *)
(* fsFFI: port of HOL4 basis/fsFFIScript.sml (CakeML v3479).                 *)
(* Logical model of filesystem and I/O streams.                              *)
(*                                                                           *)
(* Notes on the rendering:                                                   *)
(* - Names (doc/names.tsv): the file-system model operations and             *)
(*   the encoders have the prefix fsFFI_ (fsFFI_nextFD, fsFFI_openFile,      *)
(*   fsFFI_read, fsFFI_write, fsFFI_encode_inode, fsFFI_encode, ...), their  *)
(*   theorems too (fsFFI_read_def, ...); the record IO_fs has the fields     *)
(*   IO_fs_inode_tbl, IO_fs_files, IO_fs_infds, IO_fs_numchars, IO_fs_maxFD  *)
(*   (HOL4 fs.infds is IO_fs_infds fs; fs with infds := v is                 *)
(*   IO_fs_infds_fupd (combin_K v) fs; fs with infds updated_by f is         *)
(*   IO_fs_infds_fupd f fs; a multiple update fs with <| f1 := v1; ... |>    *)
(*   applies the update of f1 outermost, as HOL4's parser does).  The ffi    *)
(*   value functions Str, Num, Cons, Stream are cf_Str, cf_Num, cf_Cons and  *)
(*   cf_Stream.                                                              *)
(* - HOL4's option monad syntax is written out: do x <- m; r od is           *)
(*   OPTION_BIND m (\x. r), do m; r od is OPTION_IGNORE_BIND m r, assert is  *)
(*   OPTION_GUARD, return is SOME, m1 ++ m2 is OPTION_CHOICE m1 m2; the      *)
(*   paired bind do (a,b) <- m; r od is OPTION_BIND m (\p. match p with      *)
(*   (a,b) -> r).                                                            *)
(* - HOL4's Overload isFile = (\inode. ?fnm. inode = File fnm) is written    *)
(*   out (beta-reduced, as HOL4's parser does) where it is used: closeFD.   *)
(* - word8 is byte, n2w is word, w2n is val, 0w is word 0; LEAST is minimal; *)
(*   [||] is LNIL; K is combin_K; ## is PAIR_MAP (infix, right associative  *)
(*   as in HOL4); HOL4 () is one; an mlstring literal is implode of a       *)
(*   string literal; h :: t ++ l (:: binds tighter than ++ in HOL4) is       *)
(*   APPEND (CONS h t) l and ++ is left associative.                         *)
(* - The commented-out HOL4 definition ffi_seek is not ported.               *)
(* ========================================================================= *)

needs "misc/misc.ml";;
needs "basis/pure/mlstring.ml";;
needs "characteristic/cfHeapsBase.ml";;
needs "basis/Marshalling.ml";;

type_invention_error := true;;

(* Logical model of filesystem and I/O streams *)

(* regular files and unnamed streams *)
let inode_INDUCT,inode_RECURSION = cake_type
  "inode = UStream mlstring | File mlstring";;

(* HOL4: Overload isFile = (\inode. ?fnm. inode = File fnm), see the header *)

let mode_INDUCT,mode_RECURSION = cake_type
  "mode = ReadMode | WriteMode";;

(* inode_tbl: maps each existing inode to its content                        *)
(* files: maps each filename to its inode identifier                         *)
(* infds: descriptor * (filename * mode * position)                          *)
(* numchars: stream of num modeling the nondeterministic output of read and  *)
(*   write                                                                   *)
(* maxFD: file descriptors are encoded on 8 bytes but there might be OS      *)
(*   limits, so we define this limit as maxFD (ulimit -n has a usual value   *)
(*   of 1024)                                                                *)

let IO_fs_INFO = cake_record "IO_fs"
  ["inode_tbl","(inode#(char list))list";
   "files","(mlstring#mlstring)list";
   "infds","(num#(inode#mode#num))list";
   "numchars","(num)llist";
   "maxFD","num"];;

let IO_fs_component_equality = IO_fs_INFO.ri_component_equality;;

let with_same_numchars = prove
 (`IO_fs_numchars_fupd (combin_K (IO_fs_numchars fs)) fs = fs`,
  RW[IO_fs_component_equality]);;

let fsFFI_get_file_content_def = cake_def
  `fsFFI_get_file_content fs fd =
     OPTION_BIND (ALOOKUP (IO_fs_infds fs) fd) (\p.
       match p with
         (ino,md,off) ->
           OPTION_BIND (ALOOKUP (IO_fs_inode_tbl fs) ino) (\c.
             SOME (c,off)))`;;

(* find smallest unused descriptor index *)
let fsFFI_nextFD_def = cake_def
  `fsFFI_nextFD fsys = minimal n. ~MEM n (MAP FST (IO_fs_infds fsys))`;;

(* adds a new file in infds *)
let fsFFI_openFile_def = cake_def
  `fsFFI_openFile fnm fsys md pos =
     let fd = fsFFI_nextFD fsys in
       OPTION_IGNORE_BIND (OPTION_GUARD (fd <= IO_fs_maxFD fsys))
        (OPTION_BIND (ALOOKUP (IO_fs_files fsys) fnm) (\iname.
         OPTION_IGNORE_BIND (ALOOKUP (IO_fs_inode_tbl fsys) (File iname))
          (SOME (fd,
                 IO_fs_infds_fupd
                   (combin_K (CONS (fsFFI_nextFD fsys,File iname,md,pos)
                                   (IO_fs_infds fsys))) fsys))))`;;

let fsFFI_openFileFS_def = cake_def
  `fsFFI_openFileFS fnm fs md pos =
     match fsFFI_openFile fnm fs md pos with
       NONE -> fs
     | SOME (_,fs') -> fs'`;;

(* adds a new file in infds and truncate it *)
let fsFFI_openFile_truncate_def = cake_def
  `fsFFI_openFile_truncate fnm fsys md =
     let fd = fsFFI_nextFD fsys in
       OPTION_IGNORE_BIND (OPTION_GUARD (fd <= IO_fs_maxFD fsys))
        (OPTION_BIND (ALOOKUP (IO_fs_files fsys) fnm) (\iname.
         OPTION_IGNORE_BIND (ALOOKUP (IO_fs_inode_tbl fsys) (File iname))
          (SOME (fd,
                 IO_fs_inode_tbl_fupd (AFUPDKEY (File iname) (\x. ""))
                   (IO_fs_infds_fupd
                      (combin_K (CONS (fsFFI_nextFD fsys,File iname,md,0)
                                      (IO_fs_infds fsys))) fsys)))))`;;

(* checks if a descriptor index is in infds *)
let fsFFI_validFD_def = cake_def
  `fsFFI_validFD fd fs <=> fd IN FDOM (alist_to_fmap (IO_fs_infds fs))`;;

(* increase by n the position in file descriptor and dump numchar's head *)
let fsFFI_bumpFD_def = cake_def
  `fsFFI_bumpFD fd fs n =
     IO_fs_numchars_fupd (combin_K (THE (LTL (IO_fs_numchars fs))))
       (IO_fs_infds_fupd (AFUPDKEY fd (I ## I ## (+) n)) fs)`;;

(* reads several chars and update position *)
let fsFFI_read_def = cake_def
  `fsFFI_read fd fs n =
     OPTION_BIND (ALOOKUP (IO_fs_infds fs) fd) (\p.
       match p with
         (ino,md,off) ->
           OPTION_IGNORE_BIND (OPTION_GUARD (md = ReadMode))
            (OPTION_BIND (ALOOKUP (IO_fs_inode_tbl fs) ino) (\content.
             OPTION_BIND (LHD (IO_fs_numchars fs)) (\strm.
               let k = MIN n (MIN (LENGTH content - off) (SUC strm)) in
               SOME (TAKE k (DROP off content),fsFFI_bumpFD fd fs k)))))`;;

(* replaces the content of the file in fs with filename fnm, set the        *)
(* position in the file and skip k fsnumchars elements                       *)
let fsFFI_fsupdate_def = cake_def
  `fsFFI_fsupdate fs fd k pos content =
     match ALOOKUP (IO_fs_infds fs) fd with
       NONE -> fs
     | SOME (fnm,_) ->
         IO_fs_inode_tbl_fupd
           (combin_K (AFUPDKEY fnm (combin_K content) (IO_fs_inode_tbl fs)))
           (IO_fs_numchars_fupd
              (combin_K (THE (LDROP k (IO_fs_numchars fs))))
              (IO_fs_infds_fupd
                 (combin_K (AFUPDKEY fd (I ## I ## combin_K pos) (IO_fs_infds fs)))
                 fs))`;;

(* "The write function returns the number of bytes successfully written    *)
(* into the array, which may at times be less than the specified nbytes.   *)
(* It returns -1 if an exceptional condition is encountered."  (can it be  *)
(* 0?)  HOL4's comment at the final return: an unspecified error occurred.  *)
let fsFFI_write_def = cake_def
  `fsFFI_write fd n chars fs =
     OPTION_BIND (ALOOKUP (IO_fs_infds fs) fd) (\p.
       match p with
         (ino,md,off) ->
           OPTION_IGNORE_BIND (OPTION_GUARD (md = WriteMode))
            (OPTION_BIND (ALOOKUP (IO_fs_inode_tbl fs) ino) (\content.
             OPTION_IGNORE_BIND (OPTION_GUARD (n <= LENGTH chars))
              (OPTION_IGNORE_BIND (OPTION_GUARD (~(IO_fs_numchars fs = LNIL)))
               (OPTION_BIND (LHD (IO_fs_numchars fs)) (\strm.
                  let k = MIN n strm in
                  SOME (k,fsFFI_fsupdate fs fd 1 (off + k)
                             (APPEND (APPEND (TAKE off content) (TAKE k chars))
                                     (DROP (off + k) content)))))))))`;;

(* remove file from infds *)
let fsFFI_closeFD_def = cake_def
  `fsFFI_closeFD fd fsys =
     OPTION_BIND (ALOOKUP (IO_fs_infds fsys) fd) (\p.
       match p with
         (fnm,md,off) ->
           OPTION_IGNORE_BIND (OPTION_GUARD (?fnm'. fnm = File fnm'))
            (SOME (one,IO_fs_infds_fupd (combin_K (ADELKEY fd (IO_fs_infds fsys)))
                                       fsys)))`;;

(* Specification of the FFI functions operating on the above model:         *)
(* open_in, open_out, read, write, close                                     *)

(* truncate byte list after null byte and convert into char list *)
let fsFFI_getNullTermStr_def = cake_def
  `fsFFI_getNullTermStr (bytes:byte list) =
     let sz = findi (word 0) bytes in
       if sz = LENGTH bytes then NONE
       else SOME (MAP (CHR o val) (TAKE sz bytes))`;;

(* read file name from the first non null bytes, open the file with read    *)
(* access, return result code in first byte, write its file descriptor     *)
(* index in the second byte                                                  *)
let ffi_open_in_def = cake_def
  `ffi_open_in (conf:byte list) bytes fs =
     OPTION_CHOICE
       (OPTION_IGNORE_BIND (OPTION_GUARD (9 <= LENGTH bytes))
         (OPTION_BIND (fsFFI_getNullTermStr conf) (\fname.
          OPTION_BIND (fsFFI_openFile (implode fname) fs ReadMode 0) (\p.
            match p with
              (fd,fs') ->
                SOME (FFIreturn (APPEND (CONS (word 0) (n2w8 fd)) (DROP 9 bytes))
                                fs')))))
       (OPTION_IGNORE_BIND (OPTION_GUARD (0 < LENGTH bytes))
         (SOME (FFIreturn (LUPDATE (word 1) 0 bytes) fs)))`;;

(* open append:                                                              *)
(*   contents <- ALOOKUP fs.inode_tbl (implode fname);                       *)
(*   (fd, fs') <- openFile (implode fname) fs (LENGTH contents);             *)

(* open for writing; position: the beginning of the file.  The file is      *)
(* truncated to zero length if it already exists.  TODO: It is created if   *)
(* it does not already exists.                                               *)
let ffi_open_out_def = cake_def
  `ffi_open_out (conf:byte list) bytes fs =
     OPTION_CHOICE
       (OPTION_IGNORE_BIND (OPTION_GUARD (9 <= LENGTH bytes))
         (OPTION_BIND (fsFFI_getNullTermStr conf) (\fname.
          OPTION_BIND (fsFFI_openFile_truncate (implode fname) fs WriteMode) (\p.
            match p with
              (fd,fs') ->
                OPTION_IGNORE_BIND (OPTION_GUARD (fd <= 255))
                 (SOME (FFIreturn (APPEND (CONS (word 0) (n2w8 fd)) (DROP 9 bytes))
                                  fs'))))))
       (OPTION_IGNORE_BIND (OPTION_GUARD (0 < LENGTH bytes))
         (SOME (FFIreturn (LUPDATE (word 1) 0 bytes) fs)))`;;

(* [descriptor index (8 bytes); number of char to read (2 bytes); buffer]    *)
(*   -> [return code; number of read chars (2 bytes); read chars]            *)
(* corresponding system call: ssize_t read(int fd, void buf, size_t count)  *)
(* HOL4's comments in the body: the buffer contains at least the number of  *)
(* requested bytes; return ok code and list of chars (the end of the array  *)
(* may remain unchanged); inaccurate: when an error occurs, it is left      *)
(* unspecified whether the file position (if any) changes.                  *)
let ffi_read_def = cake_def
  `ffi_read (conf:byte list) bytes fs =
     match bytes with
       CONS n1 (CONS n0 (CONS pad1 (CONS pad2 tll))) ->
         OPTION_CHOICE
           (OPTION_IGNORE_BIND (OPTION_GUARD (LENGTH conf = 8))
             (OPTION_IGNORE_BIND (OPTION_GUARD (LENGTH tll >= w22n [n1; n0]))
               (OPTION_BIND (fsFFI_read (w82n conf) fs (w22n [n1; n0])) (\p.
                  match p with
                    (l,fs') ->
                      SOME (FFIreturn
                              (APPEND (APPEND (APPEND (CONS (word 0) (n2w2 (LENGTH l)))
                                                      [pad2])
                                              (MAP (word o ORD) l))
                                      (DROP (LENGTH l) tll))
                              fs')))))
           (SOME (FFIreturn (LUPDATE (word 1) 0 bytes) fs))
     | _ -> NONE`;;

(* [descriptor index; number of chars to write; chars to write]             *)
(*   -> [return code; number of written chars]                               *)
(* corresponding system call:                                                *)
(* ssize_t write(int fildes, const void buf, size_t nbytes)                  *)
(* HOL4's comments in the body: the buffer contains at least the number of  *)
(* requested bytes; return ok code and number of bytes written; return      *)
(* error code.                                                               *)
let ffi_write_def = cake_def
  `ffi_write (conf:byte list) bytes fs =
     match bytes with
       CONS n1 (CONS n0 (CONS off1 (CONS off0 tll))) ->
         OPTION_CHOICE
           (OPTION_IGNORE_BIND (OPTION_GUARD (LENGTH conf = 8))
             (OPTION_IGNORE_BIND (OPTION_GUARD (LENGTH tll >= w22n [off1; off0]))
               (OPTION_BIND
                  (fsFFI_write (w82n conf) (w22n [n1; n0])
                     (MAP (CHR o val) (DROP (w22n [off1; off0]) tll)) fs) (\p.
                  match p with
                    (nw,fs') ->
                      SOME (FFIreturn (APPEND (CONS (word 0) (n2w2 nw)) (CONS off0 tll))
                                      fs')))))
           (SOME (FFIreturn (LUPDATE (word 1) 0 bytes) fs))
     | _ -> NONE`;;

(* closes a file given its descriptor index *)
let ffi_close_def = cake_def
  `ffi_close (conf:byte list) (bytes:byte list) fs =
     OPTION_IGNORE_BIND (OPTION_GUARD (LENGTH bytes >= 1))
      (OPTION_IGNORE_BIND (OPTION_GUARD (LENGTH conf = 8))
        (OPTION_CHOICE
           (OPTION_BIND (fsFFI_closeFD (w82n conf) fs) (\p.
              match p with
                (_,fs') -> SOME (FFIreturn (LUPDATE (word 0) 0 bytes) fs')))
           (SOME (FFIreturn (LUPDATE (word 1) 0 bytes) fs))))`;;

(* HOL4 has a commented-out ffi_seek here (not ported) *)

(* Packaging up the model as an ffi_part *)

let fsFFI_encode_inode_def = cake_def
  `(fsFFI_encode_inode (UStream s) = cf_Cons (cf_Num 0) (cf_Str s)) /\
   (fsFFI_encode_inode (File s) = cf_Cons (cf_Num 1) (cf_Str s))`;;

let fsFFI_encode_inode_tbl_def = cake_def
  `fsFFI_encode_inode_tbl tbl =
     encode_list (encode_pair fsFFI_encode_inode (cf_Str o implode)) tbl`;;

let fsFFI_encode_mode_def = cake_def
  `(fsFFI_encode_mode ReadMode = cf_Num 0) /\
   (fsFFI_encode_mode WriteMode = cf_Num 1)`;;

let fsFFI_encode_fds_def = cake_def
  `fsFFI_encode_fds fds =
     encode_list (encode_pair cf_Num
                    (encode_pair fsFFI_encode_inode
                       (encode_pair fsFFI_encode_mode cf_Num))) fds`;;

let fsFFI_encode_files_def = cake_def
  `fsFFI_encode_files fs = encode_list (encode_pair cf_Str cf_Str) fs`;;

let fsFFI_encode_def = cake_def
  `fsFFI_encode fs =
     cf_Cons
       (cf_Cons
          (cf_Cons
             (cf_Cons (fsFFI_encode_inode_tbl (IO_fs_inode_tbl fs))
                      (fsFFI_encode_fds (IO_fs_infds fs)))
             (cf_Stream (IO_fs_numchars fs)))
          (fsFFI_encode_files (IO_fs_files fs)))
       (cf_Num (IO_fs_maxFD fs))`;;

let encode_inode_11 = prove
 (`!x y. fsFFI_encode_inode x = fsFFI_encode_inode y <=> x = y`,
  REPEAT GEN_TAC THEN QCASES_ON "x" THEN QCASES_ON "y" THEN
  FS[fsFFI_encode_inode_def]);;
let _ = cake_add_simps [encode_inode_11];;

let encode_inode_tbl_11 = prove
 (`!xs ys. fsFFI_encode_inode_tbl xs = fsFFI_encode_inode_tbl ys <=> xs = ys`,
  RW[] THEN EQ_TAC THEN RW[fsFFI_encode_inode_tbl_def] THEN
  DRULE encode_list_11 THEN ANTS_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM] THEN FS[encode_pair_def; o_THM]; SIMP[]]);;
let _ = cake_add_simps [encode_inode_tbl_11];;

let encode_mode_11 = prove
 (`!x y. fsFFI_encode_mode x = fsFFI_encode_mode y <=> x = y`,
  REPEAT GEN_TAC THEN QCASES_ON "x" THEN QCASES_ON "y" THEN
  RW[fsFFI_encode_mode_def]);;
let _ = cake_add_simps [encode_mode_11];;

let encode_fds_11 = prove
 (`!xs ys. fsFFI_encode_fds xs = fsFFI_encode_fds ys <=> xs = ys`,
  RW[] THEN EQ_TAC THEN RW[fsFFI_encode_fds_def] THEN
  DRULE encode_list_11 THEN
  FS[encode_pair_def; FORALL_PAIR_THM; fsFFI_encode_inode_def]);;
let _ = cake_add_simps [encode_fds_11];;

let encode_files_11 = prove
 (`!xs ys. fsFFI_encode_files xs = fsFFI_encode_files ys <=> xs = ys`,
  RW[] THEN EQ_TAC THEN RW[fsFFI_encode_files_def] THEN
  DRULE encode_list_11 THEN
  FS[encode_pair_def; FORALL_PAIR_THM]);;
let _ = cake_add_simps [encode_files_11];;

(* HOL4: encode_11 *)
let fsFFI_encode_11 = prove
 (`!x y. fsFFI_encode x = fsFFI_encode y <=> x = y`,
  FS[fsFFI_encode_def] THEN RW[] THEN EQ_TAC THEN RW[] THEN
  FS[IO_fs_component_equality]);;
let _ = cake_add_simps [fsFFI_encode_11];;

(* HOL4: encode_decode_exists (local) *)
let fsFFI_encode_decode_exists = prove
 (`?decode. !cls. decode (fsFFI_encode cls) = SOME cls`,
  QEXISTS_TAC "\\f. some c. fsFFI_encode c = f" THEN
  FS[fsFFI_encode_11; some_EQ]);;

(* HOL4: decode_encode, new_specification of decode *)
let fsFFI_decode_encode =
  new_specification ["fsFFI_decode"] fsFFI_encode_decode_exists;;
let _ = cake_add_simps [fsFFI_decode_encode];;

let fs_ffi_part_def = cake_def
  `fs_ffi_part =
     (fsFFI_encode,fsFFI_decode,
      [(implode "open_in",ffi_open_in);
       (implode "open_out",ffi_open_out);
       (implode "read",ffi_read);
       (implode "write",ffi_write);
       (implode "close",ffi_close)])`;;
