(* ========================================================================= *)
(* lightcake: the CakeML compiler of the port as a command-line program, in  *)
(* the manner of CakeML's cake (HOL4 compilerScript.sml's main):             *)
(*                                                                           *)
(*   lightcake [cake flags] [--time-limit=SECONDS] INPUT.cml [-o OUTPUT.S]   *)
(*                                                                           *)
(* The program is read from the file INPUT.cml; the output of the compiler  *)
(* is written to the file OUTPUT.S (by default INPUT with the suffix .S in   *)
(* place of .cml) and its error text goes to standard error.  The output    *)
(* file is written only when the compilation succeeds (exit status 0).  The *)
(* exit status is 1 when the error text is an error message ("### ..."),    *)
(* 2 for bad command-line arguments.  --help and --version print the texts  *)
(* of compiler.ml at the end of standard output (after the messages of     *)
(* HOL Light's loading) and need no input file.                             *)
(*                                                                           *)
(* The result is computed in the logic: the program evaluates               *)
(* lightcake_main_col cl input col (src/driver/compiler_eval.ml), a theorem  *)
(* |- lightcake_main_col cl input col = (out,err) of HOL Light's kernel, and *)
(* writes out and err.  col holds the register colourings, computed outside *)
(* the logic (src/driver/colour_oracle.ml) and checked in it; the code can   *)
(* differ from cake's, whose allocator (IRC) runs inside the compiler.       *)
(* This is slow: see doc/EXECUTABLES.md.  --time-limit (CPU                  *)
(* seconds, default none) stops an evaluation that takes too long (exit     *)
(* status 3).                                                                *)
(*                                                                           *)
(* Batch mode, for the tests (one loading for many programs):                *)
(*   lightcake --batch=IN_DIR --batch-out=OUT_DIR [--time-limit=SECONDS]    *)
(* compiles each IN_DIR/NAME.cml with the flags of IN_DIR/NAME.flags (one    *)
(* line, if the file exists) and writes OUT_DIR/NAME.out, NAME.err and       *)
(* NAME.status (the exit status that lightcake would give).                  *)
(*                                                                           *)
(* Built by the Makefile: tools/inline.py inlines the files that this one    *)
(* needs into build/lightcake.ml, which hol.sh compile and link build.       *)
(* The program loads (proves) those files when it starts.                    *)
(* ========================================================================= *)

let lc_usage_error s = prerr_endline ("lightcake: " ^ s); exit 2;;

let lc_read_channel ic =
  let b = Buffer.create 4096 in
  (try while true do Buffer.add_channel b ic 1 done with End_of_file -> ());
  Buffer.contents b;;

let lc_read_file f =
  let ic = open_in_bin f in
  let s = lc_read_channel ic in close_in ic; s;;

let lc_write_file f s =
  let oc = open_out_bin f in output_string oc s; close_out oc;;

let lc_flag_value pre a =
  let np = String.length pre in
  if String.length a >= np && String.sub a 0 np = pre
  then Some (String.sub a np (String.length a - np)) else None;;

(* lightcake's own flags and files, and the flags of the compiler *)
let lc_args, lc_time_limit, lc_batch, lc_files =
  let lim = ref 0.0 and bin = ref None and bout = ref None in
  let input = ref None and output = ref None in
  let rec go acc l =
    match l with
      [] -> List.rev acc
    | "-o" :: f :: rest ->
        if String.length f > 0 && f.[0] = '-'
        then lc_usage_error ("-o needs a file name, not " ^ f) else
        if !output <> None then lc_usage_error "more than one -o" else
        (output := Some f; go acc rest)
    | ["-o"] -> lc_usage_error "-o needs a file name"
    | a :: rest ->
        match lc_flag_value "--time-limit=" a, lc_flag_value "--batch=" a,
              lc_flag_value "--batch-out=" a with
          Some v,_,_ ->
            lim := (try float_of_string v with Failure _ -> lc_usage_error ("bad flag " ^ a));
            go acc rest
        | _,Some v,_ -> bin := Some v; go acc rest
        | _,_,Some v -> bout := Some v; go acc rest
        | _ ->
            if String.length a > 0 && a.[0] = '-' then go (a :: acc) rest
            else if !input <> None then lc_usage_error ("more than one input file: " ^ a)
            else (input := Some a; go acc rest) in
  let args = go [] (List.tl (Array.to_list Sys.argv)) in
  let cwd = Sys.getcwd () in
  let abs f = if Filename.is_relative f then Filename.concat cwd f else f in
  let batch = match !bin, !bout with
      None, None -> None
    | Some i, Some ou -> Some (abs i, abs ou)
    | _ -> lc_usage_error "--batch and --batch-out go together" in
  let files = match !input, !output with
      None, None -> None
    | None, Some _ -> lc_usage_error "-o without an input file"
    | Some i, out ->
        let out = match out with
            Some f -> f
          | None -> (if Filename.check_suffix i ".cml" then Filename.chop_suffix i ".cml"
                     else i) ^ ".S" in
        Some (abs i, abs out) in
  if batch <> None && files <> None then
    lc_usage_error "an input file and --batch do not go together";
  args, !lim, batch, files;;

let lc_only_info = List.mem "--help" lc_args || List.mem "--version" lc_args;;

(* the input file is read before the loading, which takes minutes, and the  *)
(* directory of the output file must exist                                 *)
let lc_input =
  if lc_only_info || lc_batch <> None then "" else
  match lc_files with
    None -> lc_usage_error
              "no input file (usage: lightcake [flags] INPUT.cml [-o OUTPUT.S]; --help for the flags)"
  | Some (i,out) ->
      let dir = Filename.dirname out in
      if not (Sys.file_exists dir && Sys.is_directory dir)
      then lc_usage_error ("no directory " ^ dir ^ " for the output file");
      let s = (try lc_read_file i with Sys_error m -> lc_usage_error m) in
      (* the same file, by another path or a link *)
      (try let si = Unix.stat i and so = Unix.stat out in
           if si.Unix.st_dev = so.Unix.st_dev && si.Unix.st_ino = so.Unix.st_ino
           then lc_usage_error "the output file is the input file"
       with Unix.Unix_error _ -> ());
      s;;

(* The repository is the working directory of the loading: the files of    *)
(* the port are read again (the kit records their needs lines).  The HOL    *)
(* Light directory is set by the prologue of tools/inline.py.               *)
let () =
  try Sys.chdir (try Sys.getenv "LIGHTCAKE_DIR" with Not_found -> lc_lightcake_dir)
  with Sys_error m -> lc_usage_error ("LIGHTCAKE_DIR: " ^ m);;

use_file_raise_failure := true;;

loadt "src/prelude.ml";;

loadt "src/driver/compiler_eval.ml";;

(* the characters of an mlstring literal (HOL Light's dest_string gives the *)
(* OCaml-escaped form)                                                     *)
let lc_mlstring tm =
  match tm with
    Comb(Const("implode",_),s) ->
      let b = Buffer.create 4096 in
      List.iter (fun c -> Buffer.add_char b (dest_char c)) (dest_list s);
      Buffer.contents b
  | _ -> failwith "lightcake: the result is not a string literal";;

let lc_mk_mlstring s = mk_comb(`implode`, mk_string s);;

type lc_result = Lc_ok of thm | Lc_time | Lc_stuck of string;;

let lc_contains s sub =
  let n = String.length s and m = String.length sub in
  let rec go i = i + m <= n && (String.sub s i m = sub || go (i + 1)) in
  go 0;;

let lc_log = lc_progress;;

ce_progress := lc_log;;

(* the standard output, the standard error and the exit status of cake on  *)
(* the flags args and the input; 3: time limit, 4: evaluation stuck         *)
let lc_compile (args:string list) (input:string) =
  if List.mem "--version" args then
    lc_mlstring (rhs (concl (ce_eval `current_build_info_str`))) ^ "\n", "", 0
  else if List.mem "--help" args then
    lc_mlstring (rhs (concl (ce_eval `help_string`))), "", 0
  else
    let cl = mk_list (map lc_mk_mlstring args, `:mlstring`) in
    (* the colourings of the register allocator from colour_oracle.ml: the *)
    (* theorem is about lightcake_main_col with them (compiler_eval.ml)     *)
    let mk col = list_mk_comb (`lightcake_main_col`, [cl; mk_string input; col]) in
    match (try Lc_ok (ce_eval_col ~lim:lc_time_limit mk) with
             Failure "mlp_eval: time limit" -> Lc_time
           | Failure s -> Lc_stuck s) with
      Lc_time ->
        "", Printf.sprintf "lightcake: time limit of %.0fs exceeded\n" lc_time_limit, 3
    | Lc_stuck s ->
        let inference = exists (fun c -> lc_contains s c) ce_inference_consts in
        "", "lightcake: " ^ s ^ "\n" ^
            (if inference then
               "lightcake: type inference cannot be evaluated in the logic (its unifier is\n\
                lightcake: specified for well-formed substitutions only, and HOL4's executable\n\
                lightcake: unifier is not ported); use --skip_type_inference=true\n"
             else ""), 4
    | Lc_ok th ->
        let out,err = dest_pair (rhs (concl th)) in
        let out = lc_mlstring out and err = lc_mlstring err in
        out, err, (if String.length err >= 3 && String.sub err 0 3 = "###" then 1 else 0);;

let lc_split_flags s =
  filter (fun w -> w <> "")
    (String.split_on_char ' ' (String.map (fun c -> if c = '\n' || c = '\t' then ' ' else c) s));;

let () =
  Format.print_flush ();
  lc_log "loaded";
  match lc_batch with
    None ->
      let out,err,code = lc_compile lc_args lc_input in
      lc_log "evaluated";
      (match lc_files with
         Some (_,outf) when not lc_only_info ->
           if code = 0 then
             (try lc_write_file outf out with Sys_error m ->
                prerr_endline ("lightcake: " ^ m); exit 2)
       | _ -> print_string out; flush stdout);
      prerr_string err; flush stderr;
      exit code
  | Some (indir,outdir) ->
      let names = List.sort compare
        (filter (fun f -> Filename.check_suffix f ".cml") (Array.to_list (Sys.readdir indir))) in
      (try Sys.mkdir outdir 0o755 with Sys_error _ -> ());
      List.iter (fun f ->
          let name = Filename.chop_suffix f ".cml" in
          let flagf = Filename.concat indir (name ^ ".flags") in
          let flags = if Sys.file_exists flagf then lc_split_flags (lc_read_file flagf) else [] in
          let t0 = Unix.gettimeofday () in
          let out,err,code = lc_compile (lc_args @ flags) (lc_read_file (Filename.concat indir f)) in
          let base = Filename.concat outdir name in
          lc_write_file (base ^ ".out") out;
          lc_write_file (base ^ ".err") err;
          lc_write_file (base ^ ".status") (string_of_int code ^ "\n");
          Printf.eprintf "lightcake: %s: status %d (%.1fs)\n%!" name code
            (Unix.gettimeofday () -. t0)) names;
      exit 0;;
