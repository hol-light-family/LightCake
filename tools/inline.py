#!/usr/bin/env python3
"""Inline the loads of a LightCake root file into one OCaml file for HOL
Light's native compilation (hol.sh compile, then hol.sh link).

  inline.py --lightcake DIR --hol DIR --root FILE --out FILE.ml

Every top-level line `needs "f";;`, `loadt "f";;` or `loads "f";;` of the root
file is replaced, recursively, by the contents of f (a file that needs loads a
second time is left out, as needs does).  Files are looked up as HOL Light does
after src/prelude.ml: in DIR/src, in DIR, in the HOL Light directory ("loads":
only there).

The kit replaces HOL Light's needs (src/kit/simp.ml): it records the file being
loaded (cake_loading) and its needs lines (cake_file_deps), on which the kit's
file-scoped simpsets depend.  Once the inlined text has defined that wrapper,
each inlined needs is surrounded by lc_needs_enter / lc_needs_leave, which do
what the wrapper does around HOL Light's needs, so that the proofs run as they
do in an interactive session.

The output opens Hol_lib.  `#install_printer` and `#trace` directives are left
out (they are toplevel directives).  With LIGHTCAKE_VERBOSE set, lc_progress
prints the name of each file on standard error as it starts loading (lc_t0:
the start).  A file that ends inside a comment, a string or a quotation (as
this scanner reads it) is an error.  lc_lightcake_dir
and lc_hollight_dir are the directories given, the defaults of LIGHTCAKE_DIR
and HOLLIGHT_DIR when the program runs.  The output is rewritten only if its
text changes (so that make does not recompile it).
"""
import argparse, os, re, sys

ap = argparse.ArgumentParser()
ap.add_argument("--lightcake", required=True)
ap.add_argument("--hol", required=True)
ap.add_argument("--root", required=True)
ap.add_argument("--out", required=True)
opts = ap.parse_args()

lc = os.path.realpath(opts.lightcake)
hol = os.path.realpath(opts.hol)
src = os.path.join(lc, "src")
LOAD_RE = re.compile(r'^(needs|loadt|loads)\s+"([^"]+)"\s*;;\s*$')
SIMP = os.path.realpath(os.path.join(src, "kit/simp.ml"))


def resolve(kind, f):
    if os.path.isabs(f):
        return os.path.realpath(f)
    dirs = [hol] if kind == "loads" else [src, lc, hol]
    for d in dirs:
        p = os.path.join(d, f)
        if os.path.exists(p):
            return os.path.realpath(p)
    sys.exit("inline.py: cannot find %s \"%s\"" % (kind, f))


def scan(line, state):
    """the lexical state (comment depth, in a string, in a `term quotation`)
    after line: OCaml's lexical structure with HOL Light's quotations, enough
    to tell a load line inside a comment from one outside"""
    depth, in_str, in_quot = state
    i = 0
    while i < len(line):
        c = line[i]
        if in_quot:
            if c == '`':
                in_quot = False
        elif in_str:
            if c == '\\':
                i += 2
                continue
            if c == '"':
                in_str = False
        elif line.startswith("(*", i):
            depth += 1
            i += 2
            continue
        elif depth > 0 and line.startswith("*)", i):
            depth -= 1
            i += 2
            continue
        elif c == '"':
            in_str = True
        elif c == "'" and (line.startswith("'\"'", i) or line.startswith("'`'", i)):
            i += 3
            continue
        elif c == "'" and line.startswith("'\\\"'", i):
            i += 4
            continue
        elif c == '`' and depth == 0:
            in_quot = True
        i += 1
    return depth, in_str, in_quot


def ocaml_str(s):
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'


PROLOGUE = '''
let lc_t0 = Unix.gettimeofday ();;
(* the directories of the repository and of HOL Light given to inline.py   *)
let lc_lightcake_dir = @LIGHTCAKE@;;
let lc_hollight_dir = @HOLLIGHT@;;
(* the HOL Light directory ("$" of the load path): HOLLIGHT_DIR, else the  *)
(* one the program was built with                                          *)
let () = if Sys.getenv_opt "HOLLIGHT_DIR" = None then hol_dir := lc_hollight_dir;;
let lc_progress s =
  if Sys.getenv_opt "LIGHTCAKE_VERBOSE" <> None then
    Printf.eprintf "[%8.1fs] %s\\n%!" (Unix.gettimeofday () -. lc_t0) s;;
'''

HOOKS = '''
let lc_needs_enter s =
  (* the program reads the files of the port when it runs (LIGHTCAKE_DIR) *)
  let s' = try file_on_path (!load_path) s with Not_found ->
    (prerr_endline ("lightcake: cannot find " ^ s ^ " of the port (in " ^
                    Sys.getcwd () ^ "/src; set LIGHTCAKE_DIR)");
     exit 2) in
  cake_file_deps := (s',read_needs_lines s') ::
                    filter (fun (g,_) -> g <> s') (!cake_file_deps);
  kit_deps_changed ();
  cake_loading := s' :: !cake_loading;;
let lc_needs_leave () = cake_loading := tl (!cake_loading);;
'''

segments = []          # texts
loaded = set()
wrapper = [False]      # the kit's needs wrapper is defined


def emit(text):
    segments.append(text)


def inline(path, kind, name):
    use_wrapper = kind == "needs" and wrapper[0]
    emit("let () = lc_progress %s;;\n" % ocaml_str(name))
    if use_wrapper:
        emit("let () = lc_needs_enter %s;;\n" % ocaml_str(name))
    state = (0, False, False)
    buf = []
    with open(path) as fh:
        for ln in fh:
            m = LOAD_RE.match(ln)
            if m and state == (0, False, False):
                emit("".join(buf))
                buf = []
                emit("let () = ();;\n")
                k, f = m.group(1), m.group(2)
                p = resolve(k, f)
                if not (k == "needs" and p in loaded):
                    loaded.add(p)
                    inline(p, k, f)
                continue
            if ln.startswith("#install_printer") or ln.startswith("#trace"):
                buf.append("(* toplevel directive left out: %s *)\n"
                           % ln.strip().replace("*)", "* )"))
            else:
                buf.append(ln)
            state = scan(ln, state)
    if state != (0, False, False):
        sys.exit("inline.py: %s ends inside a %s" % (path,
                 "comment" if state[0] else "string" if state[1] else "quotation"))
    emit("".join(buf))
    emit("\nlet () = ();;\n")
    if use_wrapper:
        emit("let () = lc_needs_leave ();;\n")
    if path == SIMP:
        emit(HOOKS)
        wrapper[0] = True


emit(PROLOGUE.replace("@LIGHTCAKE@", ocaml_str(lc)).replace("@HOLLIGHT@", ocaml_str(hol)))
root = os.path.realpath(opts.root)
inline(root, "loadt", os.path.basename(root))

text = "open Hol_lib;;\nopen Hol_loader;;\n" + "".join(segments)
old = None
if os.path.exists(opts.out):
    with open(opts.out) as fh:
        old = fh.read()
if text != old:
    os.makedirs(os.path.dirname(os.path.abspath(opts.out)), exist_ok=True)
    with open(opts.out, "w") as fh:
        fh.write(text)
print("inline.py: %d files, %d lines%s"
      % (len(loaded) + 1, text.count("\n"), "" if text != old else " (unchanged)"))
