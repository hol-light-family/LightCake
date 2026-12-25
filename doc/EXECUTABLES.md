# Native executables: `bin/lightcake` and `bin/ag32sim`

`make` builds `bin/lightcake`, the port's CakeML compiler for the ag32 target
as a command-line program in the manner of CakeML's `cake`, and
`bin/ag32sim`, a simulator that runs its output (see
[below](#the-simulator-binag32sim)). Neither is needed for loading or
checking the port (`make.ml`, `check.ml`).

    make HOLLIGHT_DIR=/path/to/hol-light     # or with hol.sh on the PATH
    make test                                # quick tests (about 3 minutes)
    make test-asm                            # assembly tests (about 7 minutes)
    make test-ag32                           # compile and run (about 10 minutes)

HOL Light must be built with `HOLLIGHT_USE_MODULE=1` (it then has
`hol_lib.cmxa`; see HOL Light's README).

## Usage

    bin/lightcake [cake flags] [--time-limit=SECONDS] prog.cml [-o prog.S]

The program is read from the input file, and the compiler's output is written
to the output file (by default the input file with `.S` in place of `.cml`).
The output file is written only when the compilation succeeds (exit status
0); otherwise an output file of an earlier run is left as it is. The error
text goes to standard error. The exit status is 1 when the error text is an
error message (`### ...`), 2 for bad arguments (e.g. a missing input file) or
a missing file of the port. `--help` and `--version` need no input file and
print their text at the end of standard output.

Standard output also has the messages that HOL Light prints while the program
starts: those of HOL Light's core (MESON's `0..0..solved at 4`, ...), and
those of the port's loading that `verbose` does not control (the Gröbner-basis
prover's `basis elements` reports, `Warning: inventing type variables`). The
port's loading has no MESON output (`src/prelude.ml` sets `verbose := false`).

`bin/lightcake` reads the files of the port again when it runs (the kit
records their `needs` lines), so it needs the repository: by default the one it was built in, or `LIGHTCAKE_DIR`.
Likewise the HOL Light directory is the one it was built with, or
`HOLLIGHT_DIR`.

The flags are `cake`'s: `compiler.ml`'s `parse_top_config` and `extend_conf`
read them, and `--help` lists them. There are some differences:

- The input and output are files, not standard input and output.
- The target is always ag32, the only target the port has (`--target` is not
  read). The output is `export_ag32`'s listing of the data words
  (`.data_word`) and code bytes (`.code_byte`).
- There is no prelude: the basis library is not loaded, so `--exclude_prelude`
  has no effect, and programs cannot use the basis (`print`, `Int.toString`,
  ...).
- Type inference cannot be evaluated (see below), so give
  `--skip_type_inference=true`. Without it, and with `--types`, lightcake
  stops with status 4 and says so.
- Programs in S-expression syntax (`--sexp=true`) cannot be parsed. The
  S-expression grammar (`hol4/simpleSexpPEG.ml`) keeps its rules in a finite
  map, which the evaluator cannot compute with. The CakeML grammar runs
  through the overrides of `ml_parseLib_core.ml`; the S-expression grammar has
  none yet.
- `--time-limit=SECONDS` (CPU time) stops an evaluation that takes too long
  (status 3).
- `LIGHTCAKE_VERBOSE=1` prints the files as they load and the times taken.

Batch mode compiles many programs with one loading:

    bin/lightcake --batch=DIR --batch-out=OUT [--time-limit=SECONDS]

It compiles each `DIR/NAME.cml` with the flags in `DIR/NAME.flags`, if that
file exists. It writes `OUT/NAME.out`, `NAME.err` and `NAME.status`. The tests
use it.

## How it works

The compiler runs in the logic. `src/driver/compiler_eval.ml` defines
`lightcake_main cl input`. This is HOL4's `compile_32` (`compilerScript.sml`)
for ag32, with the empty prelude: `parse_top_config`, `extend_conf` of
`ag32_backend_config`, `compiler_compile`, then `format_compiler_result`
with `export_ag32`. The program proves `|- lightcake_main cl input = (out,err)`
by evaluation and prints `out` and `err`. The evaluator is the one that
parses the basis library's CakeML text (`translator/ml_parseLib_core.ml`): Compute
with compsets built by dependency closure. It is extended with HOL Light's
conversions for words (`Library/words.ml`) and with executable equations
(`ce_overrides`, proved where they are not already theorems of the port) for
the few constants whose definitions cannot be evaluated.

The executable is HOL Light compiled natively. `tools/inline.py` replaces
the `needs` and `loadt` lines of `src/driver/lightcake.ml` with the files
they load (169 files of the port: the compiler and the ag32 target, without
the proofs), keeping the kit's per-file bookkeeping. The result,
`build/lightcake.ml` (about 125,000 lines), is compiled with `hol.sh compile`
(under a minute) and linked with `hol.sh link`. HOL Light cannot save
its state, so the program loads these files, proving their theorems, every
time it starts. This takes about 2 minutes on a fast machine; the
evaluation of the empty program takes about 70 s more.

## The simulator: `bin/ag32sim`

    make bin/ag32sim                         # plain OCaml: no HOL Light needed
    bin/ag32sim [--ffi=NAME,...] [--max-steps=N] [--stats] prog.S [ARG ...] < input

`bin/ag32sim` runs `bin/lightcake`'s output on a simulated Silver (ag32)
machine. It is one OCaml file, `tools/ag32/ag32sim.ml`, with two parts:

- **The machine.** A transcription of `ag32_Decode`, `ag32_Run` and
  `ag32_Next` of `src/compiler/encoders/ag32/ag32.ml`, the port of HOL4's L3
  model, keeping the names and order of the definitions, and of
  `ag32_Encode`. Nothing checks it against the model (there is no
  differential testing). It runs about 50 million instructions a second.
- **The memory the program runs in.** This is HOL4's
  `compiler/backend/ag32/ag32_memoryScript.sml` (`init_memory_words`) and
  `proofs/ag32_machine_configScript.sml`, at CakeML v3479. Neither is
  ported to HOL Light. The memory has 128 MB:
  - the startup code, which sets up the heap and jumps to the program;
  - the command line, standard input (at most 5 MB, read in full before
    the run) and the output buffer;
  - the basis's FFI routines (`ag32_ffi_*_code`, in Silver machine code);
  - the 80 MB heap;
  - the FFI jump table;
  - the program's code and data.

The machine starts at PC 0 with every register 0, and stops when the PC
reaches `halt_pc`. Register 1 is then 0 for Success; any other value means
Resource_limit_hit (targetSem's halt). The machine affects the outside world
only at `Interrupt`, where HOL4's model appends the whole memory to
`io_events`. There the simulator reads the FFI call's id and, after a write
that succeeds, copies the output buffer to file descriptor 1 or 2.
Everything else the FFI routines do, such as `read`, `get_arg`, and the
failing `open_in`, `open_out` and `close`, is machine code running in that
memory.

The exit status is:

| Status | Meaning |
| --- | --- |
| 0 | halted with Success |
| 1 | halted with Resource_limit_hit (e.g. the stack or the heap is full) |
| 2 | bad arguments or input file |
| 3 | `--max-steps` reached |
| 4 | the machine stopped (see below) |

A machine stop happens on a reserved instruction, which HOL4's machine
executes as a no-op that leaves the PC where it is, so it would loop for
ever. It also happens on a memory access outside the 128 MB, or when the PC
leaves the code. A wrong `--ffi` list leads to that last case.

`--ffi` gives the program's FFI names in the compiler's order (that of
`find_ffi_names` in `lab_to_target`). `ag32_export` writes only code and
data, as in HOL4, but the names fix the size of the jump table and so the
address the code is loaded at. The names must be the basis's
(`FFI_codes`): `get_arg_count`, `get_arg_length`, `get_arg`, `read`,
`write`, `open_in`, `open_out`, `close`, and the empty name.

Programs without the basis cannot do much. Integers, booleans (`true` and
`false` are constructors of the basis) and byte arrays, which the FFI needs,
are all the basis's. The programs of `tests/ag32/` therefore use their own
datatypes. A program shows a wrong result by looping, and the test's step
limit catches that. `make test-ag32` compiles them and checks the
simulator's exit status and output (`tests/run.sh`).

## What is slow, and what does not work

- **Type inference.** The inferencer's unifier (`unifDef_unify`) and
  `walkstar` are specified only for well-formed substitutions
  (`wfs s ==> unify s t1 t2 = ...`). The executable versions that HOL4 uses
  (`cunify`, `cwalkstar`, ... in `unifyScript.sml`) are not ported (see
  `src/compiler/inference/unify.ml`). Making the inferencer executable
  means porting them.
- **The backend.** Every program, even the empty one, is compiled together
  with the runtime's stub functions (bignum arithmetic, the garbage
  collector, ...): 123 functions after `data_to_word`. Evaluation produces
  a theorem for every step (register allocation runs outside the logic, by
  the oracle of `src/driver/colour_oracle.ml`, and is checked inside it), so
  a compilation to ag32 code takes about a minute even for a small program.
  HOL4 avoids this by bootstrapping, or with `cv_compute`.
