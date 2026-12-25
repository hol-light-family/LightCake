# LightCake: CakeML in HOL Light

LightCake is a HOL Light port of [CakeML](https://cakeml.org), the verified implementation of
a dialect of ML, from CakeML's HOL4 development (release v3479). It is not the CakeML project
itself (https://github.com/CakeML/cakeml). It has two parts:

- **the proofs**: the correctness theorem of the CakeML compiler, proved in HOL Light from
  HOL Light's three axioms only, with its instance for the ag32 target, and more (below);
- **an executable**: `bin/lightcake`, the compiler as a command-line program that runs the
  compiler's definitions by evaluation in the logic.

<a href="https://hol-light.github.io/benchmark-results/"><img src="https://img.shields.io/badge/hol%20light%20benchmark-8A2BE2" alt="Proofs are continuously checked by HOL Light Benchmarks" /></a>

## The proofs

The main theorem is HOL4's `compile_correct`, stated in
`src/compiler/proofs/compile_correct_statement.ml`. For a compiler and machine configuration
satisfying `config_ok`: if compiling a program succeeds, the program has a CakeML semantics,
and every behaviour of a machine running the compiled code is one of the program's behaviours
or a prefix of one that ends at a resource limit. The port also proves:

- the instance for the ag32 target (`ag32_compile_correct`);
- the Pancake compiler's correctness theorem (`pan_to_target_compile_semantics`);
- the soundness and consistency of HOL in Candle (`proves_sound`, `hol_consistent`, ...),
  and the soundness of the Candle prover;
- the translator from HOL to CakeML, the basis library, characteristic formulae (CF), and
  the theorems of four example programs (Hello World, `echo`, `cat`, `wordcount`).

To check them, start HOL Light (commit `bef958f` or later) in this directory and run

    loadt "check.ml";;

It loads the whole port (`make.ml`), checks that the only axioms are HOL Light's three and
that each headline theorem has no hypotheses and is its statement, and prints `CHECK_OK`
(about 1.5 hours).

## The executable

    make HOLLIGHT_DIR=/path/to/hol-light    # needs HOL Light built with HOLLIGHT_USE_MODULE=1
    bin/lightcake --skip_type_inference=true prog.cml -o prog.S
    make test

`bin/lightcake` compiles a CakeML program to ag32 code. The flags are those of CakeML's
`cake`. It is slow: it loads the compiler when it starts (about 2 minutes), and type
inference cannot be evaluated yet. `bin/ag32sim prog.S` runs the code on a simulated
Silver machine (`tools/ag32/ag32sim.ml`, plain OCaml). See `doc/EXECUTABLES.md`.

## More

- `doc/ARCHITECTURE.md`: the structure of the compiler and of the port, the files, loading;
- `doc/CORRECTNESS.md`: the semantics, how the correctness proof is built, the headline
  theorems;
- `doc/PORTING-FROM-CANDLE.md`: how CakeML and Candle were ported from HOL4, and credits;
- `doc/CONVENTIONS.md`: the conventions of the port;
- `doc/EXECUTABLES.md`: `bin/lightcake`, its build and what does not work yet, and
  `bin/ag32sim`.

## Credits and licence

The port is BSD-3-Clause licensed (`LICENSE`). Its definitions, theorem statements and
names follow the CakeML sources (BSD-3-Clause, `LICENSE-CakeML`) and, in `src/hol4/`, the
HOL4 library theories (BSD, `LICENSE-HOL4`). An earlier, generated port of the same scope by
Freek Wiedijk (https://github.com/cverified/cakeml-hol-light) was a useful reference for HOL
Light renderings of the CakeML definitions and for the naming table.
