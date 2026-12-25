# LightCake: correctness

What LightCake proves: the semantics that its theorems are about, how the correctness proof
of the compiler is built, and the headline theorems. The structure of the compiler is in
`doc/ARCHITECTURE.md`.

LightCake is a HOL Light port of [CakeML](https://cakeml.org), the verified implementation
of a dialect of ML, from CakeML's HOL4 development. It is not the CakeML project itself:
for CakeML, its compiler and its HOL4 sources see https://cakeml.org and
https://github.com/CakeML/cakeml. LightCake proves the main correctness theorem of the CakeML
compiler, HOL4's `compilerProofTheory.compile_correct`, and its instance for the ag32
("Silver") target, HOL4's `ag32_configProofTheory.ag32_compile_correct`, in HOL Light from HOL
Light's three axioms only. It also ports the compiler for Pancake, CakeML's low-level language,
with its end-to-end correctness theorem (HOL4's `pan_to_target_compile_semantics`); the logic
part of Candle, the "HOL in HOL" development behind CakeML's verified HOL Light kernel, with the
soundness and consistency theorems of HOL (`proves_sound`, `extends_consistent`,
`hol_consistent` and `hol_light_consistent`); and CakeML's proof-producing translator from HOL
functions to CakeML programs. With the translator it builds the CakeML code of the basis
library and of the Candle kernel, and proves the soundness theorem of the Candle prover (HOL4's
`candle_prover_semanticsTheory.semantics_thm`): if a program running on top of the kernel
neither builds kernel values nor writes on the kernel's output channel itself, every theorem
that it prints through the kernel is provable in HOL, in the context of definitions and axioms
in which the kernel proved it. Finally, it ports CakeML's characteristic formulae (CF), a
separation logic for specifying and verifying CakeML programs, with the CF tactics that the
HOL4 proofs use and the specifications of the basis library, among them those of its `TextIO`,
`CommandLine` and `Runtime` modules on HOL4's FFI models of the file system, the command line
and the runtime. With these it proves the theorems of four of CakeML's example programs, Hello
World, `echo`, `cat` and `wordcount`: run with the basis library's model of the command line
and the file system, each program terminates with exactly the output that its theorem states.

## The semantics

**Source.** CakeML's semantics is functional big-step: `evaluate`
(`src/semantics/evaluate.ml`) runs a list of expressions or declarations in an environment
and a state with a clock, which decreases at each function call, so that `evaluate` is a total
function; the values, environments, primitive operations (`do_app`) and pattern matching are
in `src/semantics/semanticPrimitives.ml`, the floating-point operations in `fpSem.ml`. The
foreign function interface (`src/semantics/ffi/ffi.ml`) is an oracle, and every FFI call is
recorded as an I/O event. `semantics_prog` (`src/semantics/semantics.ml`) turns `evaluate`
into the behaviours of a program: `Terminate` with the list of I/O events, `Diverge` with
the (possibly infinite) lazy list of them, or `Fail`. CakeML's official semantics of a
program text, `semantics` in the same file, first lexes and parses it (`CannotParse`), then
checks it against the type system of `typeSystem.ml` (`IllTyped`), and otherwise is the set of
its behaviours. Type soundness (`src/semantics/proofs/typeSound.ml`) shows that a well-typed
program does not `Fail`.

**Intermediate languages.** Each language of the backend has a semantics of the same shape
(`src/compiler/backend/semantics/flatSem.ml`, `closSem.ml`, `bvlSem.ml`, `bviSem.ml`,
`dataSem.ml`, `wordSem.ml`, `stackSem.ml`, `labSem.ml`): a clocked functional big-step
`evaluate` (for labLang, a clocked interpreter that runs one instruction after the other)
over its own values and state, and a `semantics` function that gives the behaviours of a
program with the same events. In the lower languages the state has the resource limits of a
real machine (bounded heap and stack), so a run can stop early because a limit is hit.
`targetSem.ml` is the semantics of the target machine: the ISA's next-state function, with the
code and data installed in memory and the FFI calls made by jumping to fixed addresses;
`asmSem.ml` is that of the abstract assembly language between labLang and the encoder.

**Pass proofs.** Each compilation step has a proof that it preserves the semantics
(`src/compiler/backend/proofs/foo_to_barProof.ml`, and `fooProof.ml` for a pass within a
language): under the conditions of the pass, if the source program's semantics does not
`Fail`, the compiled program's behaviours are its behaviours, up to an early stop at a
resource limit. `backendProof.ml` composes them into the correctness of `backend_compile`
(HOL4's `backendProof` `compile_correct`), and `compilerProof.ml` adds the front end: the PEG
parser is sound and complete for the grammar (`src/compiler/parsing/proofs/pegSound.ml`,
`pegComplete.ml`), type inference is sound for the type system
(`src/compiler/inference/proofs/inferSound.ml`), and type soundness rules out `Fail`. The target's part is the correctness of its instruction encoder (for ag32
`ag32_encoder_correct`) and the conditions of `config_ok`.

## The headline theorems

`src/compiler/proofs/compile_correct_statement.ml` is a short file that states the two
end-to-end theorems of HOL4's `compilerProofScript.sml` as HOL Light terms:
`compile_correct_statement` (HOL4's `compile_correct`) and
`compile_correct_safe_for_space_statement` (HOL4's `compile_correct_safe_for_space`). Like
HOL4's theorems they are polymorphic in the machine word size, the target machine and the
state of the foreign function interface. It also defines `config_ok`, the condition on the
compiler configuration and the target machine that both theorems assume, and the two
auxiliary notions of the space-safety version; its header lists every notion the statements
use and the file that defines it.

`src/compiler/proofs/compilerProof.ml` proves them as `compilerProof_compile_correct` and
`compile_correct_safe_for_space`, and fails unless each theorem has no hypotheses and its
conclusion is alpha-equivalent to the corresponding statement term. `check.ml` repeats these
checks after loading everything (`doc/ARCHITECTURE.md`, Loading).

In words, `compile_correct` says: for a compiler configuration and a target machine
configuration satisfying `config_ok`, if compiling a program (a prelude and an input string)
succeeds, then the program has a CakeML semantics (it parses, type-checks and its semantics
is a set of behaviours), and on every machine state in which the compiled code and data are
installed, every behaviour of the machine is one of these behaviours or a prefix of one that
ends because a resource limit of the machine was hit; if compilation fails with a parse or a
type error, the semantics of the program is CannotParse or IllTyped (for assembler and
configuration errors it says nothing). The space-safety version gives equality of the
behaviours when the source program is safe for space.

`src/compiler/backend/ag32/proofs/ag32_compile_correct_statement.ml` states the ag32 theorem in
the same way, as the term `ag32_compile_correct_statement`, and defines
`is_ag32_machine_config`, the condition on the machine configuration. It is the correctness
theorem of the compiler backend (HOL4's `backendProof` `compile_correct`) instantiated with the
ag32 assembler configuration `ag32_config`, the compiler configuration `ag32_backend_config`
and a machine configuration for the ag32 ISA (`src/compiler/encoders/ag32/ag32.ml`, the ISA
definition that HOL4 generates with L3): if the backend compiles a program whose source
semantics does not fail, then every behaviour of an ag32 machine on which the compiled code is
installed is a behaviour of the program, or a prefix of one that ends at a resource limit. The
proof uses the correctness of the ag32 instruction encoder (`ag32_encoder_correct` in
`src/compiler/encoders/ag32/proofs/ag32_targetProof.ml`).
`src/compiler/backend/ag32/proofs/ag32_configProof.ml` proves it as `ag32_compile_correct` and
checks it against the statement in the same way.

`src/pancake/proofs/pan_to_target_statement.ml` states HOL4's `pan_to_target_compile_semantics`
as the term `pan_to_target_compile_semantics_statement`, with the four notions only it uses
(`pancake_good_code`, `pan_installed`, `compile_prog_max` and `option_lt`). In words: for a
compiler configuration and a target machine (other than ag32) satisfying the backend's
conditions, if the Pancake compiler compiles a well-formed program with distinct function
names and parameters, the initial state and memory are laid out as the statement requires, the
compiled code is installed, and the program's semantics from `main` does not fail, then every
behaviour of the machine is the program's behaviour, or a prefix of it that ends at a resource
limit; if the stack bound that the compiler computes is below the machine's stack size, the
machine's behaviour is exactly the program's.
`src/pancake/proofs/pan_to_targetProof.ml` proves it and checks it against the statement in the
same way.

`src/candle/standard/semantics/candle_logic_statement.ml` states four theorems of HOL in HOL
(Kumar, Arthan, Myreen and Owens) as terms and, loaded after them, checks them in the same way:
`proves_sound` (every derivable sequent is valid in every model, for any model `mem` of set
theory), `extends_consistent` (a model of a theory extends to a model of any extension by
definitions, i.e. by updates without new axioms), `hol_consistent` (every such extension of
HOL's standard context, with the axioms of extensionality, choice and infinity, is consistent,
for a set theory with an infinite set) and `hol_light_consistent` (the same for contexts of the
shape that HOL Light actually builds, in which the axioms are interleaved with definitions and
stated in closed form, for the set model of `src/candle/set-theory/setModel.ml`). HOL4's
overloads (`thyof`, `tysof`, `|=`, `models`, ...) are written out, so the statements are longer
than in HOL4, and `===` and `|-` are infix constants, as in HOL Light's `Model/syntax.ml`.

`src/candle/prover/candle_prover_statement.ml` states the soundness theorem of the Candle
prover, HOL4's `semantics_thm` (`candle_prover_semanticsScript.sml`), as the term
`candle_prover_semantics_statement`; its header lists the notions it uses and the files that
define them. `candle_code` is the Candle program: the CakeML code of the basis library followed
by the kernel's datatypes and the kernel module, which the translator produces from the monadic
kernel `src/candle/standard/monadic/holKernel.ml`, proving a certificate theorem for each kernel
function. In words: run `candle_code` followed by any program `prog` that is safe (`safe_dec`:
it neither builds values with the constructors of the kernel's types, such as theorems, nor
makes FFI calls on the kernel's channel), from the initial state, with any evaluation state that
is ok (`candle_eval_state_ok`) and an FFI state with no events yet. If the result is not `Fail`,
every event of the terminating or diverging run is ok (`ok_event`): whatever is written on the
kernel's FFI channel is the printed form (`thm2bytes`) of a theorem that the kernel's logic
proves (`holKernelProof_THM`) in a context that extends HOL's initial context `init_ctxt`. As in
HOL4, that context may contain axioms that the program added through the kernel; the printed
form includes it. The statement keeps HOL4's hypothesis `prog_syntax_ok candle_code`;
`candle_prover_semantics_strong_statement` (not in HOL4) is the same theorem without it, since
LightCake proves the hypothesis by evaluation (`src/translator/ml_progSyntaxOkLib.ml`).
`src/candle/prover/candle_prover_semantics.ml` proves both, as `semantics_thm` and
`semantics_thm_strong`, and checks them against the statements in the same way.

`src/examples/` has four programs of CakeML's `examples/` directory. For each, a program file
defines the program and proves its theorem as HOL4 does, by `basis_ffiLib`'s `prove_sem_thm`
from the program's CF specification, and a statement file states HOL4's theorem as a term,
loads the program file and checks the theorem against the term in the same way; the headers of
the statement files list the notions that the statements use and the files that define them.
A third file proves the same theorem for CakeML's official semantics (after the list below).
Each program is the CakeML code of the whole basis library, followed by the example's
declarations and a call of its main function. The four theorems have the same form: for any
well-formed command line `cl` (`wfcl`: not empty, fewer than 65536 arguments, each shorter than
65536 characters and without the character 0), any well-formed file system `fs` (`wfFS`) with
the standard streams (`STD_streams`: stdin, stdout and stderr open on the descriptors 0, 1 and
2) and any oracle `ext` for the FFI calls that are not the basis library's, the program, run
from CakeML's initial state with the FFI state `basis_ffi ext cl fs` (the basis library's model
of the command line, the file system and the runtime), terminates with some list of I/O events,
and replaying the events on that model (`extract_fs`) gives exactly the file system that the
theorem states. Terminating is HOL4's `Terminate Success`: a run that ends in an uncaught
exception counts too; a run that ends with an FFI outcome (an FFI call that stops the program),
that times out or that has a type error does not.

- Hello World: `src/examples/hello_semantics_statement.ml` states HOL4's `hello_semantics`
  (`helloProgScript.sml`) as `hello_semantics_statement`; `helloProg.ml` proves it as
  `hello_semantics`. The program `hello_prog` prints `Hello World!` and a newline, and the
  final file system is `fs` with that string added to stdout. For the official semantics:
  `hello_semantics_prog.ml` proves `hello_semantics_prog`, with the statement
  `hello_semantics_prog_statement`.
- echo: `echo_semantics_statement.ml` states HOL4's `echo_semantics` (`echoProgScript.sml`)
  as `echo_semantics_statement`, proved in `echoProg.ml` as `echo_semantics`: `echo_prog`
  prints its arguments (`TL cl`, the command line without the program name) separated by
  single spaces and then a newline, and the final file system is `fs` with that string added
  to stdout. For the official semantics: `echo_semantics_prog.ml` proves
  `echo_semantics_prog`, with the statement `echo_semantics_prog_statement`.
- cat: `cat_semantics_thm_statement.ml` states HOL4's `cat_semantics_thm`
  (`catProgScript.sml`) as `cat_semantics_thm_statement`, proved in `catProg.ml` as
  `cat_semantics_thm`. It also assumes, as HOL4's, that every argument is the name of a file
  of `fs` (`inFS_fname`) and that `fs` has a free file descriptor; `cat_prog` prints the
  contents of these files in order, and the final file system is `fs` with their
  concatenation (`catfiles_string fs (TL cl)`) added to stdout. For the official semantics:
  `cat_semantics_prog.ml` proves `cat_semantics_prog` (named like the others, without the
  `_thm` of HOL4's name), with the statement `cat_semantics_prog_statement`.
- wordcount: `wordcount_semantics_statement.ml` states HOL4's `wordcount_semantics`
  (`wordcountProgScript.sml`) as `wordcount_semantics_statement`, proved in
  `wordcountProg.ml` as `wordcount_semantics`. Its extra hypothesis `wordcount_precond cl fs
  contents fs'` says what the program reads: with exactly one argument, `contents` is the
  contents of that file of `fs` (`fs` has a free file descriptor, and `fs'` is `fs`);
  otherwise stdin must not have been read yet (descriptor 0 at offset 0), `contents` is all
  of it, and `fs'` is `fs` with stdin read to its end. `wordcount_prog` prints the number of
  words of `contents` (its maximal runs of non-space characters) and its number of lines (a
  last line without a newline counts too), in decimal, separated by a space and followed by a
  newline, and the final file system is `fs'` with that string added to stdout. For the
  official semantics: `wordcount_semantics_prog.ml` proves `wordcount_semantics_prog`, with
  the statement `wordcount_semantics_prog_statement`.

As in HOL4, the four statements use `semantics_dec_list` (`src/translator/evaluate_dec.ml`), the
semantics of a list of declarations without the constructor checks of CakeML's official
semantics `semantics_prog` (`src/semantics/semantics.ml`). The four files
`src/examples/*_semantics_prog.ml` (not in HOL4, like `semantics_thm_strong`) prove the same
theorems for `semantics_prog`. In each, the statement of the corollary (for example
`echo_semantics_prog_statement`) is checked to be the statement of the program's theorem
(`echo_semantics_statement`) with `semantics_prog` in place of `semantics_dec_list`; the proof
shows by evaluation that the program passes the checks (`prog_syntax_ok echo_prog`, with
`src/translator/ml_progSyntaxOkLib.ml`), on which the two semantics agree, and the file checks
the corollary against its statement in the same way. HOL4 takes the same step in its proofs
about the compiled programs (`helloProofScript.sml`, `echoProofScript.sml`,
`catProofScript.sml` and `wordcountProofScript.sml`).

## Divergence in CF

`src/characteristic/cfDiv_part2.ml`, with its two parts `cfDiv_part2_p1.ml` and
`cfDiv_part2_p2.ml`, is the theory of HOL4's `cfDivScript.sml`, CF reasoning about calls that
do not terminate. A specification with the postcondition `POSTd Q` says that the call diverges
and that `Q` holds of its I/O events, a possibly infinite lazy list. The theory derives such
specifications from specifications of the single steps of a loop: for the function `repeat`
of the basis program (`repeat_POSTd`; `repeat_POSTe` is the case of a step that raises an
exception) and for a recursive function that calls itself only in tail position
(`IMP_app_POSTd`, with the FFI in the heap as `FFI_full`, and `IMP_app_POSTd_one_FFI_part`,
with one `FFI_part` for all FFI calls). Its lemmas about lazy lists use `LGENLIST` and
`LREPEAT` of HOL4's llist theory (`src/hol4/llist_part2.ml`). `src/characteristic/cfDivLib.ml`
has HOL4's tactics `xcf_div` (with `IMP_app_POSTd_one_FFI_part`), `xcf_div_FFI_full` (with
`IMP_app_POSTd`) and `xcf_div_rule` (with a given theorem of this form), which start such a
proof for a recursive CakeML function: they unfold the function's closure, apply the theorem
and turn the application of the step into its characteristic formula. HOL4's two example
programs that use these tools, `examples/divScript.sml` and `examples/filterProgScript.sml`,
are not ported.
