# Native executables of LightCake (see doc/EXECUTABLES.md).
#
#   make                 bin/lightcake: the CakeML compiler for ag32, run by
#                        evaluation in the logic (needs HOL Light built with
#                        HOLLIGHT_USE_MODULE=1), and bin/ag32sim
#   make bin/ag32sim     the simulator of ag32 machine code (plain OCaml)
#   make test            the quick tests (front end: parsing, type inference)
#   make test-asm        the assembly tests (whole compilation to ag32)
#   make test-ag32       compilation to ag32, then runs in bin/ag32sim
#   make clean
#
# HOLLIGHT_DIR is the HOL Light directory; by default the one of hol.sh on the
# PATH.  Loading the port itself (make.ml) needs no build: see README.md.

HOLLIGHT_DIR ?= $(shell hol.sh -dir 2>/dev/null)
HOL := $(HOLLIGHT_DIR)/hol.sh
HOL_LIB := $(HOLLIGHT_DIR)/hol_lib.cmxa
OCAMLFIND ?= ocamlfind

.PHONY: all test test-asm test-ag32 clean FORCE

all: bin/lightcake bin/ag32sim

# tools/inline.py inlines the files that src/driver/lightcake.ml loads (of
# the port and of HOL Light's libraries) into build/lightcake.ml.  It runs
# every time (in a second or so) and rewrites the file only when its text
# changes, so that make recompiles only then.  hol.sh compiles the file
# (ocamlopt -linscan) and links it with hol_lib.
build/lightcake.ml: FORCE
	@test -n "$(strip $(HOLLIGHT_DIR))" || \
	  { echo "HOLLIGHT_DIR is not set and hol.sh is not on the PATH" >&2; exit 1; }
	@test -f $(HOL_LIB) || { echo "$(HOL_LIB) is missing: build HOL Light with \
	HOLLIGHT_USE_MODULE=1" >&2; exit 1; }
	python3 tools/inline.py --lightcake . --hol $(HOLLIGHT_DIR) \
	  --root src/driver/lightcake.ml --out $@

build/lightcake.cmx: build/lightcake.ml $(HOL_LIB)
	$(HOL) compile $< -w -a

bin/lightcake: build/lightcake.cmx $(HOL_LIB)
	@mkdir -p bin
	$(HOL) link $< -o $@

# The simulator is one OCaml file that does not use HOL Light. It is compiled
# in build/, so that the compiler's files stay out of tools/, with the OCaml
# of HOL Light's local opam switch if it has one (as hol.sh does), else the
# one on the PATH.
bin/ag32sim: tools/ag32/ag32sim.ml
	@mkdir -p bin build/ag32
	cp $< build/ag32/ag32sim.ml
	cd build/ag32 && \
	  if [ -n "$(strip $(HOLLIGHT_DIR))" ] && [ -d "$(HOLLIGHT_DIR)/_opam" ]; then \
	    eval $$(opam env --switch "$(HOLLIGHT_DIR)/" --set-switch); fi && \
	  $(OCAMLFIND) ocamlopt -package unix -linkpkg -unsafe -inline 200 \
	    ag32sim.ml -o ../../bin/ag32sim

test: bin/lightcake
	tests/run.sh quick

test-asm: bin/lightcake
	tests/run.sh asm

test-ag32: bin/lightcake bin/ag32sim
	tests/run.sh ag32

clean:
	rm -rf build bin
