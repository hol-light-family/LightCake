# Native executables of LightCake (see doc/EXECUTABLES.md).
#
#   make                 bin/lightcake: the CakeML compiler for ag32, run by
#                        evaluation in the logic (needs HOL Light built with
#                        HOLLIGHT_USE_MODULE=1)
#   make test            the quick tests (front end: parsing, type inference)
#   make test-asm        the assembly tests (whole compilation to ag32)
#   make clean
#
# HOLLIGHT_DIR is the HOL Light directory; by default the one of hol.sh on the
# PATH.  Loading the port itself (make.ml) needs no build: see README.md.

HOLLIGHT_DIR ?= $(shell hol.sh -dir 2>/dev/null)
HOL := $(HOLLIGHT_DIR)/hol.sh
HOL_LIB := $(HOLLIGHT_DIR)/hol_lib.cmxa

.PHONY: all test test-asm clean FORCE

all: bin/lightcake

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

test: bin/lightcake
	tests/run.sh quick

test-asm: bin/lightcake
	tests/run.sh asm

clean:
	rm -rf build bin
