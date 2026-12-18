# Native executables of LightCake (see tools/README.md).
#
#   make                 bin/lightcake: the CakeML compiler for ag32, run by
#                        evaluation in the logic (needs HOL Light built with
#                        HOLLIGHT_USE_MODULE=1)
#   make test            the quick tests (front end: parsing, type inference)
#   make clean
#
# HOLLIGHT_DIR is the HOL Light directory; by default the one of hol.sh on the
# PATH.  Loading the port itself (make.ml) needs no build: see README.md.

HOLLIGHT_DIR ?= $(shell hol.sh -dir 2>/dev/null)

ifeq ($(strip $(HOLLIGHT_DIR)),)
$(error HOLLIGHT_DIR is not set and hol.sh is not on the PATH)
endif

HOL := $(HOLLIGHT_DIR)/hol.sh
SOURCES := $(shell find src -name '*.ml') tools/inline.py

.PHONY: all test clean

all: bin/lightcake

# tools/inline.py inlines the files that src/driver/lightcake.ml loads into
# build/lightcake.ml, rewriting it only when its text changes; hol.sh compiles
# it (ocamlopt -linscan) and links it with hol_lib.
build/lightcake.ml: $(SOURCES)
	python3 tools/inline.py --lightcake . --hol $(HOLLIGHT_DIR) \
	  --root src/driver/lightcake.ml --out $@

build/lightcake.cmx: build/lightcake.ml
	@test -f $(HOLLIGHT_DIR)/hol_lib.cmxa || { echo "$(HOLLIGHT_DIR)/hol_lib.cmxa is missing: \
	build HOL Light with HOLLIGHT_USE_MODULE=1" >&2; exit 1; }
	$(HOL) compile $< -w -a

bin/lightcake: build/lightcake.cmx
	@mkdir -p bin
	$(HOL) link $< -o $@

test: bin/lightcake
	tests/run.sh quick

clean:
	rm -rf build bin
