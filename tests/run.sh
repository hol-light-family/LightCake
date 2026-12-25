#!/bin/bash
# Run a test suite of bin/lightcake: tests/run.sh SUITE [--update]
#
# The suite tests/SUITE has the programs NAME.cml, with the flags of
# NAME.flags.  One run of lightcake (batch mode: the port loads once) compiles
# them all into build/test-SUITE/.  A test passes when its exit status, its
# standard output and its standard error are those of tests/SUITE/expected/
# (NAME.status, NAME.out, NAME.err; a missing NAME.err is not compared, and
# NAME.err-contains, if it exists, lists lines that the error text must
# contain).  --update copies the results into expected/ (NAME.status,
# NAME.out and the NAME.err that exist).
#
# The suite ag32 runs the programs too: its expected/ has no NAME.out (the
# code is not compared); instead bin/ag32sim runs build/test-ag32/NAME.out,
# with the flags of NAME.simflags if it exists and standard input from
# /dev/null, and the test passes when the simulator's exit status and
# standard output are expected/NAME.sim-status and NAME.sim-out.
#
# LIGHTCAKE_BIN is the executable (default bin/lightcake), AG32SIM_BIN the
# simulator (default bin/ag32sim).
# LIGHTCAKE_TIME_LIMIT (CPU seconds per program, default 600 for the quick
# suite, else none) bounds each compilation.
set -uo pipefail

ROOT=$(cd "$(dirname "$0")/.." && pwd)
SUITE=${1:?usage: tests/run.sh quick|asm|ag32 [--update]}
UPDATE=${2:-}
IN="$ROOT/tests/$SUITE"
OUT="$ROOT/build/test-$SUITE"
EXP="$IN/expected"
[ -d "$IN" ] || { echo "no test suite $IN" >&2; exit 2; }

case "$SUITE" in
  quick) LIMIT=${LIGHTCAKE_TIME_LIMIT:-600} ;;
  *)     LIMIT=${LIGHTCAKE_TIME_LIMIT:-0} ;;
esac
# ag32: compare the runs in the simulator, not the code
if [ "$SUITE" = ag32 ]; then RUN=1; else RUN=0; fi

rm -rf "$OUT"
mkdir -p "$OUT"
ulimit -s unlimited 2>/dev/null || true
start=$(date +%s)
if ! "${LIGHTCAKE_BIN:-$ROOT/bin/lightcake}" --batch="$IN" --batch-out="$OUT" --time-limit="$LIMIT" \
       > "$OUT/lightcake.stdout" 2> "$OUT/lightcake.log"; then
  echo "lightcake failed (see $OUT/lightcake.log):" >&2
  tail -5 "$OUT/lightcake.log" >&2
  exit 1
fi
grep "^lightcake: " "$OUT/lightcake.log" | sed 's/^/  /'
echo "  ($(( $(date +%s) - start ))s in all)"

if [ $RUN = 1 ]; then
  for f in "$IN"/*.cml; do
    n=$(basename "$f" .cml)
    flags=()
    [ -f "$IN/$n.simflags" ] && read -r -a flags < "$IN/$n.simflags"
    "${AG32SIM_BIN:-$ROOT/bin/ag32sim}" "${flags[@]}" "$OUT/$n.out" < /dev/null \
      > "$OUT/$n.sim-out" 2> "$OUT/$n.sim-err"
    echo $? > "$OUT/$n.sim-status"
  done
fi

if [ "$UPDATE" = "--update" ]; then
  mkdir -p "$EXP"
  for f in "$IN"/*.cml; do
    n=$(basename "$f" .cml)
    cp "$OUT/$n.status" "$EXP/"
    if [ $RUN = 1 ]; then cp "$OUT/$n.sim-status" "$OUT/$n.sim-out" "$EXP/"
    else cp "$OUT/$n.out" "$EXP/"; fi
    [ -f "$EXP/$n.err" ] && cp "$OUT/$n.err" "$EXP/"
  done
  echo "updated $EXP"
  exit 0
fi

pass=0; fail=0
for f in "$IN"/*.cml; do
  n=$(basename "$f" .cml)
  why=""
  cmp -s "$EXP/$n.status" "$OUT/$n.status" ||
    why="$why status $(cat "$OUT/$n.status") (expected $(cat "$EXP/$n.status" 2>/dev/null))"
  if [ $RUN = 1 ]; then
    cmp -s "$EXP/$n.sim-status" "$OUT/$n.sim-status" ||
      why="$why run status $(cat "$OUT/$n.sim-status") (expected $(cat "$EXP/$n.sim-status" 2>/dev/null))"
    cmp -s "$EXP/$n.sim-out" "$OUT/$n.sim-out" || why="$why run stdout"
  else
    cmp -s "$EXP/$n.out" "$OUT/$n.out" || why="$why stdout"
  fi
  if [ -f "$EXP/$n.err" ]; then cmp -s "$EXP/$n.err" "$OUT/$n.err" || why="$why stderr"; fi
  if [ -f "$EXP/$n.err-contains" ]; then
    while IFS= read -r line; do
      grep -qF -- "$line" "$OUT/$n.err" || why="$why stderr lacks \"$line\""
    done < "$EXP/$n.err-contains"
  fi
  if [ -z "$why" ]; then pass=$((pass+1)); echo "PASS $n"
  else fail=$((fail+1)); echo "FAIL $n:$why (results in $OUT)"; fi
done
echo "$SUITE: $pass passed, $fail failed"
[ $fail = 0 ]
