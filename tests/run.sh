#!/bin/bash
# Run a test suite of bin/lightcake: tests/run.sh quick [--update]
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
# LIGHTCAKE_BIN is the executable (default bin/lightcake).
# LIGHTCAKE_TIME_LIMIT (CPU seconds per program, default 600 for the quick
# suite, else none) bounds each compilation.
set -uo pipefail

ROOT=$(cd "$(dirname "$0")/.." && pwd)
SUITE=${1:?usage: tests/run.sh quick [--update]}
UPDATE=${2:-}
IN="$ROOT/tests/$SUITE"
OUT="$ROOT/build/test-$SUITE"
EXP="$IN/expected"
[ -d "$IN" ] || { echo "no test suite $IN" >&2; exit 2; }

case "$SUITE" in
  quick) LIMIT=${LIGHTCAKE_TIME_LIMIT:-600} ;;
  *)     LIMIT=${LIGHTCAKE_TIME_LIMIT:-0} ;;
esac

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

if [ "$UPDATE" = "--update" ]; then
  mkdir -p "$EXP"
  for f in "$IN"/*.cml; do
    n=$(basename "$f" .cml)
    cp "$OUT/$n.status" "$OUT/$n.out" "$EXP/"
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
  cmp -s "$EXP/$n.out" "$OUT/$n.out" || why="$why stdout"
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
