#!/usr/bin/env bash
# Golden toy test of atlas-extract. CI runs exactly this script (.github/workflows/ci.yml).
#
#   usage: extractor/test/run_toy.sh [OUT_BASE]        (default OUT_BASE: <repo>/.cache/toy-test)
#
# Needs the built extractor (cd extractor && lake build) and the toolchain of extractor/test/Toy.
# Builds the toy package (the `sorry` and deprecation warnings are intended), then:
#   OUT_BASE/default   run with fixed ATLAS_PACKAGE/... metadata and a fixture manifest
#                      -> check_toy.py: per-case assertions, invariants, golden snapshot diff
#   OUT_BASE/type      ATLAS_EDGES=type        -> compared with the default run
#   OUT_BASE/cap0      ATLAS_SUBTERM_CAP=0     -> compared with the default run
#   OUT_BASE/exported  ATLAS_LEVEL=exported    -> must exit 3 (sanity check), outputs still written
#                      (roots Toy.Basic Toy.Fold: the exported level cannot import classic files)
#   OUT_BASE/exported-type  ATLAS_LEVEL=exported ATLAS_EDGES=type -> exit 0 (no sanity check for
#                      statement-only runs)
#   OUT_BASE/noprivate a copy of the built toy package without its .olean.private files -> exit 3,
#                      nothing written, and a stale unit.json from an earlier run is removed
#   CLI contract: no arguments exit 1; a bad environment variable or manifest exits 2; an unknown
#   module or an unusable output path exits 4 and leaves no unit.json.
# The toy imports Lean, so every run also extracts all of Lean core (about 5-10 s each).
# To accept an intended output change: python3 extractor/test/check_toy.py OUT_BASE/default --update
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
extractor=$(dirname "$here")
repo=$(dirname "$extractor")
out=${1:-$repo/.cache/toy-test}
exe=$extractor/.lake/build/bin/atlas-extract
[ -x "$exe" ] || { echo "run_toy.sh: $exe is not built (cd extractor && lake build)" >&2; exit 2; }

# a caller's ATLAS_* settings must not leak into the golden runs
while IFS= read -r v; do unset "$v"; done < <(env | sed -n 's/^\(ATLAS_[A-Za-z0-9_]*\)=.*/\1/p')

mkdir -p "$out"
out=$(cd "$out" && pwd)
rm -rf "$out/default" "$out/type" "$out/cap0" "$out/exported" "$out/exported-type" "$out/bad" \
  "$out/noprivate" "$out/noprivate-pkg" "$out/stale" "$out/a-file"

status=0
fail() { echo "FAIL $*"; status=1; }
step() { echo; echo "== $*"; }

step "build the toy package"
cd "$here/Toy"
lake build

# extract DIR [VAR=value ...]: run the extractor on the modules "${roots[@]}" of the toy package
# with extra environment variables
roots=(Toy)
extract() { local dir=$1; shift; env "$@" lake env "$exe" "$out/$dir" "${roots[@]}"; }

step "default run"
extract default \
  ATLAS_PACKAGE=toy ATLAS_REPO=https://example.invalid/math-atlas-toy \
  ATLAS_REV=0123456789abcdef0123456789abcdef01234567 ATLAS_TAG=toy-v1 \
  ATLAS_EXTRACTOR_SHA=toy-test ATLAS_MANIFEST="$here/fixtures/lake-manifest.json"
python3 "$here/check_toy.py" "$out/default" || status=1

step "ATLAS_EDGES=type run"
extract type ATLAS_EDGES=type
python3 "$here/check_toy.py" --mode type "$out/type" --full "$out/default" || status=1

step "ATLAS_SUBTERM_CAP=0 run"
extract cap0 ATLAS_SUBTERM_CAP=0
python3 "$here/check_toy.py" --mode cap0 "$out/cap0" --full "$out/default" || status=1

step "ATLAS_LEVEL=exported run (must exit 3)"
# Only module-system roots: at the exported level Lean refuses to import a classic (non-`module`)
# file such as Toy.lean ("cannot import non-`module` Toy from `module`").
code=0
roots=(Toy.Basic Toy.Fold)
extract exported ATLAS_LEVEL=exported || code=$?
if [ "$code" -eq 3 ]; then
  echo "ok   exit code 3"
  python3 "$here/check_toy.py" --mode exported "$out/exported" || status=1
else
  fail "ATLAS_LEVEL=exported exited $code, expected 3"
fi

# unit_field DIR EXPR: print a Python expression over unit.json (`u`) of DIR
unit_field() { python3 -c 'import json, sys; u = json.load(open(sys.argv[1] + "/unit.json")); print(eval(sys.argv[2]))' "$1" "$2"; }

step "ATLAS_LEVEL=exported ATLAS_EDGES=type run (no sanity check: exit 0)"
code=0
extract exported-type ATLAS_LEVEL=exported ATLAS_EDGES=type || code=$?
if [ "$code" -eq 0 ] && [ "$(unit_field "$out/exported-type" 'u["sanity"]["checked"], u["sanity"]["ok"]')" = "(False, True)" ]; then
  echo "ok   exit 0, sanity not checked"
else
  fail "ATLAS_LEVEL=exported ATLAS_EDGES=type: exit $code, sanity $(unit_field "$out/exported-type" 'u.get("sanity")' 2>&1)"
fi

step "missing .olean.private files (must exit 3, nothing written, stale unit.json removed)"
# Lean 4.36 reads .olean.private for every module-system file at every ATLAS_LEVEL, so the import
# itself fails; a cache without private oleans is the case PLAN §5.4's exit 3 is for.
mkdir -p "$out/noprivate-pkg" "$out/noprivate"
cp -R lakefile.toml lean-toolchain lake-manifest.json Toy.lean Toy .lake "$out/noprivate-pkg/"
find "$out/noprivate-pkg/.lake" -name '*.olean.private' -delete
cp "$out/default/unit.json" "$out/default/summary.json" "$out/noprivate/"
code=0
(cd "$out/noprivate-pkg" && lake env "$exe" "$out/noprivate" Toy.Basic) || code=$?
if [ "$code" -eq 3 ] && [ ! -e "$out/noprivate/unit.json" ] && [ ! -e "$out/noprivate/summary.json" ] \
   && [ ! -e "$out/noprivate/nodes.jsonl" ]; then
  echo "ok   exit 3, no outputs, stale unit.json/summary.json removed"
else
  fail "missing .olean.private: exit $code (expected 3); left: $(cd "$out/noprivate" && echo *)"
fi

step "CLI contract (exit codes 1, 2 and 4)"
expect_exit() {  # expect_exit CODE DESCRIPTION [VAR=value ...] -- ARGS...
  local want=$1 what=$2 code=0; shift 2
  local envs=()
  while [ "$1" != "--" ]; do envs+=("$1"); shift; done
  shift
  env ${envs[@]+"${envs[@]}"} "$exe" "$@" >/dev/null 2>&1 || code=$?
  if [ "$code" -eq "$want" ]; then echo "ok   $what: exit $code"; else fail "$what: exit $code, expected $want"; fi
}
expect_exit 1 "no arguments" --
expect_exit 1 "output dir but no module" -- "$out/bad"
expect_exit 2 "ATLAS_SUBTERM_CAP=abc" ATLAS_SUBTERM_CAP=abc -- "$out/bad" Toy
expect_exit 2 "ATLAS_MAX_DEPTH=-1" ATLAS_MAX_DEPTH=-1 -- "$out/bad" Toy
expect_exit 2 "ATLAS_EDGES=bogus" ATLAS_EDGES=bogus -- "$out/bad" Toy
expect_exit 2 "ATLAS_LEVEL=Exported" ATLAS_LEVEL=Exported -- "$out/bad" Toy
expect_exit 2 "ATLAS_MANIFEST missing" ATLAS_MANIFEST="$out/no-such-manifest.json" -- "$out/bad" Toy
[ ! -e "$out/bad" ] || fail "a rejected invocation created $out/bad"
# runtime failures exit 4; a previous run's unit.json (the completion marker) must not survive
mkdir -p "$out/stale"
cp "$out/default/unit.json" "$out/default/summary.json" "$out/stale/"
expect_exit 4 "unknown module" -- "$out/stale" No.Such.Module
[ ! -e "$out/stale/unit.json" ] && [ ! -e "$out/stale/summary.json" ] \
  || fail "a failed run left the stale unit.json/summary.json of an earlier run in $out/stale"
touch "$out/a-file"
expect_exit 4 "output path is a regular file" -- "$out/a-file" Init.Prelude

echo
if [ "$status" -eq 0 ]; then echo "run_toy.sh: all toy checks passed"; else echo "run_toy.sh: FAILED"; fi
exit "$status"
