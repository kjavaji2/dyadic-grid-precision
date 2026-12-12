#!/usr/bin/env bash
set -euo pipefail
lib=$(cd "${1:?Pass the path to a prepared mathlib 4.35.0 checkout}" && lake env printenv LEAN_PATH)
cd "$(dirname "$0")"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
python3 -B verify_oracle.py > "$build/checks.json"
cmp checks.json "$build/checks.json"
python3 -B example.py > "$build/example.json"
cmp example.json "$build/example.json"
echo 'Both Python output files reproduced.'
cp *.lean lean-toolchain "$build/"
cd "$build"
export LEAN_PATH="$lib:$PWD"
lean --version
for module in Grid Correction Threshold Asymptotic Counts Interpolation FiniteGrid
do
  echo "Checking $module"
  lean -o "$module.olean" "$module.lean"
done
set -- $(awk '/^#print axioms/ {print $3}' FiniteGrid.lean)
test "$#" = 5
leanexport FiniteGrid -- "$@" > grid.ndjson
con-ron --verified --jobs=3 grid.ndjson
