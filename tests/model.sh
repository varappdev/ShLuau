#!/bin/sh
# Compares the parser with the Lean model on random sources. Run it from the root
# of the repository, after `lake build` in `lean`: tests/model.sh [COUNT [SEED]]
set -eu
count=${1:-20000} seed=${2:-1}
check=lean/.lake/build/bin/check
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

luau tests/model.luau -a "$count" "$seed" > "$work/cases"
"$check" < "$work/cases"

# The same with a low nesting limit, which is reached often.
cp -R src tests "$work"
sed 's/^local MAX_DEPTH = 150$/local MAX_DEPTH = 4/' src/source.luau > "$work/src/source.luau"
grep -q 'MAX_DEPTH = 4$' "$work/src/source.luau"
luau "$work/tests/model.luau" -a "$count" "$seed" > "$work/cases"
"$check" 4 < "$work/cases"
