#!/usr/bin/env bash
# Compile the six polygonal representation proofs from source with a fresh build directory.
set -euo pipefail
research=$(cd "$(dirname "$0")" && pwd)
source "$research/lean-env.sh"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
cd "$formal"
lean_path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$build:$lean_path"
compile() {
  local source_dir="$research/$1" unit="$2"
  lean -R "$source_dir" -o "$build/$unit.olean" "$source_dir/$unit.lean"
}
for unit in Practical Collisions Scales Intervals Finite Theorem; do
  compile oeis-a373687 "$unit"
done
for unit in SquareResidues SmallSquares TwoSquares; do
  compile oeis-a373686 "$unit"
done
for unit in DyadicLift PolygonalFinite Hexagonal; do
  compile oeis-a373688 "$unit"
done
for unit in TernaryLift Octagonal; do
  compile oeis-a374415 "$unit"
done
compile oeis-a375582 Decagonal
compile practical-heptagonal Heptagonal
compile somu-tran Conjecture14
compile somu-tran Conjecture14Statement
