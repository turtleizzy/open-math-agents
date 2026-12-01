#!/usr/bin/env bash
# Build and audit the exact 500-even interval from the current upstream statement.
set -euo pipefail
source_dir=$(cd "$(dirname "$0")" && pwd)
source "$source_dir/../lean-env.sh"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
cd "$formal"
dependency_path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$build:$dependency_path"
mkdir -p "$build/OMAReductions"
for suffix in R2 R2.H2.R1 R2.H2.R1.H2.R1; do
  problem=GoldbachConjecture.goldbach.$suffix
  mod=OMAReductions/R_${problem//./_}
  cp "$repository/reductions/$problem.lean" "$build/$mod.lean"
  lean -j1 -R "$build" -o "$build/$mod.olean" "$build/$mod.lean"
done
for mod in FiniteLog PrimeBitmap FiniteProgression PackedHistogram PackedPrimes PackedPrimeData FiniteWindow WindowRows WindowArithmetic WindowRange51000 CertifiedWindowRows FiniteRange; do
  lean -j1 -R "$source_dir" -o "$build/$mod.olean" "$source_dir/$mod.lean" | tee "$build/$mod.log"
done
for theorem in certified_window_rows verified_50002_51000 official_finite_H1_of_remaining; do
  grep -Fq "'GoldbachFinite.$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" "$build"/*.log
done
