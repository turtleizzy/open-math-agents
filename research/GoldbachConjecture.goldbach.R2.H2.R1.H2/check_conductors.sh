#!/usr/bin/env bash
# Rebuild the exact upstream reduction statement and both partial bounds from source.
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
  lean -R "$build" -o "$build/$mod.olean" "$build/$mod.lean"
done
for mod in ConductorWeight SelbergMass ExceptionalBudget ConductorTail; do
  lean -R "$source_dir" -o "$build/$mod.olean" "$source_dir/$mod.lean" | tee "$build/$mod.log"
done
for theorem in conductor_weight_le conductor_weight_log_bound exceptional_power_budget standard_H2_of_corrected large_conductor_tail standard_H2_of_large_conductor original_step_of_alternatives; do
  grep -Fq "'GoldbachConductor.$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" "$build"/*.log
done
