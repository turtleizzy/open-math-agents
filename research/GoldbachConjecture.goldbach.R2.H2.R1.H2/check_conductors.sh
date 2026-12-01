#!/usr/bin/env bash
# Rebuild the public parent, proposed fork reduction, and local bounds.
set -euo pipefail
source_dir=$(cd "$(dirname "$0")" && pwd)
source "$source_dir/../lean-env.sh"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
cd "$formal"
dependency_path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$build:$dependency_path"
python3 - "$source_dir" "$build" "$repository" <<'PY_STAGE'
from pathlib import Path
import sys
sys.path.insert(0,sys.argv[1])
from check_full_finite import stage_reductions
stage_reductions(Path(sys.argv[2]), Path(sys.argv[3]))
PY_STAGE
for suffix in R2 R2.H2.R1 R2.H2.R1.H2.R1; do
  problem=GoldbachConjecture.goldbach.$suffix
  mod=OMAReductions/R_${problem//./_}
  lean -R "$build" -o "$build/$mod.olean" "$build/$mod.lean"
done
for mod in ConductorWeight SelbergMass ExceptionalBudget ConductorTail CharacterMoments MangoldtMoments LargeSieveTail EffectiveConductorTail; do
  lean -R "$source_dir" -o "$build/$mod.olean" "$source_dir/$mod.lean" | tee "$build/$mod.log"
done
for theorem in conductor_weight_le conductor_weight_log_bound exceptional_power_budget standard_H2_of_corrected large_conductor_tail standard_H2_of_large_conductor original_step_of_alternatives fourier_discrepancy primitive_moment_loss ordinary_le_primitive_moments imprimitive_cost_bound standard_H2_of_primitive_moments standard_H2_of_tail_moments standard_H2_of_tail_psi_moments weighted_prime_to_psi primitive_theta_to_psi primitive_count_divisors partial_reciprocal_sum primitive_large_conductor_bound large_conductor_envelope effective_large_conductor_budget cutoff_fifth; do
  grep -Fq "'GoldbachConductor.$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" "$build"/*.log
done
