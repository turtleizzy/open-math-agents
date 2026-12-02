#!/usr/bin/env bash
# Fresh from-source verification and axiom audit for InertPrimeCancellation,
# BadReductionCancellation, CompositeCancellationMass, and DyadicCancellation.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
source "$src/../lean-env.sh"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
cd "$formal"
project_path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$build:$project_path"

for unit in \
  CancellationCounts PrimitiveCubeCounts TernaryCancellationMass \
  SharpThreeCancellation ThreeAdicCubeDensity SmoothPrimeCancellation \
  SmoothPrimeCancellationMass SmoothPrimeCancellationPower \
  SplitPrimeCubicCosets SplitPrimeMassBounds SplitPrimeFourier \
  SplitPrimeSpectral SplitPrimePairZero SmoothPrimeCancellationBridge \
  SplitPrimeFourierCounts SmoothPrimeCancellationSeven \
  SmoothPrimeCancellationThirteen SharpSplitPrimeCancellation \
  GeneralCancellationPowers \
  InertPrimeCancellation BadReductionCancellation \
  CompositeCancellationMass DyadicCancellation; do
  lean -j2 -R "$src" -o "$build/$unit.olean" "$src/$unit.lean" >/dev/null
done

cat >"$build/AuditNew.lean" <<'LEAN'
import InertPrimeCancellation
import BadReductionCancellation
import CompositeCancellationMass
import DyadicCancellation

open ThreeCubesResearch

#print axioms InertPrimeCancellation.cube_bijective
#print axioms InertPrimeCancellation.count_mod_prime
#print axioms InertPrimeCancellation.count_eq_zero_add_primitive
#print axioms InertPrimeCancellation.primitiveRows_dvd
#print axioms InertPrimeCancellation.primitiveRows_zero
#print axioms InertPrimeCancellation.primitiveRows_not_dvd
#print axioms InertPrimeCancellation.finite_bound
#print axioms InertPrimeCancellation.zero_row_not_dvd
#print axioms InertPrimeCancellation.count_pow_not_dvd
#print axioms InertPrimeCancellation.exact_coprime
#print axioms InertPrimeCancellation.strict_coprime
#print axioms InertPrimeCancellation.power_bound
#print axioms InertPrimeCancellation.one_half
#print axioms InertPrimeCancellation.dyadic_four_sevenths
#print axioms BadReductionCancellation.zero_row_of_not_dvd_cube
#print axioms BadReductionCancellation.count_val_one_or_two
#print axioms BadReductionCancellation.count_bad_reduction
#print axioms BadReductionCancellation.exact_bad_fraction
#print axioms BadReductionCancellation.attained_at_val_one_or_two
#print axioms CompositeCancellationMass.count_eq_zmod
#print axioms CompositeCancellationMass.count_zero_mod
#print axioms CompositeCancellationMass.count_mul_coprime
#print axioms CompositeCancellationMass.count_unit_scale
#print axioms CompositeCancellationMass.prime_power_bound
#print axioms CompositeCancellationMass.composite_count_bound
#print axioms CompositeCancellationMass.composite_cancellation_bound
#print axioms DyadicCancellation.dyadic_identity
#print axioms DyadicCancellation.mul_eight_iff
#print axioms DyadicCancellation.prime_of_dyadic_form
#print axioms DyadicCancellation.dyadic_halving_family
#print axioms DyadicCancellation.dyadic_five_mod9_classes
#print axioms DyadicCancellation.elliptic_doubling_three_obstruction
#print axioms DyadicCancellation.p2_114_no_rational_half
LEAN

lean -j1 "$build/AuditNew.lean" >"$build/axioms.txt"
cat "$build/axioms.txt"
python3 - "$build/axioms.txt" <<'PY'
import re, sys
from pathlib import Path
text = Path(sys.argv[1]).read_text()
reports = re.findall(r"depends on axioms: \[([^\]]*)\]", text)
axiom_free = re.findall(r"does not depend on any axioms", text)
assert len(reports) + len(axiom_free) == 33, f"Expected 33 reports, got {len(reports) + len(axiom_free)}"
for report in reports:
    ax = {name.strip() for name in report.split(",")}
    assert ax <= {"propext", "Classical.choice", "Quot.sound"}, f"Forbidden axioms: {ax}"
print("VERIFIED ALL 33 NEW THEOREMS: ONLY [propext, Classical.choice, Quot.sound], ZERO SORRYS!")
PY
