#!/usr/bin/env bash
# Fresh from-source verification and axiom audit for
# PairSumMultiplicationCancellation, AsymptoticSplitCancellationReduction,
# and LowDegreePolynomialObstruction.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
source "$src/../lean-env.sh"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
cd "$formal"
project_path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$build:$project_path"

# Static check: no sorry, axiom, native_decide, or admit in source files.
python3 - "$src" <<'PY'
import re, sys
from pathlib import Path
src = Path(sys.argv[1])
files = [
    "PairSumMultiplicationCancellation.lean",
    "AsymptoticSplitCancellationReduction.lean",
    "LowDegreePolynomialObstruction.lean",
]
banned = re.compile(r"\b(sorry|admit|axiom|native_decide|implemented_by|extern)\b")
for fname in files:
    text = (src / fname).read_text()
    # Strip block and line comments before checking banned tokens
    no_block = re.sub(r"/-.*?-/", "", text, flags=re.S)
    no_line = re.sub(r"--[^\n]*", "", no_block)
    hits = banned.findall(no_line)
    assert not hits, f"Banned tokens in {fname}: {hits}"
print("Static check passed: zero sorry/admit/axiom/native_decide across all 3 modules.")
PY

for unit in \
  AsymptoticSplitCancellationReduction \
  LowDegreePolynomialObstruction \
  PairSumMultiplicationCancellation; do
  echo "Compiling $unit.lean ..."
  lean -j2 -R "$src" -o "$build/$unit.olean" "$src/$unit.lean"
done

cat >"$build/AuditPairSumAndPoly.lean" <<'LEAN'
import PairSumMultiplicationCancellation
import AsymptoticSplitCancellationReduction
import LowDegreePolynomialObstruction

open ThreeCubesResearch

#print axioms PairSumMultiplicationCancellation.mordell_model_of_pairSum
#print axioms PairSumMultiplicationCancellation.pairSum_double_identity
#print axioms PairSumMultiplicationCancellation.pairSum_triple_identity
#print axioms PairSumMultiplicationCancellation.tripling_branch1_identities
#print axioms PairSumMultiplicationCancellation.tripling_branch1_is_3P
#print axioms PairSumMultiplicationCancellation.universal_cancellation_via_tripling
#print axioms PairSumMultiplicationCancellation.tripling_branch2_identities
#print axioms PairSumMultiplicationCancellation.tripling_branch3_identities
#print axioms PairSumMultiplicationCancellation.all_seven_mod9_classes_tripling
#print axioms PairSumMultiplicationCancellation.pairSum_doubling_cancellation
#print axioms PairSumMultiplicationCancellation.pairSum_doubling_three_obstruction
#print axioms AsymptoticSplitCancellationReduction.richmond_identity_27
#print axioms AsymptoticSplitCancellationReduction.exists_split_good_denominator
#print axioms AsymptoticSplitCancellationReduction.reduction_of_asymptotic_split_and_three
#print axioms LowDegreePolynomialObstruction.rat_cube_sum_zero
#print axioms LowDegreePolynomialObstruction.no_linear_section_deg_le_three
#print axioms LowDegreePolynomialObstruction.degree4_section_over_cube_root_two
#print axioms LowDegreePolynomialObstruction.degree4_three_cubes_over_cube_root_two
#print axioms LowDegreePolynomialObstruction.no_rational_degree4_even_odd_section
#print axioms LowDegreePolynomialObstruction.no_linear_section_deg_le_four
#print axioms LowDegreePolynomialObstruction.no_rational_degree6_even_odd_section
LEAN

lean -j1 "$build/AuditPairSumAndPoly.lean" >"$build/axioms.txt"
cat "$build/axioms.txt"
python3 - "$build/axioms.txt" <<'PY'
import re, sys
from pathlib import Path
text = Path(sys.argv[1]).read_text()
reports = re.findall(r"depends on axioms: \[([^\]]*)\]", text)
axiom_free = re.findall(r"does not depend on any axioms", text)
total = len(reports) + len(axiom_free)
assert total == 21, f"Expected 21 reports, got {total}"
for report in reports:
    ax = {name.strip() for name in report.split(",")}
    assert ax <= {"propext", "Classical.choice", "Quot.sound"}, f"Forbidden axioms: {ax}"
print(f"VERIFIED ALL {total} THEOREMS ACROSS 3 MODULES: ONLY [propext, Classical.choice, Quot.sound], ZERO SORRYS!")
PY
