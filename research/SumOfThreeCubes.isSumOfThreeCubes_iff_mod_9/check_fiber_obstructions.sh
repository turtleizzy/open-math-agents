#!/usr/bin/env bash
# Fresh from-source verification and axiom audit for FiberObstructions.lean.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
source "$src/../lean-env.sh"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
cd "$formal"
project_path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$build:$project_path"

python3 - "$src" <<'PY'
import re, sys
from pathlib import Path
text = (Path(sys.argv[1]) / "FiberObstructions.lean").read_text()
no_block = re.sub(r"/-.*?-/", "", text, flags=re.S)
no_line = re.sub(r"--[^\n]*", "", no_block)
banned = re.compile(r"\b(sorry|admit|axiom|native_decide|implemented_by|extern)\b")
hits = banned.findall(no_line)
assert not hits, f"Banned tokens in FiberObstructions.lean: {hits}"
print("Static check passed: zero sorry/admit/axiom/native_decide in FiberObstructions.lean.")
PY

echo "Compiling FiberObstructions.lean ..."
lean -j2 -R "$src" -o "$build/FiberObstructions.olean" "$src/FiberObstructions.lean"

cat >"$build/AuditFiber.lean" <<'LEAN'
import FiberObstructions

/-! Axiom audit for `FiberObstructions`. -/

open ThreeCubesResearch.FiberObstructions

#print axioms isPInt_Y_of_isPInt_X
#print axioms pole_order_of_not_isPInt_X
#print axioms formalGroupSubgroup
#print axioms fixedTotal_three_adic_empty_of_not_dvd_diff
#print axioms fixedTotal_no_multiple_cancels
#print axioms fixedTotal_three_adic_empty_of_not_dvd_S
#print axioms pairSum_non_integral_of_not_dvd_coords
#print axioms pairSum_forced_valuation_ne_three
#print axioms pairSum_forced_valuation_three
#print axioms pairSum_mod3_forced_of_three_or_six_mod_nine
#print axioms pairSum_three_adic_empty
#print axioms no_pairSum_cancellation_at_three_mod_nine
#print axioms pairSum_split_noncube_empty
#print axioms pairSum_bad_reduction_val1_empty
#print axioms no_pairSum_cancellation_at_val1
#print axioms pairSum_bad_reduction_val2_empty
#print axioms concrete_114_pairSum_obstructed
LEAN

lean -j1 "$build/AuditFiber.lean" >"$build/axioms.txt"
cat "$build/axioms.txt"
python3 - "$build/axioms.txt" <<'PY'
import re, sys
from pathlib import Path
text = Path(sys.argv[1]).read_text()
reports = re.findall(r"depends on axioms: \[([^\]]*)\]", text)
axiom_free = re.findall(r"does not depend on any axioms", text)
total = len(reports) + len(axiom_free)
assert total == 17, f"Expected 17 reports, got {total}"
for report in reports:
    ax = {name.strip() for name in report.split(",")}
    assert ax <= {"propext", "Classical.choice", "Quot.sound"}, f"Forbidden axioms: {ax}"
print(f"VERIFIED ALL {total} THEOREMS/DEFS IN FiberObstructions: ONLY [propext, Classical.choice, Quot.sound], ZERO SORRYS!")
PY
