#!/usr/bin/env bash
# Check the complete degree-five obstruction in the pinned Lean kernel.
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
src=$(dirname -- "$here")
source "$src/../lean-env.sh"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
mkdir -p "$work/src" "$work/olean"
python3 "$here/generate_lean_certificate.py" "$work/src"
cd -- "$formal"
project_path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$work/olean:$project_path"
export LEAN_NUM_THREADS=1
python3 - "$src" > "$work/local-order" <<'PY'
from pathlib import Path
import re
import sys
directory = Path(sys.argv[1])
seen = set()
def emit(name):
    if name in seen:
        return
    seen.add(name)
    source = directory / (name + ".lean")
    for dep in re.findall(r"^(?:public\s+)?import\s+(\w+)", source.read_text(), re.M):
        if (directory / (dep + ".lean")).is_file():
            emit(dep)
    print(name)
for module in ("DegreeFiveBucketCertificate", "DegreeFiveCenteredEquations",
               "DegreeFiveCenteredHorner", "DegreeFiveCenteredZero", "DegreeFiveCenteredNormalization"):
    emit(module)
PY
compile() {
  local directory=$1 unit=$2
  echo "Checking $unit"
  lean -j1 -R "$directory" -o "$work/olean/$unit.olean" "$directory/$unit.lean" > "$work/$unit.log" 2>&1 || {
    cat "$work/$unit.log" >&2
    return 1
  }
  if grep -E "sorryAx|declaration uses .sorry." "$work/$unit.log"; then
    return 1
  fi
}
while IFS= read -r unit; do compile "$src" "$unit"; done < "$work/local-order"
while IFS= read -r unit; do compile "$work/src" "$unit"; done < "$work/src/sources.txt"
python3 - "$work/DegreeFivePolynomialObstruction.log" <<'PY'
from pathlib import Path
import re
import sys
log = Path(sys.argv[1]).read_text()
found = dict(re.findall(r"'ThreeCubesResearch\.DegreeFiveCertificate\.(\w+)' depends on axioms:\s*\[([^]]*)\]",log))
assert set(found) == {"no_linear_section_deg_le_five", "nonzero_impossible"}, log
for name, axioms in found.items():
    assert {a.strip() for a in axioms.split(",")} <= {"propext", "Classical.choice", "Quot.sound"}, name
print(log.strip())
PY
