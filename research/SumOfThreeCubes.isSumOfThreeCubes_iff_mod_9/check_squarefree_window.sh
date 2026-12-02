#!/usr/bin/env bash
# Cold replay of the 42-factor census and the height-124 equivalence.
set -euo pipefail
src=$(cd -- "$(dirname -- "$0")" && pwd)
source "$src/../lean-env.sh"
source "$src/prepare_mertens.sh"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
prepare_mertens "$work"

# Compile each local source dependency once in import order. The final proof
# cannot silently import an older research .olean from another work directory.
python3 - "$src" > "$work/order" <<'PY'
from pathlib import Path
import re
import sys
src = Path(sys.argv[1])
seen = set()
def emit(name):
    if name in seen:
        return
    seen.add(name)
    path = src / f'{name}.lean'
    for module in re.findall(r'^(?:(?:public|private|meta)\s+)*import\s+([\w.]+)', path.read_text(), re.M):
        if (src / f'{module}.lean').is_file():
            emit(module)
    print(name)
emit('SquarefreeBoundedCancellationTheorem')
PY
while IFS= read -r unit; do
  echo "Checking $unit"
  lean -j1 -R "$src" -o "$work/$unit.olean" "$src/$unit.lean" > "$work/$unit.log" 2>&1 || {
    cat "$work/$unit.log" >&2
    exit 1
  }
done < "$work/order"
python3 - "$work/SquarefreeBoundedCancellationTheorem.log" <<'PY'
from pathlib import Path
import re
import sys
log = Path(sys.argv[1]).read_text()
results = dict(re.findall(r"'ThreeCubesResearch\.SquarefreeCubicApplication\.(\w+)' depends on axioms:\s*\[([^]]*)\]", log))
if results.keys() != {'bounded_census_42', 'height_124_equivalence'}:
    raise SystemExit(f'Missing endpoint axiom report: {log}')
for name, text in results.items():
    if set(re.split(r',\s*',text.strip())) != {'propext','Classical.choice','Quot.sound'}:
        raise SystemExit(f'Unexpected axioms for {name}: {text}')
print(log.strip())
PY
