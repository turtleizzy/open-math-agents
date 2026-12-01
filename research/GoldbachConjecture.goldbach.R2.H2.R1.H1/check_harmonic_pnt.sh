#!/usr/bin/env bash
set -euo pipefail
here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
source "$here/../lean-env.sh"
: "${BV_PROJECT:?Set BV_PROJECT to the pinned Bombieri–Vinogradov checkout used for the Goldbach estimates}"
bv=$(cd -- "$BV_PROJECT" && pwd)
cd -- "$bv"
test "$(git rev-parse HEAD)" = 7a1748306e026825ed6a5555516cc2f28989b2ac
test "$(git -C .lake/packages/PrimeNumberTheoremAnd rev-parse HEAD)" = 0f15a38c619298b5cd786d39a84dd4bb8997324c
lake build +PrimeNumberTheoremAnd.MediumPNT:olean
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
lake env lean -j1 -R "$here" -o "$work/HarmonicMangoldtPNT.olean" "$here/HarmonicMangoldtPNT.lean" | tee "$work/axioms"
python3 - "$work/axioms" <<'PY'
import re
import sys
from pathlib import Path
reports = re.findall(r"'OMA\.GoldbachMainTerm\.HarmonicPNT\.(\w+)' depends on axioms:\s*\[([^\]]+)\]", Path(sys.argv[1]).read_text())
if {name for name, _ in reports} != {"harmonic_error", "harmonic_error_uniform"}:
    raise SystemExit("Missing harmonic von Mangoldt result")
for name, axioms in reports:
    if set(re.split(r",\s*", axioms.strip())) != {"propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit(f"Unexpected axioms in {name}")
PY
