#!/usr/bin/env bash
set -euo pipefail

here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
source "$here/../lean-env.sh"
: "${BV_PROJECT:?Set BV_PROJECT to the pinned kimihiro64/bombieri-vinogradov checkout}"
bv=$(cd -- "$BV_PROJECT" && pwd)
pin=7a1748306e026825ed6a5555516cc2f28989b2ac
[[ $(git -C "$bv" rev-parse HEAD) == "$pin" ]] || { echo "Unexpected Bombieri–Vinogradov source revision" >&2; exit 1; }
stock=$bv/.lake/build/lib/lean
roots=(
  BombieriVinogradov.Assembly.WeightedBombieriVinogradov.Main
  BombieriVinogradov.Proof.PrimeCountingConversion.PrimePowerError
  BombieriVinogradov.Proof.WeightedBombieriVinogradov.AverageMonotonicity
  BombieriVinogradov.Helpers.Nat.ReciprocalTotientSum
)
if [[ -n ${BV_RELEASE_LIB:-} ]]; then
  external=$(cd -- "$BV_RELEASE_LIB" && pwd)
  for mod in "${roots[@]}"; do
    [[ -s "$external/${mod//./\/}.olean" ]] || { echo "Missing release module $mod" >&2; exit 1; }
  done
else
  external=$stock
fi

cd -- "$bv"
targets=(+PrimeNumberTheoremAnd.MediumPNT:olean)
if [[ -n ${BV_RELEASE_LIB:-} ]]; then
  # The upstream binary archive contains the BV project only. Build the
  # external imports recorded by its source, including the Robin1984 modules.
  mapfile -t dependencies < <(python3 - <<'PY'
from pathlib import Path
import re
pattern = re.compile(r"^(?:public\s+)?import\s+((?:PrimeNumberTheoremAnd|Robin1984)\.[\w.]+)", re.M)
modules = {module for f in Path('BombieriVinogradov').rglob('*.lean')
           for module in pattern.findall(f.read_text())}
for module in sorted(modules):
    print(module)
PY
)
  for mod in "${dependencies[@]}"; do targets+=("+$mod:olean"); done
else
  for mod in "${roots[@]}"; do targets+=("+$mod:olean"); done
fi
lake build "${targets[@]}"

python3 - <<'PY'
import json, pathlib, subprocess
for package in json.loads(pathlib.Path("lake-manifest.json").read_text())["packages"]:
    path = pathlib.Path(".lake/packages") / package["name"]
    actual = subprocess.check_output(["git", "-C", str(path), "rev-parse", "HEAD"], text=True).strip()
    if actual != package["rev"]:
        raise SystemExit(f"Dependency pin mismatch for {package['name']}: {actual}")
PY

out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
deps=$(lake env printenv LEAN_PATH)
lean=$(lake env which lean)
export LEAN_PATH="$out:$external:$deps"
mods=(PrimeDivisorCorrection BVProjectFinite BVProjectScale BVProjectTail BVVerifiedInputs BVProjectConclusion)
for mod in "${mods[@]}"; do
  "$lean" -j1 -R "$here" -o "$out/$mod.olean" "$here/$mod.lean"
done
cat > "$out/Audit.lean" <<'LEAN'
import BVProjectConclusion
#print axioms OMA.GoldbachProgression.BV.weighted_error_log_saving
#print axioms OMA.GoldbachProgression.BV.eventual_catalogue_H2
#print axioms OMA.GoldbachProgression.BV.finite_remaining_interval
LEAN
"$lean" -j1 "$out/Audit.lean" | tee "$out/audit.log"
python3 - "$out/audit.log" <<'PY'
import pathlib, re, sys
log = pathlib.Path(sys.argv[1]).read_text()
allowed = {"propext", "Classical.choice", "Quot.sound"}
expected = {"weighted_error_log_saving", "eventual_catalogue_H2", "finite_remaining_interval"}
found = {}
for name, axioms in re.findall(r"'OMA\.GoldbachProgression\.BV\.(\w+)' depends on axioms:\s*\[([^\]]*)\]", log):
    found[name] = {word.strip() for word in axioms.split(",")}
if set(found) != expected or any(a != allowed for a in found.values()):
    raise SystemExit(f"Unexpected axiom report: {found}")
PY

if [[ -n ${FINITE_LIB:-} ]]; then
  finite=$(cd -- "$FINITE_LIB" && pwd)
  export LEAN_PATH="$out:$finite:$external:$formal/.lake/build/lib/lean:$deps"
  "$lean" -j1 -R "$here" -o "$out/BVFiniteExceptions.olean" "$here/BVFiniteExceptions.lean" | tee "$out/Window.log"
  for name in catalogue_iff_project remaining_window finite_exceptional_set; do
    grep -Fq "'OMA.GoldbachProgression.BV.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/Window.log"
  done
fi
