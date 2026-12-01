#!/usr/bin/env bash
set -euo pipefail
source_dir=$(cd "$(dirname "$0")" && pwd)
source "$source_dir/../lean-env.sh"
expected=$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["meta"]["upstreamCommit"])' "$repository/data/catalog.json")
test "$(git -C "$formal" rev-parse HEAD)" = "$expected"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
cd "$formal"
lean_path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$build:$lean_path"
if [[ ! -f .lake/build/lib/lean/FormalConjectures/Wikipedia/GoldbachConjecture.olean ]]; then
  lake build FormalConjectures.Wikipedia.GoldbachConjecture
fi
mkdir -p "$build/OMAReductions"
for id in GoldbachConjecture.goldbach.R2 GoldbachConjecture.goldbach.R2.H2.R1; do
  module="R_${id//./_}"
  base="$build/OMAReductions/$module"
  git -C "$repository" show "HEAD:reductions/$id.lean" > "$base.lean"
  lean -j2 -R "$build" -o "$base.olean" "$base.lean"
done
for module in Convolution ConvolutionSums ConvolutionMoment ConvolutionEuler ConvolutionBins ConvolutionFactors ConvolutionTail ConvolutionProject; do
  lean -j2 -R "$source_dir" -o "$build/$module.olean" "$source_dir/$module.lean"
done
cat > "$build/Audit.lean" <<'LEAN'
import ConvolutionProject
import ConvolutionFactors

/-! # Kernel dependency audit for the Goldbach main-term identities. -/

#print axioms OMA.GoldbachMainTerm.coefficient_convolution
#print axioms OMA.GoldbachMainTerm.extraKernel_nonneg
#print axioms OMA.GoldbachMainTerm.extraKernel_prime_power
#print axioms OMA.GoldbachMainTerm.mainTerm_eq_project
#print axioms OMA.GoldbachMainTerm.mainTerm_convolution
#print axioms OMA.GoldbachMainTerm.coefficient_tail_convolution
#print axioms OMA.GoldbachMainTerm.tailKernel_prime_power
#print axioms OMA.GoldbachMainTerm.mainTerm_tail_convolution
#print axioms OMA.GoldbachMainTerm.mainTerm_tail_smoothed
#print axioms OMA.GoldbachMainTerm.mainTerm_moment_lower
#print axioms OMA.GoldbachMainTerm.hasSum_extraKernel_moment
#print axioms OMA.GoldbachMainTerm.hasSum_extraKernel
#print axioms OMA.GoldbachMainTerm.mainTerm_euler_lower
#print axioms OMA.GoldbachMainTerm.local_lower_of_bin
#print axioms OMA.GoldbachMainTerm.mainTerm_lower_of_bins
#print axioms OMA.GoldbachMainTerm.massFactor_antitone
#print axioms OMA.GoldbachMainTerm.momentFactor_antitone
#print axioms OMA.GoldbachMainTerm.project_H1_iff_mainTerm
#print axioms OMA.GoldbachMainTerm.project_H1_iff_positive
#print axioms OMA.GoldbachMainTerm.project_H1_iff_tail
LEAN
lean "$build/Audit.lean" | tee "$build/axioms.txt"
python3 - "$build/Audit.lean" "$build/axioms.txt" <<'PY_AUDIT'
import re
import sys
from pathlib import Path
expected = set(re.findall(r"^#print axioms (\S+)$", Path(sys.argv[1]).read_text(), re.M))
found = {}
report = Path(sys.argv[2]).read_text()
for name, axioms in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", report):
    found[name] = {item.strip() for item in axioms.split(",") if item.strip()}
for name in re.findall(r"'([^']+)' does not depend on any axioms", report):
    found[name] = set()
allowed = {"propext", "Classical.choice", "Quot.sound"}
if found.keys() != expected or any(deps - allowed for deps in found.values()):
    sys.exit("Unrecognized or incomplete axiom report")
PY_AUDIT
