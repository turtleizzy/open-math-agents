#!/usr/bin/env bash
set -eu -o pipefail
with_density=false
case "$#" in
  0) ;;
  1) if [[ "$1" == --density ]]; then with_density=true; else echo "Usage: $0 [--density]" >&2; exit 2; fi ;;
  *) echo "Usage: $0 [--density]" >&2; exit 2 ;;
esac
source_dir=$(cd "$(dirname "$0")" && pwd)
source "$source_dir/../lean-env.sh"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
cd "$formal"
lean_path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$build:$lean_path"
mkdir -p "$build/OMAStatements"
statement="$repository/statements/oeis-a336431.lean"
sha256sum "$statement"
cp "$statement" "$build/OMAStatements/S_oeis_a336431.lean"
lean -R "$build" -o "$build/OMAStatements/S_oeis_a336431.olean" "$build/OMAStatements/S_oeis_a336431.lean"
practical_dir="$source_dir/../oeis-a373687"
lean -R "$practical_dir" -o "$build/Practical.olean" "$practical_dir/Practical.lean"
lean -R "$practical_dir" -o "$build/Finite.olean" "$practical_dir/Finite.lean"
for unit in HeptagonalRoots HeptagonalScales FourRepresentations ZeroRoots AnnularCover ZeroCertificate TwoRepresentationsZero PrefixPracticals SingletonUpper PrefixLower ZeroAndPrefix SevenScales SevenRepresentations; do
  lean -R "$source_dir" -o "$build/$unit.olean" "$source_dir/$unit.lean"
done
cat > "$build/Axioms.lean" <<'LEAN'
import SevenRepresentations
#print axioms A336431.four_representations
#print axioms A336431.Seven.four_representations_of_mod_seven
#print axioms A336431.Seven.four_representations_expanded
LEAN
lean "$build/Axioms.lean" | tee "$build/axioms.log"
if "$with_density"; then
  python3 "$source_dir/../somu-tran/check_density.py" --formal-conjectures "$formal" \
    --practical-source "$practical_dir/Practical.lean" --export-oleans "$build/density"
  export LEAN_PATH="$build:$build/density:$lean_path"
  lean -j 1 -R "$source_dir" -o "$build/HeptagonalDensity.olean" "$source_dir/HeptagonalDensity.lean" \
    | tee -a "$build/axioms.log"
fi
python3 - "$build/axioms.log" "$with_density" <<'PYTHON'
from pathlib import Path
import re
import sys

reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", Path(sys.argv[1]).read_text())
standard = {"propext", "Classical.choice", "Quot.sound"}
expected = {"A336431.four_representations", "A336431.Seven.four_representations_of_mod_seven",
            "A336431.Seven.four_representations_expanded"}
if sys.argv[2] == "true":
    expected.update({"A336431.ordinary_count_le_heptagonal_indices", "A336431.heptagonal_quantitative_multiplicity",
                     "A336431.conjectureOne_exception_count"})
if {name for name, _ in reports} != expected or any(set(raw.replace(" ", "").replace("\n", "").split(",")) != standard for _, raw in reports):
    raise SystemExit("Unexpected axiom report for the heptagonal theorems.")
PYTHON
c++ -std=c++17 -O3 "$source_dir/finite.cpp" -o "$build/finite"
"$build/finite"
