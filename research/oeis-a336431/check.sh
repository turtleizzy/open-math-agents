#!/usr/bin/env bash
set -eu -o pipefail
source_dir=$(cd "$(dirname "$0")" && pwd)
source "$source_dir/../lean-env.sh"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
cd "$formal"
lean_path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$build:$lean_path"
mkdir -p "$build/OMAStatements"
cp "$repository/statements/oeis-a336431.lean" "$build/OMAStatements/S_oeis_a336431.lean"
lean -R "$build" -o "$build/OMAStatements/S_oeis_a336431.olean" "$build/OMAStatements/S_oeis_a336431.lean"
practical_dir="$source_dir/../oeis-a373687"
lean -R "$practical_dir" -o "$build/Practical.olean" "$practical_dir/Practical.lean"
lean -R "$practical_dir" -o "$build/Finite.olean" "$practical_dir/Finite.lean"
for unit in HeptagonalRoots HeptagonalScales FourRepresentations ZeroRoots AnnularCover ZeroCertificate TwoRepresentationsZero PrefixPracticals SingletonUpper PrefixLower ZeroAndPrefix; do
  lean -R "$source_dir" -o "$build/$unit.olean" "$source_dir/$unit.lean"
done
cat > "$build/Axioms.lean" <<'LEAN'
import FourRepresentations
#print axioms A336431.four_representations
LEAN
lean "$build/Axioms.lean"
c++ -std=c++17 -O3 "$source_dir/finite.cpp" -o "$build/finite"
"$build/finite"
