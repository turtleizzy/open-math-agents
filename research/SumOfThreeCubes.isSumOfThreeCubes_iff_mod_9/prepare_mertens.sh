#!/usr/bin/env bash
# Prepare the pinned Lean path and build the two Mertens sources into a fresh
# research build directory. The caller has sourced research/lean-env.sh.
prepare_mertens() {
  local work=$1 bv pnt architect checkdecls project_path unit rel
  bv=${BV_PROJECT:-/tmp/lts-kimihiro-bv}
  pnt="$bv/.lake/packages/PrimeNumberTheoremAnd"
  architect="$bv/.lake/packages/LeanArchitect"
  checkdecls="$bv/.lake/packages/checkdecls"

  verify_pin() {
    local directory=$1 expected=$2
    local observed
    observed=$(git -C "$directory" rev-parse HEAD)
    if [[ $observed != "$expected" ]]; then
      echo "Unexpected checkout at $directory, expected $expected, found $observed" >&2
      exit 1
    fi
  }
  verify_pin "$bv" 7a1748306e026825ed6a5555516cc2f28989b2ac
  verify_pin "$pnt" 0f15a38c619298b5cd786d39a84dd4bb8997324c
  verify_pin "$architect" d9013cc08bd2b5483e837368dfa4cc7ead92a5c2
  verify_pin "$checkdecls" 3d425859e73fcfbef85b9638c2a91708ef4a22d4
  verify_pin "$formal/.lake/packages/mathlib" 0df444a360eaa60ab8c11dca51a86af692955474
  for unit in EulerMaclaurin IEANTN/Mertens; do
    rel="PrimeNumberTheoremAnd/$unit.lean"
    git -C "$pnt" show "HEAD:$rel" | cmp - "$pnt/$rel"
  done

  mkdir -p "$work/PrimeNumberTheoremAnd/IEANTN"
  cd -- "$formal"
  project_path=$(lake env printenv LEAN_PATH)
  export LEAN_PATH="$work:$project_path:$architect/.lake/build/lib/lean:$checkdecls/.lake/build/lib/lean"
  # Rebuild both arithmetic source files byte-for-byte from the pinned checkout.
  # Previously compiled PrimeNumberTheoremAnd artifacts are absent from LEAN_PATH.
  for unit in EulerMaclaurin IEANTN/Mertens; do
    lean -j1 -R "$pnt" -o "$work/PrimeNumberTheoremAnd/$unit.olean" "$pnt/PrimeNumberTheoremAnd/$unit.lean"
  done
}
