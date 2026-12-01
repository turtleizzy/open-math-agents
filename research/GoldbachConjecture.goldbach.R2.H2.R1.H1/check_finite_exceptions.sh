#!/usr/bin/env bash
set -euo pipefail
# Run after the hundred-million H1, million H2 and analytic checks. Supply the
# absolute library directories they created, separated by colons. OMA_FC is
# the pinned Formal Conjectures checkout, and BV_PROJECT is the BV checkout.
# For example, using shell variables that name your completed builds:
# GOLDBACH_ANALYTIC_LIB="$h1_tail_lib:$h2_tail_lib" \
# GOLDBACH_FINITE_LIB="$hundred_million_lib:$one_million_lib:$progression_lib" \
# BV_PROJECT="$bv_checkout" OMA_FC="$formal_checkout" ./check_finite_exceptions.sh
# Include any additional library directories used for transitive local imports.
here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
source "$here/../lean-env.sh"
: "${BV_PROJECT:?Set BV_PROJECT to the pinned v0.1.4 Bombieri–Vinogradov checkout}"
: "${GOLDBACH_ANALYTIC_LIB:?Set GOLDBACH_ANALYTIC_LIB to the colon-separated absolute Lean library paths from the H1 and H2 analytic builds}"
: "${GOLDBACH_FINITE_LIB:?Set GOLDBACH_FINITE_LIB to the colon-separated absolute Lean library paths containing MainTermHundredMillion, ShortDivisorsMillion and FullFinite}"
cd -- "$BV_PROJECT"
[[ $(git rev-parse HEAD) == 7a1748306e026825ed6a5555516cc2f28989b2ac ]]
lean=$(lake env which lean)
deps=$(lake env printenv LEAN_PATH)
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
# Lean chooses the first directory matching a module namespace. Select the
# deeper official reduction from the finite certifier when several libraries
# contain partial OMAReductions directories.
IFS=: read -r -a certificate_libs <<< "$GOLDBACH_FINITE_LIB:$GOLDBACH_ANALYTIC_LIB"
for lib in "${certificate_libs[@]}"; do
  if [[ -f $lib/OMAReductions/R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1.olean ]]; then
    ln -s -- "$lib/OMAReductions" "$out/OMAReductions"
    break
  fi
done
export LEAN_PATH="$out:$GOLDBACH_ANALYTIC_LIB:$GOLDBACH_FINITE_LIB:$formal/.lake/build/lib/lean:${BV_RELEASE_LIB:+$BV_RELEASE_LIB:}$deps"
"$lean" -j1 -R "$here" -o "$out/GoldbachFiniteExceptions.olean" "$here/GoldbachFiniteExceptions.lean" | tee "$out/check.log"
python3 - "$out/check.log" <<'PY'
import pathlib, re, sys
s = pathlib.Path(sys.argv[1]).read_text()
expected = {"simultaneous_finite_windows", "official_finite_windows"}
found = dict(re.findall(r"'OMA\.GoldbachMainTerm\.(\w+)' depends on axioms:\s*\[([^\]]*)\]", s))
if set(found) != expected or any({a.strip() for a in v.split(",")} != {"propext","Classical.choice","Quot.sound"} for v in found.values()):
    raise SystemExit(f"Unexpected axiom report: {found}")
PY
