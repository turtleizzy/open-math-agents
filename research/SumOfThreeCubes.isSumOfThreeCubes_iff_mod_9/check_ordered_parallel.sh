#!/usr/bin/env bash
# Recompile the two certificates and their shared dependency, one worker at a time.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
source "$src/../lean-env.sh"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
cd "$formal"
project_path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$build:$project_path"
lean -j1 -R "$src" -o "$build/CubicPath.olean" "$src/CubicPath.lean" >"$build/dependency.log"
for name in OrderedParallelNodalSection ParallelOriginSmallPrimes; do
    lean -j1 -R "$src" -o "$build/$name.olean" "$src/$name.lean" | tee "$build/$name.log"
done
python3 - "$src" "$build" <<'PY'
from pathlib import Path
import re
import sys

src, build = map(Path, sys.argv[1:])
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name in ("OrderedParallelNodalSection", "ParallelOriginSmallPrimes"):
    source = (src / f"{name}.lean").read_text()
    expected = set(re.findall(r"^#print axioms (\w+)$", source, re.MULTILINE))
    output = (build / f"{name}.log").read_text()
    reports = re.findall(r"'[^']+\.(\w+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", output)
    assert expected and {root for root, _ in reports} == expected
    for root, axioms in reports:
        dependencies = {item.strip() for item in axioms.split(",") if item.strip()}
        assert dependencies <= allowed, (root, dependencies - allowed)
    print(f"{name} passed the axiom audit for {len(expected)} declarations.")
PY
