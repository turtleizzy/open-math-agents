#!/usr/bin/env bash
# Compile the local research modules, then check their transitive axioms.
# Optional positional arguments select root modules and their imports.
set -euo pipefail
src=$(cd -- "$(dirname -- "$0")" && pwd)
source "$src/../lean-env.sh"
source "$src/prepare_mertens.sh"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
python3 "$src/corpus_audit.py" "$work/order" "$work/Audit.lean" "$@"
cd -- "$formal"
export LEAN_NUM_THREADS=1
if grep -qx 'SquarefreeMertensReference' "$work/order"; then
  prepare_mertens "$work"
else
  project_path=$(lake env printenv LEAN_PATH)
  export LEAN_PATH="$work:$project_path"
fi
while IFS= read -r name; do
  echo "Checking $name"
  lean -j1 -R "$src" -o "$work/$name.olean" "$src/$name.lean" > "$work/$name.log" 2>&1 || {
    cat "$work/$name.log" >&2
    exit 1
  }
  if grep -E "sorryAx|declaration uses .sorry." "$work/$name.log"; then exit 1; fi
done < "$work/order"
lean -j1 "$work/Audit.lean"
