#!/usr/bin/env bash
# Sourced by the pinned Lean research checks. OMA_FC and OMA_REPO may be overridden.
research_dir=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
workspace=$(cd "$research_dir/.." && pwd)
if [[ -x "$workspace/tools/oma.sh" ]]; then
  repository=${OMA_REPO:-$workspace}
else
  repository=${OMA_REPO:-$workspace/open-math-agents}
fi
formal=${OMA_FC:-$repository/.oma/formal-conjectures}
if [[ -x "$workspace/.tooling/elan/bin/lake" ]]; then
  export ELAN_HOME="$workspace/.tooling/elan"
  export PATH="$ELAN_HOME/bin:$PATH"
fi
