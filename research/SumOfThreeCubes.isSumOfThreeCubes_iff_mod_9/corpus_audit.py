"""Generate the local import order and a Lean audit of the compiled declarations."""
import argparse
import json
from pathlib import Path
import re


IMPORT = re.compile(r"^(?:(?:public|private|meta)\s+)*import\s+([\w.]+)", re.MULTILINE)
SOURCE = Path(__file__).resolve().parent


def import_order(roots):
    sources = {p.stem: p for p in SOURCE.glob("*.lean")}
    seen = set()
    order = []

    def visit(name):
        if name in seen:
            return
        seen.add(name)
        for dep in IMPORT.findall(sources[name].read_text()):
            if dep in sources:
                visit(dep)
        order.append(name)

    for name in roots or sorted(sources):
        visit(name)
    return order


def audit(order):
    imports = "\n".join(f"import {name}" for name in order)
    # Parse names at run time to keep Lean's expression depth independent of corpus size.
    names = json.dumps(" ".join(order), ensure_ascii=False)
    return imports + """
import Lean.Util.CollectAxioms

/-! Audit all theorem and axiom declarations exported from the research modules.
Lean collects the transitive axioms of each declaration. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let targets := (""" + names + """.splitOn " ").toArray.map String.toName
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut modules : Nat := 0
  let mut checked : Nat := 0
  for h : idx in [:env.header.moduleNames.size] do
    let name := env.header.moduleNames[idx]
    if targets.contains name then
      modules := modules + 1
      for ci in env.header.moduleData[idx]!.constants do
        match ci with
        | .thmInfo _ | .axiomInfo _ =>
          let deps ← collectAxioms ci.name
          unless deps.all allowed.contains do
            throwError "unexpected axioms in {name} for {ci.name}: {deps}"
          checked := checked + 1
        | _ => pure ()
  unless modules == targets.size do
    throwError "loaded {modules} of {targets.size} requested modules"
  unless checked > 0 do throwError "empty theorem audit"
  logInfo m!"Audited {checked} proof declarations in {modules} research modules."
"""


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("order", type=Path)
    parser.add_argument("audit", type=Path)
    parser.add_argument("roots", nargs="*")
    args = parser.parse_args()
    names = import_order(args.roots)
    args.order.write_text("\n".join(names) + "\n")
    args.audit.write_text(audit(names))
