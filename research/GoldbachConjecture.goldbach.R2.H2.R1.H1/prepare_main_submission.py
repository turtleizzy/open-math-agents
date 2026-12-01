#!/usr/bin/env python3
"""Generate the proposed catalogue range split and its finite child's proof."""
import argparse
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
SIBLING = HERE.with_name("GoldbachConjecture.goldbach.R2.H2.R1.H2")
PARENT = "GoldbachConjecture.goldbach.R2.H2.R1.H1"


def sequential_certificates(lines):
    """Keep independent row and block verifications bounded in a single Lean file.

    The frontend elaborates proofs stored in PLift values synchronously. Each
    consumer projects the same kernel-checked proof from its certificate.
    """
    result = []
    inside_block = False
    seen_doc = False
    for line in lines:
        if inside_block and not line.strip():
            result.append("⟩")
            inside_block = False
        decl = re.fullmatch(r"private theorem (row[0-9]+|block[0-9]+) : (.+) := by(.*)", line)
        if decl:
            name, typ, tactic = decl.groups()
            line = f"private def {name} : PLift ({typ}) := ⟨by{tactic}"
            if tactic.strip():
                line += "⟩"
            else:
                inside_block = True
        line = re.sub(r"(?<=exact )(row[0-9]+|block[0-9]+)\b", r"\1.down", line)
        if line.startswith("/-!"):
            if seen_doc:
                line = "/-" + line[3:]
            seen_doc = True
        result.append(line)
    return result


def write(output, revision):
    problem = f"{PARENT}.R{revision}"
    namespace = "OMA.R_" + problem.replace(".", "_")
    parent_import = "OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1"
    expr = """(1 : ℝ) < -(∑ d ∈ (Finset.Icc 1 (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)))).filter (fun d => Nat.Coprime d n),
      (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ) / (Nat.totient d : ℝ))"""
    reduction = f"""import {parent_import}

/-!
The elementary short-divisor main term on either side of one million.
The finite child admits a separate kernel-checked fixed-point certificate.

Credit: @turtleizzy
-/
namespace {namespace}

def H1 : Prop :=
  ∀ n : ℕ, 50000 < n → n ≤ 1000000 → Even n →
    {expr}

def H2 : Prop :=
  ∀ n : ℕ, 1000000 < n → Even n →
    {expr}

theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1.H1 := by
  intro hsmall hlarge n hn he
  rcases le_or_gt n 1000000 with h | h
  · exact hsmall n hn h he
  · exact hlarge n h he

end {namespace}
"""
    red_dir, proof_dir = output / "reductions", output / "proofs"
    red_dir.mkdir(parents=True, exist_ok=True)
    proof_dir.mkdir(parents=True, exist_ok=True)
    (red_dir / f"{problem}.lean").write_text(reduction)
    with tempfile.TemporaryDirectory(prefix="goldbach-main-candidate-") as td:
        src = Path(td)
        subprocess.run([sys.executable, str(HERE/"generate_main_lanes.py"), "--directory", str(src)],
                       check=True, stdout=subprocess.DEVNULL)
        source_files = [SIBLING/"FiniteLog.lean", HERE/"MainLanes.lean", HERE/"MainFiniteWeights.lean",
                        HERE/"MainPeriodic.lean", src/"MainLaneTable.lean", HERE/"MainLaneChecks.lean",
                        *sorted(src.glob("MainLaneSegment*.lean")), src/"MainTermMillion.lean"]
        lines = ["import OMAReductions.R_" + problem.replace(".", "_"), "import Mathlib", "",
                 "/-! Single-file local certificate of the finite portion of the catalogue main term. -/", ""]
        local_limits = False
        for path in source_files:
            for line in path.read_text().splitlines():
                if line.startswith(("import ", "#print ")):
                    continue
                if line.startswith("set_option "):
                    local_limits = True
                    continue
                if local_limits and re.match(r"^(?:private\s+)?(?:noncomputable\s+)?(?:def|lemma|theorem)\s+",line):
                    lines += ["set_option maxRecDepth 30000 in", "set_option maxHeartbeats 0 in"]
                lines.append(line)
            lines.append("")
    lines.extend(["", "", f"theorem OMA.solution : {namespace}.H1 := by", "  intro n hn hN he",
                  "  exact OMA.GoldbachMainTerm.main_term_through_million hn hN he", ""])
    (proof_dir / f"{problem}.H1.lean").write_text("\n".join(sequential_certificates(lines)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--revision", type=int, required=True,
                        help="Child reduction number chosen for this local candidate")
    args = parser.parse_args()
    if args.revision < 1:
        parser.error("The reduction number must be positive.")
    write(args.output, args.revision)


if __name__ == "__main__":
    main()
