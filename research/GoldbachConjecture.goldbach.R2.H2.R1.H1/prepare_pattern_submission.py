#!/usr/bin/env python3
"""Generate the single-file proof of AB6162's pending hundred-million H3."""
import argparse
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
WEIGHTED = HERE.with_name("GoldbachConjecture.goldbach.R2.H2.R1.H2")
PROBLEM = "GoldbachConjecture.goldbach.R2.H2.R1.H1.R1.H3"
PARENT = "OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1"
TARGET = "OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1.H3"
PARENT_COMMIT = "a412c8894f281bafe7bba2f54cf3bfe0c5e3bbaf"
PARENT_SHA256 = "81eaae019071fa934658bc20ecd0a35b48eb9aa0830789472a3416831c6f2718"

def build(out):
    with tempfile.TemporaryDirectory(prefix="goldbach-pattern-proof-") as temp:
        gen=Path(temp)
        subprocess.run([sys.executable,HERE/"generate_main_patterns.py","--directory",gen],check=True)
        inputs=[WEIGHTED/"FiniteLog.lean", HERE/"Cutoff.lean", HERE/"MainLanes.lean",
                HERE/"MainFiniteWeights.lean", HERE/"MainPeriodic.lean", HERE/"MainPattern.lean",
                HERE/"MainPatternRange.lean", gen/"MainPatternRows.lean",
                *sorted(gen.glob("MainPatternRows??.lean")), gen/"MainPatternTable.lean",
                HERE/"MainPatternPredicates.lean", HERE/"MainPatternChecks.lean",
                *sorted(gen.glob("MainPatternGuards*.lean")), *sorted(gen.glob("MainPatternBand*.lean")),
                gen/"MainTermHundredMillion.lean"]
        lines=[f"import {PARENT}", "import Mathlib", "",
               "/-! The finite main-term step proposed in pull request 140557.",
               "Proof credit: @turtleizzy. The 30-bit coefficient data and each interval bound",
               "are verified in the kernel. Finite proof certificates are elaborated in sequence",
               "to bound working memory during one-file verification. -/",""]
        for file in inputs:
            limits = False
            for line in file.read_text().splitlines():
                if line.startswith(("import ","#print ")):
                    continue
                if line.startswith("set_option "):
                    limits = True
                    continue
                if limits and re.match(r"^(?:private )?(?:noncomputable )?(?:theorem|lemma|def|instance)\b",line):
                    lines += ["set_option maxRecDepth 30000 in","set_option maxHeartbeats 0 in"]
                if line.startswith("/-!"):
                    line = "/-"+line[3:]
                cert = re.fullmatch(r"(?:private )?theorem (row[0-9]+|patternGuard[0-9]+_[0-9]+) : (.+) := by decide \+kernel",line)
                if cert:
                    name, prop = cert.groups()
                    line=f"private def {name} : PLift ({prop}) := ⟨by decide +kernel⟩"
                else:
                    line=re.sub(r"\b(row[0-9]+|patternGuard[0-9]+_[0-9]+)\b",r"\1.down",line)
                lines.append(line)
            lines.append("")
    lines += ["","",f"theorem OMA.solution : {TARGET} := by","  intro n hn hN he",
              "  exact OMA.GoldbachMainTerm.main_term_through_hundred_million hn hN he",""]
    path=out/"proofs"/(PROBLEM+".lean")
    path.parent.mkdir(parents=True,exist_ok=True)
    path.write_text("\n".join(lines))
    return path

if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("output",type=Path)
    args=ap.parse_args()
    print(build(args.output))
