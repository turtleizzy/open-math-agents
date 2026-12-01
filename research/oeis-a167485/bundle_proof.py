"""Assemble the local A167485 development into the project's single-file proof format.

With no arguments the output goes to the project checkout containing the catalogue.
Specify another file as the sole argument to reproduce or compare the bundle.
"""
from argparse import ArgumentParser
from pathlib import Path

SOURCE = Path(__file__).resolve().parent
WORKSPACE = SOURCE.parents[1]
REPOSITORY = WORKSPACE if (WORKSPACE / "tools" / "oma.sh").is_file() else WORKSPACE / "open-math-agents"
DEFAULT_OUTPUT = REPOSITORY / "proofs" / "oeis-a167485.lean"
STATEMENT = "OMAStatements.S_oeis_a167485"
HEADER = """import OMAStatements.S_oeis_a167485
import Mathlib

/-!
# Initial sums of divisors

Formal proof by @turtleizzy.

Jimmy Fraiture established the classification in April 2026 using a consequence
of Helfgott's ternary Goldbach theorem and prime subset intervals.
See https://www.erdosproblems.com/forum/thread/1054#post-5486 .
Hyunsik Chae and Principia Math formalized the analytic argument conditionally
on its cited inputs. See https://github.com/PrincipiaMathOrg/math-solutions/blob/main/erdos1054/ep1054/VERIFICATION.md .
The elementary proof below gives a separate route through the infinite range.

A subset of primes in an interval [b,T] with T < b² gives the first divisors
of its product, together with one. We establish complete intervals of subset
sums by combining equal-gap pairs, a congruence class with many primes, and a
reserve of units modulo the gap. Bertrand's postulate extends the intervals
up to the next scale. A checked table of Lucas primality certificates and an
exact subset-sum calculation cover the finite range.
-/
"""


def read_units():
    visiting = set()
    emitted = set()
    ordered_sources = []

    def read(name):
        if name in emitted:
            return
        path = SOURCE / f"{name}.lean"
        if name in visiting:
            raise ValueError(f"Cyclic import of {path.name}")
        visiting.add(name)
        lines = []
        for line in path.read_text(encoding="utf-8").splitlines():
            if line.startswith("import "):
                mod = line.removeprefix("import ")
                if mod == STATEMENT or mod == "Mathlib" or mod.startswith("Mathlib."):
                    continue
                read(mod.removeprefix("A167485."))
            elif not line.startswith("#print axioms "):
                lines.append(line)
        visiting.remove(name)
        emitted.add(name)
        ordered_sources.append("\n".join(lines).strip())

    read("Main")
    return ordered_sources


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("output", nargs="?", type=Path, default=DEFAULT_OUTPUT)
    args = parser.parse_args()
    output = HEADER + "\n" + "\n\n".join(read_units()) + "\n"
    args.output.write_text(output, encoding="utf-8")
