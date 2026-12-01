"""Write the individual Lucas certificates used by the four finite prime bands.

The source data provides a witness and a complete factorization of p - 1 for
each large prime. All numerical claims in the generated file are checked by
Lean's kernel. The generator only arranges the input into proof terms.
"""
import argparse
import json
from pathlib import Path

DIRECTORY = Path(__file__).resolve().parent
SMALL = 65536


def generate(data):
    certificates = {int(p): row for p, row in data["pratt"].items()}
    targets = set()
    for _, extra, pairs in data["stages"]:
        targets.add(extra)
        for low, high in pairs:
            targets.update((low, high))

    needed = set()

    def include(p):
        if p in needed:
            return
        needed.add(p)
        if p > SMALL:
            for q, _ in certificates[p][1]:
                include(q)

    for p in targets:
        include(p)

    lines = ["import PrattCheck", "", "namespace A167485", "",
             "/-- Primality certificates for the separate inputs of the Lucas tests. -/"]
    for p in sorted(needed):
        if p <= SMALL:
            lines.append(f"private theorem prime_{p} : Nat.Prime {p} := by norm_num1")
            continue
        witness, factors = certificates[p]
        literal = "[" + ",".join(f"({q},{e})" for q, e in factors) + "]"
        hypotheses = [f"prime_{q}" for q, _ in factors]
        proof = "⟨" + ",".join(hypotheses) + "⟩" if len(hypotheses) > 1 else hypotheses[0]
        lines.extend([f"private theorem prime_{p} : Nat.Prime {p} :=",
                      f"  row_sound (p:={p}) (a:={witness}) (fs:={literal}) {proof} (by decide +kernel)"])

    ordered = sorted(targets)
    blocks = []
    for i in range(0, len(ordered), 30):
        name = f"primeBlock_{i // 30}"
        blocks.append(name)
        entries = ", ".join(f"⟨{p}, prime_{p}⟩" for p in ordered[i:i + 30])
        lines.extend(["", f"private def {name} : List {{p : ℕ // p.Prime}} :=", f"  [{entries}]"])
    lines.extend(["", "private def primeEntries := " + " ++ ".join(blocks),
                  "", "def certifiedPrimes := primeEntries.map Subtype.val", "",
                  "theorem certified_prime {p : ℕ} (hp : p ∈ certifiedPrimes) : p.Prime := by",
                  "  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp", "  exact q.property", "",
                  "end A167485"])
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", nargs="?", type=Path, default=DIRECTORY / "FinitePrimes.lean")
    args = parser.parse_args()
    data = json.loads((DIRECTORY / "finite-seeds.json").read_text(encoding="utf-8"))
    args.output.write_text(generate(data), encoding="utf-8")
