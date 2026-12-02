"""Generate independent Lean arithmetic checks for the centered nonzero chart.

Usage: python3 generate_lean_certificate.py OUTPUT_DIRECTORY
sources.txt gives the compilation order. Every integer identity is checked
inside the Lean kernel. The input is the exact rational membership certificate.
"""
import argparse
import gzip
import json
from pathlib import Path

from centered_system import centered_system


DIRECTORY = Path(__file__).resolve().parent
NAMESPACE = "ThreeCubesResearch.DegreeFiveCertificate"
EQUATIONS = "DegreeFiveCenteredEquations"
CORE = "DegreeFiveCertificateData"
SEMANTICS = "DegreeFiveCertificateInputs"
SLICES = {"basis32": 7, "step17": 17, "step18": 7}


def integer_terms(polynomial):
    terms = [(sum(int(x) * 64**j for j, x in enumerate(key)), int(c))
             for key, c in polynomial.terms()]
    return 1, sorted(terms)


def data():
    raw = json.loads(gzip.decompress((DIRECTORY / "centered_nonzero.json.gz").read_bytes()))
    _, equations, shape = centered_system(True)
    polynomials = {"one": (1, [(0, 1)]), "shape": integer_terms(shape)}
    for i, eq in enumerate(equations, 1):
        polynomials[f"input{i}"] = integer_terms(eq)
    for name, row in raw["basis"].items():
        polynomials["basis" + name] = row["poly"]
    for i in (16, 17, 18):
        polynomials[f"step{i}"] = raw["steps"][i]["rem"]
    rows = {}

    def add(key, row, initial, rhs_prefix):
        terms = list(initial)
        for j, q in row["rhs"].items():
            name = key + "factor" + j
            polynomials[name] = q
            terms.append((-1, name, rhs_prefix + j))
        products = []
        for sign, left, right in terms:
            left_d, left_terms = polynomials[left]
            right_d, right_terms = polynomials[right]
            if not left_terms or not right_terms:
                continue
            scale, remainder = divmod(row["clear"], left_d * right_d)
            assert remainder == 0 and scale > 0
            if len(left_terms) > len(right_terms):
                left, right = right, left
            products.append((sign * scale, left, right))
        rows[key] = products

    for j, row in raw["basis"].items():
        add("basis" + j, row, [(1, "one", "basis" + j)], "input")
    for i in (17, 18):
        add(f"step{i}", raw["steps"][i],
            [(1, "shape", f"step{i-1}"), (-1, "one", f"step{i}")], "basis")
    return polynomials, rows


def lean_list(items):
    return "[" + ",\n  ".join(items) + "]"


def sparse(terms):
    return lean_list([f"({k}, {c})" for k, c in sorted(terms)])


def def_poly(name, polys):
    return f"def {name} : Sparse := " + sparse(polys[name][1])


def name_for(row):
    return "DegreeFiveCertificate" + row.capitalize()


def generate(out):
    polys, rows = data()
    sources = []

    def write(module, imports, parts):
        sources.append(module)
        pre = [*(f"import {s}" for s in imports),
               f"namespace {NAMESPACE}", "open DegreeFiveSparseCertificate",
               "set_option maxRecDepth 20000", "set_option maxHeartbeats 8000000"]
        body = "\n\n".join([*pre, *parts, f"end {NAMESPACE}"])
        path = out / (module + ".lean")
        if not path.exists() or path.read_text() != body + "\n":
            path.write_text(body + "\n")

    common = [k for k in polys if "factor" not in k and k != "step18"]
    write(CORE, ["DegreeFiveSparseCertificate"], [def_poly(k, polys) for k in common])
    parts = []
    for name in ["one", "shape", "step16", *(f"input{i}" for i in range(1, 5))]:
        ev = f"eval a v w z {name}"
        target = {"one": "1", "shape": EQUATIONS + ".shape a v w z",
                  "step16": "DegreeFiveCenteredHorner.horner DegreeFiveCenteredHorner.nonzeroCoeffs z"}
        rhs = target.get(name, EQUATIONS + ".nonzero" + name[-1] + " a v w z")
        extra = ("" if name == "one" else "," + (rhs.split()[0] if name != "step16" else
                 "DegreeFiveCenteredHorner.horner,DegreeFiveCenteredHorner.nonzeroCoeffs,List.foldl"))
        output_name = "eval_" + name
        finish = "" if name == "one" else "\n  ring"
        parts.append(f"theorem {output_name} (a v w z : ℚ) : {ev} = {rhs} := by\n"
                     f"  norm_num [{name},eval,monomial{extra}]{finish}")
    write(SEMANTICS, [CORE, "DegreeFiveCenteredHorner", "DegreeFiveCenteredEquations"], parts)

    for key, row in rows.items():
        module = name_for(key)
        factors = sorted({n for _, left, right in row for n in (left, right) if "factor" in n})
        common_parts = [def_poly(name, polys) for name in factors]
        products = key + "Products"
        items = [f"({s},{p},{q})" for s, p, q in row]
        common_parts.append(f"def {products} : List Product := " + lean_list(items))
        m = SLICES.get(key, 0)
        imports = [SEMANTICS]
        if m:
            tables = {}
            for _, _, q in row:
                if q not in tables:
                    t = key + "Table" + q.capitalize()
                    tables[q] = t
                    bins = [[] for _ in range(m)]
                    for k, c in polys[q][1]:
                        bins[k % m].append((k, c))
                    common_parts.append(f"def {t} : Array Sparse := #" +
                                        lean_list([sparse(b) for b in bins]))
            cache = key + "Cached"
            items = [f"⟨{s},{p},{q},{tables[q]}⟩" for s, p, q in row]
            common_parts.append(f"def {cache} : List Cached := " + lean_list(items))
            common_parts.append(f"theorem {key}_valid : {cache}.all (valid {m}) := by decide +kernel")
            common_parts.append(f"theorem {key}_safe : ({cache}.map original).all (fun t => "
                                "(t.2.1.all fun x => admissible x.1) && (t.2.2.all fun x => admissible x.1)) "
                                ":= by decide +kernel")
            write(module + "Data", [CORE, "DegreeFiveBucketCertificate"],
                  ["open DegreeFiveBucketCertificate", *common_parts])
            slices = []
            for j in range(m):
                sub = module + "Slice" + str(j)
                slices.append(sub)
                write(sub, [module + "Data"], ["open DegreeFiveBucketCertificate",
                      f"theorem {key}_slice{j} : (cachedSum {m} {j} {cache}).isEmpty := by decide +kernel"])
            proof = (f"theorem {key}_all : ∀ j : Fin {m}, (cachedSum {m} j.val {cache}).isEmpty := by\n"
                     f"  intro j\n  fin_cases j\n" +
                     "\n".join(f"  · exact {key}_slice{j}" for j in range(m)))
            cert = (f"theorem {key}_identity (a v w z : ℚ) : value a v w z {products} = 0 :=\n"
                    f"  zero_of_cached (m:={m}) (by decide) a v w z {cache} {key}_safe {key}_valid {key}_all")
            write(module, slices, ["open DegreeFiveBucketCertificate", proof, cert])
        else:
            common_parts.extend([f"theorem {key}_checked : checked {products} := by decide +kernel",
                      f"theorem {key}_identity (a v w z : ℚ) : value a v w z {products} = 0 :=\n"
                      f"  zero_of_checked a v w z {products} {key}_checked"])
            write(module, [CORE], common_parts)

        assumptions = " (a v w z : ℚ) (h : DegreeFiveCenteredEquations.NonzeroChart a v w z)"
        start = f"  have id := {key}_identity a v w z\n"
        simp_rules = [products, "value", "eval_one", "mul_zero", "zero_mul", "zero_add", "add_zero", "mul_one"]
        if key.startswith("basis"):
            simp_rules.extend([f"eval_input{i}" for i in range(1, 5)])
            simp_rules += ["h.2.1", "h.2.2.1", "h.2.2.2.1", "h.2.2.2.2"]
            scalar = row[0][0]
            statement = f"eval a v w z {key} = 0"
            body = start + f"  have eq : (({scalar}:ℤ):ℚ)*eval a v w z {key}=0 := by\n"
            body += "    simpa only [" + ",".join(simp_rules) + "] using id\n"
            body += "  exact (mul_eq_zero.mp eq).resolve_left (by norm_num)"
        else:
            imports = [name_for(f"basis{i}") + "Conclusion" for i in range(1, 33)] + [SEMANTICS]
            simp_rules.extend([f"basis{i}_vanishes a v w z h" for i in range(1, 33)])
            simp_rules.append("eval_shape")
            if key == "step17":
                imports.append(name_for("step18") + "Conclusion")
                simp_rules += ["step18_vanishes a v w z h"]
            previous = "step16" if key == "step17" else "step17"
            scalar = row[0][0]
            statement = f"eval a v w z {previous}=0"
            body = start + f"  have eq : ((({scalar}:ℤ):ℚ)*{EQUATIONS}.shape a v w z)*eval a v w z {previous}=0 := by\n"
            body += "    simpa only [" + ",".join(simp_rules) + "] using id\n"
            body += "  exact (mul_eq_zero.mp eq).resolve_left (mul_ne_zero (by norm_num) h.1)"
        write(module + "Conclusion", [module, *imports],
              [f"theorem {key}_vanishes{assumptions} : {statement} := by\n{body}"])

    final_name = "DegreeFivePolynomialObstruction"
    sources.append(final_name)
    final_target = out / (final_name + ".lean")
    final_source = (DIRECTORY / (final_name + ".lean")).read_bytes()
    if not final_target.exists() or final_target.read_bytes() != final_source:
        final_target.write_bytes(final_source)
    # The second Horner row kills the remainder used in the first.
    name17 = name_for("step17") + "Conclusion"
    sources.remove(name17)
    sources.insert(-1, name17)
    (out / "sources.txt").write_text("\n".join(sources) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    target = parser.parse_args().output
    target.mkdir(parents=True, exist_ok=True)
    generate(target)
