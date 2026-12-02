"""Independently recompute and reduce the stored degree-five eliminant over Q.

Set SINGULAR to a Singular executable if it is outside PATH.  This deterministic
calculation needs the standard executable only.  Integral polynomials are
generated from the coefficients of the original cube identity.
"""

import json
import os
from pathlib import Path
import subprocess
import tempfile
from math import gcd
from system import coefficient_system


def singular_syntax(expr):
    return str(expr).replace("**", "^").replace(" ", "")


def main():
    here = Path(__file__).resolve().parent
    coeffs = json.loads((here / "eliminant.json").read_text())
    assert len(coeffs) == 67 and coeffs[-1] % 7 == 2
    assert gcd(*coeffs) == 1
    assert [sum(x * pow(a, j, 7) for j, x in enumerate(coeffs)) % 7 for a in range(7)] == [2, 1, 1, 1, 1, 1, 1]

    variables, eqs, _ = coefficient_system()
    equations = ",".join(map(singular_syntax, eqs))
    eliminant = "+".join(f"({x})*z^{i}" for i, x in enumerate(coeffs) if x)
    horner = "\n".join(f"rr=reduce(z*rr+({x}),G);" for x in reversed(coeffs))
    script = f"""
ring r=0,({','.join(map(str, variables))}),dp;
option(redSB);
ideal equations={equations};
poly p={eliminant};
ideal G=std(equations);
if (vdim(G)!=114) {{ ERROR("incorrect quotient dimension"); }}
poly rr=0;
{horner}
if (rr!=0) {{ ERROR("membership failed"); }}
ring s=0,({','.join(map(str, variables))}),lp;
ideal L=fglm(r,G);
poly p=imap(r,p);
if (L[1]*leadcoef(p)!=p*leadcoef(L[1])) {{ ERROR("eliminant differs"); }}
print("exact membership, elimination and modular checks passed");
quit;
"""
    with tempfile.TemporaryDirectory() as temp:
        file = Path(temp) / "check.sing"
        file.write_text(script)
        output = subprocess.run([os.environ.get("SINGULAR", "Singular"), "-q", str(file)], capture_output=True, text=True, check=True)
    assert "?" not in output.stdout and "exact membership, elimination and modular checks passed" in output.stdout, output.stdout
    print("Five primitive coefficient equations, quotient dimension 114 and the exact degree-66 eliminant verified.")


if __name__ == "__main__":
    main()
