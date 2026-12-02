"""Rebuild the characteristic-zero coefficient ideal and check its rational-root obstruction."""
import json
import re
import subprocess
import sys
from pathlib import Path

from sympy import QQ
from sympy.polys.rings import ring

directory = Path(__file__).resolve().parent
R, p, q, ell, m, h, b = ring("p,q,l,m,h,b", QQ)


def add(*polynomials):
    return [
        sum((row[i] for row in polynomials if i < len(row)), R.zero)
        for i in range(max(map(len, polynomials)))
    ]


def multiply(first, second):
    result = [R.zero] * (len(first) + len(second) - 1)
    for i, a in enumerate(first):
        for j, b in enumerate(second):
            result[i + j] += a * b
    return result


def scale(factor, polynomial):
    return [factor * coefficient for coefficient in polynomial]


def coefficient_equations(z_degree):
    f = [q, p, R.zero, R.one]
    z = [R.zero] * z_degree + [-3 * R.one]
    f_squared = multiply(f, f)
    f_cubed = multiply(f, f_squared)

    def expansion():
        if z_degree == 5:
            g = add(scale(6, f_squared), scale(ell, z), scale(m, f), [h])
        else:
            g = add(scale(6, f_cubed), scale(ell, z), scale(m, f_squared), scale(h, f), [b])
        return add(f_cubed, scale(3, multiply(f, multiply(g, g))),
                   scale(4, multiply(z, multiply(z, z))))

    leading_square_degree = 2*z_degree
    for i in range(z_degree - 1, -1, -1):
        z[i] = -expansion()[i + leading_square_degree] / 108
        assert not expansion()[i + leading_square_degree]
    values = expansion()
    assert not any(values[leading_square_degree:])
    return values[1:leading_square_degree]


def singular_polynomial(poly):
    integer_multiple = poly.clear_denoms()[1]
    return str(integer_multiple).replace("**", "^").replace(" ", "")


def verify(z_degree, variables, dimension, coefficients, power, prime, rational_power):
    """Verify a polynomial in q**power when q**rational_power is rational."""
    equations = ",".join(map(singular_polynomial, coefficient_equations(z_degree)))
    elimination = [
        f"ring r=0,({variables}),dp;",
        "option(redSB);",
        f"ideal I={equations};",
        "ideal G=std(I);",
        'print("DIMENSION="+string(vdim(G)));',
        f"ring s=0,({variables}),lp;",
        "ideal L=fglm(r,G);",
        "poly certified=0;",
    ]
    for value in reversed(coefficients):
        elimination.append(f"certified=q^{power}*certified+({value});")
    elimination += [
        'print("EQUAL="+string(L[1]==certified));',
        'print("REMAINDER="+string(reduce(certified,L)));',
        "setring r;",
        "poly remainder=0;",
    ]
    for value in reversed(coefficients):
        elimination.extend(["remainder=reduce(q*remainder,G);"] * (power - 1))
        elimination.append(f"remainder=reduce(q*remainder+({value}),G);")
    elimination += ['print("ORIGINAL_ORDER="+string(remainder));', "quit;"]
    binary = sys.argv[1] if len(sys.argv) > 1 else "Singular"
    process = subprocess.run([binary, "-q"], input="\n".join(elimination) + "\n",
                             text=True, capture_output=True, check=True)
    transcript = process.stdout + process.stderr
    for expected in (f"DIMENSION={dimension}", "EQUAL=1", "REMAINDER=0", "ORIGINAL_ORDER=0"):
        assert re.search(r"^" + expected + r"$", transcript, re.M), transcript
    assert power % rational_power == 0
    assert coefficients[-1] % prime
    residues = [sum(c * pow(q0, (power//rational_power)*i, prime) for i, c in enumerate(coefficients)) % prime
                for q0 in range(prime)]
    assert all(residues)
    print(f"Coordinate profile ({3*(z_degree-1)//2},{z_degree},3), quotient dimension {dimension}.")
    print(f"Leading coefficient and residues modulo {prime}:",
          coefficients[-1] % prime, residues)


if __name__ == "__main__":
    sextic = json.loads((directory / "sextic_eliminant.json").read_text())
    verify(5, "p,l,m,h,q", 136, sextic, 2, 7, 1)
    nonic = [-27, 156931, 2957808, 25355244, 147731794, 733449816, 2302202412, 2711943423]
    verify(7, "p,l,m,h,b,q", 28, nonic, 4, 2, 4)
