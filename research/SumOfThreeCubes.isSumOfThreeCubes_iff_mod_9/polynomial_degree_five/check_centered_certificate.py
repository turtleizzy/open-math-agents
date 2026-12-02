"""Verify the stored rational ideal memberships by exact integer arithmetic.

Run with Python 3 and SymPy. No Gröbner-basis solver is used.
"""

import gzip
import json
from pathlib import Path

from centered_system import centered_system


HERE = Path(__file__).resolve().parent
RADIX = 64
VARIABLES = 4


def packed(degrees):
    assert len(degrees) == VARIABLES and all(0 <= e < RADIX for e in degrees)
    return sum(e*RADIX**i for i,e in enumerate(degrees))


class Polynomial:
    """Integer monomial coefficients with one explicit positive denominator."""

    def __init__(self, denominator, terms):
        self.denominator = denominator
        self.terms = dict(terms)
        assert isinstance(denominator,int) and denominator > 0
        assert len(self.terms) == len(terms)
        assert all(isinstance(k,int) and 0 <= k < RADIX**VARIABLES and isinstance(v,int) and v for k,v in terms)
        self.maximum = [max((k//RADIX**i % RADIX for k in self.terms),default=0) for i in range(VARIABLES)]

    @staticmethod
    def from_sympy(poly):
        return Polynomial(1,[(packed(m),int(c)) for m,c in poly.terms() if c])


ONE = Polynomial(1,[(0,1)])
ZERO = Polynomial(1,[])
Z = Polynomial(1,[(packed((0,0,0,1)),1)])


def verify_identity(clear, products):
    """Test that a signed sum of polynomial products vanishes over Z."""
    assert isinstance(clear,int) and clear > 0
    result = {}
    for sign,left,right in products:
        scale, residue = divmod(clear, left.denominator*right.denominator)
        assert residue == 0, "certificate denominator was not explicitly cleared"
        assert all(a+b < RADIX for a,b in zip(left.maximum,right.maximum)), "monomial exponents overflow"
        for a,c in left.terms.items():
            factor = sign*scale*c
            for b,d in right.terms.items():
                k = a+b
                result[k] = result.get(k,0)+factor*d
    assert all(v == 0 for v in result.values()), "integer polynomial identity failed"


def verify(chart):
    marker = "nonzero" if chart else "zero"
    with gzip.open(HERE / f"centered_{marker}.json.gz","rt") as handle:
        data = json.load(handle)
    variables, equations, shape = centered_system(bool(chart))
    assert data["chart"] == chart
    assert data["variables"] == [str(v) for v in variables]
    inputs = {i:Polynomial.from_sympy(p) for i,p in enumerate(equations,1)}
    shape = Polynomial.from_sympy(shape) if chart else None
    basis = {}
    for i,row in data["basis"].items():
        b = Polynomial(*row["poly"])
        products = [(1,ONE,b)]
        products.extend((-1,Polynomial(*q),inputs[int(j)]) for j,q in row["rhs"].items())
        verify_identity(row["clear"],products)
        basis[int(i)] = b

    coefficients = data["eliminant"]
    assert len(coefficients) == (17 if chart else 19)
    assert all(isinstance(x,int) for x in coefficients)
    assert coefficients[0] % 7
    for z in range(7):
        value = 0
        for c in coefficients:
            value = (value*z+c) % 7
        assert value != 0, "unexpected projective root in F7"
    assert len(data["steps"]) == len(coefficients)+2*chart
    old = ZERO
    for i,step in enumerate(data["steps"]):
        rem = Polynomial(*step["rem"])
        multiplier = Z if i < len(coefficients) else shape
        coefficient = coefficients[i] if i < len(coefficients) else 0
        products = [(1,multiplier,old),(coefficient,ONE,ONE),(-1,ONE,rem)]
        products.extend((-1,Polynomial(*q),basis[int(j)]) for j,q in step["rhs"].items())
        verify_identity(step["clear"],products)
        old = rem
    assert not old.terms
    print(f"Centered {marker} chart: {len(basis)} membership identities, {len(data['steps'])} reduction identities, and the obstruction on P¹(F7) verified.")


if __name__ == "__main__":
    verify(0)
    verify(1)
