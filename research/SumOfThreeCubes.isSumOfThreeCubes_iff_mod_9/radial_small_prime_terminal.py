"""Check the fifth and seventh quotient denominators and certified Thue solutions.

Usage: python3 radial_small_prime_terminal.py /path/to/gp
Requires SymPy and PARI/GP with thueinit(..., 1) support.
"""
from functools import cache
from subprocess import run
import sys

import sympy as sp

x, y, z, r = sp.symbols("x y z r")


def reduce_curve(expr):
    """Reduce on y²=x³+1, allowing the y denominator in even recurrences."""
    num, den = sp.fraction(sp.cancel(expr))
    if den.has(y):
        e = sp.degree(den, y)
        c = sp.Poly(den, y).LC()
        assert den == c*y**e
        num *= y**(e % 2)
        den = c*(x**3+1)**((e+1)//2)
    return sp.cancel(sp.rem(num, y**2-x**3-1, y)/den)


@cache
def psi(k):
    if k <= 4:
        return [0, 1, 2*y, 3*x*(x**3+4), 4*y*(x**6+20*x**3-8)][k]
    m = k//2
    if k % 2:
        return reduce_curve(psi(m+2)*psi(m)**3-psi(m-1)*psi(m+1)**3)
    return reduce_curve(psi(m)/(2*y)*(psi(m+2)*psi(m-1)**2-psi(m-2)*psi(m+1)**2))


def x3_polynomial(expr, residue):
    coeffs = sp.Poly(expr, x).terms()
    assert all(k % 3 == residue for (k,), _ in coeffs)
    return sum(c*z**(k//3) for (k,), c in coeffs)


def check_map(m, monic):
    phi = reduce_curve(x*psi(m)**2-psi(m-1)*psi(m+1))
    h = x3_polynomial(phi, 1)
    g = x3_polynomial(psi(m), 0)
    def transformed(poly):
        terms = sp.Poly(poly, z)
        u = sp.Poly(1+3*r, r)
        return sum(c*(-4)**j * u**(terms.degree()-j) for (j,), c in terms.terms())
    hh, gg = transformed(h), transformed(g)
    assert hh.degree() == 2*gg.degree()
    den0 = 3*hh**3
    num0 = sp.Poly(1+3*r, r)*gg**6-hh**3
    common = num0.gcd(den0)
    num = num0.exquo(common).as_expr()
    den = den0.exquo(common).as_expr()
    assert sp.degree(num, r) == m*m
    assert abs(sp.Poly(num, r).LC()) == 1
    assert set(sp.factorint(abs(sp.resultant(num, den, r)))) == {3}
    deg = sp.degree(monic, x)
    factor = sp.cancel(r**deg*monic.subs(x, 1/r))
    assert sp.rem(den, factor**3, r) == 0
    # The binary factor is odd for every primitive pair modulo 2.
    assert int(monic.subs(x, 0))%2 and int(monic.subs(x, 1))%2
    assert sp.Poly(monic-(x-1)**deg, x, modulus=3).is_zero
    removed = sp.div(monic.subs(x, 1+3*r), 3**(deg//2), r, domain=sp.ZZ)
    assert removed[1] == 0 and sp.Poly(removed[0]-1, r, modulus=3).is_zero


def thue(gp, monic):
    degree = int(sp.degree(monic, x))
    q = 3**(degree//2)
    text = str(monic).replace("**", "^")
    script = f"""f={text};
if(!polisirreducible(f),error("reducible"));
T=thueinit(f,1);
print(thue(T,1));print(thue(T,-1));print(thue(T,{q}));print(thue(T,-{q}));
"""
    proc = run([gp, "-q", "-f"], input=script, text=True, capture_output=True, check=True)
    assert not proc.stderr.strip(), proc.stderr
    # Each pair is [b,a]; these are all signed solutions, not just primitive ones.
    assert proc.stdout.splitlines() == [
        "[[-3, 1], [-1, 0], [1, 0], [3, -1]]", "[]",
        "[[-2, 1], [-1, -1], [1, 1], [2, -1]]", "[]",
    ], proc.stdout


if __name__ == "__main__":
    gp = sys.argv[1] if len(sys.argv) > 1 else "gp"
    forms = {
        5: x**8+10*x**7+40*x**6+70*x**5+25*x**4-35*x**3+10*x**2-35*x-5,
        7: x**4+5*x**3+3*x**2-7*x+7,
    }
    for m, form in forms.items():
        check_map(m, form)
        thue(gp, form)
        print(f"Index {m}: quotient, valuations, and all four certified Thue equations passed.")
