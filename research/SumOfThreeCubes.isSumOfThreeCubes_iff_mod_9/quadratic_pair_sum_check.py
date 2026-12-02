"""Check the quadratic-pair-sum obstruction in degrees 8, 11, and 14.

For a rational three-cube section with quadratic pair sum, the common-zero
condition in Vaserstein's Lemma 5 gives the following normalization. At T=0
write the three coordinates as a,-a,0. Scale T by a**3 and the coordinates
by 1/a. The second root of the pair sum is rational and is a cube b**3,
since the remaining coordinate cubed equals T there. With u=T/b**3 the
pair sum is b**3*u*(1-u)/3. Write v for the difference of the first two
coordinates, and b*u*w for the third. Then v(0)=2 and

    (1-u)*v**2 + 4*u**2*w**3 = g = 4 - B*u**2*(1-u)**3/27,   B=b**6.

Write N=deg(v) and d=(2*N-1)/3=deg(w). The derivative identity in
SectionDegreeBound.lean gives a nonzero polynomial K with deg(K)<=d+5-N
and K*v=w*u*g'-(2*w+3*u*w')*g. In the chart with first nonzero coefficient
h of K in degree c, write L=h**3 and j_i=K_i/h for i>c. Every w_i is h
times a polynomial in (B,L,j_i) and every v_i is a polynomial in the same
variables. A polynomial solution forces all w_i with i>d and v_i with i>N
to vanish. This script rules out the simultaneous vanishing of seven such
coefficients using integer polynomial identities and exact resultants.

Run `python quadratic_pair_sum_check.py` with SymPy installed. The three
compressed certificates store integer monomial multiples of the generated
polynomials whose sum is a nonzero integer. The checker uses Python integer
arithmetic for this multiplication. On the three monomial charts, it uses
SymPy's characteristic-zero resultants and polynomial gcd instead.
"""

from collections import defaultdict
from functools import reduce
import gzip
import json
from pathlib import Path

from sympy import gcd, resultant, symbols
from sympy.polys.domains import QQ
from sympy.polys.rings import ring


CERTIFICATES = Path(__file__).with_name("quadratic_pair_sum_certificates")


def coefficients(N, d, k):
    names = ["B"] + [f"h{i}" for i in range(k + 1)]
    ring_Q, B, *H = ring(",".join(names), QQ)
    g = [ring_Q(4), ring_Q.zero, -B / 27, B / 9, -B / 9, B / 27]
    v, v_squared, w, w_squared, w_cubed = [], [], [], [], []

    def at(values, index):
        return values[index] if 0 <= index < len(values) else ring_Q.zero

    for i in range(max(N + 4, d + 5)):
        if i == 0:
            v.append(ring_Q(2))
        else:
            middle = sum(v[j] * v[i-j] for j in range(1, i))
            v.append((at(g, i) - 4 * at(w_cubed, i-2) + at(v_squared, i-1) - middle) / 4)
        v_squared.append(sum(v[j] * v[i-j] for j in range(i+1)))
        # In w*u*g' - (2*w+3*u*w')*g, the multiplier of w_j*g_(i-j)
        # is i-2-4*j. When j=i, it gives -4*(2+3*i)*w_i.
        known = sum((i - 2 - 4*j) * w[j] * at(g, i-j) for j in range(i))
        quotient_product = sum(H[j] * at(v, i-j) for j in range(k+1))
        w.append((known - quotient_product) / (4 * (2 + 3*i)))
        w_squared.append(sum(w[j] * w[i-j] for j in range(i+1)))
        w_cubed.append(sum(w[j] * w_squared[i-j] for j in range(i+1)))
    return [(w[i], 1) for i in range(d+1, d+5)] + [(v[i], 0) for i in range(N+1, N+4)]


def chart_equations(equations, k, c):
    names = ["B", "L"] + [f"j{i}" for i in range(c+1, k+1)]
    ring_Q, *gens = ring(",".join(names), QQ)
    polynomials = []
    for equation, residue in equations:
        out = ring_Q.zero
        for exponents, coefficient in equation.items():
            B_power, *h_powers = exponents
            if any(h_powers[:c]):
                continue
            h_power = sum(h_powers)
            assert h_power % 3 == residue
            powers = [B_power, h_power // 3] + h_powers[c+1:]
            term = ring_Q(coefficient)
            for generator, power in zip(gens, powers):
                term *= generator**power
            out += term
        if out:
            polynomials.append(out.clear_denoms()[1].primitive()[1])
    return polynomials


def verify_identity(path, polynomials):
    with gzip.open(path, "rt") as handle:
        certificate = json.load(handle)
    denominator = int(certificate["denominator"])
    assert denominator != 0
    residual = defaultdict(int)
    for index, exponents, scalar in certificate["multipliers"]:
        assert 0 <= index < len(polynomials)
        assert len(exponents) == polynomials[0].ring.ngens
        assert all(isinstance(e, int) and e >= 0 for e in exponents)
        for monomial, coefficient in polynomials[index].items():
            assert coefficient.denominator == 1
            product = tuple(a + b for a, b in zip(exponents, monomial))
            residual[product] += int(scalar) * int(coefficient)
    zero = (0,) * polynomials[0].ring.ngens
    assert {m: v for m, v in residual.items() if v} == {zero: denominator}


def check(N):
    d = (2*N - 1) // 3
    k = d + 5 - N
    equations = coefficients(N, d, k)
    for c in range(k+1):
        polynomials = chart_equations(equations, k, c)
        if c == k:
            L = symbols("L")
            exprs = [p.as_expr() for p in polynomials]
            resultants = [resultant(exprs[0], p, L) for p in exprs[1:]]
            common = reduce(gcd, resultants)
            assert common.is_number and common != 0
            print(f"N={N}, c={c}: resultant gcd is a nonzero rational", flush=True)
        else:
            verify_identity(CERTIFICATES / f"degree{N}_first{c}.json.gz", polynomials)
            print(f"N={N}, c={c}: verified integer polynomial identity", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without Python -O so all checks are enabled")
    for N in (8, 11, 14):
        check(N)
