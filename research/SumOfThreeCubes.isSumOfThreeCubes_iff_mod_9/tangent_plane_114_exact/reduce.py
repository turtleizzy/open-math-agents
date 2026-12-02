"""Rigorous fixed-point enclosure for the Tzanakis--de Weger lattice reduction.
The external PARI LLL is merely a candidate change of basis. Determinants
and each Gram--Schmidt lower bound are checked by exact integer arithmetic.
"""

import ast, itertools, subprocess, os, math
from sieve import run, data, cubic
from functools import lru_cache
from fractions import Fraction as Fr
from decimal import Decimal as D, localcontext
from sympy import Matrix, Poly, symbols

P = 760
S = 10**P


def ceil(n, d):
    return -((-n) // d)


class Iv:
    def __init__(self, a, b):
        assert a <= b
        self.a, self.b = a, b

    def __add__(v, w):
        return Iv(v.a + w.a, v.b + w.b)

    def __neg__(v):
        return Iv(-v.b, -v.a)

    def __sub__(v, w):
        return v + -w

    def __mul__(v, w):
        z = [a * b for a in (v.a, v.b) for b in (w.a, w.b)]
        return Iv(min(z) // S, ceil(max(z), S))

    def __truediv__(v, w):
        assert w.a * w.b > 0
        return v * Iv(S * S // w.b, ceil(S * S, w.a))

    def logabs(v):
        if v.b < 0:
            return (-v).logabs()
        assert v.a > 0
        with localcontext() as c:
            c.prec = P + 100

            def log(n):
                a = D((0, tuple(map(int, str(n))), -P)).ln()
                assert abs(a) < 10**10
                return int(a.scaleb(P))

            return Iv(log(v.a) - 3, log(v.b) + 3)

    def upper(v):
        return ceil(max(abs(v.a), abs(v.b)), S)


def I(n):
    q = Fr(n)
    return Iv(q.numerator * S // q.denominator, ceil(q.numerator * S, q.denominator))


def poly(p, v):
    z = I(0)
    for a in p:
        z = z * v + I(a)
    return z


def roots():
    coef = [1, -1, -75295786778452, 247180784041381863898]

    def sign(t):
        return (((t - S) * t + coef[2] * S * S) * t + coef[3] * S**3) > 0

    res = []
    for (a, b), _ in Poly.from_list(coef, symbols("x")).intervals():
        i, j = int(a) * S, int(b) * S
        assert sign(i) != sign(j)
        side = sign(i)
        while j - i > 1:
            t = (i + j) // 2
            if sign(t) == side:
                i = t
            else:
                j = t
        res.append(Iv(i, j))
    assert len(res) == 3 and all(res[i].b < res[i + 1].a for i in range(2))
    return res


R = roots()


@lru_cache(None)
def factor(p, i):
    return poly(p, R[i]).logabs()


def logarithms(values):
    return [
        sum((factor(tuple(v), i) * I(e) for v, e in values), I(0)) for i in range(3)
    ]


def near(z, Q):
    a = z.a * Q // S
    assert max(abs(z.b * Q - a * S), abs(z.a * Q - a * S)) < 2 * S
    return a


def reduced(M):
    # Columns are the input basis. A unimodular PARI change of basis is independently checked.
    mat = "[" + ";".join(",".join(map(str, M.row(i))) for i in range(3)) + "]"
    code = "m=" + mat + ";red=qflll(m);for(i=1,3,print(Vec(red[,i])));quit;\n"
    proc = subprocess.run(
        [os.environ.get("GP", "gp"), "-f", "-q"],
        input=code,
        text=True,
        check=True,
        capture_output=True,
    )
    if proc.stderr.strip():
        raise RuntimeError(proc.stderr)
    T = Matrix([ast.literal_eval(l) for l in proc.stdout.splitlines() if l != "[]"]).T
    assert abs(T.det()) == 1
    return M * T


def prove(A, B, C, Q, bnd):
    # Lower bound for any vector with integer coefficients, including coefficient e>0 on C.
    z, w = B / A, C / A
    al, be = near(z, Q), near(w, Q)
    M = Matrix([[1, 0, 0], [0, 1, 0], [al, be, Q]])
    L = reduced(M)
    G = L.T * L
    det = 1
    for j in range(1, 4):
        prev, det = det, int(G[:j, :j].det())
        assert det > (10 * bnd) ** 2 * prev
    # Thus Q*abs((mA+nB+eC)/A)>bnd whenever abs(m),abs(n),abs(e)<=bnd:
    # otherwise last lattice coordinate <=5*bnd, both other coordinates <=bnd.


def main():
    forms = run()
    U = [logarithms(row) for row in data["units"]]
    det = U[0][0] * U[1][1] - U[0][1] * U[1][0]
    assert (det.a > 10**13 * S or det.b < -(10**13) * S) and det.upper() < 10**14
    assert max(u.upper() for row in U for u in row) < 10**8
    for ks, dt in data["targets"].items():
        assert list(forms[ks]) == dt["form"]
        assert math.gcd(*forms[ks]) == 1 and max(map(abs, forms[ks])) < 10**21
        # Theorem 3 (3.3), n=3, H=10^21, B=95; log H<49 and log B<5.
        assert 3**108 * 10**84 * 49**5 * 5 < 10**160
        # e<10^16, the inverse log matrix has entries <10^-5, and the
        # compact generator's balanced logs have absolute value <10^9.
        assert 2 * 10**11 * (10**9 + 100 + 2 * 10**160) < 10**180
        assert 2 * 10**11 * (10**9 + 100 + 2 * 520) < 10**25
        # Q*|Lambda/A| <= Q*10^35/|t|^3 when |t|>=10^50.
        assert 10**600 * 10**35 < 10**180 * (10**220) ** 3
        assert 10**100 * 10**35 < 10**25 * (10**50) ** 3
        th = [poly(dt["theta"], r) for r in R]
        bs = logarithms(dt["generator"])
        # Replace the generator by a unit multiple to bound its archimedean coordinates.
        e0 = (bs[0] * U[1][1] - bs[1] * U[1][0]) / det
        e1 = (U[0][0] * bs[1] - U[0][1] * bs[0]) / det
        n, m = (e0.a + S // 2) // S, (e1.a + S // 2) // S
        bs = [b - I(n) * r - I(m) * s for b, r, s in zip(bs, U[0], U[1])]
        print(
            ks,
            "root size",
            max(z.upper() for z in th),
            "unit log maximum",
            max(z.upper() for p in U for z in p),
            "generator log maximum",
            max(z.upper() for z in bs),
            flush=True,
        )
        assert max(z.upper() for z in th) < 100
        assert max(z.upper() for z in bs) < 10**9
        for i, j in itertools.combinations(range(3), 2):
            d = th[i] - th[j]
            assert d.a * 100000 > S or d.b * 100000 < -S
        for i in range(3):
            j, k = (i + 1) % 3, (i + 2) % 3
            A, B = (row[j] - row[k] for row in U)
            assert A.a > S or A.b < -S
            C = (bs[j] - bs[k]) - ((th[i] - th[j]) / (th[i] - th[k])).logabs()
            prove(A, B, C, 10**600, 10**180)
            prove(A, B, C, 10**100, 10**25)
            print(
                "root case",
                i,
                "two exact Gram determinant certificates passed",
                flush=True,
            )
            # If the closest root is theta_i, every fraction solving F(s,t)=95
            # satisfies |s/t-theta_i| <= 4*95/(|a|*gap^2*|t|^3) < 1/(2*t^2).
            a = abs(forms[ks][0])
            assert 8 * 95 * 10**10 < a
            lo, hi = Fr(th[i].a, S), Fr(th[i].b, S)
            p0, p1, q0, q1 = 0, 1, 1, 0
            steps = 0
            while q1 <= 10**55:
                n, d = lo.numerator // lo.denominator, hi.numerator // hi.denominator
                assert n == d
                p0, p1 = p1, n * p1 + p0
                q0, q1 = q1, n * q1 + q0
                assert abs(cubic(forms[ks], p1, q1)) != 95
                lo, hi = 1 / (hi - n), 1 / (lo - n)
                steps += 1
            print("continued fractions", i, "terms", steps, flush=True)


if __name__ == "__main__":
    main()
