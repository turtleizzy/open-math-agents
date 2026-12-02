"""Symbolic checks for the local tensors and the elliptic-curve relation."""
from itertools import combinations
import sympy as sp

s, b, ds, db = sp.symbols("s b ds db")


def order(f):
    """Order along s=0 over the field Q(b,ds,db)."""
    numerator, denominator = sp.fraction(sp.cancel(f))
    if numerator == 0:
        return sp.oo
    def first(p):
        return min(i for (i,), v in sp.Poly(p, s).terms() if v != 0)
    return first(numerator) - first(denominator)


def exceptional():
    u, v = s, s*b
    du, dv = ds, b*ds+s*db
    r = u**3+v**3
    gu, gv = u*du**2/(1-u**3), v*dv**2/(1-v**3)
    gk = (u**2*du+v**2*dv)**2/((1-r)*r)
    assert order(gu+gv-gk) >= 2
    assert order(gu-gv+gk) >= 1
    assert order(-gu+gv+gk) >= 1

    # At infinity X_i=u, W=v, X_j=1 and X_k^3=R.
    R = v**3-u**3-1
    dR = 3*v**2*dv-3*u**2*du
    hi = u*(v*du-u*dv)**2/(v**3-u**3)
    hj = dv**2/(v**3-1)
    hk = R*(v*dR/(3*R)-dv)**2/(v**3-R)
    assert order(hi) >= 2 and order(hj) == order(hk) == 0
    assert order(hi+hj-hk) >= 1 and order(hi-hj+hk) >= 1
    assert order(-hi+hj+hk) >= 0


def coordinate_swap():
    U, V, a, b = sp.symbols("U V a b")
    Z = 1-U-V
    # a,b,c are logarithmic differentials; c follows by differentiating the cubic.
    c = -(U*a+V*b)/Z
    g = [p*h**2/(1-p) for p, h in zip((U,V,Z), (a,b,c))]
    weighted = sum((1-2*p)*h for p,h in zip((U,V,Z), g))
    swapped = Z*((-U/Z)*(a-c)**2/(1+U/Z)+(-V/Z)*(b-c)**2/(1+V/Z)
                 -(1/Z)*c**2/(1-1/Z))
    assert sp.cancel(weighted+swapped) == 0
    assert sp.Matrix([[-1,1,1],[1,-1,1],[1,1,-1]]).det() == 4


def singular_supports():
    # Enumerate triples of distinct allowable vanishing subsets. Linear
    # algebra checks that each would force a zero coefficient, a forbidden
    # binary equality involving index 3, or a twice-cube equality.
    idx = range(4)
    supports = [J for k in range(2,5) for J in combinations(idx,k)
                if not (k==2 and 3 in J) and not (k==3 and 3 not in J)]
    def vector(J):
        return [int(i in J) for i in idx]
    forbidden = [vector([i]) for i in idx]
    for i in range(3):
        for k in (1,-1,2,-2):
            row = vector([3])
            row[i] = k
            forbidden.append(row)
    for triple in combinations(supports,3):
        M = sp.Matrix([vector(J) for J in triple])
        assert any(M.col_join(sp.Matrix([row])).rank() == M.rank() for row in forbidden)
    for triple in combinations([J for k in (2,3) for J in combinations(range(3), k)],3):
        M = sp.Matrix([[int(i in J) for i in range(3)] for J in triple])
        assert any(M.col_join(sp.eye(3)[i,:]).rank() == M.rank() for i in range(3))


def audit():
    exceptional()
    coordinate_swap()
    singular_supports()
    print("Verified all generic exceptional orders, the fourth tensor identity, and the node bounds.")


if __name__ == '__main__':
    audit()
