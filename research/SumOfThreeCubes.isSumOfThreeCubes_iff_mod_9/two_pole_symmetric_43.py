"""Certify all symmetric special fibers at slope 10 in characteristic 43."""

import sympy as sp

p = 43
t = 10
n = 114 % p
X = sp.Symbol("r")


def poly(value):
    return sp.Poly(value, X, modulus=p)


def branch(S, H, G):
    return ((1 + 4*t**3)*S**2 + 12*t*t*S*H + 12*t*H**2 + 4*G).set_modulus(p)


def shape(f):
    return [(g.degree(), exponent) for g, exponent in f.sqf_list()[1]]


def positive_genus(f):
    # A nontrivial quadratic cover of the line of genus zero has <=2 odd roots,
    # including the potential root at infinity.
    k = sum(degree for degree, exponent in shape(f) if exponent % 2)
    return k + k % 2 > 2


def check_symmetric():
    candidates = []
    h = poly(X)
    f = poly(X**3 - n)
    for b in range(p):
        for d in range(p):
            if b == d == 0:
                continue
            den = poly(b*X + d)
            assert positive_genus(branch(f, h*den, den**3))

    for a in range(1, p):
        A = 4*a % p
        for b in range(p):
            B = b*b % p
            for d in range(p):
                C, D = 2*b*d % p, (d*d - 4*a*n) % p
                disc = B*B*C*C - 4*A*C**3 - 4*B**3*D - 27*A*A*D*D + 18*A*B*C*D
                if disc % p:
                    continue
                h0 = next(i for i in range(p) if (A*i**3 + B*i**2 + C*i + D) % p == 0
                          and (3*A*i**2 + 2*B*i + C) % p == 0)
                h1 = (-B*pow(A,-1,p) - 2*h0) % p
                H = poly(h1 + pow(A,-1,p)*X**2)
                S = pow(2*a,-1,p)*(h*(H-h0) - b*H - d)
                G = a*S + b*H + d
                w = branch(S, H, G)
                if positive_genus(w):
                    continue
                assert shape(w) == [(2,1), (2,2)]
                s0 = -(b*h0+d)*pow(2*a,-1,p) % p
                w2 = -( (1+4*t**3)*s0**2 + 12*t*t*s0*h0 + 12*t*h0**2
                      + 4*(a*s0+b*h0+d) )*pow(3,-1,p) % p
                assert h0 != h1 and s0*w2 % p != 0
                candidates.append((a,b,d,h0,h1,s0,w2))
    assert candidates == [(3,40,2,24,5,26,6), (18,25,29,15,30,27,1),
                          (19,38,34,37,36,30,28), (22,21,12,4,8,33,36),
                          (28,13,20,7,1,8,19), (39,35,32,42,6,5,39)]


def check_boundary():
    x = -12*t % p
    D = (x**3-432) % p
    assert D == 39 and pow(D,(p-1)//2,p) == p-1
    # The quadratic twist turns (x,sqrt(D)) into this F_p-rational point.
    P = (D*x % p,D**2 % p)
    twist = -432*D**3 % p
    assert (P[1]**2-P[0]**3-twist) % p == 0
    assert pow(n,(p-1)//3,p) != 1
    cur = P
    for j in range(2,14):
        u,v = cur
        z,w = P
        if u == z and (v+w) % p == 0:
            assert j == 13
            break
        m = (3*u*u*pow(2*v,-1,p) if u == z else (w-v)*pow(z-u,-1,p)) % p
        q = (m*m-u-z) % p
        cur = (q,(m*(u-q)-v) % p)
    else:
        raise AssertionError("wrong order")


if __name__ == "__main__":
    check_boundary()
    check_symmetric()
    print("Verified the pole order and all six four-nodal symmetric reductions.")
