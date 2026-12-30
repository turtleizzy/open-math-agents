from fractions import Fraction as F
from math import isqrt
def chart(y,t):
 x=y**3
 h=9*y*(x-1)*(x*x-20*x-8)
 a=4*x**4*t-4*x**4-93*x**3*t+164*x**3-69*x**2*t-1710*x**2+158*x*t+28*x+64
 b=2*x**4*t-2*x**4-6*x**3*t+82*x**3+6*x**2*t-855*x**2-2*x*t+14*x+32
 c=4*x**4*t-4*x**4-12*x**3*t+83*x**3+12*x**2*t+396*x**2-4*x*t+190*x+64
 d=27*x*t*(x-1)*(x+2)
 e=9*x*(2*x*x*t+2*x*x-4*x*t-49*x+2*t-34)
 f=27*x*(x*x-14*x-14)
 W0=a*a+3*d*d+2*t*(b*c+3*e*f)
 W1=2*(a*b+3*d*e)+t*(c*c+3*f*f)
 W2=b*b+3*e*e+2*(a*c+3*d*f)
 P=a**3-9*a*d**2+t*(b**3-9*b*e**2)+t*t*(c**3-9*c*f**2)-3*t*(a*b*c-3*(d*e*c+d*b*f+a*e*f))
 L=W0-t*W2;M=W2-W0;T=4*h**3*t*(1-t)
 return 9*T+P,9*T-P,-6*h*t*M,6*h*L
def v(x,p):
 if x==0:return 999
 a=x.numerator; b=x.denominator; m=0
 while a%p==0:a//=p;m+=1
 while b%p==0:b//=p;m-=1
 return m

# All arithmetic here is exact and needs only the standard library.
def degree_five_coefficients(g):
    # Newton interpolation at 0, ..., 5 in the ordinary power basis.
    diff = [F(g(i)) for i in range(6)]
    coeff = [F(0)] * 6
    basis = [F(1)]
    for j in range(6):
        for i, b in enumerate(basis):
            coeff[i] += diff[0] * b
        diff = [t - s for s, t in zip(diff, diff[1:])]
        new = [F(0)] * (len(basis) + 1)
        for i, b in enumerate(basis):
            new[i] -= j * b / (j + 1)
            new[i+1] += b / (j + 1)
        basis = new
    return coeff


# For n0 + step*w and an integer scale s, test (sX, sY, sZ, Q)
# at level t = (n0 + step*w)/s^3.
def test_row(p, y, n0, step, s, exponent):
    def values(w):
        x1, x2, x3, q = chart(F(y), F(n0 + step*w, s**3))
        return s*x1, s*x2, s*x3, q
    C = [degree_five_coefficients(lambda w: values(w)[i]) for i in range(4)]
    assert all(v(z, p) >= exponent for row in C for z in row)
    assert v(C[3][0], p) == exponent
    assert all(v(z, p) > exponent for z in C[3][1:])
    assert C[0][5] != 0 and C[3][3] != 0 and C[3][4:] == [0, 0]
    assert C[0][5] == -C[1][5] and not C[2][5]
    # No common polynomial factor since X+Y is proportional to t*(1-t).
    assert chart(F(y), 0)[3] and chart(F(y), 1)[3]
    for i in range(16):
        x1, x2, x3, q = values(i)
        assert x1**3 + x2**3 + x3**3 == (n0 + step*i)*q**3
    print('verified', p, y, n0, step, s, exponent)


def check():
    rows = [
        (-2, 0, 27, 1, 24), (-2, -9, 27, 1, 24), (-2, -1, 27, 1, 22),
        (3, 43, 81, 3, 6), (-1, 12, 81, 1, 9), (2, 30, 81, 1, 9),
        (F(1, 2), -6, 81, 1, 9),
    ]
    for row in rows:
        test_row(3, *row)
    for n in range(81):
        if n % 9 not in (4, 5):
            assert any((a**3*n - n0) % m == 0
                       for a in range(-13, 14) if a % 3
                       for _, n0, m, _, _ in rows)
    test_row(2, 2, 0, 2, 1, 15)
    test_row(2, 2, 3, 4, 1, 16)
    for p in (5, 7, 11, 13, 17, 19):
        for n in range(p):
            assert any(chart(y, n*r**3)[3] % p
                       for y in range(2, p) for r in range(1, p))
    t = F(-13, 2)
    x1, x2, x3, q = chart(F(-6, 5), t)
    assert x1**3 + x2**3 + x3**3 == t*q**3 and q
    x, y, z = x1/q, x2/q, x3/q
    assert x < y < z < 0
    assert 64 * min(y-x, z-y, -z)**3 > -t
    # Cross-check the exact ball formula at all pairs of residue representatives.
    # Section 9 of Dec29AGIQuinticEdge.md treats arbitrary three-adic precision.
    for y in range(27):
        for k in range(27):
            if not k % 3:
                continue
            t = 3*k
            x1, x2, x3, q = chart(y, t)
            ok = q != 0 and min(v(x1, 3), v(x2, 3), v(x3, 3)) >= v(q, 3)
            assert ok == (y % 3 == 2 and (y**3 - 5*(t+4)) % 81 == 0)
    print('verified residue coverage, finite-prime checks, real chamber and ball samples')


if __name__ == '__main__':
    check()
