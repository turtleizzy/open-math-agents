"""Verify the small finite-field certificates in cusp_split_directions.md."""
import sympy as sp


T = sp.symbols("T")
V = (-54*T, T**3+153, 2*T**3-180)
D = T**3-63


def discriminant(source):
    first = sum(x*x*v for x, v in zip(source, V))
    second = sum(x*v*v for x, v in zip(source, V))
    return second**2-12*D**3*first


def simple_reduction(polynomial, prime, degree):
    f = sp.Poly(polynomial, T, modulus=prime)
    assert f.degree() == degree
    assert f.gcd(f.diff()).is_one


def target(coords):
    return sum(x**3 for x in coords)


for source, prime in [
    ((1,-1,3),5), ((-39,-46,1),5), ((165,-200,83),7), ((39,-41,-22),5)
]:
    simple_reduction(discriminant(source), prime, 12)

g = 810*T*T-1
h = 14-800*T
simple_reduction(target((55*g+h,-40*g+27*T*h,47*g)), 7, 6)

g = 1-189*T*T
h = 18-182*T
simple_reduction(target((-13*g+h,5*g+9*T*h,-10*g)), 11, 6)

f = sp.Poly(discriminant((0,6,1)), T, modulus=13)
residues = [int(f.eval(i)) % 13 for i in range(13)] + [int(f.LC()) % 13]
assert residues == [7,11,7,11,11,7,7,5,5,11,11,5,11,8]
assert not set(residues).intersection(i*i % 13 for i in range(13))
print("Verified four squarefree cusp discriminants, two squarefree targets and the mod-13 table.")
