"""Exact replay of the dual-plane and tangent formulas in Dec26GCDual.md."""
import sympy as S


def cube_sum(v):
    return sum(q**3 for q in v)


def covector(u):
    total = cube_sum(u)
    return u.applyfunc(lambda a: a * (3*a**3 - 2*total))


def multiplier(u):
    return cube_sum(u)**3 - 54*S.prod(u)**3


def matrix(u):
    return S.diag(*[cube_sum(u) - 6*v**3 for v in u]) + 3*u*u.applyfunc(lambda v: v**2).T


def discriminant(u):
    return 2*sum(v**6 for v in u) - cube_sum(u)**2


def check():
    r, s, t, x, y, z = S.symbols("r s t x y z")
    u = S.Matrix([r, s, t])
    v = S.Matrix([x, y, z])
    B = matrix(u)
    image = covector(u)
    M = multiplier(u)
    assert S.expand(B.det()+2*M) == 0
    assert all(S.expand(a) == 0 for a in B*u+2*image)
    assert all(S.expand(a) == 0 for a in image.jacobian(u)+2*B)
    assert S.expand(discriminant(image)-discriminant(u)*M**2) == 0
    p = image.cross(v)
    assert S.expand(cube_sum(B.T*p)-M*cube_sum(p)) == 0
    tangent = S.Matrix([x*(y**3-z**3), y*(z**3-x**3), z*(x**3-y**3)])
    f = S.cancel(cube_sum(v).subs(z, -(r*x+s*y)/t))
    g = S.cancel(image.dot(tangent).subs(z, -(r*x+s*y)/t))
    assert S.rem(g, f, y) == 0
    assert S.rem(cube_sum(tangent), cube_sum(v), z) == 0
    assert S.expand(sum(a*b**2 for a, b in zip(tangent, v))) == 0
    print("All matrix identities, the discriminant and the tangent formula verified.")


if __name__ == "__main__":
    check()
