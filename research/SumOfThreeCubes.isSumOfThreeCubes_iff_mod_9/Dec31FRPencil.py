"""Exact determinant check for the degree-two relations in Dec31FRPencil.md."""

from sympy import Matrix, Poly, symbols
from sympy.polys.matrices import DomainMatrix


def main():
    x, y, t = symbols("x y t")
    z = -x*t-y
    f = z**3 + x*t**3 + y
    q = z**2 + x*t**2 + y
    gradient = [Poly((f-3*q*w)**2, t) for w in (z, t, 1)]
    matrix = Matrix([
        [poly.nth(j-k) if j >= k else 0
         for poly in gradient for k in range(3)]
        for j in range(9)
    ])
    actual = DomainMatrix.from_Matrix(matrix).det().as_expr()
    s = 1+x+y
    expected = (-39366*x**7*y**7*(1+x)**4*(x+y)**4*(1+y)**4*s**9
                * (s**3 - 4*s*(x+y+x*y) - 4*x*y))
    if Poly(actual - expected, x, y) != Poly(0, x, y):
        raise ArithmeticError("Incorrect determinant formula")
    print("Verified the polynomial identity over the integers.")


if __name__ == "__main__":
    main()
