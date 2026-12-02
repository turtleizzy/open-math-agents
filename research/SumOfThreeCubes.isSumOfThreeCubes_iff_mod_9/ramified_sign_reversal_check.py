"""Exact Jacobian and squarefreeness checks for the opposite-residue family."""
import sympy as sp

u, w, x, y, ell, em = sp.symbols("u w x y L M")
variables = (u, w, x, y, ell, em)
point = sp.Matrix([u, w, x, y])
scale = 2 * u - 3  # chart d=1
i = 3 * (x**2 * ell + y**2 * em - 2 * w**2)
direction = sp.Matrix([i, scale, scale * ell, scale * em])
quadratic = 6*w*scale**2 + i**2 - 3*x*(scale*ell)**2 - 3*y*(scale*em)**2
cubic = scale**3 * (2 - ell**3 - em**3)
step = point - direction * quadratic / cubic
jacobian = step.jacobian(variables)


def evaluate(expression, base, par_l=0, par_m=0):
    return expression.xreplace(dict(zip(variables, [*base, par_l, par_m])))


seed = sp.Matrix([-5, 2, 1, 4])
first = evaluate(step, seed)
left = evaluate(jacobian, seed)
right = evaluate(jacobian, first)
# (s,t) in Lean are (ell/3, em/3). Compose (a,0), then (b,c).
derivative = 3 * sp.Matrix.hstack(right[:, :4] * left[:, 4], right[:, 4], right[:, 5])
minor = derivative[1:, :]
mod101 = minor.applyfunc(lambda v: int(v.p) * pow(int(v.q), -1, 101) % 101)
assert mod101 == sp.Matrix([[38,65,30],[100,85,0],[0,0,85]])
assert mod101.det() % 101 == 2
print('Jacobian at zero modulo 101', mod101.tolist(), 'determinant over Q', minor.det())

# Restrict to one tangent using integral homogeneous output, before division by d.
t = sp.Symbol('t')
first_integral = evaluate(point*cubic - direction*quadratic, seed, 3*t)
_, wz, xx, yy = first_integral
polynomial = sp.Poly(xx**3 + yy**3 - wz**3, t)
content, primitive = polynomial.primitive()
assert content == 6591 and primitive.degree() == 9
assert sp.gcd(primitive, primitive.diff()) == sp.Poly(1, t)
print('One-step targets', content, '*', primitive.as_expr(), 'squarefree over Q')
