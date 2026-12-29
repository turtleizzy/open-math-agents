# A uniform obstruction for the total after a cyclic base change

Let \(d\) be any nonzero rational number and \(m>0\) prime to three.
There are no \(U_i\in\mathbb Q(t)\) satisfying
\[
              U_1+U_2+U_3=1,\qquad U_1^3+U_2^3+U_3^3=d t^m.     \tag{1}
\]
In particular there is no rational formula for three cubes of
an indeterminate target \(n\) with coordinate total any Laurent
monomial \(b n^j\), \(j\in\mathbb Z,\ b\in\mathbb Q^\times\).
Indeed divide the three summands by this proposed total and use
\(t=n\) or \(1/n\), with \(m=|1-3j|\). The assertion includes
the reciprocal case \(j=-1\). This would otherwise have given
integer totals at each fixed target \(n_0\), by specializing the
formula at \(n=n_0/v^3\) and multiplying the coordinates by a
sufficiently divisible integer \(v\).

This is a paper argument. Its key step is wild inertia at three
on the *two-division curve* of the total plane. We do not claim
the same argument excludes (1) for \(3\mid m\), the case relevant
to a monomial total at a fixed level.

## Descent

Set \(F=\mathbb Q(t),\ r=d t^m,\ K=(1-r)/3\).
Use the [total-plane Weierstrass model](ramified_total_sum.md).
The three points at infinity give a boundary subgroup of order
three. After completing the square the curve is
\[
                  v^2=X^3+X^2+KX+K^2/4.
\]
The cubic on the right has a root \(\theta=-(1-a)^2\) where
\[
                   f(a)=1-6a(a-1)^2=d t^m .                      \tag{2}
\]
Indeed \(K=2a(1-a)^2\), and this recovers \(a\) from the root.
The smooth projective curve \(C\) of (2) is geometrically integral,
as seen by Eisenstein for the \(m\)-th root at any simple zero of
\(f\). The projection to \(t\) has degree three, with a single
geometric place at infinity because \(\gcd(m,3)=1\).
Thus \(F(\theta)=\mathbb Q(C)\). The [ordinary odd-degree
two-descent map](https://doi.org/10.1006/jnth.1995.1044) sends
a finite point to \(X-\theta\) modulo squares and has kernel the
doubles.

As in the [quadratic total-base argument](quadratic_total_base_change.md),
each valuation of \(X-\theta\) is even. In detail its norm \(v^2\)
is a square. At infinity there is one place above the rational
base point, of residue degree one. At any finite pole of \(X\)
the pole order is even by the monic equation and \(\theta\) is
integral. At finite places of integrality off \(r=1,1/9\), the
roots \(\theta\) are distinct after reduction. Thus if any place
over the base place contributes positive valuation, there is only
one and it has residue degree one. This includes \(t=0\), since
the three geometric roots at \(r=0\) are distinct. At \(r=1,1/9\)
the value of \(t\) is nonzero and \(r\) is an étale parameter
change. For \(r=1\) the \(a\)-roots are \(0,1,1\), and for
\(r=1/9\) they are \(1/3,1/3,4/3\). In each case the simple and
double root give two places of residue degree one with distinct
\(\theta\)-reductions, so the same norm argument applies.

We prove below that \(J(C)(\mathbb Q)[2]=0\). Therefore the
half-divisor is principal and its defining function can be taken
over \(\mathbb Q\) by Hilbert 90. The remaining constant is a
square by the norm, since the degree is odd. Hence the rational
group equals its doubles. By Mordell–Weil over the finitely
generated field it is finite. All torsion injects into the good
fiber at \(t=0\), since the formal group in residue characteristic
zero has no torsion. The good fiber there has only the three
boundary points over \(\mathbb Q\), by Fermat's theorem for
exponent three. This proves the assertion.

## The vanishing of rational two-torsion

Work over \(\mathbb Q_3\) with \(v(3)=1\), and let \(a_0,a_1,a_2\)
be the roots of \(f\). They all have valuation \(-1/3\), directly
from \(6a(a-1)^2=1\), so wild inertia acts by a transitive
three-cycle on them. Indeed a root generates a totally ramified
extension of degree three. The pairwise differences have equal
valuation, which must be \(-1/6\) since the discriminant of \(f\)
is \(-108\) and the leading coefficient is \(-6\).

Write \(\Delta=a_1-a_0\) and take \(\lambda\) with
\(\lambda^m=-6\Delta^3/d\). In coordinates
\[
              X=(a-a_0)/\Delta,\qquad Y=t/\lambda
\]
the equation is \(Y^m=X(X-1)(X-b)\) with
\(b=(a_2-a_0)/\Delta\) and \(b,b-1\) units.
This gives good reduction over a finite extension. The affine
model is smooth by the simple roots and \(3\nmid m\). At infinity
the normalization is smooth as well, since locally after taking
an \(m\)-th root of a unit in the parameter \(1/X\) the equation
is a monomial cover of coprime exponents \(3,m\). More explicitly
the completed normalization is given by \(1/X=z^m\) and the
unit-adjusted \(1/Y=z^3\).

Choose a wild inertia element \(\sigma\) acting by
\(a_0\mapsto a_1\mapsto a_2\mapsto a_0\). For any nonzero algebraic
number \(z\) over the local field, \(\sigma z/z\) reduces to one.
Indeed the map on wild inertia given by this residue is a continuous
homomorphism from a pro-three group to the multiplicative group of
the residue field. Apply this both to \(\Delta\) and to \(\lambda\).
Then \(b\) reduces to \(2\), and the inertia action on the reduced
curve \(Y^m=X^3-X\) is a translation \(X\mapsto X+1\), fixing \(Y\)
(up to taking the inverse action). The quotient has rational
function field \(\overline{\mathbb F}_3(Y)\), since this subfield
has degree three and the automorphism has order three. On its
Jacobian the sum \(1+\sigma+\sigma^2\) therefore vanishes, by
norm followed by pullback along the quotient. A fixed two-torsion
class is killed by both two and three, hence is zero.
Prime-to-three torsion injects under good reduction, compatibly
with this inertia action. This proves the claim.
