# Heights and counts on a small plane section

This paper note proves the plane-curve estimates used in
[the sparse criterion](Dec31FRSparse.md). Fix a nonzero integer
\(n\) which is not a rational cube. Use
\(F(Z)=\sum_i Z_i^3,\ J(Z)=(Z_i^2)_i\).
Write \(X\to\infty,\ T=\log X\), and
\(\Lambda=\lfloor\exp(\sqrt T)\rfloor\). A factor
\(\Lambda^{O_n(1)}\) is \(X^{o(1)}\).

Consider integer data \(b\ne0,\ d\) with \(b\) a triple and
\(\max(\|b\|_\infty,|d|)\le\Lambda\), satisfying
\[
        F|_{b\cdot Z=0}\text{ has three distinct geometric
        zeros on the projective line}.                           \tag{1}
\]
The zeros in (1) are taken over the algebraic closure of
\(\mathbb Q\). The projective plane section we use is
\[
           F(A)=nD^3,\qquad b\cdot A=dD .                         \tag{2}
\]
Use primitive integer coordinates \((A,D)\), with \(D>0\).
Write \(R=\max(\|A\|_\infty,D)\).

Two estimates will be useful.

* If \(N\ne0\) is integral with
  \(b\cdot N=J(A)\cdot N=0\), then
  \[
                        R\le\Lambda^{O_n(1)}\|N\|_\infty.          \tag{3}
  \]
* For fixed \(\kappa>0,\ H=X^\kappa\), the total number of
  points (2), even summed over all the indicated planes, with
  \[
                   D\le H,\qquad R\le\exp(T^2)
  \]
  is \(\le H^{2/3+o(1)}\).

## Reduction to a plane cubic

Eliminate a coordinate with \(b_i\ne0\), clearing its denominator.
This gives a ternary homogeneous cubic \(f(x,y,z)\) with
\(z=D\) before any common factor is removed. Its coefficients
are bounded by \(\Lambda^{O_n(1)}\). Passage to primitive
\((x,y,z)\) changes height by at most a factor
\(\Lambda^{O_n(1)}\) in either direction. Indeed the common
divisor of the retained coordinates divides \(b_i\), by (2)
and primitivity. This passage can only decrease \(D\).
The direction \(N\) retains a nonzero pair of coordinates
\((u,v)\), and the tangency condition becomes
\[
                        u f_x+v f_y=0
\]
at the retained point. Condition (1) makes \(f(x,y,0)\)
squarefree and nonzero.

The cubic \(f\) is irreducible over \(\mathbb Q\).
Otherwise there would be a rational line on the surface.
For completeness, restricting the four cubes to such a line
would give a dependence among cubes of rational linear forms in
two variables. After grouping proportional forms, the distinct
cubes are independent by Vandermonde, as there are at most four.
Every nonzero form therefore needs a partner. At least two
directions are needed to parametrize a line, so there are exactly
two pairs, and the pair with \(D\) makes \(n\) a rational cube.
This also excludes lines with a zero form.

We use elementary height facts in fixed degree. A system of a
bounded number of polynomials of bounded degree with integer
coefficients of size \(\Lambda^{O_n(1)}\) has the following
properties.

* If the homogeneous forms have no common projective zero,
  powers of the coordinates belong to their ideal after a
  common nonzero integer multiplier. All degrees can be bounded
  in terms of the fixed degrees and dimensions. The multiplier
  and coefficients of the identities are \(\Lambda^{O_n(1)}\).
  One way to see the degree uniformity is to regard coefficients
  as variables. For a fixed degree the condition that all forms
  of that degree belong to the ideal is open by a maximal
  minor. These opens increase with degree and cover the locus
  with empty projective zero set by the Nullstellensatz, so
  Noetherianity suffices. Solve by minors and clear denominators.
* An isolated rational point of the singular locus of the cubic
  has coordinates of height \(\Lambda^{O_n(1)}\). Indeed intersect
  \(f\) with a nonzero first partial derivative. They have no
  common component by irreducibility and characteristic zero.
  On affine charts take the two ordinary elimination resultants,
  whose coefficients have the indicated size, and use the
  rational root bound. A nonzero partial that is constant
  on the chart leaves no points.

For basepoint-free homogeneous forms of common degree \(k\) on a
projective line these identities show that the image height of a
primitive pair of height \(L\) is at least
\(L^k/\Lambda^{O_n(1)}\). In fact the gcd of all values divides
the common multiplier, and evaluating a coordinate-power identity
at the largest coordinate gives the absolute lower bound before
division.

## The tangent direction

For a smooth cubic the forms \(f,f_x,f_y\) have no common
projective zero. On \(z\ne0\) this follows from Euler's formula,
and at infinity from (1). At a primitive point of \(f=0\) of
height \(R'\), the same coordinate-power identities therefore
give
\[
   \max(|f_x|,|f_y|)\ge(R')^2/\Lambda^{O_n(1)},\qquad
   \gcd(f_x,f_y)\le\Lambda^{O_n(1)} .
\]
The primitive tangent direction is proportional to \((f_y,-f_x)\),
which proves more than (3).

If the cubic splits geometrically, each rational point is singular.
Indeed its components form one orbit by rational irreducibility, so
a rational point lies on every component. The singular-point bound
suffices. Otherwise a singular cubic has a unique singular point,
since a line through two would be a component. The point is rational
and finite by (1). Translate it to the origin, clearing denominators.
The affine equation becomes
\[
                     f_3(x,y)+f_2(x,y)=0
\]
with homogeneous terms of degrees three and two. The cubic \(f_3\)
is squarefree and the two forms are coprime. Irreducibility excludes
\(f_2=0\). The coordinates of any other rational point are given by
\[
       (x,y)=-\frac{f_2(s,t)}{f_3(s,t)}(s,t),\qquad(s:t)\in\mathbb P^1 .
\]
In particular \(R'\le\Lambda^{O_n(1)} L^3\), where \(L\) is the
height of the primitive parameter.

On the chart \(t=1\) put \(g=f_2(s,1),\ h=f_3(s,1)\).
The affine tangent direction is given up to sign by
\[
                   \big(gh+s(g'h-gh'),\quad g'h-gh'\big).        \tag{4}
\]
These entries homogenize to degree four, since the highest terms
in the first entry cancel. On the other chart the formula
interchanges the two coordinates and changes a common sign,
by the chain rule. At a root of \(h\) the second entry is nonzero.
At any other simultaneous zero we must have \(g=g'=0\), giving
only a double root of the quadratic. Its multiplicity in the
common divisor is one because \(h\ne0\) there and the second entry
has a simple zero. Thus after cancelling at most one linear form
we have a basepoint-free pair of degree at least three. Its
coefficients after clearing denominators are still
\(\Lambda^{O_n(1)}\) by the quadratic formula for the double root
and ordinary division. At the nonsingular affine point in question
(4) is nonzero, and differentiating gives the tangent direction.
Its primitive height is at least \(L^3/\Lambda^{O_n(1)}\).
This proves (3) in every case.

## A determinant count with a small last coordinate

Here are details including the dependence on the real height when
\(R'\) is much larger than \(H\). For a fixed plane group primitive
ternary triples by dyadic height \(R'\asymp R_0\). Discard the
bounded number of singular points. Fix \(\epsilon>0\) and take
\(m\ge3\) so large that
\[
             \frac{2m}{3m-1}<\frac23+\epsilon/2 .
\]
In degree \(m\) fix \(k=3m\) ordinary monomials giving a basis
modulo multiples of \(f\). This dimension follows by subtracting
the dimension in degree \(m-3\). Write \(r=k(k-1)/2\).

Take \(\lceil T^2\rceil\) distinct primes between
\(H^{2/3+\epsilon}\) and twice that value, available by the
elementary dyadic prime estimate. Every point considered is smooth
modulo at least one such prime. A nonzero gradient coordinate
has log absolute value \(O_n(T^2)\), while the product of the
primes has log size \(\gg T^3\). The cubic is nonzero modulo
each such prime for large \(X\), by its coefficient bound.
At each prime \(p\) the projective zero set has \(O(p)\) residues
by the elementary polynomial zero bound.

Within a smooth projective residue class the evaluation determinant
of the \(k\) monomials at any \(k\) points is divisible by \(p^r\).
Choose a unit coordinate to make a common affine chart. Dividing
the rows by its \(m\)-th powers costs only units at \(p\).
One affine partial derivative is a unit, by Euler. About the first
point one coordinate is a power series in the difference in the
other coordinate with coefficients in \(\mathbb Z_p\).
This follows by recursive coefficient comparison, dividing by
the unit partial. The series converges for differences in
\(p\mathbb Z_p\) and Hensel uniqueness gives the specified
branch. Truncate modulo \(p^r\). In the determinant expansion
using powers of that difference as columns, a surviving term
uses distinct exponents and hence has valuation at least
\(0+1+\cdots+(k-1)\).

Over the reals the determinant is at most
\[
        \Lambda^{O_{n,m}(1)}R_0^{mk}
                          \min(1,H/R_0)^r .                      \tag{5}
\]
If \(H/R_0\ge\Lambda^{-C_n}\), this is the trivial bound with
an adjusted implied constant. Otherwise use at most a bounded
number of groups, first fixing which of \(x,y\) is largest in
absolute value and normalizing by it. The remaining affine
coordinates \(u,v\) satisfy \(|u|\le1,\ |v|\ll H/R_0\), with
\(v\) coming from the last coordinate. The equation \(g(u,v)=0\)
has squarefree \(g(u,0)\). Near each real root of \(g(u,0)\)
in the enlarged bounded chart there is one smooth branch
\(u=u(v)\) through all sufficiently small \(v\), and all relevant
points are on these branches. The needed intervals can be taken
of radius \(\Lambda^{-C_n}\). To see uniformity, the root
separations and nonzero derivatives are bounded below by
\(\Lambda^{-O_n(1)}\) by the nonzero integral discriminant and
the elementary root bound. Nonreal conjugates have imaginary
parts bounded away from zero by the same estimate. Factoring
\(g(u,0)\) localizes every possible \(u\) using
\(|g(u,0)|\ll\Lambda^{O_n(1)}|v|\). On a small interval about
a real root the partial in \(u\) stays away from zero, and the
endpoint signs persist for \(|v|\le\Lambda^{-C_n}\) after increasing
\(C_n\). Implicit differentiation bounds every fixed number of
derivatives by \(\Lambda^{O_{n,m}(1)}\). Use the branches as
the groups when necessary, also in the preceding residue count.

The real monomial columns after row normalization are smooth
functions of \(v\) with these derivative bounds. Their determinant
is bounded by a constant times the absolute Vandermonde product
of the \(v\)'s. Indeed successive divided differences remove this
product and are bounded by the corresponding derivatives divided
by factorials. Coincident parameters give zero determinant.
Restoring the row factors proves (5).

Now \(mk/r=2m/(3m-1)<1\). Thus
\(R_0^{mk/r}\min(1,H/R_0)\le H^{mk/r}\).
Estimate (5) is strictly less than \(p^r\). Every evaluation
determinant in the smooth residue class and real group vanishes.
Some rational combination of the basis monomials, nonzero
modulo \(f\), vanishes on all points there. Bézout bounds their
number by \(3m\). A shared geometric component would force
\(f\) to divide this rational combination, by conjugation.
Counting the groups, residues, primes, \(O(T^2)\) shells and
\(\Lambda^{O(1)}\) possible planes proves the stated estimate
since \(\epsilon>0\) was arbitrary.
