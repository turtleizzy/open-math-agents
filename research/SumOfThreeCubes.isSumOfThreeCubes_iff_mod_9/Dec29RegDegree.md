# A degree bound for changing a cube class

Write \(F=x^3+y^3+z^3,\ U_a=\{F=a\}\) and let \(a,b\) be nonzero
rational numbers. Suppose
\[
    R(b)=\prod_{\substack{p\ne3\\3\nmid v_p(b)}}p>1 .
\]
This excludes just the cube classes of \(1,3,9\). Suppose
\(f:U_a\to U_b\) is dominant and regular over the rationals.
Take its coordinates of degree at most two in \(z\) using the source
equation. Write \(D\) for their maximum total degree, \(m\ne0\) for
the multiplier of the induced map on the elliptic boundary.

* If \(a\) is in the rational cube class of \(b^2\), then
  \[
                   R(b)\mid Dm,\qquad D^3\ge R(b)^2 .               \tag{1}
  \]
  By the [conic restriction](Dec29MapThreePencil.md) the only other
  possible class of \(a\) is the class of \(b\).
* More generally, if \(R(b)\nmid Dm\), then \(D=1+3q\) and
  \(3\nmid m\). There is a triple \(G\) of integral homogeneous forms
  of degree \(D\), a permutation matrix \(L\), and a rational \(c\)
  with \(b=a^D c^3\), such that
  \[
    f=cG|_{U_a},\qquad F(G)=F^D,\qquad G\equiv F^q L(x,y,z)^t\bmod3 .
                                                                    \tag{2}
  \]
  Here the last comparison is coefficientwise, with triples viewed
  as columns.

In particular at each fixed degree only finitely many target cube
classes can be reached by a regular map from the opposite class.
There is no bound here on the degree of a hypothetical map at a
given level. The result leaves the existence of individual integral
points open.

## Comparison at a smooth prime

By the [conic restriction](Dec29MapThreePencil.md), \(3\nmid D\) and
\(b=a^D c^3\) for rational \(c\). The degree of the boundary map is
\(m^2\) since it is multiplication by \(m\) followed by translation.
The top forms on the plane cubic have total linear series degree
\(3D\). Removing the common zero divisor gives degree \(3m^2\), so
\(m^2\le D\).

Choose \(p\mid R(b)\) with \(p\nmid Dm\), if one exists. Work in a
finite extension of \(\mathbb Q_p\) with \(\alpha^3=a\) and a primitive
third root \(\zeta\) of unity. Put
\[
        \Phi(X)=\frac{f(\alpha X)}{c\alpha^D},\qquad
        \Psi(X)=\zeta^{-D}\Phi(\zeta X).
\]
Both are maps of \(U_1\). By [integral reduction](Dec29AGITransfer.md),
the coefficients are integral. The reduced map \(\phi=\bar\Phi\)
has degree \(D\) and nonconstant boundary map. The two maps have
identical degree \(D\) terms and the same reduction. Indeed the
valuation of a normalized nonzero coefficient in degree \(j\) is
\[
                  n+(jv_p(a)-v_p(b))/3,\qquad n\in\mathbb Z.
\]
If \(j\not\equiv D\bmod3\), this is strictly positive.

On the smooth projective surface \(F=w^3\) write \(E=\{w=0\}\).
The nowhere vanishing logarithmic two-form \(\omega\) has simple
pole on \(E\). One affine formula is \(dx\wedge dy/(3z^2)\).
As in the [logarithmic form argument](regular_map_denominators.md),
\(\Phi^*\omega=Dm\omega\), by taking residues at the boundary. We
can reduce the equality at the generic point of the special fiber,
since there is a chart with nonzero target partial derivative there.
Thus \(\phi^*\omega=\overline{Dm}\omega\) and \(d\phi\) has rank two
at the generic point.

Suppose \(\Psi\ne\Phi\). Divide their difference by a coefficient
of minimum valuation and reduce. The result \(W\) is nonzero in the
coordinate ring by monic division. Its entries have degree at most
\(D-1\). Linearizing the cubic equation yields
\(\sum_i \phi_i^2 W_i=0\). Thus \(W\) is a vector along \(\phi\)
tangent to the target. The one-form
\[
                   \eta=\omega(W,d\phi)
\]
is regular on the affine special fiber.

At the generic point of \(E\) choose local coordinates \(w,r\)
with \(w=0\) the boundary, and similarly \(s,t\) on the target.
Use projective charts with nonzero leading coordinates there.
In particular \(s=w^D/h\) with \(h\) a unit and the tangential
coordinate \(t\) can be taken to be a ratio of projective coordinates.
The projective variation \((w^D W,0)\) is divisible by \(w\),
since \(W\) has degree less than \(D\). Thus \(W(s)/s\) and \(W(t)\)
are both divisible by \(w\). Contracting the target form, a unit
times \(ds/s\wedge dt\), now gives
\[
                 \eta=O(1)\,dw+O(w)\,dr.
\]
Write \(\eta=\iota_Z\omega\) on the source. This defines a regular
vector field on the affine open. Since the source form is a unit
times \(dw/w\wedge dr\), we have \(Z(w)=O(w^2), Z(r)=O(w)\).
A function of pole order at most one along \(E\) therefore has
regular derivative there. In particular \(Z(x), Z(y), Z(z)\)
extend to global regular functions by normality and hence are
constant. Tangency forces these three constants to vanish, as seen
by evaluation at the three coordinate unit vectors. Thus \(\eta=0\).
Full rank of \(d\phi\) and nondegeneracy give \(W=0\), a contradiction.

## Homogenization

We have \(\Phi=\Psi\). Consequently all degrees \(j\) occurring in
\(\Phi\) satisfy \(j\equiv D\bmod3\), and their coefficients are
rational. If \(\Phi=\sum H_j\) denotes the decomposition into
homogeneous parts, set
\[
                   G=\sum_j H_j F^{(D-j)/3}.
\]
This gives \(f=cG\) on \(U_a\). On \(U_1\) we have \(F(G)=1\).
By homogeneity over an algebraic closure, \(F(G)=F^D\) identically.
The maps \(U_T\to U_{T^D}\) so obtained for nonzero rational \(T\)
all have degree \(D\), boundary multiplier \(m\), and are dominant,
by scalar conjugation over the algebraic closure. Taking \(T=3\)
in [the test at three](Dec29MapThreeTame.md) rules out \(D\equiv2\bmod3\).
Then taking \(T=9\) gives \(3\nmid m\). This proves the asserted
degree and forces \(a\) to be in the class of \(b\). Hence for the
opposite class every \(p\mid R(b)\) divides \(Dm\), giving (1) by
\(m^2\le D\).

## At all primes

The rational map \(\Phi:U_1\to U_1\) has integral coefficients at
every prime other than three by [integral reduction](Dec29AGITransfer.md).
At three, use the ordinary coordinates \(P=x+y,\ Q=x-y,\ S=x+y+z\)
and reduce to degree at most two in \(S\). The linear change and
its inverse are integral at three, and monic reduction preserves
degrees modulo three. By equation (3) of
[the test at three](Dec29MapThreeTame.md), a nonzero coefficient of
\(P^{i-k}Q^r S^k\) of valuation \(n\) in any ordinary output
combination \(P',Q',S'\) satisfies
\[
            12n-6i-3r+4k+3o\ge-2,\qquad 0\le k\le\min(i,2),
            \quad o\in\{0,1,2\}.
\]
Thus \(n\ge0\), with \(n\ge1\) for \(i+r\ge4\). Changing back carries
the surviving linear terms to linear terms. It follows that all
\(H_j\) are integral and \(G\equiv F^q H_1\bmod3\).

For a unit vector or sum of two distinct unit vectors \(X\), set
\(s=F(X)=1\) or \(2\). Cubes of congruent integers modulo three
agree modulo nine, so
\[
           s^{3q} F(H_1(X))\equiv F(G(X))=s^{1+3q}\pmod9.
\]
Hence each column of \(H_1\) has sum of cubes one modulo nine and
each pair sum has sum of cubes two modulo nine. In the representatives
\(0,\pm1\), each column is a unit vector or a permutation of
\((-1,1,1)^t\). Each pair sum has two entries one and the other
entry zero. If a column has a negative entry, the other two columns
must each have one at that position, contradicting the pair test.
The unit vectors are distinct by the same test. This proves (2).

## Verification scope

The geometric comparison and the passage from geometry to the
coefficient assumptions are paper arguments. The following steps
are checked in Lean.

* [Tangent vectors](Dec29RegDegreeTangent.lean) handles first
  variation and separation by the two-form, written on tangent
  vectors as a nonzero multiple of the determinant with first
  column the point.
* [Coefficients](Dec29RegDegreeCoefficients.lean) handles strict
  valuation, support modulo three, the two specialization tests
  and the size inequality.
* [Integrality](Dec29RegDegreeIntegral.lean) and
  [columns](Dec29RegDegreeColumns.lean) handle the numerical bounds
  at three, the cube lift and the permutation test.
