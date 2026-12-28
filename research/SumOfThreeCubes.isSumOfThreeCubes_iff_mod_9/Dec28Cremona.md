# Degree growth under a change of plane coordinates

Suppose that over the rationals
\[
 f(T)^3+g(T)^3+h(T)^3=T .
\]
Write \(E\) for the smooth cubic \(U^3+V^3+W^3=0\). Homogenize the three polynomials at their maximum degree \(d\) and take the resulting plane curve \(C\).

**Claim.** Every nonlinear birational transformation of the plane over characteristic zero preserving \(E\) *increases* the degree of \(C\). In particular two curves of this type cannot be related by such a map. The claim is conditional on the polynomial identity. It leaves open both its existence and the integer problem.

## Two branches

After a permutation the leading vector is \((a,-a,0)\) with \(a\ne 0\), by the exponent-three Fermat theorem over the rationals. The constant vector is a nonzero multiple of the leading vector by [endpoint alignment](polynomial_flex_alignment.md). Hence the homogenized triple has no common zero. The pullback of \(E\) has divisor
\[
 [0]+(3d-1)[\infty],
\]
with both points mapping to \(P=[1:-1:0]\).

The parametrization is birational onto its image. Indeed factor it through the normalization of the image over an algebraic closure. The point over \(0\) has ramification index one for the map to the normalization and contact order one there with \(E\), since the product is one. If the cover has degree greater than one, the same normalization point must also have \(\infty\) in its fiber. Then it accounts for the entire intersection divisor on the normalization with multiplicity one, contrary to Bézout since that divisor has degree at least three. Thus \(\deg C=d\) and \(C\) has just two branches at \(P\).

Put \(b=\deg(f+g)\), \(c=\deg h\), \(j=d-c\). Then
\[
 b\ge 2,\qquad d=3j+b .
\]
The factor \(f+g\) vanishes at zero, cannot vanish identically, and cannot be linear by the [linear pair obstruction](PolynomialLinearPair.lean). Comparing degrees in
\((f+g)(f^2-fg+g^2)+h^3=T\) gives \(b+2d=3c\), since the quadratic factor has degree \(2d\). This also proves that \(h\) is nonconstant. The branch at zero has multiplicity one and meets \(E\) transversely. In the chart \(U\ne 0\) the orders of \((f+g)/f\) and \(h/f\) at infinity are \(3j\) and \(j\), so the other branch has multiplicity \(j\).

## The transformed degree

Take a plane birational map preserving \(E\) of degree \(m\ge 2\), with base point multiplicities \(\mu_i\) including infinitely near points. They sum to \(3(m-1)\) and the centers lie on the successive transforms of \(E\). See [Blanc, *On the inertia group of elliptic curves in the Cremona group of the plane*, equation (1) and Proposition 10(1)](https://arxiv.org/pdf/math/0703804#page=3). The weight \(a_P\) at \(P\) is at most \(m-1\), with weight zero if absent. Indeed a degree \(m\) system with multiplicity \(m\) at a point factors through the pencil of lines there.

Let \(r_i\) be the multiplicities of \(C\) at the centers. Only the centers above or equal to \(P\) can contribute. The transverse branch leaves the transform of \(E\) after the first blowup, and multiplicity of the other branch cannot increase under blowup. Consequently
\[
 \sum_i \mu_i r_i\le a_P+j\sum_i\mu_i
       \le (m-1)(1+3j).
\]
Intersecting the strict transform with the pullback of a general line gives
\[
 md-\sum_i\mu_i r_i\ \ge\ d+(m-1)(b-1)>d.
\]
The positive intersection excludes contraction, so the left hand side is the degree of the image. Applying the same argument to the inverse gives the last assertion, as the inverse of a nonlinear birational transformation is nonlinear.

[Lean degree calculation](Dec28CremonaDegree.lean) and [Lean weighted inequality](Dec28CremonaGrowth.lean) verify the two numerical steps. The normalization and blowup arguments above are on paper.
