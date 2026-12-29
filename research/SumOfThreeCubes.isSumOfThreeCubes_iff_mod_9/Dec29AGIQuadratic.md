# Cubic numerators with a common quadratic denominator

Consider the identity
\[
 P^3+Q^3+R^3=tD^3,\qquad P,Q,R,D\in\mathbf Q[t],
 \qquad \deg D=2,\quad\max(\deg P,\deg Q,\deg R)=3 .
\]
Assume the four polynomials have no nonconstant common divisor. We classify all such sections up to permutation and simultaneous scaling by a nonzero rational constant. The family is nonempty, but **no member gives integral coordinates at a level \(n\) with \(3\parallel n\)**.

## The formulas

Take \(v,r\in\mathbf Q^\times\). Use
\[
\begin{aligned}
 J&=1+6r^2-2r^3,& H&=2-6r^2+5r^3,\\
 L&=1+3r-6r^2+r^3,& I&=1-3r^2-2r^3.
\end{aligned}
\]
The polynomial \(J\) has no rational zero by the rational root test. Put
\[
 u=\frac{t/v^3+L}{9r},\qquad
 G=L-9ru,\qquad B_*=(u+1)r^2+(2u-1)r+3u^2-2u+1,
\]
\[
 K_*=2r^3u+r^3+6r^2u^2-6ru^2+3ru-3r-6u^3+6u^2-4u+1.
\]
Then all sections are obtained as
\[
 D=v^2 B_*,\qquad P+Q=t,\qquad P-Q=-v^3 K_*,\qquad R=tu .
\]
In fact \(3K_*^2+(1+4u^3)G^2=4B_*^3\) and \(t=-v^3G\), so
\[
 4(P^3+Q^3+R^3)=t^3+3t(P-Q)^2+4R^3=4tD^3.
\]
The degrees are as asserted. Moreover \(D(0)=v^2 J^2/(27r^2)\ne0\), proving primitivity since \(P+Q=t\). The form \(27B_*\) is the Hessian expression \(G_r^2-\tfrac32 G G_{rr}\), with \(u\) held fixed. These identities are checked in [the coefficient file](Dec29AGIQuadratic.lean) except for the interpretation as a Hessian, which follows by differentiating \(G\).

## Completeness

The leading cubic coefficients and the constant coefficients both give nonzero vectors with zero sum of cubes. By Fermat's theorem for exponent three each is a permutation of \((c,-c,0)\) for some nonzero rational \(c\). Primitivity rules out a zero constant vector because otherwise \(D(0)=0\) as well.

For the pair \(P,Q\), suppose \(M=P^2-PQ+Q^2\) is coprime to \(D\). Then \(t=(R/D)^3\) modulo \(M\), so that \(M(0)/\operatorname{lc}(M)\) is a rational cube by taking norms in \(\mathbf Q[t]/(M)\), as in [the endpoint argument](polynomial_flex_alignment.md). Here \(M(0)\ne0\) and \(\deg M=6\). The same reasoning applies to the other pairs. At any rational root of \(D\), the numerator vector is again a nonzero rational Fermat vector, so none of the three pair norms vanishes there. If \(D\) is irreducible, at most one pair norm can vanish at either root. Indeed a vanishing pair norm forces the complementary coordinate to be zero. Two vanishing pair norms would therefore force all coordinates to vanish. Conjugation gives the same vanishing pattern at both roots.

Consequently at least two of the three norm ratios are cubes. If the zero coordinate at the two ends differed, the three ratios would be a common rational factor times \(1,3,1/3\). No two of these can both be cubes. Thus we can permute the coordinates to have \(R(0)=0\), \(\deg R\le2\) and leading terms of \(P,Q\) opposite. The identity
\[
 (P+Q)(P^2-PQ+Q^2)=tD^3-R^3
\]
now gives \(\deg(P+Q)=1\) and \(P(0)+Q(0)=0\). Rescale all four polynomials to have \(P+Q=t\).

Set \(M_1=P-Q\). We have \(M_1(0)\ne0\) and \(\deg M_1=3\). Write
\[
 4D^3=3M_1^2+t^2\big(1+4(R/t)^3\big).
\]
The highest and lowest coefficients give \(D_2=3a^2,\ M_{1,3}=6a^3,\ D_0=3c^2,\ M_{1,0}=6c^3\) with \(a,c\in\mathbf Q^\times\). Indeed in either instance take the difference coefficient divided by twice the denominator coefficient. In particular \(D(0)\ne0\). With \(T=at/c\) the first-order comparison gives the shape
\[
 D=3c^2(T^2+2hT+1),\quad M_1=6c^3(T^3+dT^2+3hT+1),\quad R/t=mT+l.
\]
Hence
\[
 A T^3+B T^2+C T+E=\delta(1+4(mT+l)^3),\qquad
 \delta=\frac{1}{108a^2c^4}>0
\]
where
\[
\begin{aligned}
 A&=6h-2d,& B&=-d^2+12h^2-6h+3,\\
 C&=-6dh+8h^3+12h-2,& E&=-2d+3h^2+3 .
\end{aligned}
\]
If \(A=0\), then \(m=0,\ d=3h\), and \(B=3(h-1)^2=0\). This gives \(E=0\), impossible since \(1+4l^3\ne0\). Thus \(A\ne0\) and
\[
 B^2-3AC=0,\qquad 27 A^2 E-B^3=27 A^2\delta>0.
\]
The first polynomial factors as \((d-3)F\) with
\[
 F=d^3+3d^2-24dh^2-24dh+3d+48h^3+36h^2-3.
\]
For \(d=3\), the second polynomial is \(-108(h-1)^4(4h+5)^2\), so \(F=0,\ d\ne3\).

Set \(k=(d-3)/6\), \(r=2(d-3h)/(d-3)\ne0\). Then \(h=1+(2-r)k\) and \(F=4k^2(6kJ+27r^2)\). This yields
\[
 2hJ=H,\quad dJ=3I,\quad
 A=\frac{27r^3}{J},\quad B=\frac{81r^3L}{J^2},\quad
 \delta=E-A(L/J)^3=\frac{19683 r^6}{4J^4}.
\]
It follows that \(m=J/(9r),\ l=L/(9r)\) by the cubic and quadratic coefficients. Interchanging \(P,Q\) negates both \(a,c\) and preserves \(T\), so we may impose \(ac^2=J^2/(729r^3)\). Defining \(v=9rc/J\) gives \(a=1/(9v^2r)\), \(T=t/(v^3J)\), and \(R/t=u\). Finally
\[
 G^2-HG+J^2=27r^2B_*,\qquad
 2G^3-6IG^2+3HJG-2J^3=243r^3 K_*
\]
give the asserted formulas for \(D,M_1\). This proves completeness.

## A cubic equation for the inverse

Specialize at \(t=n\ne0\) with \(D(n)\ne0\). Write \(x=P/D,\ y=Q/D,\ z=R/D,\ s=x+y\ne0,\ d=(x-y)/s\), reusing \(d\) in this section only. We have \(u=z/s,\ dG=K_*\). Define
\[
 \xi=(d-2u-1)r-2d-2u^2,\qquad w=s^2 \xi/2.
\]
Writing \(F_0=1+4u^3+3d^2\), direct expansion gives
\[
 \xi^3-3F_0(1+u)\xi-F_0(6du+3d+4u^3+1)
      =(d-2u-1)^2(dG-K_*).
\]
Substitution therefore gives the monic equation
\[
 w^3-3n(x+y+z)w=n\big(2n+3(x-y)(x+y)(y+z)\big).
\]
If \(x,y,z\) are integers, \(w\) is integral by the rational root theorem. For \(3\parallel n\) the three cubes modulo nine must all be \(1\) or all be \(-1\). Thus \(3\mid x-y\). Also \(3\mid w\) by the monic equation. Its left side is divisible by \(27\), while the right side has valuation exactly two. So no such integral specialization exists.

More generally at any \(p\parallel n\), the same equation gives \(p\mid w\), whence \(p\mid 3(x-y)(x+y)(y+z)\). This is a condition on the ordered triple coming from the section. The stronger obstruction at three uses the particular residue pattern of all triples at that level.

## Verification scope

[Dec29AGIQuadratic.lean](Dec29AGIQuadratic.lean) checks the expansions, discriminant factorization, parameter identities, and the Hessian formulas. [Dec29AGIQuadraticInverse.lean](Dec29AGIQuadraticInverse.lean) checks the inverse equation, rational-root integrality and the contradiction for \(3\parallel n\). The endpoint alignment, degree arguments, passage between the coefficient identities and the classification, and the observation at general primes are on paper. This treats only the specified degrees of a moving rational section. It gives no obstruction to an individual integer level having a representation outside this family.
