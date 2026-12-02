# An odd cubic cannot give the third coordinate at 114

For nonzero rational \(a,b\), there are no rational functions \(x(t),y(t)\) satisfying

\[
x(t)^3+y(t)^3+(at^3+bt)^3=114.
\]

More generally, after affine rational reparametrization the same proof applies to \(H(t)=At^3+t+c\) whenever \(A\ne0\) and \(c\in7\mathbf Z_7\). Replacing the constant 114 by any rational 7-adic integer congruent to 2 modulo 7 also works. Negating all three coordinates gives the corresponding statement for targets congruent to −2. The restriction to an odd cubic concerns the shape of an identity in a free parameter. It leaves open the integer problem at 114.

Set \(A=a/b^3\) by replacing the original parameter by \(t/b\). For a rational section with third coordinate \(H\), the smooth projective model of \(C_k\colon k w^3=114-H^3\) would map nonconstantly by \((x/w,y/w)\) to \(E_k\colon X^3+Y^3=k\), for each \(k=1,2\). The cover is geometrically connected because \(114-H^3\) has simple roots. At the stated 7-adic centers, simplicity follows in characteristic zero as well: a repeated root would be a critical point over a field of degree at most two over \(\mathbf Q_7\) at which \(H\) is a cube root of 114, whereas this element generates an unramified cubic extension. A constant map would make \(w\) rational in \(t\). The maps on Jacobians induced by pullback and pushforward compose to multiplication by the positive degree on \(E_k\), so they cannot both disappear under specialization.

## Nonpositive valuation of the cubic coefficient

If \(v_7(A)=0\), the reduced third coordinate is \(a_0 U^3+U\), with \(a_0\in\mathbf F_7^*\). Use \(k=2\). If \(v_7(A)=-m<0\), adjoin a cube root \(\pi\) of 7, a totally ramified extension, and set \(t=\pi^m U\). Now \(A\pi^{3m}\) is a unit, and the reduced third coordinate is \(a_0U^3\). Use \(k=1\). In both cases, at a repeated branch point the third coordinate would be a cube root of 2 in a residue extension of degree at most two, because its derivative has degree two. This is impossible. The degree-nine branch polynomial has unit leading coefficient and the three points at infinity are unramified. Consequently the projective cyclic cover has good reduction.

For the basis differentials \(U^i\,dU/w^j\), the Cartier blocks have sizes 2 and 5 for \(j=1,2\). The \((r,i)\) entry is the coefficient of \(U^{7(r+1)-1-i}\) in \(((114-H^3)/k)^{2j}\). The Frobenius trace of \(E_1\) is \(-1\), and that of \(E_2\) is \(-4\). If \(E_k\) were a quotient, its nonzero Frobenius eigenvalue modulo 7 would make at least one trace-shifted block singular. Both determinants are nonzero in every case. Lean checks the stronger assertion that each shifted coefficient matrix has a left inverse over \(\mathbf F_7\). The use of the Cartier–Manin formula and of specialization is a mathematical argument outside the Lean certificate. [Kernel-checked matrices](OddCubicSeven.lean) · [Sutherland on the Cartier–Manin matrix](https://arxiv.org/abs/2004.10189)

| Reduced third coordinate | Leading coefficients | Two determinants modulo 7 |
|---|---|---|
| \(a_0 U^3\) | all six units | 1, 3 |
| \(a_0 U^3+U\) | 1, 2, 4 | 5, 5 |
| \(a_0 U^3+U\) | 3, 5, 6 | 1, 2 |

## Positive valuation of the cubic coefficient

Use \(k=1\) and put \(\sigma^2=-A\), \(U=\sigma t\). This extension has residue degree at most two and \(H=(U-U^3)/\sigma+c\). On the central chart the equation in \(U,\sigma w\) has three rational components in the special fiber. At the three simple roots \(r=0,1,-1\) of \(U-U^3\), set \(U=r+\sigma V\). The reduced tail is

\[
w^3+(1-3r^2)^3 V^3=2,
\]

a copy of \(E_2\). More generally a 7-integral \(c\) translates \((1-3r^2)V\) by its residue. Each tail joins the central sheets at three points. On the intermediate annuli, \(w/H\) has three distinct residues with cube \(-1\). The cover there is split étale, and resolving the nodes inserts rational components. The abelian part of the semistable Jacobian is \(E_2^3\). The nine edges between the three central components and the three tails give toric rank four, accounting together with the abelian part for all seven dimensions. This is the same semistable model used in the pure-cubic-root chart. [Chart construction](cubic_coordinate_descent.md) · [Jacobians and semistable models](https://www.math.stonybrook.edu/~kamenova/homepage_files/Bosch_Raynaud_Neron_Model_tc.pdf#page=253)

Over \(\mathbf F_7\) the traces of \(E_1,E_2\) are \(-1,-4\); over \(\mathbf F_{49}\) they are \(-13,2\). Hence the two curves are nonisogenous over either possible residue field. Every homomorphism from the torus to \(E_1\) is zero. Therefore a nonzero-degree composite on \(E_1\) cannot factor through the special Jacobian, as required.

## Rational odd functions with at most two poles

Suppose instead that a degree-three rational function satisfies \(H\circ\iota=2c-H\) for a nontrivial rational involution \(\iota\) of the parameter line. If \(H\) has at most two geometric poles, then it becomes an odd cubic plus \(c\) after a rational change of parameter. Indeed, the involution preserves the pole divisor. Two distinct poles would have multiplicities one and two, so it would fix each. At a fixed point its local action has derivative \(-1\), whereas the identity \((H-c)\circ\iota=-(H-c)\) forces every fixed pole to have odd order. Thus there is just one pole, of order three. It is rational, and the other fixed point of the rational involution is rational as well. Sending them to infinity and zero gives \(\iota(t)=-t\) and \(H(t)=at^3+bt+c\). The preceding proof also excludes \(b=0\) directly by the monomial good-reduction case, after a totally ramified cubic scaling at 7.

For an infinite set of rational parameters with integral \(H(t)\), the pole bound follows from Siegel's theorem on the line minus the poles. A fixed rational map extends to a morphism over the integers with finitely many primes inverted. Outside those primes, any rational parameter specializing to a pole makes \(H(t)\) nonintegral. Hence integral values give \(S\)-integral parameters on the complement of the poles. This excludes infinitely many integral values of a symmetric degree-three coordinate with \(c\in7\mathbf Z_7\) on any rational parametrization of the surface.

## An elliptic quotient of the separate cube-class test

A reducible composition \(n-H^3\) can lead to the auxiliary condition

\[
(2Z+3R+1)^2=8R^3+21R^2+6R+1,\qquad Z=n w^3.
\]

With \(X=8R\), \(Y=8(2Z+3R+1)\), this is the elliptic curve \(Y^2=X^3+21X^2+48X+64\). Suppose \(wX\ne0\), set \(l=(Y-8)/X\), and take \(\alpha^3=4n\). The cubic equation for the intersection with the line \(Y=8+lX\) and the equality \(16nw^3=(l-3)X\) give

\[
16n^2w^6-n(l^2-21)(l-3)w^3-(l-3)^3=0.
\]

Putting \(V=3-l\) and \(U=\alpha w+V/(\alpha w)\) yields

\[
4U^3+V^3-6V^2-12(U+1)V=0.
\]

Indeed the left hand side equals the preceding sextic expression times \(4/(\alpha^3w^3)\). Here \(V\ne0\). With \(u=U/V\), \(v=1/V\) we get \((12v+6u+3)^2=48u^3+36u^2+36u+21\). The coordinates \(x=12u+3\), \(y=6(12v+6u+3)\) give a finite point of the fixed curve \(y^2=x^3+81x+486\) over \(\mathbf Q(\alpha)\), which at \(n=114\) is \(\mathbf Q(\sqrt[3]{57})\). The extra constraint \(v\in\mathbf Q\) remains. The curve over \(\mathbf Q\) has rank zero and trivial torsion by PARI's rational two-descent and torsion computation. The rank over the cubic field has not been determined in this analysis. The proof at 7 above is independent of this auxiliary condition.
