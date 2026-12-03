# Rational torsion and integrality in a radial flex plane

Let $I,J$ be coprime, $J\ne0$, $n\ne0$ integral, and use the marked cubic $Jz=I(x+y)$ on $x^3+y^3+z^3=n$ with origin its rational flex $O=[1:-1:0:0]$. Put $h=(x+y)/J$, $s=(x-y)/2$ and $C=I^3+J^3/4$. The curve is $Ch^3+3Jhs^2=n$ and its boundary is a geometric subgroup $K$ of order three. The following exhausts the rational torsion relevant to finding an integral point on this same plane.

* Rational torsion has exponent dividing 6. Indeed its short model is a Mordell curve. At every prime $p\equiv2\pmod3$ of good reduction above 3 its group over $\mathbb F_p$ has $p+1$ points since cubing permutes $\mathbb F_p$. For each prime $\ell\ge5$, Dirichlet gives such a good $p\equiv1\pmod\ell$, which excludes rational order $\ell$ by reduction. Good primes $p\equiv5\pmod{12}$ and $p\equiv2\pmod9$ likewise exclude orders four and nine. [Mordell torsion classification, Proposition 1](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/9BCC27AD0EA056233BFF224A5EEEDD7A/S0010437X98000153a.pdf#page=4)
* If any affine point has order three, then $I=0$ and $n$ is an integer cube. In that case $(\sqrt[3]n,0,0)$ is an integral point on this same plane $z=0$.
* The boundary contains rational torsion besides $O$ precisely when $I=-J$. In this case all three boundary points are rational.
* There is at most one nonidentity rational point of order two. It exists exactly when $r^3=n/C$ has a rational root. This point $T_2$ has $s=0,h=r$ and the original triple $(Jr/2,Jr/2,Ir)$. It is always integral at 2 and 3. At every prime dividing its affine denominator the integral locus reduces to the origin after passing to the scaled good Mordell curve. The reduction of $T_2$ there has order two.

For the flex classification, a point has order dividing three exactly when its plane tangent has triple contact, because the marked origin is itself a flex. The homogeneous Hessian determinant of $Ch^3+3Jhs^2-nw^3$ is $-216Jnw(Ch^2-Js^2)$. At an affine flex $h\ne0$ and $Ch^2=Js^2$, so
\[
  \left(\frac{2s}{Jh}\right)^2=4\left(\frac IJ\right)^3+1,
  \qquad n=4Ch^3 .
\]
The only rational abscissa for $v^2=4\lambda^3+1$ is zero. Hence $I=0$, and $(Jh)^3=n$. A rational cube root of an integer is an integer. At a boundary point other than $O$ we have $h\ne0$ and $Ch^2=-3Js^2$. This time
\[
  \left(\frac{18s}{Jh}\right)^2=4\left(\frac{-3I}{J}\right)^3-27 .
\]
The only rational abscissa here is $-3I/J=3$, so $I=-J$. Conversely $I=-J$ gives the two rational boundary directions $2s=\pm Jh$. Both rational-abscissa classifications follow from Fermat's theorem for exponent three. [Lean proof of both Mordell classifications](AffineTargetSections.lean)

On the short model $X_0=12Jn/h$, $Y_0=72J^2n s/h$, the nonzero rational two-torsion point has $Y_0=0$, and the short abscissa satisfies a cubic with at most one rational root. Thus it is precisely $T_2$ above. For $J$ odd, $v_2(C)=-2$, so $v_2(n)=-2+3v_2(r)\ge0$ implies $v_2(r)\ge1$. For $J$ even, $C$ is odd and $r$ is integral at 2. Accordingly both $Jr/2$ and $Ir$ are dyadically integral. At 3, if $3\mid J$ then $C$ is a unit. Otherwise $J^3+4I^3\not\equiv0\pmod9$, giving $v_3(C)\le1$. It follows from $v_3(n)=v_3(C)+3v_3(r)$ that $v_3(r)\ge0$.

Suppose $T_2$ has a denominator at $p$. Then $p>3$, $p\nmid J$, and $r$ has a pole. In particular $v_p(C)>v_p(n)$. On the good twist $Y^2=X^3+1$ over a finite extension used in the local descent, an affine integral mark satisfies $v(X)\le(v_p(n)-v_p(C))/3<0$. Every such point therefore reduces to $O$. On this good model $T_2$ has ordinate zero and an abscissa satisfying $X^3=-1$, so it reduces to a nonzero point of order two in the residue field. [Good-twist inverse formulas](radial_smooth_descent.md)

Consequently, let $\widehat mH+\tau$ be a profinite mark integral at every finite place, with $\tau$ rational torsion. If the plane has no integral point already, then $\tau=\tau_2+\tau_3$ with $\tau_3\in K$. If $\tau_2\ne O$, it equals a nonintegral $T_2$, and $\widehat m_2$ is nonzero in $\mathbb Z_2$. Indeed, at any prime dividing $d(T_2)$ the finite good-reduction group sees the nonzero two-primary part of $T_2$. The image of $\tau_3$ has order dividing three. If $\widehat m_2$ were zero then $\widehat m$ would annihilate the whole two-primary part of that finite group, so the sum could not reduce to $O$. This supplies the finite-valuation condition at every prime dividing the nonboundary part of $\tau$ for the rank-one closure argument.

The [Lean certificate](RadialRationalTorsion.lean) checks both flex implications over the rationals, the boundary factorization and the valuation inequalities for $T_2$. The reductions of rational torsion and the local group argument are the mathematical deductions given here.
