# Denominators of coprime multiples on a saturated radial flex plane

Let $n\ne0$ be any integer and $I,J$ coprime integers, $J\ne0$. Give the plane cubic $Jz=I(x+y)$ on $x^3+y^3+z^3=n$ its group law with origin the rational flex $[1:-1:0:0]$. If $P,mP,kP$ are affine rational points and $\gcd(m,k)=1$, then their reduced common denominators satisfy
\[
 d(P)\mid\operatorname{lcm}(d(mP),d(kP)).
\]
The argument works prime by prime for local points as well. Together with the Hessian denominator estimate it gives
\[
 d(P)\mid \gcd(d(mP),d(kP))\prod_{p} p^{\lfloor v_p(J^3(J^3+4I^3))/2\rfloor}.
\]
The two conclusions use the same saturated lattice $x+y=Jh$, $z=Ih$. [Hessian denominator estimate](radial_plane_composition.md) · [Good-prime proof and the global bound](radial_smooth_descent.md)

It suffices to prove the integral implication at each prime for arbitrary $n$. Applying that implication after multiplying all affine triples by $p^r$, for $r$ the larger of the two endpoint denominator exponents, proves the full bound. This is a group isomorphism to the same plane on level $p^{3r}n$, since it is a linear projective isomorphism preserving the marked flex. The previous result already covers $p>3$, as well as $p=2,3$ when $p\nmid J$. The remaining cases use the following local reduction. [Cubefree local argument](radial_ramified_descent.md)

## Dividing the level

Fix $p=2$ or 3 dividing $J$. Put $C=I^3+J^3/4$, $L=3J$ and $s=x-Jh/2$, so $C$ is a local unit. Write $a=v_p(n)$ and $\ell=v_p(L)$. The integral conditions are $h,s\in\mathbb Z_p$ on
\[
 n=C h^3+L h s^2 .
\]
All coordinate changes below are linear projective isomorphisms over $\mathbb Q_p$ fixing the marked point $h=w=0$ on the projective model.

As long as $a\ge3$ and $\ell\ge1$, every integral point has $p\mid h$ by reduction modulo $p$. Setting $h=pH$ therefore gives an equivalence of integral loci on the old and new models, with parameters
\[
       n'=n/p^3,\qquad L'=L/p^2,\qquad (H,s)=(h/p,s).
\]
Repeat, except that at 3 we may stop at $\ell=1$ at any level by the Hessian test below. If the process stops with $a<3$ and $\ell\ge1$ at 2 or $\ell\ge2$ at 3, apply the cubefree local proof with $J'=L/3$ and $C$ unchanged. That proof only uses $C$ a unit and the identity $n=C h^3+3J'h s^2$, with $v_p(J')\ge1$; the coefficient $-t_0^3$ of its Mordell curve is $-1728(J')^3 C n^2$. Thus only the terminal coefficient valuations remain. At 3 these are 0 and 1. At 2 they are 0 and $-1$.

## A local Hessian test for three terminal cases

On a cubic $A h^3+Uhs^2=N$ with $A,U,N$ nonzero integral local coefficients, its Hessian isogeny has coordinates
\[
 K=U^2s^2-3AUh^2,\qquad V=U^3s^3+9AU^2h^2s,\qquad V^2=K^3+27AU^3N^2 .
\]
For $U=3U_1$, the coordinates $K/9,V/27$ have integral coefficients, on $y^2=x^3+A U_1^3N^2$. The formulas give the classical degree-three isogeny by scaling the normalized Hessian, or directly because $K$ has poles of order two at all three distinct boundary points. Its nonconstant morphism takes the marked flex to infinity, and hence is a homomorphism. To see the asserted poles over characteristic zero, the homogeneous binary quadratic $K$ is nonzero at each of the three roots of $h(Ah^2+Us^2)$, and $w$ is a uniformizer at each one on $A h^3+Uhs^2=Nw^3$. [Binary covariants](radial_plane_composition.md)

If a point has reduced local denominator $p^b$, $b\ge1$, write $(h,s)=(H,S)/p^b$ with $(H,S)$ primitive at $p$. If the applicable quadratic $K(H,S)$ or $(K/9)(H,S)$ is a unit, the image point reduces to infinity on its integral equation. Every multiple is then in the formal subgroup of that equation. Conversely, an integral affine point has finite integral Hessian coordinates and cannot lie there. The same reasoning applies to a boundary point, whose image is infinity. The integral formal-group parameter at infinity suffices for this test even on a nonminimal integral equation. [Silverman, Chapters IV and VII](https://www.pdmi.ras.ru/~lowdimma/BSD/Silverman-Arithmetic_of_EC.pdf#page=204)

* At 3 with $\ell=1$, take $A=C$, $U=L$. The primitive congruence $F(H,S)\equiv0\pmod3$ forces $3\mid H$, $3\nmid S$. Thus $(K/9)(H,S)=(U/3)^2 S^2-A(U/3)H^2$ is a unit. With $\ell=0$, both $A,U$ are units, and the same congruence forces $3\nmid S$, since otherwise $H$ is a unit. Thus $K(H,S)$ is a unit.
* At 2 with $\ell=-1$, multiply the equation by 2. The new coefficient $A=2C$ has valuation one, $U=2L$ is odd, and the new level is $N=2n$. If $S$ is even then $H$ is odd and $v_2(AH^3+UHS^2)=1$, impossible since $2^{3b}\mid F(H,S)$. Therefore $S$ is odd and $K(H,S)$ is odd.
* At 2 with $\ell=0$, take $A=C,U=L$, both odd. The primitive congruence modulo 2 has either $H$ even and $S$ odd or both odd. In the first case $K(H,S)$ is odd. In the second case $F(H,S)\equiv0\pmod8$ forces $A+U\equiv0\pmod8$, as odd squares are 1 modulo 8.

Consequently one integral multiple suffices for descent in these cases, except for the dyadic terminal form with $A+U\equiv0\pmod8$.

## The split dyadic model

For the last case, $-A/U\equiv1\pmod8$, so it has a square root $\alpha\in\mathbb Z_2^\times$. Set
\[
  u=s+\alpha h,\quad v=s-\alpha h,\quad
  m=(2\alpha/U)N,\qquad uv(u-v)=m.
\]
Over the finite extension of $\mathbb Q_2$ containing $t$ with $t^3=m$, use $X=t/(u-v)$ and $Y=u/(u-v)$. This is a linear projective isomorphism to the good curve $Y^2-Y=X^3$ sending the marked flex $u=v$ at infinity to its origin. The two other boundary points are $T=(0,0)$ and $-T=(0,1)$, distinct in characteristic two and of order three. Inverse coordinates on the affine plane are
\[
       h=\frac{t}{2\alpha X},\qquad s=\frac{t(2Y-1)}{2X}.
\]
Let $A_0=v_2(m)/3-1$, using $v_2(2)=1$ also on the extension. Off the formal group, $X,Y$ are integral and $2Y-1$ is a unit. Thus $h,s$ are integral exactly when $v(X)\le A_0$. For a formal point of finite depth $b=v(-X/Y)>0$, the valuations of $X,Y$ are $-2b,-3b$. In the two inverse coordinates the larger denominator contribution is
\[
 \max\{v(X),v(X)-v(2Y-1)\}=\max\{-2b,b-1\}.
\]
Indeed if $3b=1$, both entries in the right maximum are equal, and possible cancellation in $2Y-1$ only decreases the second entry on the left. Consequently a formal point is integral exactly when
\[
     -A_0/2\le b\le A_0+1.
\]
The boundary points themselves are excluded, with infinite formal depth at the origin.

If $A_0<0$, only this formal annulus occurs. Two coprime integral multiples imply via Bézout that $P$ lies in the subgroup of depth at least $-A_0/2$. Its depth cannot exceed $A_0+1$, since that deeper subgroup contains all its multiples. If $A_0\ge0$, a nonintegral formal point likewise has all its multiples nonintegral. Any other nonintegral point reduces to $T$ or $-T$ and has $v(X)>A_0$. Translation to the origin from that boundary point gives the same depth $v(X)$: the function $X$ is an integral local parameter at either smooth point since $2Y-1$ is a unit there, and translation preserves the formal parameter up to a unit. Multiplication by any integer prime to 3 takes the boundary point to $T$ or $-T$ and preserves the condition of lying in the translated subgroup of depth $>A_0$. At least one of $m,k$ is prime to 3 (here $m,k$ denote the multipliers). This proves the integral implication in the last case.

The [Lean certificate](RadialArbitraryLevel.lean) checks the changes of level, both Hessian identities, the repeated-root tests and the algebraic change of variables to the good dyadic curve. The interpretation of those identities on local elliptic curves and the resulting all-level denominator theorem are the mathematical arguments given above.
