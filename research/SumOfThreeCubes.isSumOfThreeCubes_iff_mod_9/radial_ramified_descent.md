# Integral multiples at 2 and 3 on a radial flex plane

Let $I,J$ be coprime integers with $J\ne0$, and let $n\ne0$ be a cubefree integer. Give the smooth plane cubic $Jz=I(x+y)$ on $x^3+y^3+z^3=n$ its boundary flex $O=[1:-1:0:0]$ as origin. For **every** prime $p$, if $mP$ and $kP$ are affine integral at $p$ and $\gcd(m,k)=1$, then $P$ is affine integral at $p$. In particular, multiplying by a profinite unit on a closed cyclic subgroup preserves the set of affine points with integral coordinates at $p$ in both directions. The argument below needs $v_p(n)<3$ only at small primes dividing $J$. For $p>3$ the arbitrary-target result is in [Radial smooth descent](radial_smooth_descent.md).

We give the remaining local argument for $p=2,3$. Throughout, valuations satisfy $v(p)=1$. Write $x+y=Jh$, $z=Ih$. The original three coordinates are all integral exactly when $x,h$ are integral, since $I,J$ are coprime. The normalized Hessian discriminant in these saturated coordinates is $\delta=J^3(J^3+4I^3)$.

If $p\nmid J$, then $v_p(\delta)\le1$. At 2 this follows by parity. At 3 it follows from $J^3\equiv\pm1\pmod9$ and $I^3\equiv0,\pm1\pmod9$. The Hessian isogeny sends $P$ to a point whose abscissa is quadratic with integral coefficients in $x,h$; if that abscissa is integral then $2v_p(d(P))\le v_p(\delta)$. If $P$ is nonintegral, its image is therefore in the kernel of reduction at the origin, hence so are all multiples. An image at infinity corresponds to a boundary point, while a finite point in the kernel has nonintegral abscissa. Thus even one integral multiple suffices here. The kernel description also holds for the integral Hessian equation if it is nonminimal, by the formal group of that equation. [Binary-cubic Hessian and denominator inequality](radial_plane_composition.md)

## Small primes dividing the plane coefficient

Assume $p\mid J$ and put $j=v_p(J)\ge1$. Put $s=x-Jh/2$ and $C=I^3+J^3/4$. At both primes $J/2$ is integral and $C$ is a unit. Hence the affine condition is $h,s\in\mathbb Z_p$, and the cube equation reads
\[
 n=C h^3+3Jh s^2.
\]
If $h$ is a unit at an integral point, then $n$ is a unit. If $p\mid h$ at an integral point and $p=3$, both terms are divisible by $27$. For $p=2$, both terms are divisible by 8 unless $j=1$, $v_2(h)=1$ and $s$ is odd. In this last case $v_2(n)=2$. Consequently only the unit case and this single dyadic case can contain any integral points at a cubefree level.

Suppose first that $n$ is a unit and there exists a local integral point. Then $n/C$ has a unique cube root $r$ in $\mathbb Z_p^\times$. At 2 this follows by simple-root Hensel. At 3 the displayed equation gives $n/(C h^3)\in1+9\mathbb Z_3$. The cube map sends $1+3t$ to $1+9(t+3t^2+3t^3)$, and the polynomial in parentheses has derivative 1 modulo 3 and induces the identity modulo 3. This proves existence by Hensel. Uniqueness follows because the only cube root of unity over either local field is 1. At 3 the equation $(1+3t)^2+(1+3t)+1=3(1+3t+3t^2)$ also shows this directly.

Set $T=(x,h)=(Jr/2,r)$. The model
\[
   X_0=12Jn/h,\qquad Y_0=72J^2 n s/h,\qquad
   Y_0^2=X_0^3-t_0^3,\qquad t_0=12Jn/r
\]
sends $T$ to $(t_0,0)$, of order two, and $O$ to its group origin. It is the projective coordinate change in [Radial smooth descent](radial_smooth_descent.md). On the original affine chart write $\xi=X_0/t_0=r/h$. Except at $T$, where we use $v(0)=+\infty$, integrality is equivalent to
\[
 v(\xi-1)\ge j. \tag{1}
\]

Indeed any integral point has $h$ and $\xi$ units. At 2 this gives $\xi\equiv1\pmod2$; at 3 it follows from $\xi^3=n/(C h^3)\equiv1\pmod3$. In either direction of (1), for such $\xi$ we have $v(\xi^2+\xi+1)=v(3)$, by reduction at 2 and the formula above at 3. The cube equation gives
\[
   \xi^3-1=3J s^2/(C h^2),\qquad v(\xi-1)=j+2v(s).
\]
Conversely (1) itself ensures $\xi$ and $h$ are units. The Weierstrass origin and the other original boundary points do not satisfy (1), interpreted projectively: the other boundary points have $\xi=0$, and the origin is a pole of $\xi$.

Write $t_0=p^{2a}e$ with $\epsilon=v(e)\in\{0,1\}$. Let $X=X_0/p^{2a}$, $Y=Y_0/p^{3a}$. The new equation is $Y^2=X^3-e^3$, and $\xi=X/e$. For $W=P+T$, the group law gives
\[
 (\xi(W)-1)(\xi(P)-1)=3.
\]
This holds as an equality of rational functions, interchanging $P=T$ and $W=O$. It identifies the integral locus with the translate $T+G$, where
\[
 G=\{O\}\cup\{ W:\;v(X(W)-e)\le b\},\qquad b=\epsilon+v(3)-j.
\]
Here $\epsilon\equiv v(12)+j\pmod2$. Thus $b$ is even and $b\le0$. It is zero exactly when $p=2,j=1$ or $p=3,j\in\{1,2\}$. For $b<0$ the group $G$ is the formal subgroup of depth at least $-b/2$, since a formal point has $v(X)=-2v(-X/Y)$. For $b=0$ it is the subgroup $E_0$ of points with nonsingular reduction. Indeed, for $p=3$ the unique singular affine point on the reduced cubic has coordinates $(\bar e,0)$; for $p=2,j=1$ we have $v(e)=1$ and the unique singular affine point is $(0,0)$. A finite point reducing elsewhere, or a point reducing to the origin, satisfies the inequality defining $G$. The model is minimal since the discriminant valuation $v(432)+6\epsilon$ is less than 12. [Silverman, Chapters IV and VII, especially Propositions VII.2.1–2](https://www.pdmi.ras.ru/~lowdimma/BSD/Silverman-Arithmetic_of_EC.pdf#page=204)

In $E(\mathbb Q_p)/G$ the integral marks have the single class $t$ of order dividing two. If $mP$ and $kP$ both have this class, Bézout puts the class of $P$ in $\langle t\rangle$. If $t\ne0$ then $P$ has nonzero class since $mP$ does, and hence its class is $t$. This gives the asserted descent in the unit case.

## The dyadic even level

Assume $v_2(n)=2$ and $j=1$. Here the original short model has constant $B=-432J^3 n^2(J^3+4I^3)$ with $v_2(B)=4+3+4+2=13$. Divide its coordinates $X_0,Y_0$ by $2^4,2^6$. This gives the minimal equation $Y^2=X^3+B'$, $v_2(B')=1$. The coordinate formulas give
\[
 v_2(X)=1-v_2(h),\qquad v_2(Y)=1+v_2(s)-v_2(h).
\]
Integrality on the original model is exactly $X$ being a unit: necessity follows from the classification above, and conversely $X$ a unit gives $Y$ a unit by the equation, so $v_2(h)=1$ and $v_2(s)=0$. The origin and the points with $X=0$ are excluded by this criterion. The reduced curve has two smooth rational points, the origin and $(1,1)$. Thus the integral locus is $E_0\setminus E_1$, with $E_1$ the kernel of reduction. Two coprime integral multiples force $P\in E_0$ by Bézout and $P\notin E_1$ since either integral multiple has nonidentity reduction. This completes the proof.

For the profinite-unit statement fix a local point $P$ and a profinite unit $u$. If $uP$ is affine integral, then the integral set is an open neighborhood of $uP$. Since the action $a\mapsto aP$ on $\widehat{\mathbb Z}$ is continuous, there is a modulus $N$ such that $a\equiv u\pmod N$ implies $aP$ integral. The ordinary representatives $a,a+N$ are coprime, so $P$ is integral by the theorem. Applying the implication with $u^{-1}$ yields the converse.

The local group and Hensel arguments above are mathematical deductions. The [Lean certificate](RadialRamifiedDescent.lean) checks the polynomial identities, the small residue computations and the coprime-multiple argument in a quotient abelian group.
