# Coprime multiples on a radial plane through a rational flex

Fix a nonzero integer $n$. Take coprime integers $I,J$ with $J\ne0$. Intersect $x^3+y^3+z^3=n$ with the plane $Jz=I(x+y)$, and use its rational boundary flex $O=[1:-1:0:0]$ as group origin. Write $d(P)$ for the least positive common denominator of the three affine coordinates of a rational point. Suppose $H,[m]H,[k]H$ are affine rational points and $m,k$ are coprime integers. Then at every prime $q>3$,

$$
 v_q(d(H))\le\max\bigl(v_q(d([m]H)),v_q(d([k]H))\bigr).
$$

In particular two integral multiples at a prime force their common divisor in the elliptic group to be integral there. This includes primes dividing $n,I,J$ or the plane discriminant. The argument below uses the formal group of a curve with good reduction.

For $J=1$ the same inequality holds at **every** prime. More precisely put $g=\gcd(d([m]H),d([k]H))$ and $L=\operatorname{lcm}(d([m]H),d([k]H))$. Then
$$
 d(H)\mid L,\qquad
 d(H)\mid g\prod_{q}q^{\lfloor v_q(1+4I^3)/2\rfloor}.
$$
Consequently if the endpoint denominators are coprime and their product avoids the square-dividing primes of $1+4I^3$, then $H$ is an integral representation of the **same** $n$. There is no squarefreeness condition on $1+4I^3$. In applying the test one need only know that the endpoints generate a cyclic subgroup. Bézout then gives its generator as an integer combination of the two inputs. There is no rank assumption on the whole elliptic curve.

## The integral lattice and the local model

Put $x+y=Jh, z=Ih$. The parameters $x,h$ are both integral at $q$ exactly when the three original coordinates are, by coprimality of $I,J$. The plane equation is
$$
 3J x^2h-3J^2 xh^2+(J^3+I^3)h^3=n .
$$
Here $h\ne0$ on the affine curve. The projective change of coordinates with $w$ the original homogenizing coordinate sends $[x:h:w]$ to
$$
 [12Jn w:36J^2n(2x-Jh):h].
$$
It takes $O$ to the Mordell origin and gives the short Weierstrass coefficient
$B=-432J^3n^2(J^3+4I^3)\ne0$. The coefficient cannot vanish because $4$ is not a rational cube.

Fix $q>3$. Pass to a finite extension containing $t$ with $t^6=B$ and the roots of $X^3=-1$. Normalize the valuation by $v(q)=1$. Scaling the affine short coordinates by $t^2,t^3$ gives $Y^2=X^3+1$ with good reduction. The two inverse formulas are
$$
 h=\frac{12Jn}{t^2 X},\qquad
 2x-Jh=\frac{tY}{3JX}.
$$
Write $a=v(n),j=v(J),s=v(J^3+4I^3)$. Coprimality gives $js=0$ at $q>3$. Take
$$
 A=(a-s)/3,\qquad D=(2a+s-3j)/6.
$$
The original point is integral exactly when
$$
 v(X)\le A,\qquad v(X)-v(Y)\le D .
$$
Use $v(0)=+\infty$ for the ordinate. The points with $X=0$, together with $O$, are the boundary subgroup of order three.

The depth of a point reducing to $O$ is $b=v(-X/Y)>0$, with $v(X)=-2b$ and $v(Y)=-3b$. Formal points of depth at least a fixed positive number form a subgroup. Near $T=(0,e)$ with $e=\pm1$, the depth of $P-T$ is $v(X(P))$. Indeed $X(P-T)=(2+2eY)/X^2$ and the numerator is a unit. Near a nonzero two-torsion point, the depth of $2P$ is $v(Y(P))$, since $X(2P)=(X^4-8X)/(4Y^2)$ has unit numerator. The exact centers satisfy the same assertions with infinite depth. [Silverman, Chapters IV and VII, especially Propositions VII.2.1–2](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf#page=204)

Three cases prove the local implication.

- If $A,D\ge0$, all points with $v(X)=0$ are integral. In the formal group nonintegrality means $b>D$ and is preserved under multiplication. A point reducing to $T$ is nonintegral when $v(X)>\min(A,D)$. Every multiplier prime to three preserves nonintegrality here, because it carries $T$ to $T$ or $-T$, and depth cannot decrease. At least one of $m,k$ is prime to three.
- If $A<0$, necessarily $j=0$ and $D>0$. The integral points form the formal annulus $-A/2\le b\le D$. If both multiples are integral, Bézout gives $H$ in the subgroup of formal depth at least $-A/2$. Its depth cannot exceed $D$, since either integral multiple has depth at most $D$.
- If $D<0$, necessarily $s=0$ and $A\ge0$. The integral points are those reducing to nonzero two-torsion with $v(Y)\ge-D$. Equivalently their reduction is nonidentity and their doubles have formal depth at least $-D$. Apply Bézout to the doubles of the two integral multiples. The reduction of $H$ is nonidentity since either integral multiple has nonidentity reduction.

Finally scale all three original coordinates by $q^r$, where $r$ is the larger denominator depth of the two endpoints. This gives an isomorphism to the same plane at target $q^{3r}n$ preserving $O$ and the multipliers. Both new endpoints are integral, giving the claimed upper bound.

## Recovering global integrality

The binary cubic of this plane has normalized discriminant $\delta=J^3(J^3+4I^3)$. Its degree-three Hessian map to another integral elliptic curve sends $O$ to the origin and so is an isogeny. The Hessian abscissa is a quadratic with integral coefficients in $x,h$. For coprime endpoint denominators, at each prime at least one of the two image points therefore has integral abscissa. If the image of $H$ were formal at that prime, both images of the multiples would be formal. The Hessian abscissa of $H$ is accordingly integral everywhere, and the known discriminant bound gives $d(H)^2\mid\delta$. For general endpoints apply the argument after scaling by their common divisor $g$. It gives $d(H)\mid g\prod_{q}q^{\lfloor v_q(\delta)/2\rfloor}$. [Binary cubic covariants and denominator theorem](radial_plane_composition.md)

For $J=1$, $1+4I^3$ is odd and has three-adic valuation at most one since cubes modulo nine are $0,1,-1$. This proves the two-adic and three-adic bounds as well. The local theorem above gives every other prime.

For example $I=11,J=1,n=1500$ gives $\delta=5325=3\cdot5^2\cdot71$. The two endpoints are
$$
 [2]H=(1708,-1707,11)/18,\qquad
 [3]H=(-2727955,2826215,1080860)/133093.
$$
Their denominators are coprime and avoid $5$, which divides the target. The discriminant bound alone leaves a possible denominator $5$. The local argument at $5$ gives integral $H=(-7,8,11)$. On the short model the tangent at $H=(18000,-810000)$ has slope $-600$, and the chord from $H$ to its double has slope $10290/17$.

The projective coordinate formulas, good-model pole identities, abstract group Bézout step and rational example are kernel-checked in [RadialSmoothDescent.lean](RadialSmoothDescent.lean). The nonarchimedean case analysis and its application to integral reduction are mathematical proofs outside the Lean kernel. The existence of two such cyclically related points with the required denominator data for an arbitrary fixed target remains open.

## Arbitrary depth at a fixed target's unique denominator prime

Let a rational representation have reduced denominator $p$ with $p>3$, $p\nmid n$ and $p\equiv2\pmod3$. Write its integer numerators as $a,b,c$. After a permutation, $a-b$, $a+b$ and $c$ are all units modulo $p$. Indeed a zero coordinate can be paired with either nonzero coordinate. If all are nonzero, an opposite pair would force a zero third coordinate, and the three cannot all be equal on the Fermat boundary. Put $g=\gcd(a+b,c)>0$, $J=(a+b)/g$, $I=c/g$. Both $I,J$ are units at $p$. The point on the radial model has
$$
 X_0=12Jnp/g,\qquad Y_0=36J^2n(a-b)/g .
$$
Its reduction is a nonzero point $T=(0,\bar Y_0)$ of order three. The coefficient $B$ reduces to the unit $\bar Y_0^2$, so this is good reduction. The horizontal tangent at $T$ has triple intersection.

The group of the reduced curve has $p+1$ points since cubing is bijective and each ordinate has a unique abscissa. It has exactly three elements annihilated by three. Indeed an additional one would have nonzero abscissa, and comparing the duplication formula with $X(2R)=X(R)$ gives $X(R)^3=-4B$. Thus $Y(R)^2=-3B$. The element $-3$ is a nonsquare, as otherwise there would be nontrivial cube roots of unity. The $3$-Sylow subgroup of this finite abelian group is therefore cyclic.

For $r\ge1$, a rational $p$-adic point $H$ with $[3^r]H=P$ exists **if and only if** $3^{r+1}\mid p+1$. This is exactly the condition for divisibility of $T$ in the cyclic $3$-Sylow subgroup. Good reduction lifts a residue point, and multiplication by a $p$-adic unit is invertible on the formal group, so the divisibility lifts to the prescribed $P$. Every local preimage has reduction of order $3^{r+1}$. It avoids the entire three-element boundary subgroup, which makes all three original affine coordinates $p$-integral. [Finite-field algebra in Lean](RadialInertDivision.lean) · [Silverman, IV.3 and VII.2](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf#page=204)

For every **fixed** admissible $n\ne0$ and every $r\ge1$, apply the earlier prime-denominator theorem to the progression $p\equiv-1\pmod{3^{r+1}}$, omitting the finitely many primes dividing $6n$. This produces infinitely many representations on the original target with a single reduced prime denominator and the displayed local division of the prescribed depth. This existence assertion invokes Heath-Brown and Moroz's translated binary-cubic prime-values theorem. The prior Lean theorem takes that analytic result as an explicit input. The criterion for an already given rational representation requires no prime-values theorem. [Uniform prime-denominator theorem and exact formal scope](prime_progressions_uniform.md) · [Heath-Brown and Moroz, Theorem 1](https://ora.ox.ac.uk/objects/uuid%3Af9bbed32-c170-427e-b683-8fd72a426827/files/m98f5c889f0f41496bdbd5f3cfca2b711)

## Controlling other primes of a rational third

If such a $P$ has a *rational* third $H$, no denominator remains at $p$ by the preceding argument. At $q\ne p$, $[3]\phi(H)=\phi(P)$ has integral abscissa on the Hessian quotient, so $\phi(H)$ does too. The Hessian bound gives $v_q(d(H))\le\lfloor v_q(\delta)/2\rfloor$.

In fact every $q>3$ with odd $v_q(\delta)$ is harmless. On the good twist used above, write $t^6=B$. Since $v_q(B)=v_q(\delta)+2v_q(n)$ is odd, inertia contains an element with $t\mapsto-t$. To see this, pass first to the maximal unramified extension, which contains sixth roots of all units and all sixth roots of unity. Writing $b=v_q(B)$, the remaining tame group acts on a sixth root of a uniformizer by all sixth roots of unity. Its action on $t$ therefore includes the factor $(-1)^b=-1$. For a rational point in short coordinates the normalized $X$ is fixed by this element while $Y$ is negated. Every rational point on the good twist consequently reduces either to $O$ or to a nonzero point of order two. Tripling fixes each such reduction. It preserves all formal depths, including those of doubles near two-torsion, since $3$ is a $q$-adic unit. The preceding three regimes give *identical* integrality for $H$ and $[3]H$ at $q$. Scaling the target also gives equality of their denominator depths.

In particular suppose $(J,6)=1$ and every positive valuation of $\delta=J^3(J^3+4I^3)$ is odd. It is enough, for example, that $J$ and $J^3+4I^3$ are squarefree. Then every rational third of $P$ yields a globally integral triple. Here $\delta$ is odd, and $v_3(\delta)\le1$ follows by reducing $J^3+4I^3$ modulo nine. The assumption on the valuations and global rational divisibility have not been established for the fixed-target progression.
