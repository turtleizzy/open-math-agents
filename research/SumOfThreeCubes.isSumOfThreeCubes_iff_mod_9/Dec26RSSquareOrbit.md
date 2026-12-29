# Primitive three-cube representations at squarefree square multiples

Write $F(x,y,z)=x^3+y^3+z^3$. Fix an integer $n\ne0$, a modulus $m\ge1$, a finite set of primes $S_0$, and a unit class $r\bmod m$. Assume the class has a representative $r$ prime to three with
$$
 nr^2\not\equiv \pm4\pmod9 .
$$
**Theorem.** For every $\epsilon>0$, at least $\gg_{n,m,S_0,r,\epsilon} X^{1/3-\epsilon}$ distinct squarefree $1\le d_*\le X$ satisfy
$$
 d_*\equiv r\bmod m,\qquad (d_*,6n)=1,\qquad
 p\nmid d_*\quad(p\in S_0),
$$
and have integral representations
$$
 F(x,y,z)=n d_*^2,\qquad
 \gcd(x,y,z)=1,\qquad (xyz,d_*)=1,\qquad
 \max(|x|,|y|,|z|)\ll_{n,m,S_0,r} d_*^{2/3}.
$$
In particular the class $1\bmod m$ works for every admissible $n$ and every $m$. The height exponent is optimal since $|n|d_*^2\le3\max(|x|,|y|,|z|)^3$. The conclusion does not give $d_*=1$. The [reciprocal twists construction](reciprocal_squarefree_twists.md) also supplies representations at $n d_*$ with a different choice of $d_*$, at the cost of forced primes in some cases and a larger height at $n d_*^2$.

The proof below is on paper. [Lean](Dec26RSSquareOrbit.lean) checks the seed, conic identities, rotation and a local cancellation. The [finite checks](Dec26RSSquareOrbit.py) use exact arithmetic.

## A seed and a binary sextic

Set $c=\gcd(3,n)$. Take integers $k,u,v$, put $P=k^3-6k-6$, $M_0=nu^2v^2$, and define
$$
 3X+(k^2-3)M_0=cku^4,\qquad
 3Y+(k^2-3)M_0=(n^2/c)P v^4 .
$$
Write $H=X+Y$, $D=X-Y$, $Z=M_0-H$, $d=uv(M_0+kH)$. Then
$$
 F(X,Y,Z)=n d^2,\qquad
 3d=uv\left(ck^2u^4+(3-2k^3+6k)nu^2v^2+(n^2/c)kP v^4\right).
$$
Indeed $F-M_0(M_0+kH)^2=-H(3XY+(k^2-3)M_0H+(2k+3)M_0^2)$ and the parenthesis vanishes by multiplication of the defining equations.

Assume $dH\ne0$. For a rational $h\ne0$ set
$$
 M=nh^2,\quad a=(M-Z)/H,\quad b=(d/h-Z)/H,\quad
 A=(4a^3-1)/3,\quad B=2M((b-a)^2-3a^2)/3,\quad C=4M^2(2b+a)/3.
$$
The relation $F=(Z+aH)(Z+bH)^2$ gives
$$
 D^2=AH^2+2BH+C,\qquad B^2-AC=(4M^2/9)(b^4-4ab^3+a+2b).
$$
We shall impose $a,b\notin\{0,1\}$, $a\ne b$, $B^2-AC\ne0$. These exclude only finitely many $h$, as is seen for the last condition from the pole of $b$ at zero. Also $A\ne0$ because $a$ is rational.

For variables $s,t$ define
$$
\begin{aligned}
 G&=s^2-A t^2,&J&=G^2+8A s^2t^2,& K&=4st(s^2+A t^2),\\
 E&=AH+B,& \delta&=8s^2t^2E+KD,\\
 H'&=G^2 H+\delta,&D'&=JD+KE,& Z'&=G^2Z-a\delta,\\
 X'&=(H'+D')/2,&Y'&=(H'-D')/2,\\
 L&=G^2d+h(b-a)\delta=h(MG^2+(b-a)H'),&
 d'&=GL .
\end{aligned}
$$
The coordinates are binary quartics and $d'$ is a quadratic times a quartic. We have
$$
 F(X',Y',Z')=n(d')^2.
$$
Indeed, with $E'=AH'+BG^2$,
$$
 E'+\sqrt A D'=(E+\sqrt A D)(s+t\sqrt A)^4.
$$
Taking the product with the opposite sign gives $D'^2=A H'^2+2BH'G^2+CG^4$. Also $Z'+aH'=MG^2$ and $h(Z'+bH')=L$, proving the identity by the conic expansion. At $(s,t)=(1,0)$ this returns the seed.

## Prescribed primes

Let $S$ include $S_0$, all primes at most seven and all divisors of $6nm$. We first give local choices for the class one. At each $p\in S$ we want integral coordinates, at least one a unit, and $d'=1$ to arbitrary precision. We use the identity rotation except possibly at three. Locally at identity the formulas just need integral seed coordinates, even if $H=0$ there. In the global construction $H\ne0$.

* For $p\mid n$ with $p\ne3$, take $k=u=1$. Modulo $p$ the polynomial $d$ reduces to $cv/3$, with unit derivative, so Hensel lifting gives $d=1$. Also $X$ is a unit.
* At two for odd $n$ take $k=0$, $u=1$ and solve $nv^3=1$ by lifting. Then $d=1$.
* For $p\ge5$ prime to $n$, it suffices to obtain a nonzero sixth power $d\bmod p$ with $u=1$ and $v$ a unit. A common unit rescaling of $u,v$ then multiplies $d$ by a sixth power and lifts it to one. Primitivity is automatic here and for odd $n$ at two. For $5\le p<211$ the finite checks enumerate $c=1,3$ and every nonzero residue of $n$, testing the displayed formula for $3d$ over $k,v$.
* For $p\ge211$ prime to $n$, take $u=v=1$ and write $\lambda=n/c$. The polynomial $(3/n)d(k)$ is
$$
 \lambda k^4-2k^3+(1/\lambda-6\lambda)k^2+6(1-\lambda)k+3.
$$
It cannot be a cube over the algebraic closure by degree. On making it monic, a square would have to be $(k^2-k/\lambda-3)^2$, inconsistent with the linear term. Thus $w^6=d(k)$ is geometrically integral. Its smooth complete model has genus at most seven by Riemann–Hurwitz. The finite roots contribute at most $20$ to ramification and infinity contributes four. There are at most four geometric points above the finite roots, counting $\gcd(6,e)\le e$ above a root of multiplicity $e$, and two above infinity. The Hasse–Weil lower bound $p+1-14\sqrt p>6$ gives the required residue.

At three we use that the sixth powers of units are exactly $1+9\mathbb Z_3$, by lifting or the $3$-adic logarithm. We may rescale both $s,t$ by the same unit once $d'\equiv1\bmod9$.

* For $n\equiv1,2,7,8\bmod9$, respectively, take $u=1$ and $(k,v)=(0,1),(2,1),(1,-1),(0,-1)$. The seed is integral with $d\equiv1\bmod9$, as checked for all such residues modulo $27$.
* For $9\mid n$ take $k=u=1$. Now the integral polynomial $d$ reduces to $v$ modulo three, and $X$ is a unit. Lift $d=1$.
* Let $n=3q$ with $3\nmid q$. Take $u=v=1$ and $k=2$ if $q\equiv1\bmod3$, $k=1$ otherwise. The seed is integral, $H$ is a unit. The table gives $d'$ modulo nine at identity and at $h=j/3$, $(s,t)=(1,9)$ for $j=1,2$.

| $q\bmod9$ | identity | $j=1$ | $j=2$ |
|---:|---:|---:|---:|
| 1 | 1 | 7 | 4 |
| 2 | 7 | 1 | 4 |
| 4 | 4 | 1 | 7 |
| 5 | 4 | 7 | 1 |
| 7 | 7 | 4 | 1 |
| 8 | 1 | 4 | 7 |

To justify the table precision and integrality, let $R=3a=(qj^2-3Z)/H$, $W=b=(3d/j-Z)/H$, $A_0=81A=4R^3-27$. Then
$$
 E_0=9E=-3H+2qj^2 W^2-4R(Rd/j+ZW)
$$
by substitution (Lean lemma `localE`). Thus
$$
\begin{aligned}
 G&=1-A_0,& \delta_0&=\delta/9=8E_0+4(1+A_0)D,\\
 H'&=G^2H+9\delta_0,& D'&=(G^2+8A_0)D+4(1+A_0)E_0,\\
 Z'&=G^2 Z-3R\delta_0,& d'&=G(G^2d+j(3W-R)\delta_0).
\end{aligned}
$$
All right sides are integral at three and the residues depend only on $q\bmod9$. A unit multiplier gives primitivity since $v_3(n)=1$.

For a general unit class at a prime $p\mid m$, apply these local constructions to $n r^2$ and replace the resulting $v,h$ by $rv,rh$ at the original $n$. Use the original $c$ throughout. This is allowed since $r$ is a unit at these primes and is prime to three. All coordinates stay fixed and $d,d'$ are multiplied by $r$. At $p\nmid m$ it suffices to have a unit multiplier, so if $n$ itself is inadmissible at three, use the same substitution at three there as well.

## Global choices and removal of fixed prime factors

Choose integral $k,u,v$ close enough to these data simultaneously by CRT. At the identity places the required output conditions depend just on the seed before the unit rescaling. At the other place, if present, $H$ is a unit so the conditions persist under sufficiently close approximations of all parameters, including $h$. Require primitive seed at $S$ as well, which holds by the local choices. First take $k$ avoiding $kP=0$, then $u$ prime to all divisors of $kP$ outside $S$, then $v$ prime to all divisors of $ukP$ outside $S$. Take $|v|$ large of the appropriate sign for $d>0$ and $H\ne0$, possible by the leading terms of degrees five and four respectively. The seed is primitive everywhere. Outside $S$, a prime avoiding $uv$ sees $M_0$ a unit, one dividing $u$ sees $Y$ a unit, and one dividing $v$ sees $X$ a unit.

We must avoid fixed square factors even at bad primes of the rotation. **Choose $h$ a unit at every prime $p\mid d$ outside $S$**, with the prescribed approximation at three if needed, and avoiding the finite exceptional set over $\mathbb Q$. These choices are possible by weak approximation. At any such $p$, $H$ is a unit. Indeed if $p\mid uv$ then exactly one of $X,Y$ is zero modulo $p$, and otherwise $d=uv(M_0+kH)$ with $M_0$ a unit proves it. Hence all coefficients are integral at $p$. We have
$$
 b=-Z/H,\qquad a-b=M/H\ne0 \pmod p.
$$
The form $d'=G h(b-a)\delta\bmod p$ is nonzero. For $D\ne0\bmod p$, the $s^3t$ coefficient of $\delta$ is a unit. For $D=0\bmod p$, the equation $F=0$ gives $4b^3=1$ in the residue field, so
$$
 3E/H=6ab^2-2b^3-1=6b^2(a-b)\ne0 .
$$
Thus the $s^2t^2$ coefficient is a unit. Since $p>7$ we may choose $(s,t)$ modulo $p$ with $d'$ a unit and hence primitive output.

We next check separability and absence of common roots over an algebraic closure of $\mathbb Q$. At a projective zero $s=\pm\sqrt A\,t$ of $G$,
$$
 H'=\delta=8At^4(E\pm\sqrt A D)\ne0,\qquad
 L=h(b-a)H'\ne0
$$
because $E^2-AD^2=B^2-AC\ne0$. Also $Z'=-aH'$ and $D'^2=AH'^2$. Since $a\ne0,1$, none of $X',Y',Z'$ vanishes. Away from $G=0$ the coordinates cannot all vanish since $Z'+aH'=MG^2\ne0$. At $L=0$ we have $H'/G^2=-M/(b-a)\ne0$, $Z'=-bH'$, and
$$
 3D'^2=(4b^3-1)H'^2 .
$$
Since $b\ne0,1$ none of the three coordinates vanishes and $D'\ne0$ by rationality of $b$.

Finally $L$ has four distinct roots. Indeed the parameter $w=(s+\sqrt A\,t)/(s-\sqrt A\,t)$ identifies the complement of $G=0$ with the multiplicative group. The equation $H'/G^2=-M/(b-a)$ prescribes a constant for
$$
 2E'/G^2=(E+\sqrt A D)w^2+(E-\sqrt A D)w^{-2}.
$$
This gives a quadratic in $w^2$ with nonzero outer coefficients. At a double root the two summands would be equal, forcing $D'=0$, which was excluded. Hence $GL$ is separable.

Enlarge the finite set of primes by the divisors of $d$ and all bad primes of these forms. Outside the enlarged set the coefficients are integral, $GL$ has simple projective roots, and none of them is a root of $X'Y'Z'$, by clearing denominators and excluding the resultants. Any primitive input gives primitive output there, since a common coordinate divisor would also divide $GL$. For the remaining bad primes outside $S$ not dividing $d$, the identity rotation suffices by primitivity of the seed and $d$ being a unit. Thus we can impose a single congruence class on the pair $(s,t)$ such that at all primes of the enlarged set the output is integral and primitive, $d'$ is a unit with the desired congruence, and $(s,t)$ is primitive locally. This only uses continuity at the chosen local inputs, allowing denominators in the fixed coefficients.

## Elementary squarefree sieve

Take integer pairs in $T\mathcal B$ for a small fixed rectangle $\mathcal B$ about $(1,0)$, where $T$ is large. Since $d>0$, after shrinking the rectangle we have
$$
 d'\asymp T^6,\qquad \max(|X'|,|Y'|,|Z'|)\ll T^4.
$$
At each prime $p$ outside the enlarged set exclude pairs with both coordinates divisible by $p$ or $p^2\mid d'$. The excluded fraction is at most $7/p^2$ since there are at most six projective roots modulo $p^2$ by simple lifting. For fixed $Y$ the sieve through $p\le Y$ therefore leaves asymptotically a positive proportion by CRT, bounded below independently of $Y$.

The contribution from common prime divisors exceeding $Y$ is $O(T^2/Y+T\log T)$. For primitive pairs and $p>Y$ outside the enlarged set, if $p^2\mid d'$ then $p^2$ divides one of $G,L$ and $p\ll T^2$ by their degrees and fixed denominators. Each projective root modulo $p^2$ imposes a lattice of determinant $p^2$. Two nonparallel points of this lattice in our box have determinant of magnitude at least $p^2$, so their projective angles are separated by $\gg p^2/T^2$. Each direction contains at most two primitive points. The contribution is therefore at most
$$
 \ll\sum_{Y<p\ll T^2}(1+T^2/p^2)\ll T^2/\log T+T^2/Y
$$
by the elementary prime counting upper bound. Taking $Y$ large and then $T$ large leaves $\gg T^2$ pairs.

To count distinct $d'$, clear fixed denominators of $G,L$. For each $d'$ the resulting integer value of the quadratic is a signed divisor of a fixed constant times $d'$, hence has $T^{o(1)}$ possibilities by the divisor bound. For any fixed nonzero such value there are at most $T^{o(1)}$ input pairs in the box. If $A$ is a square, this is another divisor bound for two independent linear factors. Otherwise multiply $s+t\sqrt A$ by a fixed integer to obtain an algebraic integer in a fixed quadratic field with prescribed nonzero norm $N\ll T^2$ in magnitude. Its principal ideal divides $(N)$, so there are at most $\tau(|N|)^2$ ideal choices by prime factorization. For each, the generators in the box differ by units, giving $O(\log T)$ possibilities by the quadratic unit theorem. Indeed both archimedean absolute values are $O(T)$ and $\gg 1/T$ in the real case, and the imaginary case has only finitely many units.

Taking $T$ a sufficiently small fixed multiple of $X^{1/6}$ proves the claimed bound with $d_*=d'$.
