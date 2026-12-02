# Combining rational points with the same coordinate sum

Let $n,s$ be integers and put $S=2s$ and $h=(s^3-n)/3$. On $x+y+z=s$, the three-cube equation becomes
\[
 u+v+w=S,\qquad uvw=h,\qquad (u,v,w)=(s-x,s-y,s-z).
\]
A rational triple integral at 3 forces $h$ to be integral. This holds on an integral sum plane containing two rational points of coprime denominators. In the arithmetic results assume $h\in\mathbb Z$ and $h(S^3-27h)\ne0$.

## Elliptic divisibility on the sum plane

The plane cubic $C$ has three rational points at infinity, all flexes. For example, the tangent at $O=[1:-1:0:0]$ in the original $[x:y:z:D]$ coordinates is $z=sD$. Substitution leaves $(s^3-n)D^3=0$. The infinity line contains the three flexes, so they form a subgroup of order three on taking one as origin.

The functions $(-h/u,hv/u)$ give a Weierstrass model
\[
 y_0^2+Sx_0y_0+hy_0=x_0^3.
\]
The inverse on the affine open is $u=-h/x_0,\ v=-y_0/x_0,\ w=x_0^2/y_0$. Cyclic permutation of the three coordinates has no fixed point on a smooth fiber. The affine fixed-point condition is $u=v=w$, giving $S^3=27h$, and the three points at infinity are permuted. Thus the permutation acts by translation by a boundary point of order three. Any automorphism with a nontrivial origin-fixing part has a geometric fixed point, since one minus that part is a nonzero endomorphism.

The cyclic quotient has affine coordinates
\[
 X=-(uv+vw+wu),\qquad Y=u^2v+v^2w+w^2u.
\]
They satisfy
\[
 Y^2+SXY+3hY=X^3-6ShX-S^3h-9h^2.
\]
The coordinate $X$ determines the unordered roots of $T^3-ST^2-XT-h$. The opposite cyclic order has a different $Y$ at a general point, since the difference is the Vandermonde product up to sign. The map thus has degree three. The target discriminant is $h(S^3-27h)^3$. The coordinate $X$ has a pole at each flex and no other poles, as one sees from its quadratic numerator on the infinity line. Consequently the map extends to an isogeny $\phi$ with exactly this boundary kernel.

Let $d>0$ be the least common denominator of a rational affine triple. Write $U=du,V=dv,W=dw$. At every prime $p\mid d$, the three scaled coordinates are primitive, their sum vanishes modulo $p$, and their product $hd^3$ vanishes modulo $p$. Exactly one vanishes modulo $p$ and the other two are nonzero opposites. The numerator $UV+VW+WU$ is a unit modulo $p$, proving that the reduced denominator of $X$ is exactly $d^2$. Lean checks this identity at all primes, both curve equations, and the example below. [SumPlaneComposition.lean](SumPlaneComposition.lean)

For a nontorsion point $R$, let $d_k$ be the denominator of the affine triple representing $kR$. Strong divisibility on the integral quotient model gives
\[
 \gcd(d_m,d_k)=d_{\gcd(m,k)}.
\]
Boundary translations preserve all these denominators. Suppose two rational points have coprime denominators and their images generate a rank-one torsion-free subgroup of the quotient. Write their images $mG,kG$, where $\gcd(m,k)=1$, and choose $am+bk=1$. The same combination of the original points lifts $G$, and its denominator is one by strong divisibility. [Streng, §§1–2](https://msp.org/ant/2008/2-2/ant-v2-n2-p04-p.pdf)

There is also a single-point test. Suppose $P$ has exact denominator $p$ for a prime $p$ and equals $pR$ up to a boundary translation. Then $R$ is integral. The elliptic formal subgroup filtration gives $d(R)\mid p$. If $d(R)=p$, the formal parameter of $\phi(R)$ has valuation one at $p$. The multiplication series $[p](t)=pt+O(t^2)$ has valuation at least two there, contrary to the exact denominator of $P$. The test requires a rational division point. The formal-subgroup argument applies to points of finite order as well. [Streng, §2](https://msp.org/ant/2008/2-2/ant-v2-n2-p04-p.pdf)

## Coprime denominators on a fiber without an integral point

At $n=250$ the following rational triples share the integral sum $s=4$:
\[
 (7,-23,24)/2,\qquad (43,11,-42)/3.
\]
An integral triple with this sum would give signed divisors of $62$ summing to $8$ with product $-62$. Their absolute values would be a permutation of $(1,1,62)$ or $(1,2,31)$. Neither admits such signs. The two rational triples give locally integral points at every prime on this smooth sum plane. The exclusion concerns this coordinate sum only.

The binary curve $a^3+b^3=163$ also contains $(11,-3)/2$ and $(17,-8)/3$. For an integer point, $t=a+b>0$ would divide $163$ and satisfy $t^3\le652$, hence $t=1$. This would require $(a-b)^2=217$.

At $n=114$ the denominator-two triple $(-55648340,-14232281,55956937)/2$ has $s=-6961842$. The corresponding $|h|$ equals $2\cdot308597\cdot69880621\cdot2607791$. Two denominator-three triples $(-36,19,35)/3$ and $(-2555,-1026,2609)/3$ have $s=6,-324$. None of the three planes admits an integer triple. The first admits no exact denominator-three triple, and the other two admit no exact denominator-two triple. For prime $d=2,3$, exactly one of $U,V,W$ is divisible by $d$ and hence equals $d^3 k$ for a signed divisor $k\mid h$. The remaining two are roots of $T^2-(Sd-d^3k)T+h/k$. This finite divisor test also works for $d=1$. These checks concern the indicated three sums only.

## The generic fiber and quadratic extensions

Fix a nonzero rational noncube $n$ and put $K=\mathbb Q(\zeta_3)(s)$. The group of the generic sum fiber over $K$ consists precisely of the three boundary flexes.

Over the algebraic closure of the constant field, blowing up the three distinct base points of the sum pencil on the smooth cubic surface gives a rational elliptic surface of Picard rank $10$. The base points form a reduced intersection of $D=0$, $x+y+z=0$, and the cubic surface. The discriminant $h^3(S^3-27h)=h^3(9n-s^3)$ has three zeros of order three at $s^3=n$ and three simple zeros at $s^3=9n$. The former fibers are triangles of lines and the latter are nodal. Infinity is the smooth Fermat cubic. The Shioda–Tate formula gives geometric Mordell–Weil rank $10-2-3(3-1)=2$. [Shioda, *On the Mordell–Weil lattices*](https://doi.org/10.14992/00009994)

For a nonidentity torsion section $P$, the height formula gives $0=2+2(P\cdot O)-\sum_v c_v$. Only the three triangles contribute, with $0$ on an identity component or $2/3$ on another component. Every such $P$ therefore meets a nonidentity component of every triangle. The torsion injects into the component group of one triangle and has order three, attained by the boundary flexes. [Shioda, Theorem 8.6](https://doi.org/10.14992/00009994)

Take $O=[1:-1:0:0]$, choose $\alpha^3=n$, and consider the three sections $P_j$ on the lines $x=-\zeta_3 y,\ z=\alpha\zeta_3^j D$. The expression $x+y+z=(1-\zeta_3)y+\alpha\zeta_3^jD$ shows they are sections. On the generic fiber these three points are collinear, so their sum is $O$. At $s=\alpha$, the point $P_0=(0,0,\alpha)$ lies only on the component $z=sD$, which also contains $O$. The height calculation implies that $P_0$ has infinite order. The cubic Galois group over $\mathbb Q(\zeta_3)$ cycles the sections. Their nonzero, trace-zero rational span is the two-dimensional irreducible representation of the cyclic group and exhausts the geometric rank. This proves the assertion about $K$.

Over any quadratic extension of $K$, an affine point $P$ and its conjugate $P'$ differ only by a permutation of the original coordinates. Indeed $P+P'$ is a boundary point, so $\phi(P')=-\phi(P)$ and their $X$-coordinates coincide. The two triples $(u,v,w)$ have the same elementary symmetric functions. Thus a degree-two base change of the sum parameter gives the same primitive denominator at both points of every smooth split rational specialization where the points are affine. Higher-degree multisections and unrelated points on special fibers remain possible. The geometric and formal-group arguments are outside the Lean kernel.

## A bound for all prime powers on one plane

Fix the integral coordinate sum $s$ and the target $m$, and suppose $3h=s^3-m$ with $h$ a nonzero integer. A point with exact denominator $d=p^e$ on this plane has integral pair sums after clearing $d$. Two of these pair sums are units modulo $p$, since their total is $2sd$ and at least one is a unit. Write the pair sums in the resulting order as $a,b,kd^3$. Their product is $hd^3$, so $abk=h$ and $kd^3-2sd+(a+b)=0$. In particular $d^2\le 4|s|$ or $d^3\le4|h|$. This bounds all such denominators on this plane independently of the coordinate sizes. If two distinct signed roots $d,e$ occur for the same $a,b,k$, the third root is $-(d+e)$. Whenever $d+e$ is nonzero and divides $a$, it also divides $b$ and the third point represents $m$ integrally. [Prime-power divisor and height bounds](SumPlanePrimePowers.lean) · [Third point](SumPlanePrimeDirections.lean)
