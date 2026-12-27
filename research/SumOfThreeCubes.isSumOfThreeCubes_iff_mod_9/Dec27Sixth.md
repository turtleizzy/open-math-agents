# A diagonal family with an exact local test

Put $t=n^2(11340m)^3$, $u=1-114^3t^2$, $v=2268t$ for $n,m\in\mathbb Z$. The integers $u,v$ are relatively prime. Use the lattice
$$
 X=-u^2 B-vR,\qquad Y=-u^2 B+vR,\qquad Z=uR+v^2 B .
$$
It lies in the plane $(v^3+u^3)X+(v^3-u^3)Y+2u^2vZ=0$. The [identity](Dec27SixthPlane.lean) on this lattice gives
$$
 X^3+Y^3+Z^3=(uR-v^2B)^3+2(v^6-u^6)B^3 .                    \tag{1}
$$

**Theorem.** For each integer $m$, equation (1) with right side equal to $n$ has a solution in $R,B\in\mathbb Z_p$ for every $p\ge5$ not dividing $n$. If $n$ is cube-free, there are solutions over $\mathbb R$ and every $\mathbb Z_p$ if and only if

* $4\nmid n$ and $n$ modulo nine is one of $1,2,3,6,7,8$,
* $2$ is a cube modulo every prime $p\ge5$ dividing $n$.

This is [all_iff](Dec27SixthTest.lean) in Lean. The forward construction also works without the cube-free assumption under the same conditions. When $n\ne0$ varying positive $m$ gives infinitely many distinct primitive directions, since $|v|$ is strictly increasing and the pairs are coprime. For example $7$ is excluded by the second condition, though $7=2^3+(-1)^3+0^3$. The test concerns this particular choice of plane and lattice.

## Controlling seven directions at once

The point is to ensure that $n$ is a cube at every prime dividing $u(v^6-u^6)$. This uses the following [field calculation](Dec27SixthTrace.lean). Put $k=-114$ and $P(y)=y^3-3ky$. For $r^3=1$ one can solve $P(y)=2268r$. Take $y=6$ at $r=1$ and $y=12+18r$ if $r^2+r+1=0$. Oddness gives the rest of the sixth roots of unity. At $r=0$ take $y=0$.

If $u=0$ or $u^6=v^6$ in the field, then $t\ne0$, and in either case $u=P(y)t$ for a suitable $y$. Thus $w=1/t$ satisfies $w^2-P(y)w+k^3=0$. Now
$$
 (w+ky)^3-w(y^2-k)^3=(w+y^3)(w^2-P(y)w+k^3).
$$
If $y^2=k$, the quadratic is $(w+y^3)^2$. In all cases $w$ and hence $t$ are cubes. Since $nt=(11340nm)^3$, this proves the desired assertion modulo the prime.

## Lifting and necessity

If $u$ is a unit, set $x=uR-v^2B$. Above unit targets with $p\ge11$, a nonsingular binary cubic represents the target modulo $p$ and gives a smooth point, by [finite-field surjectivity and lifting](ResidualPadic.lean). If $v^6=u^6$ modulo the prime, lift $x^3=n$ with $B=0$ instead. At a prime of $u$ take $R=0$ and lift $(v^6-2u^6)B^3=n$, which works by the same cube condition. The [supply proof](Dec27SixthSupply.lean) also covers five and seven directly.

If $p\mid n$, then $u=1,v=0$ modulo $p$. At $p\ge5$ a cube root of $2$ now gives a smooth point with $B=1$. Conversely, in the absence of such a root the equation forces $R=B=0$ modulo $p$, giving $p^3\mid n$.

At two and three the coefficients $u,v$ reduce to $1,0$ even modulo $p^3$. Thus the value reduces to $R^3-2B^3$. At two a multiple of four is automatically zero modulo eight. At three a multiple of nine is automatically zero modulo 27, and (1) excludes $4,5$ modulo nine. The [small-prime lifts](Dec27SixthSmall.lean) give actual solutions at the remaining classes. See the [converse tests](Dec27SixthSmallTest.lean) and the [combined proof](Dec27SixthTest.lean).

Finding an integral point on such a plane would give a triple immediately. Even for levels passing the test this global implication has not been established.
