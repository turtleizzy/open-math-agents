# Which index factors can give an integer root at a fixed level?

Fix $n\in\mathbb Z$ and set $u=rv$, $A=n-3u(r+v)$, $Q=A^2-32u^3=d m^2>0$, with $d$ positive squarefree and $m>0$. Suppose $T^3-6uT=A$. Set $x=T-r$, $y=T-v$, $z=r+v-T$ and $w=x+y=2T-r-v$. The earlier index test gives $a=T^2-2u>0$, $b=m/a\in\mathbb Z_{>0}$ and $q=T^2-8u=db^2$. Thus $d b^3\le4m$, and $b=1$ whenever $m<2d$. [Exact index theorem](MonicDirectionIndex.md)

## A finite construction with prescribed residual squareclass

Choose a noncube level $n$, a positive squarefree integer $d$ and an integer $b>0$, and put $q=d b^2$. The following gives every ordered integer triple at this $n$ having $T^2-8rv=q$, with the order determined by the chosen complementary pair sums.

1. Take the signed divisors $u$ of the nonzero integer $n^2-q^3$.
2. For each square $q+8u=T^2$, test both signs of $T$ and retain integer $w=(T^3-n)/(3u)$.
3. If $(2T-w)^2-4u=j^2$ is a square, put $r=(2T-w+j)/2$ and $v=(2T-w-j)/2$. Return $(T-r,T-v,r+v-T)$, including the order with $r,v$ exchanged. The congruence of the two squares modulo four ensures the two halves are integers.

Indeed $n=T^3-3uw$ and $q=T^2-8u$, whence $n^2\equiv T^6\equiv q^3\pmod u$. With $u=0$ we would have $n=T^3$, and $n^2=q^3$ would also force $|n|$ to be a cube. Conversely the last square gives $r+v=2T-w$ and $rv=u$; direct substitution recovers the stated level. The other two factors are $a=(q+3T^2)/4>0$ and $m=ba$, so a requested range for $m$ is an explicit final check. At a prescribed $n,d$ and $m/d\le K$, one needs only $b\le(4K)^{1/3}$. This leaves $O_{K,\epsilon}((|n|+d)^\epsilon)$ divisor candidates for fixed $K$ and every $\epsilon>0$. This counts candidates once the integers are factored. The parameter $d$ is unbounded as the level is held fixed. [Lean reconstruction equivalence](MonicDirectionIndexFactors.lean)

## The primes of the index

The exact norm identity is $4a=3T^2+d b^2$. If $g=\gcd(T,b)$, then $g^2\mid8u$ and $g^2\mid8n$. For a prime $p>3$ inert in $\mathbb Q(\sqrt{-3d})$, divide the norm identity by $p^{2s}$ with $s=\min(v_p(T),v_p(b))$. At least one of the resulting two variables is a unit, and $3X^2+dY^2$ is anisotropic modulo $p$. Consequently $v_p(a)=2s\le2\lfloor v_p(n)/2\rfloor$. Here and below $v_p(0)=+\infty$ where it occurs in a minimum. If $p>3$ ramifies (equivalently $p\mid d$), the two terms have valuations of opposite parity. Both $4a=3T^2+db^2$ and $8u=T^2-db^2$ then have valuation $e=\min(2v_p(T),1+2v_p(b))$. Since $p^e\mid T^3$ we get $e\le v_p(n)$.

In particular let $I$ be the product of the prime powers $p^{v_p(m)}$ for all nonsplit $p\nmid6n$ dividing $m$. Then $I\mid b$, $dI^3\le4m$ and $2|rv|I\le m$, since $a\ge2|rv|$. If $n$ is squarefree, include also every inert $p>3$ dividing $n$ in $I$. In the critical case $b=1$, at every level $n$ all primes $p>3$ dividing $m$ and coprime to $d$ split. For a ramified $p>3$ dividing $m$ its exponent in $m$ is at most $v_p(n)$. The Lean module verifies the norm identity, primitive gcd divisibility, residual square test, and the implication that an inert $p>3$ dividing $a$ forces $p^2\mid n$. The full prime power statements follow by the valuations above. [Lean checks](MonicDirectionIndexFactors.lean)

## Gaps near the critical diagonal and its outer boundary

Fix $n$ such that neither $n$ nor $4n$ is an integer cube. This includes every hard level $n\equiv\pm3\pmod9$. For all sufficiently large successful $m$ in the $b=1$ branch,

$$
 |m-d|\gg_n m^{3/4}\frac{(\log m)^{1/5}}{(\log\log m)^{4/5}},
 \qquad
 4m-d\gg_n m^{2/3}\frac{(\log m)^{4/15}}{(\log\log m)^{16/15}}.
$$

To see the contribution of any pair sum, permute the coordinates and put $w=x+y\ne0$. The integers $X=-12wz$ and $Y=36w^2(x-y)$ satisfy

$$
 Y^2=X^3+K,\qquad K=432w^3(4n-w^3)\ne0.
$$

Let $K_{(2)}=\prod_p p^{\min(2,v_p(K))}$. It satisfies $K_{(2)}\ll \operatorname{rad}(|w|)^2|4n-w^3|\ll_n |w|^5$, and $|K|\ll_n |w|^6$. Pasten's 2026 preprint, Theorem 1.3, bounds $\log\max(2,|X|,|Y|)$ by $O_n(|w|^{5/2}\log^4(2|w|))$. The original coordinates have size $O(1+|X|+|Y|+|w|)$ and $m=T^2-2rv$ is quadratic in those coordinates. It follows that every such pair sum satisfies

$$
 |w|\gg_n \frac{(\log m)^{2/5}}{(\log\log m)^{8/5}}
$$

for large $m$. For the inversion, if $|w|\ge\log m$ the bound is immediate; otherwise $\log(2|w|)\ll\log\log m$. Even without a uniform height theorem, finiteness of integral points on each of the displayed nonsingular Mordell curves shows that every pair sum tends to infinity in absolute value as $m$ tends to infinity. [Pasten, Theorem 1.3](https://arxiv.org/pdf/2608.23559#page=2)

For the first gap, $m-d=6u$. If $|u|>m/40$ the assertion follows for large $m$. Otherwise $T^2=m+2u\ge19m/20$. Write $L=\min(|r|,|v|)$, which is positive since $n$ is a noncube. Then

$$
 |T|^3\le |n|+6|u||T|+3|u|(|r|+|v|)\le |n|+6|u||T|+6u^2/L.
$$

For large $m$ the first two terms are each at most $|T|^3/4$. Hence $|u|\gg m^{3/4}\sqrt L$. Both $r$ and $v$ are pair sums, giving the claim. For the second gap, $4m-d=3T^2$. The range $T^2>m/2$ gives the claim directly. Otherwise $|u|=|m-T^2|/2\ge m/4$ and $|T|^3+|n|\ge3|u||w|$. For large $m$ we get $T^2\gg(m|w|)^{2/3}$, giving the result. Qualitatively the strips $|m-d|\le C m^{3/4}$ and $4m-d\le C m^{2/3}$ contain only finitely many successful lines on each such fixed level for each fixed $C$. The estimates still allow unbounded successful indices elsewhere in the critical region. [Algebraic identities](MonicDirectionIndexFactors.lean)
