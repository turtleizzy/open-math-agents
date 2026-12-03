# When an ambiguous Cardano ideal supplies a triple at level 6p

For a prime $p\ge29$, an ordered monic line at the prescribed level $n=6p$ has an ordinary integer root with a conjugation-invariant principal Cardano ideal precisely when one of the following four equalities holds for an integer $j$:

$$p=36j^3-6j\pm1,\qquad p=36j^3+12j\pm1.$$

Each equality supplies the original integer triple explicitly. Take $T=6j$ and select $(r,v)=(1,1),(-1,-1),(1,-2),(-1,2)$ respectively, in the displayed order with the plus sign first. The coordinates are $(T-r,T-v,r+v-T)$. For instance $p=47$ gives $282=7^3+4^3-5^3$. The four images avoid both $7$ and $-7$ modulo $29$. Among $p\le X$ there are $O(X^{1/3})$ passing primes, since any such parameter has $|j|\ll X^{1/3}$. This classifies the conjugation-invariant ideals on this pencil. A line with a principal Cardano cube-root ideal can also have unequal conjugate ideals. [Earlier ideal criterion](monic_line_mirror.md) · [Lean arithmetic checks](MonicAmbiguousSixPrime.lean)

## The ideal condition

Write $u=rv\ne0$, $c=2u$, $A=n-3u(r+v)$, and $\eta=(A+\sqrt{A^2-4c^3})/2$ in its quadratic field or split quadratic algebra. Assume the discriminant is nonzero, and use the maximal order. Then $\eta\bar\eta=c^3$. For any finite set $S$ of rational primes, $(\eta)=(\bar\eta)$ after inverting $S$ exactly when $\eta/\bar\eta$ is an $S$-unit. Its norm is one, so integrality away from $S$ of its trace $A^2/c^3-2$ is necessary and sufficient, by the monic quadratic for this element and its inverse. The criterion is therefore $3v_\ell(c)\le2v_\ell(A)$ for each $\ell\notin S$. This implies $v_\ell(u)\le v_\ell(n)$ outside $S$, using $n=A+3u(r+v)$. If $S$ is empty it demands $u\mid n$. In every odd level $A$ is odd, since $rv(r+v)$ is even, while $c$ is even. Consequently literal conjugation-invariance never occurs globally on an odd level. If a cube-root ideal exists, invariance of its ideal cube is equivalent to invariance of the ideal, by unique factorization of ideals. Invariance of the *ideal class* has a different meaning. Conjugation inverts quadratic ideal classes, so a class of order dividing three is conjugation-invariant exactly when it is already trivial.

At an integral root $T$ of $T^3-3cT=A$, put $V=T^2/c$. Then $A^2/c^3=V(V-3)^2$. This value is an integer exactly when $V$ is an integer, by the rational-root theorem for its monic cubic. Thus on a passing line global ideal invariance reduces to $2rv\mid T^2$. In particular $u\mid n$ also follows directly from the level equation.

## Exhaustion at 6p

An integer triple at $6p$, with $p>3$, has all three coordinates in the same nonzero class modulo three, since its three cube residues modulo nine must sum to $3$ or $6$. Thus $3\mid T$, $r\equiv v\not\equiv0\pmod3$ and $u\equiv1\pmod3$. Also $2\mid T$ by reducing the cube sum modulo two. Combining $u\mid 6p$ and $3\nmid u$ gives $|u|\mid2p$.

Suppose $p\mid u$. Then $p\mid T$ since $2u\mid T^2$. We have $|r+v|\le |u|+1$ for nonzero integral $r,v$, by $(|r|-1)(|v|-1)\ge0$. Thus $y=|T|$ satisfies

$$y^3\le6p+12py+6p(2p+1).$$

For $y\ge p\ge29$, the right side is at most $25y^2$, a contradiction. Hence $T=0$. The level equation forces $u(r+v)=2p$, so $|r+v|\le2$. One of $r,v$ is a multiple of $p$ of absolute value at least $p$, and its partner has absolute value at most two since $|u|\le2p$. This gives $|r+v|\ge p-2>2$. It follows that $p\nmid u$. Now $|u|\mid2$ and $u\equiv1\pmod3$ force $u=1$ or $u=-2$. For $u=1$ the sum $r+v$ is $\pm2$, and for $u=-2$ the sum is $\pm1$. Substituting $T=6j$ gives the four cubics. Conversely the choices in the first paragraph verify the level and $2rv\mid T^2$. At the resulting hard levels the discriminant is nonzero, since $Q=A^2-32u^3\equiv1\pmod3$.

## Localizing a fixed set of primes

At each fixed noncube level $n$, only finitely many successful lines can have $(\eta)$ conjugation-invariant after inverting a fixed finite $S$. For an integer $a\ne0$, let $[a]_S$ be its positive $S$-part. In fact every successful line satisfies, for each $\epsilon>0$,

$$[u]_S\ll_{n,S,\epsilon}|u|^{2/3+\epsilon},\qquad
 \frac{|u|}{[u]_S}\gg_{n,S,\epsilon}|u|^{1/3-\epsilon}.$$

For a root, $u\mid T^3-n$ and $|T|\ll_n |u|^{2/3}$, by the cubic and $|r+v|\le |u|+1$. For the latter bound, either $T^2\le12|u|$, or $6|u||T|<|T|^3/2$ and the remaining terms bound $|T|^3\ll_n |u|^2$. Apply Bugeaud–Evertse–Győry's Theorem 2.1(i) to the separable polynomial $X^3-n$. The value never vanishes for integer $T$ at this noncube level. It gives $[T^3-n]_S\ll_{n,S,\delta}|T^3-n|^{1/3+\delta}$ for every $\delta>0$. Take $\delta=\epsilon/2$; the case $S=\varnothing$ is immediate. But conjugation-invariance forces $|u|/[u]_S\le|n|$, bounding $u$ ineffectively. A bounded nonzero $u$ allows only finitely many signed pairs $r,v$ and roots. This limitation concerns ordinary successful lines; candidate quadratic fields alone need not be finite. [Bugeaud, Evertse and Győry, Theorem 2.1(i)](https://arxiv.org/pdf/1708.08290#page=3)
