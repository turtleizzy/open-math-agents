# A single integral coordinate and a prime-power denominator

Fix a nonzero integer $M$. Among the rational solutions $u^3+v^3=M$, only finitely many have reduced common denominator $P=p^e$, for a prime $p>3$ and $e\ge1$. They can be found from the integral points on the single Mordell curve $V^2=U^3-432M^2$ and a finite elementary branch. Both the prime and its exponent can vary.

Write $u=X/P$, $v=Y/P$, choosing the order so that $p\nmid X$. Set $L=X+Y$ and $Q=X^2-XY+Y^2$. Then $LQ=P^3M$ and $Q>0$.

- If $p\mid L$ then $Q\equiv3X^2\bmod p$ is a unit. Hence $L=P^3d$ for $dQ=M$. In particular $P^6\le L^2\le4Q\le4|M|$. Both $X$ and $Y$ are bounded by $Q\le |M|$, using $4Q=3X^2+(X-2Y)^2$ and the symmetric formula.
- If $p\nmid L$, then $Q=P^3k$ with $k\ge1$ and $Lk=M$. The identity $4Q=L^2+3(X-Y)^2$ gives the integral Mordell point
  \[
  U=12kP,\qquad V=36k(X-Y),\qquad V^2=U^3-432M^2.
  \]
  It satisfies $U\ge12P$. Conversely, given such an integral Mordell point one can test every positive $k\mid |M|$, set $P=U/(12k)$, $L=M/k$, $S=V/(36k)$, and test $X=(L+S)/2$, $Y=(L-S)/2$ for integrality, reducedness, and the original equation. The finite candidate list follows already from Mordell's classical theorem on integral points on this curve. [Kernel-checked split, height, and Mordell identity](PrimePowerCoordinateSlice.lean) · [Stark's effective Mordell bound, Theorem 1](https://matwbn.icm.edu.pl/ksiazki/aa/aa24/aa2433.pdf#page=1)

Consequently for fixed $n$ and $w\in\mathbb Z$ with $M=n-w^3\ne0$, only finitely many prime powers can be the reduced common denominator of a triple $(u,v,w)$ at target $n$, with no restriction on the heights of $u$ and $v$. This includes every fixed $w$ when $n$ is a noncube. The case $M=0$ has $u=-v$ and allows arbitrary denominators. For a prime-power denominator, even without fixing $w$, a bound $H$ on both $|X/P|$ and $|Y/P|$ forces $P\le3H^2$ for $H\ge1$ and $M\ne0$. Indeed $Q\le3H^2P^2$, while $|L|\le2HP$. If $P>3H^2$, each is smaller than $P^3$ and neither can absorb that factor.

## Effective dependence on the slice and the complementary cofactor

Pasten's preprint gives the bound $\log\max(|U|,|V|)\ll |a|^{1/2}\log^4(2|a|)$ for integral points of $V^2=U^3+a$ with $a\ne0$. Combined with the elementary alternative $P^6\le4|M|$, this yields the effective bound
\[
 \log P\ll |M|\log^4(2|M|).
\]
Thus along any sequence of primitive solutions of a fixed noncube $n$ with an integral coordinate $w$ and prime-power denominators $P\to\infty$, one must have
\[
 |w|\gg_n \frac{(\log P)^{1/3}}{(\log\log P)^{4/3}} .
\]
For example, to invert the first estimate either $|M|\ge\log P$ or $\log(2|M|)\ll\log\log P$. Applying Stark's earlier theorem in place of the recent preprint already gives an effective estimate $\log P\ll_\epsilon |M|^{2+\epsilon}$ and the same qualitative finiteness. [Pasten, Theorem 1.1, preprint v2](https://arxiv.org/pdf/2608.23559#page=2) · [Stark, Theorem 1](https://matwbn.icm.edu.pl/ksiazki/aa/aa24/aa2433.pdf#page=1)

More generally write a reduced common denominator on a fixed slice $u^3+v^3=M\ne0$ as $D=P s$, where $P=p^{v_p(D)}$ and $p>3$. Apply the split to $X^3+Y^3=P^3(Ms^3)$. If $P^6>4|M|s^3$, the integral Mordell parameter is $a=-432M^2s^6$, whose radical is at most $6\,\mathrm{rad}(|M|)s$. Pasten's radical bound in Theorem 1.4 then gives
\[
 \log P\ll_M s\log^4(2s).
\]
The complementary elementary branch satisfies this bound as well. Consequently $s\gg_M\log P/(\log\log P)^4$ for large $P$. Even discarding all quantitative external estimates, $s$ must leave every bounded interval as $P\to\infty$, by applying the classical fixed-$M$ finiteness result to finitely many targets $Ms^3$. [Pasten, Theorem 1.4, preprint v2](https://arxiv.org/pdf/2608.23559#page=2)

The Lean theorem proves the exact assertion $P^6\le4|M|$ or the existence of an integral Mordell point with $P\mid U$, $12P\le U$. The integral-point finiteness theorem and its effective estimates enter as external results. Neither finiteness on a slice nor growth of $w$ decides existence on all slices of a prescribed $n$.

## Fixed radial planes with a rational flex

Choose saturated integral plane coordinates $(u,h)$ so that the rational flex direction is $h=0$. The restricted ternary cube sum is then the binary form $h(Au^2+Buh+Ch^2)$, with $A\ne0$ and $\Delta=B^2-4AC\ne0$ on a nonsingular plane section. At nonzero target $n$ an exact denominator $P=p^e$ gives $hQ=nP^3$, where $Q=Au^2+Buh+Ch^2$ and the integer numerators $u,h$ are primitive at $p$. For $p\nmid A$, at most one factor is a $p$-multiple. The identity $(2Au+Bh)^2=4AQ+\Delta h^2$ gives two alternatives.

- If $p\mid h$, then $h=P^3d$, $Q=k$ and $dk=n$. Put $\gamma=\Delta d^2$. Then $U=\gamma P^2$, $V=\gamma(2Au+Bh)$ give $V^2=U^3+4Ak\gamma^2$. The finitely many nonzero divisors $d\mid n$ give finitely many Mordell curves with nonzero constants.
- If $p\nmid h$, then $Q=P^3k$ and $hk=n$. Now $U=4AkP$, $V=4Ak(2Au+Bh)$ satisfy $V^2=U^3+16A^2\Delta n^2$, independently of $h$.

Thus this fixed radial plane has only finitely many rational points with prime-power denominator at target $n$. For the finitely many $p\mid A$ use Siegel's theorem on $S$-integral points on this fixed affine genus-one curve with $S$ consisting of these primes. For good $p$, the finite list of nonzero divisors and the integral Mordell points bound $P,h,u$ in the two branches. A common factor of $u,h$ away from $p$ causes no change. [Kernel-checked component identities](RadialPrimePowerSlice.lean)
