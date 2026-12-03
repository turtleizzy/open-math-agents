# Counting the unbounded cusp of the three-cube level

Fix $0<\theta<1$ and $\eta>0$. Suppose that $X/2<n\le X$ is cubefree, $n=x^3+y^3+z^3$, $|z|=\min(|x|,|y|,|z|)$ and $|x|=\max(|x|,|y|,|z|)$. Count all triples satisfying
$$
 2X^{1/3}\le |z|\le X^\theta,\qquad |x|\ge X^\eta |z|.
$$
Their total number across these levels is
$$
 \ll_{\eta,\theta}(1+\log X)^2
   \big(X^{1-\eta/2}+X^{\theta-\eta/3}\big).
$$
In particular, even before restriction to a progression, the extreme cusp discards only $o(X/m)$ targets for every $m=X^{o(1)}$. This complements the congruence-restricted count in the central region. It gives a height barrier only when combined with that count and a surviving supply of cubefree targets. [Earlier height estimates and the progression](split_ruling_height_barriers.md)

Put $u=|z|$, $a=|x+y|$, $w=|x-y|$. Since $u^3\ge 8X$, the signs of $x+y$ and $z$ differ and $a\ge1$. As $x^3+y^3$ has magnitude comparable with $u^3$, and $x^2-xy+y^2\asymp x^2$, one gets
$$
 a\asymp u^3/|x|^2,\qquad w\asymp |x|.
$$
The second estimate follows from $a\ll uX^{-2\eta}$ and the triangle inequality applied to $2x=(x+y)+(x-y)$. Split $a\in[A,2A)$ and $u\in[U,2U)$ into dyadic blocks, with $A,U$ positive powers of two. Write $K=(U/A)^{1/2}\asymp |x|/u$, so $K\gg X^\eta$. The midpoint identity implies
$$
 |a(a^2+3w^2)-4u^3|\le 4X.
$$
For $f(s)=\sqrt{(4s^3-1)/3}$, the equation with zero right-hand side gives $w_0=a f(u/a)\asymp U^{3/2}/\sqrt A$. Differencing squares yields, for a sufficiently large absolute constant $C_0$,
$$
 \left|w/a-f(u/a)\right| < \delta/A,\qquad
 \delta=C_0X/(\sqrt A U^{3/2})=C_0XK/U^2 .
$$

Cover $u/a\in[U/(2A),2U/A]$ by a bounded number of dyadic intervals $[M,2M]$ with positive integral $M\asymp U/A$. For sufficiently large $X$, $M\ge2$. Write $f(s)=T F(s/M)$ with $T=M^{3/2}$, so
$$
 F(t)=\sqrt{(4t^3-M^{-3})/3},\qquad \Delta=T/M^2=M^{-1/2}.
$$
The curvature hypotheses hold with an absolute constant independent of $M$: for $c=M^{-3}\in[0,1/8]$,
$$
 F''(t)=\frac{4t(t^3-c)}{3F(t)^3},\qquad
 1/64\le F''(t)\le 22\quad(1\le t\le2).
$$
Indeed $1\le F(t)\le 4$ and $7/8\le t^3-c\le8$. The number $R$ of distinct rational points $(u/a,w/a)$ in the indicated strip thus satisfies Huxley's Theorem 1, bound (1.6), with his denominator parameter $Q=A$. For $\delta<1/4$ it gives
$$
 R\ll_\epsilon \delta M A^2 (MT/\delta)^\epsilon + \Delta^{1/3} M A .
$$
For $\delta\ge1/4$ the bound $R\ll\delta M A^2$ follows by summing over $a,u$ and counting ordinates in an interval of length $O(\delta)$. This also covers the endpoint $\delta=1/4$. [Huxley, *The rational points close to a curve*, Theorems 1 and 2, pp. 358–359](https://www.numdam.org/article/ASNSP_1994_4_21_3_357_0.pdf#page=3)

Here $\delta M A^2\asymp X/K$ and $\Delta^{1/3} M A\asymp U K^{-1/3}$. The factor $MT/\delta$ is $O(X^4)$ because $M\ll U\le X$, $T=M^{3/2}$ and $1/\delta\ll U^2/X\le X$. Choose $\epsilon=\eta/8$. The count per block has order at most $X^{1-\eta/2}+X^{\theta-\eta/3}$. Huxley counts each rational point once. Cubefreeness makes $(x,y,z)$ primitive, and $\gcd(a,w,u)\mid2$ because this gcd divides each of $2x,2y,2z$. There are therefore at most two positive triples $(a,w,u)$ per rational point, and at most eight original triples per positive triple from the signs of $z,x+y,x-y$. Since $1\le A,U\ll X$, summing over the dyadic blocks proves the assertion.

The application of Huxley's theorem and the counting argument are paper proofs.

## Dependence near the linear threshold

The per-block estimate also holds at $U\le X$:
$$
 R \ll C_\epsilon X^{4\epsilon} X/K + U K^{-1/3}.
$$
In particular $U=X$ is admissible in the cusp for every fixed $\eta>0$ and $K\gg X^\eta$. Define
$$
 L(X)=\max\big(1,\inf_{j\ge1} C_{1/j} X^{4/j}\big).
$$
The constants can absorb the finite ranges of the parameters: for bounded $M,T,Q$ and positive $\delta<1/4$ the term $\Delta^{1/3}MA$ is bounded below in the present chart and there are only finitely many points. With the fixed curvature bounds above the constants are independent of the block. We have $L(X)=X^{o(1)}$ since each fixed $j$ gives an upper bound. Given a progression modulus $m=X^{o(1)}$, put
$$
 K_*(X)=(1+L(X))\,\big((1+m)(1+\log X)^3\big)^4.
$$
Then $K_*(X)=X^{o(1)}$, grows to infinity, and the extreme cusp $K\ge K_*(X)$ contributes $o(X/m)$ across all blocks with $U\le X$. Indeed the two terms after summing are bounded by constants times $(\log X)^2 X L(X)/K_*(X)$ and $(\log X)^2 X/K_*(X)^{1/3}$. A prescribed polylogarithmic formula for $L(X)$ does not follow from the statement of Huxley's theorem. The quantitative assertion here is the per-block inequality at arbitrary fixed $\epsilon$, together with the displayed implicit choice of cutoff.

For $U\le X^{1+\eta/4}$, $0<\eta\le1$, the first term can still be bounded by $O_\eta(X^{1-\eta/2})$ when $K\gg X^\eta$: the parameters now give $MT/\delta\ll X^5$ and we take $\epsilon=\eta/10$. The second term is $O(X^{1-\eta/12})$. This limited superlinear range concerns only elongated triples.

Lean checks the two derivatives of the normalized phase and both absolute curvature constants. The proofs use only `propext`, `Classical.choice` and `Quot.sound`. [Normalized cusp curvature](OriginalCuspHuxley.lean)
