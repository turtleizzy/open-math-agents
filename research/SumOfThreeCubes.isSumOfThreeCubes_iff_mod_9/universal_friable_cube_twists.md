# Many integer representations on one universal sequence of cube twists

Write $R_m(H)$ for the number of ordered integer triples in $[-H,H]^3$ with cube sum $m$. The sequence below depends only on $X$. For every fixed $n\not\equiv4,5\bmod9$, there is an integer $H_n>0$ such that
\[
R_{nD_X^3}(H_nD_X)\ge X^{2-o(1)}
\quad\text{and hence}\quad
\frac{R_{nD_X^3}(H_nD_X)}{(\log D_X)^A}\longrightarrow\infty
\quad (A>0).
\]
Dividing by six gives the same order of lower bound for triples up to permutations. The least prime divisor of $D_X$ tends to infinity. For $n\equiv4,5\bmod9$ the twisted count is eventually zero at every height, since $3\nmid D_X$. This characterizes admissibility by the growth of actual integer representation counts along a single explicit sequence.

For integer $X$ sufficiently large, take
\[
 B=\log\log X,\qquad y=\exp\!\left(\frac{\log X}{(\log\log X)^{1/4}}\right),\qquad
 D_X=\prod_{B<p\le y}p^{\lfloor4\log X/\log p\rfloor}.
\]
The threshold for the lower bound can depend on $n$. For any fixed finite collection of admissible targets, one threshold suffices for all of them.

## A binary cubic with bounded real image

For each nonzero admissible $n$, the uniform tangent construction supplies four integral homogeneous binary cubics $G_1,G_2,G_3,F$ satisfying
\[
 G_1^3+G_2^3+G_3^3=nF^3.
\]
The form $F$ is irreducible, and $F(1,0)$ and $F(0,1)$ are coprime. Some numerator $G_i$ has a fixed nonzero resultant bound with $F$ on primitive parameter pairs. In particular $G_i/F$ is nonconstant; otherwise the resultant bound at primitive pairs would bound $F$ on those pairs, up to a fixed scalar denominator. These properties come from the tangent pencil for modulus one. [Construction and endpoint certificates](prime_progressions_uniform.md) · [Precise pencil data](UniformPrimeProgressions.lean) · [Choice of a pencil at every nonzero admissible target](UniformReducedProgressions.lean)

Choose an open interval in the real projective parameter line whose closure misses the zeros of $F$. Inside it choose a primitive vector $v$ and a vector $w_0$ with $\det(v,w_0)=1$. The vectors $v,w=w_0+kv$ for sufficiently large $k$ bound a closed cone lying in this interval. Precompose the four forms with the unimodular map with columns $v,w$. The three ratios $G_j/F$ are now bounded on the entire positive quadrant by some $H_n$. A suitable sign gives a positive denominator there. The transformed $F$ has no fixed prime divisor, because its reduction at each prime still represents a nonzero value. It is primitive and irreducible. A prescribed value of the nonconstant ratio $G_i/F$ has at most three projective preimages.

## Friable values and the common twist

Put $q=\prod_{p\le B}p$. The prime number theorem gives $q\le(\log X)^2$ for large $X$. At every $p\mid q$, choose a pair on which $F$ is nonzero. By the Chinese remainder theorem there is one class $(a,b)\bmod q$ with this property at all those primes, and $\gcd(a,b,q)=1$.

Apply Lachand's general translated binary-cubic theorem on the unit square. The input points are $(u,v)=(a+qj,b+qk)$ with $1\le j,k\le X$ and $\gcd(u,v)=1$. It supplies $X^{2-o(1)}$ such pairs with all prime factors of $|F(u,v)|$ at most $y$. To see the size of the main term, the Dickman parameter is $\log X/\log y=(\log\log X)^{1/4}$. The logarithm of the reciprocal of its Dickman factor is $O((\log\log X)^{1/4}\log\log\log X)$. The strong absolute error, relative to $X^2$, is $O(\exp(-(\log\log X)^{1/2-\epsilon}))$, and one may take $\epsilon=1/8$. The primitive-pair density factor is bounded below uniformly in $q$. The general theorem for translated arbitrary irreducible cubics is in the author's thesis and preprint. The journal article proves the special form $X_1^3+2X_2^3$ and explicitly refers to the thesis for the result used here. [Lachand, Theorem 1.2, pp. 5–6](https://arxiv.org/pdf/1408.2111#page=5) · [Thesis, Chapter 3](https://docnum.univ-lorraine.fr/public/DDOC_T_2014_0189_LACHAND.pdf) · [Journal article, p. 1301](https://www.numdam.org/item/10.5802/aif.3189.pdf#page=6)

The fixed form satisfies $|F(u,v)|\ll_n(qX)^3\le X^4$. By the CRT condition and friability, every prime factor is in $(B,y]$. The exponents in the definition of $D_X$ therefore give $F(u,v)\mid D_X$. Multiplying the rational triple $(G_1/F,G_2/F,G_3/F)$ by $D_X$ gives an integer solution in the required box. Positive primitive pairs supply distinct projective parameters. The fiber bound for $G_i/F$ leaves at least one third as many ordered triples. For $n=0$, the triples $(j,-j,0)$ give the assertion directly. Indeed the product over $y/2<p\le y$ alone gives $\log D_X\gg y$.

Finally $\log D_X\le4\pi(y)\log X$, so $\log\log D_X=o(\log X)$. Hence $X^{2-o(1)}$ dominates every fixed power of $\log D_X$.

## A squarefree universal choice

The same conclusions hold with the squarefree universal multipliers
\[
\widetilde D_X=\prod_{B<p\le Y}p,\qquad B=\log\log X,\qquad
U=(\log B)^{1/2},\qquad Y=X^{1/U}.
\]
The squarefree restriction uses a slower growing friability parameter. The primitive smooth-value main term in the same progression has size $X^2B^{-o(1)}$, since $\log(1/\rho(3U))=O(U\log U)=o(\log B)$. It suffices to remove the translated parameter pairs for which some $p>B$ satisfies $p^2\mid F(a+qj,b+qk)$.

Write $M_F$ for the sum of absolute values of the coefficients of $F$. For large $X$ the primes above $B$ avoid the fixed leading coefficient and resultant with the derivative. A primitive solution lies in one of at most three conditions $a+qj\equiv r(b+qk)\bmod p^2$. Two points of the same class in the parameter box give a nonzero difference $(J,K)$ with $J\equiv rK\bmod p^2$, because $p\nmid q$. Consequently $p^2\mid F(J,K)$. Irreducibility gives $F(J,K)\ne0$, and
\[
 p^2\le|F(J,K)|\le M_F\max(|J|,|K|)^3.
\]
Partition the box into half-open squares of side $(p^2/M_F)^{1/3}$. Each square contains at most one point of any one slope class. The number of parameter pairs contributed by $p$ is therefore $O_F((1+X/p^{2/3})^2)$, uniformly in the translated progression. The at most three slopes and their exceptional set are established in [SquarefreeCubicLocalRoots.lean](SquarefreeCubicLocalRoots.lean).

The prime range stops at $P\ll_F(qX)^{3/2}$, since the nonzero values have size $O_F((qX)^3)$. Summing the packing bound over all integers between $B$ and $P$ gives
\[
 O_F\big(P+XP^{1/3}+X^2B^{-1/3}\big)
 =O_F\big(X^{3/2+o(1)}+X^2B^{-1/3}\big).
\]
This is smaller than the main term. Each surviving value is squarefree with every prime in $(B,Y]$, so it divides $\widetilde D_X$. The proof of multiplicity applies directly. Since $\log\log\widetilde D_X\le (1+o(1))\log Y=o(\log X)$, one squarefree sequence suffices for every fixed logarithmic power. All primes in its support eventually give good reduction at every member of any prescribed finite list of nonzero targets.

## What exact divisibility would require

At the same normalized height, the number of triples with *all* coordinates divisible by $D_X$ is exactly $R_n(H_n)$, by division and multiplication. Thus their proportion in the entire integer solution set is $O_{n,A}((\log D_X)^{-A})$ for every fixed $A$. This remains true when $n$ is known to have an integral representation. No bound for that fixed count follows from the growth of the larger count. The local product bound for composite moduli depends on all prime divisors of $D_X$ and can decay much faster than a power of $\log D_X$.

One can even choose the real interval above so that its three-coordinate image avoids $\mathbb Z^3$. Choose a nonintegral value of the nonconstant real ratio and restrict to a sufficiently short closed interval. The same count then gives $X^{2-o(1)}$ exact triples in a patch containing no fully divisible triple.

Lean checks the common-multiple injection and the exact bounded-height bijection for fully divisible triples. The friable-form theorem and its asymptotic application are external mathematical results. [Finite scaling and divisibility proofs](CommonTwistMultiplicity.lean)
