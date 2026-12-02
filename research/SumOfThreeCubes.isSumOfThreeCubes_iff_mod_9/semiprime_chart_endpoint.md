# A summable set of large primes at the square-root cutoff

Let $F$ be a fixed irreducible homogeneous binary cubic over $\mathbb Z$, with nonzero leading coefficient. Fix $K,C\ge1$. For primes $p$, consider
\[
   |F(u,v)|=k p q,\qquad 1\le k\le K,\quad (u,v)\in\mathbb Z^2.
\]
For some $\theta_F>0$, the reciprocal sum of all such $p$ for which $q=1$ or $q$ is prime and $q\le C\sqrt p(\log p)^{\theta_F}$ **converges**. This includes arbitrary heights of the parameter pair. In a tangent chart with uniformly bounded content on primitive parameters, this applies when $p q$ is the reduced denominator, by taking the content as $k$. A finite union of charts satisfies the same assertion, taking the minimum of the finitely many admissible exponents.

For arbitrary integer $q\ge1$ with $q\le p^{1/2-\delta}$, $\delta>0$, a shorter proof applies. For $P<p\le2P$ the raw value is $O_{C,K}(P^{3/2-\delta})$. The number of nonzero values, counting parameter multiplicities, is $O_F(P^{1-2\delta/3})$ by Mahler's bound for a fixed cubic Thue inequality. Since $q<p$ eventually, the largest prime $p$ is determined by the value. Dyadic summation now gives convergence. The same proof gives convergence for arbitrary $q\le\sqrt p/(\log p)^B$ when $B>3/2$. [Mahler, *On the lattice points on curves of genus 1*](https://ems.press/content/book-chapter-files/27410#page=2)

## Sieve proof for a prime cofactor

Write $L=\log P$ and restrict to $P<p\le2P$. Remove $q=1$ and $q<\sqrt P/L^4$ by the preceding Thue bound, at cost $O_{F,K}(P/L^{8/3})$ candidate primes. The remaining $q$ lie between $\sqrt P/L^4$ and $C'\sqrt P L^\theta$ for a fixed $\theta\in[0,1]$ to be chosen. For large $P$ each $q$ differs from $p$ and exceeds all fixed exceptional primes. Put $Z=C''K P^{3/2}L^\theta$. Remove all pairs with maximum coordinate exceeding $H=Z^{1/3}L^5$. The cubic Thue cusp bound gives $O_F(Z^{1/3}\log(1+Z)+Z^{2/3}/L^5)$ such pairs. Each pair determines at most one possible $p$ in this dyadic block, since $p$ is its largest prime factor. [Stewart and Xiao, *On the representation of $k$-free integers by binary forms*, Lemma 2.2](https://uwaterloo.ca/pure-mathematics/sites/default/files/uploads/documents/ontherepresentationofkfreeintegersbybinaryforms.pdf#page=8)

In the region $\mathcal R=\{|F|\le Z,\ \max(|u|,|v|)\le H\}$ the area is $O_F(Z^{2/3})$ by homogeneity and the finite area of the cubic Thue region. Its boundary has length $O_F(H)$ and a bounded number of components uniformly in $Z,H$. Indeed $F=\pm Z$ is smooth by Euler's identity. Its horizontal and vertical critical points number $O(1)$ by Bézout, since the homogeneous partial derivatives have only lines through the origin as possible factors and $F=\pm Z$ has no such component. After splitting at these critical points and the intersections with the square, each piece is coordinate-monotone with length $O(H)$. The straight square edges have the same bound.

Because $v_q(F(u,v))=1$ we have $(u,v)\not\equiv(0,0)\pmod q$. The pair belongs to one of at most three index-$q$ root lattices. For $r\le z=\exp(\sqrt L)$ take the primes with a projective root, omitting primes $r\le K$ and $r$ dividing the leading coefficient. Select one root lattice for each $r$. Any pair counted for $p,q$ lies outside all these lattices, since $r\nmid kpq$. Write
\[
 S=\sum_{r\le z,\ \mathrm{selected}}1/r .
\]
The elementary degree-one estimate gives $S\ge c_F\log\log z-O_F(1)$ for some $c_F>0$; the ordinary prime reciprocal upper bound gives $S\ll\log\log P$. [Lean proof of the lower estimate](DegreeOneCubicIntervals.lean)

Fix a root at $q$. Intersect its lattice with the selected root lattices at the primes dividing a squarefree $d$. The Chinese remainder theorem gives an index-$qd$ lattice. Every nonzero vector $w$ in it satisfies $qd\mid F(w)\ne0$, so $\|w\|\gg_F(qd)^{1/3}$. The successive minima product bound in the plane gives a fundamental parallelogram of diameter $O_F((qd)^{2/3})$. Its translates meeting the boundary lie in a tube of area $O_F(H(qd)^{2/3}+(qd)^{4/3})$, by the perimeter and component bounds above. Thus the number of these lattice points in $\mathcal R$ equals
\[
 \frac{\operatorname{area}(\mathcal R)}{qd}
 +O_F\!\left(\frac{H}{(qd)^{1/3}}+(qd)^{1/3}\right).
\]
This estimate also applies if $\mathcal R$ contains the origin; the upper-bound sieve overcounts admissible parameter pairs.

Use the upper Bonferroni bound truncated at an even $J$ between $B\log\log P$ and $B\log\log P+2$, with $B$ a sufficiently large absolute constant. The truncated product exceeds $\prod_r(1-1/r)$ by at most $\sum_{i>J}S^i/i!$, which is $O((\log P)^{-3})$ by $J!\ge(J/e)^J$ and the upper bound for $S$. The full product is $O_F((\log P)^{-c_F/2})$. Hence for any $0<\sigma<\min(1,c_F/2)$ the sieve main term for this slope is $O_F(Z^{2/3}/(q L^\sigma))$. All $d$ in the finite sum satisfy $d\le z^J=P^{o(1)}$ and are distinct. As $q=P^{1/2+o(1)}$, the total absolute lattice error for each slope is $P^{1/3+o(1)}$ and the sum of errors for all $q$ is $P^{5/6+o(1)}$.

The reciprocal sum of ordinary primes in the displayed $q$ range is $O_{C,\theta}(\log\log P/\log P)$ by the elementary upper bound $\pi(2t)-\pi(t)\ll t/\log t$ on the $O(\log\log P)$ dyadic intervals. We conclude
\[
 \#\{P<p\le2P\}\ll_{F,C,K} P L^{-8/3}
 +P L^{-5+2\theta/3}
 +P L^{-1-\sigma+2\theta/3}\log L
 +P^{5/6+o(1)} .
\]
Taking $0\le\theta<\min(1,3\sigma/2)$ makes the reciprocal contributions summable over dyadic $P$. This proves the claim.

The semiprime Type II argument gives divergent mass with a cofactor exponent tending to $1/2$ from above. The estimate here constrains the **larger primes supplied directly by a fixed chart**. A smaller prime from the same pair may witness a cancellation failure at the original target through a representation produced elsewhere. Prime factors coming from an unrestricted collection of charts can also have a different harmonic density. [Semiprime lower bound and its fixed-target implication](semiprime_harmonic_cancellation.md)

## Forcing many distinct cofactor primes

For primitive parameter pairs the conclusion strengthens further. There are constants $\kappa_F,\theta_F>0$ such that the reciprocal sum converges even when $q$ ranges over **all** positive integers satisfying
\[
 q\le C\sqrt p(\log p)^{\theta_F},
 \qquad \omega(q)\le\kappa_F\log\log p ,
\]
where $\omega$ counts distinct prime divisors. Here is the additional argument. Write $B=2\kappa_F\log\log P$ on a large dyadic block. Keep the same small-$q$ and cusp deletions, and put $T=\sqrt P/L^4$, so remaining $q\ge T$.

For any such $q$, primitive zeros modulo $q$ belong to at most $C_F3^{\omega(q)}$ index-$q$ lattices, each consisting entirely of zeros modulo $q$. At powers of good primes this follows by simple root lifting in an affine chart; excluding the leading coefficient among good primes rules out the point at infinity. At a fixed bad prime $\ell$ use either affine chart of the projective line according to which coordinate is a unit. Both univariate polynomials $g$ are separable, so there exists $E_g\in\mathbb Z\setminus\{0\}$ in the ideal generated by $g,g'$ over $\mathbb Z[T]$. Write $b=v_\ell(E_g)$. If $e>b$, every root $x$ modulo $\ell^e$ satisfies $v_\ell(g'(x))\le b$. Roots $x,y$ congruent modulo $\ell^{b+1}$ satisfy $x\equiv y\pmod{\ell^{e-b}}$ by expanding $(g(x)-g(y))/(x-y)$ at $x$ for distinct integer lifts. Each of the $\ell^{b+1}$ initial classes therefore gives at most $\ell^b$ classes modulo $\ell^e$. For $e\le b$ the bound is immediate. This bounds the contribution of each bad prime independently of $e$. The Chinese remainder theorem assembles all the chosen local slope conditions with determinant $q$.

In the small-prime sieve omit all $r\mid q$ so that each remaining root-lattice intersection still has determinant $qd$. At most $B$ Euler factors are removed, each at least $1/2$, so the product saving $L^{-\sigma}$ loses at most a factor $2^B$. The absolute lattice errors remain $P^{5/6+o(1)}$, even after multiplying by the number of slopes per $q$.

To bound the reciprocal sum of admissible $q$, fix one of the $O(\log L)$ dyadic intervals $(V,2V]$ in the retained range. Some exact prime-power factor of $q$ is at least $M=T^{1/B}$. The reciprocal sum of $q$ divisible by a power $\ell^e\ge M$ with $e\ge2$ is $O(LM^{-1/4})$. Indeed $\sum_{\ell,e\ge2,\,\ell^e\ge M}\ell^{-e}\le M^{-1/4}\sum_{\ell,e\ge2}\ell^{-3e/4}\ll M^{-1/4}$, and the harmonic sum over the remaining factor is $O(L)$. This is smaller than any inverse power of $L$. In the remaining case we can write $q=\ell h$ with $\ell$ prime and $\ell\ge M$. Since $2V/h\ge M$, the ordinary prime upper bound gives $\ll V/(h\log M)$ choices of $\ell$. For $0<t<1$ fixed,
\[
 \sum_{h\le 2V,\ \omega(h)\le B}\frac1h
 \le t^{-B}\prod_{\ell\le2V}\left(1+\frac{t}{\ell-1}\right)
 \ll_t t^{-B}(\log P)^t
\]
by the ordinary prime reciprocal upper Mertens estimate $\sum_{\ell\le Z}1/\ell\le\log\log Z+O(1)$. Hence the reciprocal sum on the whole $q$ range is
\[
 \ll_t L^{-1+t} t^{-B}(\log L)^2+O_A(L^{-A})
\]
for every fixed $A$. The total main term for the dyadic $p$ block is consequently
\[
 \ll_{F,C,K,t} P L^{-1-\sigma+2\theta_F/3+t}
                    (6/t)^B(\log L)^2.
\]
First choose $t<\sigma/4$, then choose $\kappa_F,\theta_F>0$ sufficiently small so that $2\kappa_F\log(6/t)+2\theta_F/3<\sigma/2$. The reciprocal sum over $p$ converges.

For every good projective-root prime $p$ the short slope construction supplies a primitive vector with $|F(u,v)|=p q$, $0<q\le C_F\sqrt p$. Divide the short vector by its coordinate gcd at the start; this gcd is prime to $p$, since each coordinate has magnitude at most $\lfloor\sqrt p\rfloor$ and the vector is nonzero. Thus, outside a harmonically summable set, **every** such short choice has more than $\kappa_F\log\log p$ distinct cofactor primes. The same conclusion holds for individually reduced chart denominators when their raw-to-reduced content is bounded. The root primes themselves have divergent reciprocal sum by the number-field bound. [Short slope construction](ShortPrimeCubicCofactor.lean) · [Harmonic growth of root primes](DegreeOneCubicIntervals.lean)

In particular, if $M_F(p)$ is the least $|F(u,v)|/p$ over nonzero primitive pairs with $p\mid F(u,v)$, then, for every fixed $\varepsilon>0$, outside a set of root primes with summable reciprocals one has
\[
 \frac{\sqrt p}{(\log p)^{3/2+\varepsilon}} < M_F(p) \le C_F\sqrt p,
 \qquad \omega(M_F(p))>\kappa_F\log\log p .
\]
The first lower bound uses only Mahler's count. All assertions in this endpoint note are on paper; the separate short-vector and harmonic lower estimates linked above are kernel-checked.
