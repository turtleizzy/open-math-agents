# Many primitive representations in every sufficiently long prescribed interval

Fix a nonzero admissible integer $n$ and an integer $M\ge1$. Put $\delta=0.24871567$ and $\beta=(7+\delta)/9=0.80541285\ldots$. For every fixed $\epsilon>0$, every sufficiently large $X$ and $X^{\beta+\epsilon}\le Y\le X$, at least
$$
 \gg_{n,M,\epsilon} \frac{Y^2}{X^{1+\delta/3+\epsilon}}
$$
different positive integers $t\in[X,X+Y]$ have all the following properties:

- $t\equiv1\pmod M$, $\gcd(t,6nM)=1$, and $t$ is cube-free with at most 30 prime factors counted with multiplicity.
- $nt$ has an integral three-cube representation with pairwise coprime coordinates, all positive if $n>0$ and all negative if $n<0$.

If $Y\ge X^{(5+\delta)/6+\epsilon}$, the same count holds for **squarefree** $t$ with at most 20 prime factors. For $Y=X$ one may impose squarefreeness and at most **12** prime factors. In the latter case the lower bound has exponent $1-\delta/3-\epsilon=0.91709477\ldots-\epsilon$. Distinct outputs represent distinct rational cube classes since the positive $t$ are cube-free. The assertion concerns globally represented targets of a prescribed integer-multiple family. It does not place $t=1$ among them.

The residue $1\bmod M$ can be replaced by any fixed integer $r$ with $\gcd(r,6nM)=1$ and $nr\not\equiv4,5\pmod9$. The proof also permits any compatible fixed residue classes on the individual coordinates. Wooley's Theorem 1.2 is the external analytic input. The extension to cube-free cofactors, pairwise coprimality, local data and these intervals is an inference, not a statement of his theorem. [Wooley, *Sums of three cubes, II*, Theorem 1.2](https://arxiv.org/pdf/1502.01944)

## Fixing the local data

Work with $N=|n|$. Choose a constant modulus $Q$ divisible by $NM$ and large enough that $m\equiv Nr\pmod Q$ forces $N\mid m$, $m/N\equiv r\pmod M$ and $\gcd(m/N,6NM)=1$. For instance use $Q=27\cdot 8\cdot NM\operatorname{rad}(NM)$, increasing the exponent of any of its primes to at least three. For every $p\mid Q$, choose residues $a,b,c$ modulo $p^{v_p(Q)}$ representing $Nr$ with at most one coordinate divisible by $p$.

Here is existence of these local data. At $p\ge5$ every class is a sum of three cubes modulo $p$, either by the elementary [fixed-unit-pair proof](PairSumFibers.lean) or by Cauchy–Davenport and the size of the cubic residues. For a noncube target at least two residues must be nonzero. For a nonzero cube $s^3$ use $(s,1,-1)$, and for zero use $(1,-1,0)$. A unit coordinate has nonzero derivative and lifts. At two use two or three units according to the target parity. At three every admissible residue modulo nine is a sum of three elements of $\{0,1,-1\}$ with at least two units. Vary any unit $b$ to $b+3u$: after dividing its cubic increment by nine, the resulting polynomial is $b^2u+3bu^2+3u^3$ with unit derivative and bijective linear reduction modulo three. This lifts through every power of three.

Combine by CRT. Choose positive fixed representatives $b_0,c_0$ of the second and third classes so that $\gcd(b_0,c_0)=1$; after $b_0$ is chosen, avoid its prime factors outside $Q$ in $c_0$ by CRT. At any prime $p\mid b_0 c_0$, $p\nmid Q$, enlarge $Q$ by $p^3$. Keep $b_0,c_0$ and select an $x$ residue that is a unit and for which $p\nmid x^3+b_0^3+c_0^3$. This is possible because $p\ge5$ and the forbidden set modulo $p$ consists of zero and at most three roots of a monic cubic. Choose any lift to $p^3$. This ensures that the cofactor has no prime divisor among the added fixed primes, including in the squarefree and almost-prime assertions. For these added primes there is no demand to keep the original value modulo $p^3$. We now have a single progression for $x$ modulo the enlarged $Q$, and use $y,z\equiv b_0,c_0\pmod Q$.

## Smooth coordinates and the collision bound

Put $P=(N X)^{1/3}$ up to a fixed constant. Choose a fixed integer $k$ with $1/k<\eta$, where $\eta$ is from Wooley's Theorem 1.2. Form $y=b_0\prod_{i=1}^k p_i$ and $z=c_0\prod_{i=1}^k q_i$ with the $p_i$ chosen in one fixed relative interval around a small constant times $P^{1/k}$ and the $q_i$ in another *disjoint* such interval. Choose the constants small enough that $y^3+z^3<NX/2$. Take all factors $1\bmod Q$, and distinct within each product. The prime number theorem in a fixed progression gives
$$
  \#\mathcal Y,\#\mathcal Z \gg P/(\log P)^k .
$$
The possible orderings of each product cost at most $k!$. The coordinates are smooth at cutoff $O(P^{1/k})$, and $y,z$ are coprime. For each $y,z$ the real interval of positive $x$ giving a target in $[NX,N(X+Y)]$ lies at scale $P$ and has length $\asymp W=Y/P^2$.

Let $R(m)$ count triples in any subset of these ranges. Orthogonality bounds $\sum_m R(m)^2$ by the unrestricted six-variable collision count with two full-size smooth coordinates and one unrestricted coordinate per side. Taking the common cutoff a fixed constant times $P$, Wooley's theorem gives
$$
 \sum_m R(m)^2\ll P^{3+\delta}.
$$
The restriction to local classes or squarefreeness is made on the *physical counting side*, where discarding triples can only decrease this moment.

## The cube-free sieve in short intervals

Set $K=(\log\log P)^2$. Fix $y,z$ and write $J=y^3+z^3>0$. Require $x$ to be coprime to all prime factors outside $Q$ of $yzJ$; let $D$ be their squarefree product. This promotes the local pairwise coprimality to global pairwise coprimality for every surviving triple. If $p\nmid Q$, $p\mid J$, a surviving $x$ is a unit there and $p\nmid x^3+J$.

For $p\le K$ outside $Q$ not dividing $J$, remove roots of $x^3+J$ modulo $p^3$. There are at most three and they are units. None of these primes divides $D$ for large $P$, since the prime factors of $yz$ outside $Q$ exceed $K$. The product $V$ of all these $p^3$ is $P^{o(1)}$, and the proportion of its good classes is bounded below by $\prod_{p\ge5}(1-3/p^3)>0$. In each allowed class modulo $QV$, inclusion–exclusion for $\gcd(x,D)=1$ gives
$$
 \frac{\text{interval length}}{QV}\frac{\varphi(D)}D+O(2^{\omega(D)}) .
$$
Here $(D,QV)=1$, $D\ll P^5$, $2^{\omega(D)}=P^{o(1)}$ and $\varphi(D)/D\gg1/\log\log P$. Summing these estimates leaves $\gg W/\log\log P$ candidates for $x$, uniformly in the chosen $y,z$. The actual loss from rounding endpoints is absorbed because $W$ is a positive power of $P$.

Write $Y=P^{\nu}$, absorbing the fixed $N$ into constants, so $\nu\ge(7+\delta)/3$ plus a fixed positive margin. Choose a sufficiently small fixed $\tau>0$ and $U=W P^{-\tau}$. For $K<p\le U$ outside $Q$, $p^3\mid x^3+J$ costs at most $3(O(W/p^3)+1)$ values of $x$ per prime; the $p\mid J$ case has already been excluded. In total this loss is $O(W/K^2+U)=o(W/\log\log P)$. Thus over the smooth pairs we retain
$$
 \gg \frac{Y}{(\log P)^{2k}\log\log P}
$$
triples before the last sieve step.

There are $O(Y/U^2+P)$ integer target values in the full interval divisible by a prime cube $p^3$, $p>U$: sum the elementary bound $O(Y/p^3+1)$ over the possible $p\ll P$. By Cauchy–Schwarz and the collision bound, the *total* lost triple mass is at most
$$
 O\left(P^{(3+\delta)/2}\sqrt{Y/U^2+P}\right)=O(YP^{-c})
$$
for some $c>0$. Indeed the first term after division by $Y$ has exponent $(7+\delta-3\nu)/2+\tau$, and the second has exponent $(4+\delta)/2-\nu$; both are negative with the chosen margin. All primes in $Q$ were already handled at the start, including primes dividing $N$ where the cofactor is a unit. Every surviving $m/N$ is therefore cube-free.

Finally apply Cauchy–Schwarz once more to the surviving triple mass and the same global collision bound. This gives the stated number of distinct $t=m/N$. The analytic proof and sieve are on paper.


## Squarefree cofactors and a bounded number of prime factors

Instead of the initial small-prime sieve above, one can first sift away **all** prime divisors of $t$ below $Z=W^{1/4.3}$. For fixed $y,z$ and $p\nmid Q$, forbid the roots of $x^3+J\equiv0\pmod p$, and also forbid $x=0$ if $p\mid yz$. The number $\rho(p)$ of forbidden residues is at most $1+2\mathbf1_{p\equiv1(3)}+\mathbf1_{p\mid yz}$, and is strictly smaller than $p$ for $p\ge5$. For squarefree $s$ prime to $Q$, the count in the chosen progression that hits a forbidden residue at every $p\mid s$ is $\operatorname{length}\,\rho(s)/(Qs)+O(\rho(s))$, with $\rho(s)=\prod_{p\mid s}\rho(p)\le4^{\omega(s)}$. Mertens in the two reduced progressions modulo 3 and the bound on $\rho(p)$ give the uniform dimension-two product inequality
$$
 \prod_{w\le p<z,\,p\nmid Q}(1-\rho(p)/p)^{-1}
 \le (\log z/\log w)^2(1+O(1/\log w)).
$$
Indeed the at most $2k$ additional prime factors in $yz$ outside $Q$ all exceed a constant times $P^{1/k}$; their total reciprocal contribution is $O_k(P^{-1/k})$ in the range required. The terms of order $p^{-2}$ are summable with tail $O(1/w)$. Uniformly $\prod_{p<Z,p\nmid Q}(1-\rho(p)/p)\gg(\log W)^{-2}$.

Use the Diamond–Halberstam–Richert dimension-two lower sieve with level $D=W^{0.999}$, whose ratio $\log D/\log Z=0.999\cdot4.3>4.2665$ exceeds the published dimension-two sifting limit. The total remainder is $O(D^{1+o(1)})$ even with a fixed divisor-function weight, since $\rho(s)\le4^{\omega(s)}$. Hence $\gg W/(\log W)^2$ candidates per smooth pair remain. This is the DHR lower sieve; the sifting limit of a different beta-sieve construction need not equal the one used here. [Diamond and Halberstam, chapters 9 and 17](https://www.cambridge.org/core/books/a-higherdimensional-sieve-method/6B47E695EF83A7E5E10EF9C70F4AA951) · [Dimension-two numerical parameter](https://doi.org/10.1016/j.jnt.2017.08.011)

Remove $x$ sharing a larger prime with $yzJ$; the cost per pair is $O((W/Z+1)\log P)$ because $yzJ$ has polynomial size. Then all $p\le Z$ outside $Q$ are absent from $t$ and the pairwise coprimality requirement holds. For $Z<p\le U$ remove $p^a\mid t$, for $a=2$ or $3$. The loss per pair is $O(W/Z^{a-1}+U)$ by the same root count for units, and is negligible compared with the new sifted mass. For $p>U$ the global number of eligible target values divisible by a prime $a$th power is $O(Y/U^{a-1}+P^{3/a})$. Thus $a=3$ is handled as before. For $a=2$ the large-prime loss, divided by $Y$, is
$$
 O(P^{(5+\delta-2\nu+\tau)/2}+P^{(4.5+\delta)/2-\nu}).
$$
Both exponents are negative for $\nu>(5+\delta)/2$ with a fixed margin and sufficiently small $\tau>0$. This proves the asserted squarefree range. The final Cauchy bound costs at most additional powers of $\log X$, absorbed into $X^\epsilon$.

By construction all prime factors of $t$ exceed $Z$. With $Y=X^\theta$ one has $Z\asymp_n X^{(\theta-2/3)/4.3}$. The numerical inequalities
$$
 31((7+\delta)/9-2/3)>4.3,\qquad
 21((5+\delta)/6-2/3)>4.3,\qquad 13/3>4.3
$$
exclude 31, 21 and 13 prime factors in the three respective ranges because $t\le2X$. The exponent comparisons and the finite collision inequalities are [kernel-checked](WooleyPrescribedCofactors.lean). The smooth sixth-moment estimate, DHR sieve and their analytic application are paper dependencies.
