# Almost-prime represented multiples in shorter prescribed intervals

Fix $0\ne n\in\mathbb Z$, $N=|n|$, $M\ge1$, and $r$ with $(r,6NM)=1$ and $nr\not\equiv\pm4\pmod9$. Let $X^\theta\le H\le X$ with fixed $\theta$ and sufficiently large $X$. In all three conclusions, $t\in[X,X+H]$, $t\equiv r\pmod M$, $(t,6NM)=1$, and $nt$ has an integral representation by three pairwise coprime cubes, all of the sign of $n$.

| Interval exponent | Cofactor $t$ | Number of distinct $t$ |
| --- | --- | --- |
| $\theta>8/27$ | Boundedly many prime factors, with a bound depending on $\theta$ | $\gg H X^{-8/27-\epsilon}$ |
| $\theta>5/9$ | Cube-free, at most 17 prime factors counted with multiplicity | $\gg H X^{-2/9-\epsilon}$ |
| $\theta>2/3$ | Squarefree, at most eight prime factors, with one common largest cube for all the outputs | $\gg H^{2/3}/\log X$ |

Here $\epsilon>0$ is fixed. Constants and lower cutoffs may depend on all fixed data. In the last row eight improves to seven if $\theta>3/4$ and to six if $\theta>6/7$. Alternatively, retaining eight and changing the common largest cube between disjoint subintervals gives $\gg H X^{-2/9-\epsilon}$ outputs. The earlier six-variable moment bound gives larger counts in some longer ranges. The table concerns shorter intervals, the number of prime factors and the common coordinate. [Earlier cofactor bounds](wooley_prescribed_cofactors.md)

## Local data and the two-variable sieve

Use a fixed $Q$ divisible by $6NM$ and coordinate residues such that $A^3+y^3+z^3=Nt$ forces the required quotient progression and units at all $p\mid Q$. Require at most one coordinate to vanish modulo each such $p$. Concretely one may take $Q=216NM\operatorname{rad}(NM)$, enlarged if necessary, and impose the stronger congruence $A^3+y^3+z^3\equiv Nr\pmod Q$. The elementary finite-field and lifting construction supplies these residues. At two and three the unit patterns must be chosen for the admissible target, and at $p\ge5$ a unit coordinate lifts. Arbitrary fixed compatible coordinate classes may instead be specified. Work with positive $Nt$ and negate the resulting triple for $n<0$. [Local construction](wooley_prescribed_cofactors.md)

In any interval whose length is a fixed positive power of $X$, we can choose $A$ in its specified class, with all its prime factors outside $Q$ larger than $X^\zeta$ for some fixed $\zeta>0$. Apply the dimension-one lower sieve to the progression after removing primes up to a small fixed power of the interval length. There are then $O_\zeta(1)$ prime factors outside $Q$. The same argument permits avoidance of an earlier coordinate's finitely many large prime factors. The loss from each is at most the interval length divided by the prime, plus one. [Iwaniec, *On the error term in the linear sieve*](https://matwbn.icm.edu.pl/ksiazki/aa/aa19/aa1911.pdf)

Fix such an $A$. In any axis-parallel square in $(y,z)$ whose side is $W\gg X^c$ for a fixed $c>0$, retain the fixed two coordinate classes modulo $Q$. At $p\nmid Q$ sieve out the residue pairs with $A^3+y^3+z^3=0$ or $y=z=0$ modulo $p$. For $p\nmid A$, the number of forbidden pairs is $p+O(\sqrt p)$. In fact the count of zeros of the cubic is $p$ for $p\equiv2\pmod3$ and differs from $p-2$ by at most $2\sqrt p$ for $p\equiv1\pmod3$. The local calculation follows by dehomogenizing the earlier exact Fourier count at zero and is checked over every prime field in the split and inert cases. For $p\mid A$ there are at most $3p$ forbidden pairs, and $p\ge X^\zeta$. The local forbidden proportion is always strictly smaller than one. [Finite-field calculation](DiminishingBoxCofactors.lean)

Write $\rho(d)$ for the multiplicative count of forbidden pairs modulo squarefree $d$ prime to $Q$. There are at most $4^{\omega(d)}d$ such pairs: for $p\nmid A$, each $y$ has at most three roots in $z$, with one additional pair for the coprimality sieve. The count in one square has main term $W^2\rho(d)/(Q^2d^2)$ and error $O_Q(4^{\omega(d)}(W+d))$ by CRT and interval counting. For $D=W^{1-\tau}$, summing the errors over $d\le D$, even with a fixed divisor-function weight, costs $O(W^{2-\tau+o(1)})$. The dimension-one product condition follows from Mertens' theorem, the convergent tail $\sum_{p\ge w}O(p^{-3/2})$, and $\sum_{p\mid A,\ p\ge w,\ p\nmid Q}1/p\ll_\zeta1/w$. Its constants are uniform in the square and in $A$.

For any fixed $0<\lambda<1/2$, choose $\tau>0$ so $(1-\tau)/\lambda>2$. The lower linear sieve leaves $\gg W^2/\log W$ pairs for which $t$ has no prime divisor below $Z=W^\lambda$. The fixed primes of $Q$ already miss $t$. This is a lower bound on points before identifying repeated target values. [Rosser–Iwaniec sieve](https://matwbn.icm.edu.pl/ksiazki/aa/aa19/aa1911.pdf)

In the boxes used below, $y,z\asymp Y$ and the allowed $z$ for each $y$ lie in one interval of length $O(W)$. In all such boxes together we can discard $p\mid (A,yz)$ for $p\nmid Q$ at cost $O_\zeta(YW X^{-\zeta}+Y+W)$. Discard $p>Z$ dividing both $y,z$, or both $A^3+y^3,z$. For each $y$ the nonzero integer $y(A^3+y^3)$ has $O(\log X)$ prime divisors, so this costs $O(Y(W/Z+1)\log X)$. Small common primes were already excluded. This leaves pairwise coprime triples, and a divisibility $p^k\mid t$ at any remaining prime $p\nmid Q$ implies $p\nmid z(A^3+y^3)$.

For fixed $A$, a collision of outputs means $y_1^3+z_1^3=y_2^3+z_2^3$. Choose separated coordinate ranges $0<y<z$ to exclude permutations. All nontrivial equalities in the full size-$Y$ box, before any sieving, number $O_\epsilon(Y^{4/3+\epsilon})$ by Heath-Brown's theorem for the Fermat cubic surface. Its three rational lines are the pair-cancellation lines. Hence deleting repeated outputs costs this order with no logarithmic loss on the main term. [Heath-Brown, *The density of rational points on cubic surfaces*, Theorem 1](https://matwbn.icm.edu.pl/ksiazki/aa/aa79/aa7913.pdf)

## Cube-free cofactors when $\theta>5/9$

Work first in a window of length $H_0\asymp X^v$, $v=\min(\theta,2/3)$, with left endpoint $X_0\asymp X$. Choose $A$ in its progression at distance between $X^\eta$ and $2X^\eta$ below $(NX_0)^{1/3}$ with the large-prime property above. Here $\eta>0$ is sufficiently small depending on the strict exponent margin and the requested $\epsilon$. Then
$$
 R=NX_0-A^3\asymp X^{2/3+\eta},\qquad
 Y=R^{1/3},\qquad W=H_0/Y^2 .
$$
The strip $R\le y^3+z^3\le R+NH_0$ contains $\gg Y/W$ disjoint squares of side a fixed positive constant times $W$ with $y\in[Y/5,Y/3]$, $z\asymp Y$ and $y<z$. Indeed the middle graph $z=(R+NH_0/2-y^3)^{1/3}$ has bounded slope there, and the strip has vertical width $\asymp W$. Sieve the squares as above to obtain $\gg YW/\log X$ candidates.

Put $U=W/(\log X)^2$. For $Z<p\le U$ the simple roots of $z^3\equiv-A^3-y^3\pmod{p^3}$ number at most three. The per-$y$ cost of these primes is $O(W/Z^2+U)$, uniformly smaller than $W/\log X$. After discarding collisions, the number of targets lost to $p^3\mid t$, $p>U$, is at most
$$
 O(H_0/U^2+X^{1/3}).
$$
This follows by counting all interval multiples of $p^3$ up to $p\ll X^{1/3}$. Write $e=2/9+\eta/3$, $w=v-2e$, so $Y\asymp X^e$, $W\asymp X^w$. At $\eta=0$ the three strict inequalities
$$
 v-2w<v-e,\qquad 1/3<v-e,\qquad 4e/3<v-e
$$
hold for $v>5/9$. They persist for small $\eta$. They control both terms in the last display and the collision loss relative to $YW/\log X$. Also $18w/2>1$, so choose $\lambda<1/2$ with $18\lambda w>1$. A surviving $t\le2X$ then has at most 17 prime factors counted with multiplicity. Summing over disjoint windows of length $\asymp X^v$ and taking $\eta$ small proves the second row.

## Squarefree cofactors when $\theta>2/3$

Choose $A$ in the required progression with its large-prime property and with $A^3$ between $NX-c_2NH$ and $NX-c_1NH$ for fixed $0<c_1<c_2<1/4$. This interval for $A$ has length $\asymp H X^{-2/3}$, a positive power. With $Y=H^{1/3}$, choose a single square of side $W\asymp Y$ with $0<y<z$, $y,z\asymp_N Y$, such that $Nt=A^3+y^3+z^3$ stays in the required interval. At $H\asymp X$, choose the constants so both companions are smaller than $A$ as well. The sieve, coprimality and collision bounds leave $\gg Y^2/\log X$ distinct rough targets.

Let $U=Y/\sqrt{\log X}$ and $P=H^{9/20}$. For $Z<p\le U$, counting at most three simple roots modulo $p^2$ for every $y$ costs $O(Y^2/Z+Y\pi(U))=o(Y^2/\log X)$. For $U<p\le P$ with $p^2\mid t$, write $t=p^2j$. The interval for $j$ has length $H/p^2\ge H^{1/10}$, and $j$ has no prime divisor below $Z$. Use an upper-bound linear sieve in this interval to a sufficiently small fixed power of $H$ below $Z$. Uniformly there are $O(H/(p^2\log X))$ possible $j$. The number of lost target values is therefore
$$
 \ll\frac H{\log X}\sum_{p>U}\frac1{p^2}
 \ll\frac H{U\log U\log X}
 =o(Y^2/\log X).
$$
The prime sum follows by partial summation from the elementary upper bound for $\pi(x)$. The extra logarithm supplied by roughness matters at this step.

For $p>P$, sum first over $j\le2X/P^2$. The allowed interval of real $p$ has length $O(H/\sqrt{Xj})$. Counting *integers* in it bounds the last loss by
$$
 O(H/P+X/P^2)=O(H^{11/20}+X/H^{9/10})=o(Y^2/\log X)
$$
for $H\ge X^\theta$, $\theta>2/3$. This leaves the claimed lower bound. For a factor cap $k$, choose $\lambda<1/2$ with $(k+1)\lambda\theta/3>1$. This gives the three caps stated above. Short disjoint windows of length $X^{2/3+\eta}$ give the alternative count with $k=8$ and variable $A$.

## Rough cofactors down to the greedy scale

Choose $8/27<v<\min(\theta,4/9)$, then a sufficiently small $\eta>0$. In a window of length $H_0\asymp X^v$, first choose $A$ as in the cube-free construction. Choose a second rough-outside-$Q$ coordinate $b$ in its specified class between $X^\eta$ and $2X^\eta$ below $R^{1/3}$ and coprime to $A$. The new residual $S=R-b^3$ has size $X^{4/9+5\eta/3}$ up to fixed factors. The eligible third coordinate $z$ ranges through a progression in an interval of length
$$
 W\asymp H_0 S^{-2/3}\asymp H_0 X^{-8/27-10\eta/9}.
$$
For $p\nmid Q$, the cubic $A^3+b^3+z^3$ has at most three roots modulo $p$, including when the constant term vanishes there. Thus this one-dimensional sequence satisfies a sieve condition of dimension at most three. For squarefree $d$ the remainder is $O(3^{\omega(d)})$ in the fixed progression, so the fundamental lemma or a lower beta sieve with level $W^{1-\tau}$ and a sufficiently small fixed power $W^\alpha$ gives $\gg W/(\log X)^3$ survivors. Exclude $z$ sharing a large prime with $Ab$ at cost $O_\eta(WX^{-\zeta}+1)$. The targets are distinct by monotonicity in $z$ and have boundedly many prime factors because all exceed the positive power $W^\alpha$. Sum over disjoint windows and reduce $\eta$ relative to $\epsilon$. [Iwaniec, *Rosser's sieve*](https://www.impan.pl/shop/publication/transaction/download/product/102606?download.pdf=)

## Exact differences of two represented levels

For each fixed admissible $h$, Dem'yanenko supplies $h=a^3+b^3+c^3+d^3$. Thus for **every** integer $s$ the two levels $s^3-a^3-b^3$ and $s^3+c^3+d^3$ are both sums of three cubes with the same third coordinate $s$ and exact difference $h$. Subtraction recovers four signed cubes. Another construction works even when $h\equiv\pm4\pmod9$. Choose positive $u,v$ with $u-v\equiv h\pmod6$ and $6Y=u^3-v^3-h>6$. The two positive levels $v^3+(Y-1)^3+(Y+1)^3$ and $u^3+2Y^3$ differ by $h$. Thus synchronizing two represented levels at a prescribed gap by itself cannot establish representability of the gap. All the positive cofactor bounds above allow $X$ large and still leave the original fixed multiplier $t=1$ unresolved. [Dem'yanenko, *Sums of four cubes*](https://www.mathnet.ru/eng/ivm2756)

The paired levels can themselves be chosen coprime, squarefree and almost prime for **every prescribed admissible $h\ne0$**. There are
$$
 \gg_h B^{1/3}/(\log B)^4
$$
such pairs of positive levels at most $B$ sharing the same integer third coordinate, with at most 15 prime factors in their product for even $h$ and at most 16 for odd $h$. Both triples are primitive because their levels are squarefree.

To prove this, group the four cubes so $u=-a^3-b^3$ and $v=c^3+d^3$ are nonzero. If every pairing has a zero pair sum, the three two-way choices imply by direct elimination that $h$ is a cube or twice a cube. For $h=k^3\ne0$ use the four-cube tuple $(k,s,-s,0)$ with $s\ne0,-k$, paired in the displayed order. For $h=2k^3$ use $(k,0,k,0)$. Thus the grouping always exists. The constants are distinct since $v-u=h$. Each $s^3+u$ and $s^3+v$ is separable, and the two polynomials are coprime in $\mathbb Q[s]$. Each has at most two irreducible factors, as the quadratic cofactor of a split binomial cubic at nonzero constant has negative discriminant.

If $h$ is even, take a parity class of $s$ on which both level polynomials are odd. If $h$ is odd, take $s$ odd and choose $s\bmod4$ so that the polynomial with odd constant is $2\bmod4$. The other is odd. On the chosen progression divide the product by 2 in the odd-$h$ case. This gives an integer polynomial of degree six with $2\le\kappa\le4$ distinct irreducible factors of degrees at most three and no fixed prime divisor. At 2 the reduced value is odd, at 3 and 5 cubing is a permutation and at most two residues are excluded, and at every prime $p\ge7$ degree six is smaller than $p$. Booker–Browning's Theorem 1.1 and Table 1 give $\gg_h T/(\log T)^\kappa$ parameters up to $T$ for which the reduced product is squarefree and has at most 15 prime factors. Restoring 2 preserves squarefreeness. The positive level increases strictly for large $s$ and grows as $s^3$. The same argument permits any prescribed progression of $s$ modulo an additional integer if both reduced factors are units at its primes and the 2-adic requirements are consistent. In particular, for every odd squarefree $m$ supported on primes $p\equiv2\pmod3$ and every $r$ with $(r(r+h),m)=1$, one may prescribe the **first represented level** to be $r\bmod m$. Cubing permutes the whole field at each $p\mid m$, so $s^3\equiv r-u\pmod m$ has a solution by CRT even when $r-u$ is a nonunit. [Booker–Browning, Theorem 1.1 and Table 1](https://arxiv.org/pdf/1511.00601#page=2)

There is a sharper dichotomy at the originally prescribed $h$. If either $u$ or $v$ is a cube then the four-cube decomposition immediately gives three integer cubes for $h$ by replacing that pair. Otherwise both binomials are irreducible over $\mathbb Q$, so $\kappa=2$, the logarithmic exponent drops to two and the total factor caps drop to nine for even $h$ and ten for odd $h$. Hence any counterexample to the original conjecture would admit the stronger paired almost-prime conclusion.

The Lean companion proves the finite-field point-count estimates, their projective-to-affine relation, the endpoint exponent inequalities, and the common-coordinate identity. The sieve, Heath-Brown collision bound and interval estimates in the table use the paper arguments above. [Lean companion](DiminishingBoxCofactors.lean)
