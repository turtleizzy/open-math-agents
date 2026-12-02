# How far a moving radial plane can reduce a squarefree grid denominator

Fix a nonzero noncube integer $n$ and four integral homogeneous binary cubics $G_1,G_2,G_3,F$ with $\sum G_i^3=nF^3$. Assume $F$ irreducible, its endpoints coprime, its leading coefficient nonzero, and its resultant with each numerator nonzero. The bounded-family theorem supplies these properties in the hypothetical-counterexample case. Let $X=\lceil Y^{14}\rceil$ and use the primitive pairs in $[X,2X)^2$ for which $D=|F(u,v)|$ is squarefree and all its primes exceed $Y$. There are $\gg_{n,F} X^2/\log^3 X$ such pairs for large $Y$. The three numerator coordinates are individually coprime to $D$, and $D$ has at most 42 prime factors. [Pencil data](CubicCancellation.lean) · [Squarefree count](quantitative_squarefree_cancellation.md)

Each input lies on three radial planes through rational boundary flexes. For example, if its raw numerators are $x,y,z$, one plane is $(x+y)Z=z(X+Y)$ in the output coordinates $(X,Y,Z)$. These three planes vary with the input. For every fixed $\eta>0$, the proportion of grid inputs for which **any** one of these planes contains a rational point at target $n$ with denominator $e$ of either following kind tends to zero with a power saving.

- An arbitrary $e\le X^{1/2-\eta}$.
- A divisor $e\mid D$ satisfying $e\le X^{2-\eta}$.

In particular for any fixed $\epsilon>0$ this excludes every $e\mid D$ with $e\le D^{2/3-\epsilon}$ at almost every input. It applies to any sequence of operations staying on the chosen plane. A change to a new radial plane after the first step has a different set of possible endpoints.

## The finite choices of radial scale

For the designated coordinate write $S=G_1+G_2$, $Z=G_3$, evaluated at the selected parameter pair. The cubic $S$ is nonzero as a polynomial and also at each grid input: otherwise $Z^3=nF^3$ there, making $n$ a rational cube. Put $h=\gcd(S,Z)>0$. Then $h\mid nF^3$ by factoring $G_1^3+G_2^3$, and $h$ is coprime to $F$, so $h\mid n$. If $(a,b,c)/e$ is any output on the same plane in integer numerator coordinates, there is an integer $t$ with
\[
 a+b=tS/h,\qquad c=tZ/h
\]
because $(S/h,Z/h)$ is a primitive pair. Moreover $t\mid ne^3$ by the same factorization and $t\ne0$ since $n\ne0$. Put $r=t/h$. Substituting $a+b=rS$ and $c=rZ$ into $4(a^3+b^3)=(a+b)^3+3(a+b)(a-b)^2$ gives
\[
 (3r S(a-b))^2 = H_{e,r}(u,v)
 :=3rS\left(4ne^3-r^3(S^3+4Z^3)\right).
\]
For each $e$ there are $O_n(\tau(e^3))$ possible rational multipliers. The theorem below is a necessary test on the entire plane and does not assume a particular elliptic group relation. [Kernel-checked divisor and square identities](RadialGridSieve.lean)

For fixed $e,r$, this is a genuine quadratic cover of the parameter plane. The nonzero homogeneous cubic $S$ has a factor of odd multiplicity over the algebraic closure. This factor does not divide the second parenthesis, whose constant term is $4ne^3$. Thus $H_{e,r}$ is a nonsquare in $\overline{\mathbb Q}(u,v)$. Quantitative Hilbert irreducibility alone gives $O_{n,F,e,r}(X^{3/2}\log X)$ square specializations. The next bound controls the dependence on $e,r$. [Serre, *Topics in Galois Theory*, §3.4](https://indico.math.cnrs.fr/event/11410/attachments/4760/7351/SerreTopicsGaloisTheory.pdf#page=44)

## A uniform elementary square sieve

At any sufficiently large prime $\ell\equiv2\bmod3$ missing the prime factors of $ne$ and the fixed coefficient content of $S$, at most $\ell^2/2+O(\ell)$ residue pairs can give square $H_{e,r}$. Indeed at most three projective directions satisfy $S=0$. On any other direction choose a representative, and vary its nonzero scale $k$. The condition becomes $w^2=c k^3(A-Bk^9)$ with $cA\ne0$. Then
\[
 (w/k^6)^2+cB=cA/k^9 .
\]
Thus the square $(w/k^6)^2$ determines $k^9$, which determines $k$ because $\gcd(9,\ell-1)=1$. There are at most $(\ell+1)/2$ such squares. The origin and the exceptional directions cost $O(\ell)$. An invertible linear parameter change modulo $\ell$ preserves this estimate. [Kernel-checked count on one direction](RadialGridLocalCount.lean)

Here is a box count using this local exclusion. Let $\mathcal A$ be the eligible integer pairs in a rectangle with side lengths $X_1\ge X_2\to\infty$. For primes $\ell\in[Q/2,Q]$ as above with $Q=\sqrt{X_2}$, the eligible residue pairs form a subset $\Omega_\ell$ of size at most $0.6\ell^2$ for all sufficiently large $\ell$. Write $T(\alpha)=\sum_{z\in\mathcal A}\exp(2\pi i\alpha\cdot z)$. Parseval and Cauchy–Schwarz give
\[
 \sum_{a\in\mathbb F_\ell^2,\ a\ne0}|T(a/\ell)|^2
 \ \ge\ (\ell^2/|\Omega_\ell|-1)|\mathcal A|^2.
\]
All frequencies $a/\ell$ thus used are $1/Q^2$-separated in the sup metric on the real two-torus. The dual large-sieve bound needed here follows directly from the rectangle Dirichlet kernel. Its absolute value at $\alpha-\beta$ is at most
\(\prod_{i=1}^2\min(X_i+1,1/(2\|\alpha_i-\beta_i\|))\).
Partition the torus around each fixed $\alpha$ into squares of side $1/Q^2$. Each contains $O(1)$ frequencies. Summing absolute values in this row gives
\[
 O\big((X_1+Q^2\log(2Q))(X_2+Q^2\log(2Q))\big).
\]
The same bound holds for the operator norm of the frequency Gram matrix by the row-sum bound. By duality it bounds $\sum_{\alpha}|T(\alpha)|^2/|\mathcal A|$. The prime number theorem in the single fixed progression gives $\gg Q/\log Q$ primes in this interval. If the exclusions above remove only $O(1)$ of them, it follows that
\[
 |\mathcal A|\ll X_1\sqrt{X_2}\log^3(2X_1).
\]
The constant is independent of $r,e$ and the linear change. [Prime number theorem in progressions](https://kskedlaya.org/ant/chap-primes-in-ap.html)

In the original square take $X_1=X_2=X$. For $e\le X^{1/2-\eta}$ all its prime factors are below $Q/2$ for large $X$. Summing over $h,t,e$ costs $O_{n,\epsilon}(X^{(1/2-\eta)(1+\epsilon)})$ by the divisor bound. This proves the first assertion.

## Divisors of the input denominator

For $e\mid D$ the number of choices of $r$ is $O_n(4^{42})$. Outside a fixed set of primes, every primitive parameter pair with $e\mid F(u,v)$ belongs to one of at most $3^{42}$ slope lattices $\Lambda$ of determinant $e$. This follows from the same slope construction modulo each prime dividing the squarefree $e$, now using simple roots modulo $\ell$ instead of modulo $\ell^2$. Indeed $v$ is a unit modulo each such prime since the leading coefficient is a unit, and $u/v$ is one of at most three roots. The case $e=1$ gives the full lattice. Every point $w\in\Lambda$ satisfies $e\mid F(w)$ by homogeneity, including nonprimitive points.

Choose a two-dimensional reduced lattice basis with lengths $\lambda_1\le\lambda_2$, angle with sine bounded below by an absolute constant, and $\lambda_1\lambda_2\asymp e$. For example take a shortest vector as first basis vector, choose a determinant-$e$ complement, then reduce its projection to at most half the first length. The preimage of the parameter box is contained in a translated rectangle of side lengths $O(1+X/\lambda_i)$. At all primes $\ell\nmid e$ the basis matrix is invertible. We may omit the at most 42 prime divisors of $e$ in the square sieve. For $\lambda_2\le X^{1-\delta}$, take $X_i\asymp X/\lambda_i$. Each eligible rectangle has
\[
 O\big((X^2/e)X^{-\delta/2}\log^3(2X)\big)
\]
points, uniformly in $e$ and the lattice. Sum over $e\le X^{2-\eta}$ using $\sum_{e\le X^2}1/e\ll\log X$.

For the remaining lattices group $e$ in dyadic intervals $E\le e<2E$. If $\lambda_2>X^{1-\delta}$, a nonzero shortest vector $w$ satisfies $\|w\|\ll E/X^{1-\delta}$. Since $\lambda_1\ge1$, such lattices occur only when $E\gg X^{1-\delta}$. Irreducibility gives $F(w)\ne0$. The divisor bound applied to $e\mid F(w)$ costs $X^{o(1)}$ choices per $w$, uniformly because the vector and the integer value have polynomial height in $X$. The root bound gives $O(3^{42})$ lattices per $e$. Thus there are at most
\(O((E/X^{1-\delta})^2X^{o(1)})\)
such lattices. Each contains $O(1+X^2/E)$ *primitive* pairs in $[X,2X)^2$: two different primitive fractions have absolute difference at least $e/(4X^2)$ by their cross determinant. The total contribution over the dyadic interval is $O(E X^{2\delta+o(1)})$, since $E\le X^{2-\eta}$. Take $\delta<\eta/2$. The skew and reduced-box bounds both save a fixed power of $X$ against the squarefree grid size. Sum over the three coordinate choices. Since $D\ll_F X^3$, the claimed reduction bound in terms of $D$ follows. [Primitive slope spacing](SquarefreeCubicSpacing.lean)

The finite-ring and cube identities are verified in Lean. The asymptotic counting, including its comparison with the quantitative squarefree grid, is a written argument. The exceptional inputs and changes between two different radial planes remain possible.
