# Harmonic density of failed prime cancellations in a bounded window

Fix an admissible nonzero integer $n$ and one of its irreducible tangent-denominator cubics $F$ with coprime endpoint coefficients. For an unrepresented $n$, the construction guarantees such a cubic and gives an integral representation of $nF(u,v)^3$ at every integral parameter. Let $E$ consist of primes $p>\max(3,|n|)$ with a projective root of $F$ modulo $p$ and a positive squarefree witness $q$, coprime to $pn$, with at most 167 prime factors, all less than $p$, such that $n(pq)^3$ is represented and $nq^3$ is unrepresented.

If $n$ has no integral representation, then
\[
 \liminf_{T\to\infty} \frac{1}{\log\log T}
               \sum_{p\le T,\ p\in E} \frac1p>0.
\]
In particular a zero lower logarithmic density of these failures at a fixed target implies an integral representation of that target. The estimate applies to lower targets $|nq^3|<p^{502}$. The construction of the tangent cubic and the finite sieve on ordinary squares have Lean proofs. The estimates for lattices varying with a prime and their combination here are given on paper. [Tangent denominator cubic](PrimeDenominatorForms.lean) · [Finite sieve](quantitative_squarefree_cancellation.md)

## Prime-root mass

Let $h(p)$ be the number of projective roots of $F$ at $p$. Outside finitely many primes this is the number of degree-one primes above $p$ in the cubic field defined by $F(X,1)$. For a general leading coefficient $a$, an integral primitive field generator is $a$ times the old root, with monic polynomial $X^3+bX^2+acX+a^2d$. Away from the prime divisors of $a$ the variable rescaling is invertible. The additional exceptional primes divide the index of the generated order. [Degree-one roots and prime ideals](HBMTranslatedDegreeOne.lean) · [Scaled generator](HBMTranslatedNorm.lean)

The number of nonzero ideals with norm at most $t$ is asymptotic to $c_Kt$ for $c_K>0$. Partial summation gives a lower bound $\gg_K\log t$ on their reciprocal-norm sum. By unique factorization each term occurs in the expansion of the finite product $\prod_{N\mathfrak p\le t}(1-1/N\mathfrak p)^{-1}$. Taking logarithms, the terms from prime powers of exponent at least two and primes of residual degree at least two contribute $O_K(1)$. Indeed each rational prime lies below at most three prime ideals and $\sum_{m\ge2}m^{-2}$ converges. Hence $\sum_{p\le t}h(p)/p\ge\log\log t-O_F(1)$. Mathlib proves the ideal-counting asymptotic. [Ideal count](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/NumberField/Ideal/Asymptotics.html#NumberField.Ideal.tendsto_norm_le_div_atTop%E2%82%80)

Put $a_0=1.499$, $b_0=1.501$ and select scales $X_j$ with $X_{j+1}=X_j^{b_0/a_0}$ and fixed $X_1>1$. The sums of $h(p)/p$ in the bins $(X_j^{a_0},X_j^{b_0}]$ are bounded above by a fixed constant by ordinary Mertens and $h(p)\le3$. Their partial sums through $j=J$ are at least $J\log(b_0/a_0)-O_F(1)$. Therefore bins of mass at least $\frac12\log(b_0/a_0)$ have positive lower density among these indices. All following estimates concern one such bin, with $X=X_j$ sufficiently large and $Y=X^{1/56}$.

## Removing large covering radii

For each nonexceptional prime $p$, a projective root defines an index-$p$ lattice $\Lambda$ in $\mathbb Z^2$. Every vector in it satisfies $p\mid F(u,v)$. Write $\lambda_1,\lambda_2$ for its successive minima in the Euclidean norm. A reduced basis gives $\lambda_1\lambda_2\ll p$ and a fundamental parallelogram of diameter $O(\lambda_2)$. Call the lattice good when $\lambda_2\le X^{1-\epsilon}$, where $\epsilon=0.247$.

In a dyadic range $P<p\le2P$, every other root lattice has a nonzero shortest vector of norm $\ll P/X^{1-\epsilon}$. For $P\le X^{1.502}$ and $P>Y/2$, this vector has size less than $p$, so its projective residue determines its slope. Each nonzero vector in the indicated box contributes to $O_F(1)$ primes in the range, since $p\mid F(u,v)$ and $0<|F(u,v)|\ll_F P^3$. Thus the number of discarded root lattices is $O_F(1+P^2/X^{2-2\epsilon})$. Their total $1/p$ mass in the anchor bin is $o_F(1)$, since $p\le X^{1.501}$ and $1.501<2-2\epsilon$.

A root lattice contains $O(1+X^2/p)$ primitive points of $[X,2X)^2$. Distinct reduced ratios differ by at least $p/(4X^2)$. All discarded lattices with $Y<p\le X^{1.502}$ therefore contribute in total
\[
 O_F\big((1+X^2/Y+X^{1.502+2\epsilon})\log X\big)
      =o_F\big(X^2/(\log X)^3\big).
\]
Here summing the term $P^2/X^{2-2\epsilon}$ alone costs less than summing it times $X^2/P$ over this range. [Primitive spacing](SquarefreeCubicSpacing.lean)

## Sieve on a good root lattice

Write $g(r)=r^{-2}\#\{(u,v)\bmod r:F(u,v)=0\}$ for primes and extend multiplicatively on squarefree integers. Put $V(Y)=\prod_{r\le Y}(1-g(r))\gg_F(\log Y)^{-3}$. For a good slope at $p>Y$, the congruences modulo a squarefree $d$ supported on primes at most $Y$ give exactly $d^2g(d)$ cosets of $d\Lambda$. For each coset, fundamental cells meeting the boundary of the square lie inside a boundary strip of width $O(d\lambda_2)$. Comparing areas of cells with the inner and outer squares gives
\[
 A_d=\frac{X^2}{p}\,g(d)\left(1+O(dX^{-\epsilon})\right)
 \quad\text{whenever } dX^{-\epsilon}=o(1).
\]
This estimate includes the translate of the lattice inside the fixed parameter square.

The signed lower Bonferroni weight $W$ and the upper weight $U=\prod_j U_j$ from the finite sieve have coefficient absolute values at most one, and both are supported on $d\le Q\ll_F Y^{13+4/7}$. Their respective independent-model means are at least $V(Y)/20$ and at most $C V(Y)$ for an absolute $C$. For the upper bound, the excess in each block is bounded by its first omitted factorial moment. Dividing by the model survival probability of the block and summing gives a convergent factorial series, as in the proof for $W$.

Here $Q\le X^{0.243}$ for sufficiently large $X$. Since $d g(d)\le3^{\omega(d)}\ll_{\eta}d^{\eta}$, with $\eta=0.01$, the total discrepancy for either weight at each slope is
\[
 \ll_F (X^2/p) X^{-\epsilon} Q^{1.01}
   = O_F\big((X^2/p)X^{-0.001}\big).
\]
The bound on $3^{\omega(d)}$ follows by absorbing the finitely many primes below $3^{1/\eta}$ into the constant. The number of $Y$-rough parameter values in this slope is consequently bounded above and below by positive absolute constant multiples of $V(Y) X^2/p$. The starting scale may depend on $F$. [Block weights and modulus exponent](quantitative_squarefree_cancellation.md)

## Extracting the failure primes

Sum the lower estimate over good anchor slopes at $X^{1.499}<p\le X^{1.501}$. Their prime-root mass is bounded below. Each value $0<|F(u,v)|\ll_F X^3$ has at most two distinct anchor primes for large $X$. Within one prime, distinct slopes cannot share a point of the box since $p>2X$. We obtain $\gg_F X^2V(Y)$ rough pairs with an anchor. Removing nonprimitive pairs and primitive square hits costs $O_F(X^2/Y+X^{3/2})$, by the ordinary large-square estimate; roughness excludes every smaller common or square prime. Every remaining $D=|F(u,v)|$ is squarefree. The anchor bounds all its prime factors by $\max(X^{1.501},C_F X^{3-1.499})\le X^{1.502}$. Since $Y^{169}>C_F X^3$ eventually, $D$ has at most 168 prime factors. [Square and common-prime tail](SquarefreeRoughTail.lean)

Let $d$ be the least positive divisor of $D$ for which $nd^3$ is represented, and choose its largest prime $p$. The nonrepresentation hypothesis gives $d>1$. Then $p\in E$ with $q=d/p$, and $Y<p\le X^{1.502}$. Sum the upper good-lattice count over these $p$ and their at most three roots. The discarded lattices have already been bounded in total by $o_F(X^2 V(Y))$. Dividing by $X^2 V(Y)$ proves
\[
 \sum_{X^{1/56}<p\le X^{1.502},\ p\in E} \frac1p \gg_F 1
\]
at every sufficiently large anchor-rich scale. Each fixed prime belongs to at most $2+\log(56\cdot1.502)/\log(b_0/a_0)$ enlarged bins. There are $\gg_F\log\log T$ rich bins with upper endpoint at most $T$, proving the assertion.

The positive-constant prime-root estimate needed for the anchor bins is now kernel checked. For this weaker constant, one can avoid the index of the generated order entirely. Reduction of the scaled generator in any degree-one quotient gives a root at $p$, or the leading coefficient vanishes and supplies the projective point at infinity. The number of primes over $p$ is at most the field degree, which only changes the constant. For arbitrary positive integers $m<n$, Lean checks linear growth in the total root-prime harmonic mass of explicit intervals $(t^m,t^n]$, where $t=2^{(m+i)2^j}$ and $0\le i<m$. Taking $m=1499,n=1501$ provides the anchor intervals above at $X=t^{1000}$. [Finite Euler product](DegreeOnePrimeEuler.lean) · [Ideal count](DegreeOneIdealCount.lean) · [Higher residue degrees](DegreeOnePrimeNorm.lean) · [Logarithmic lower bound](DegreeOnePrimeGrowth.lean) · [Residue roots](DegreeOneCubicMass.lean) · [Every upper endpoint](DegreeOneCubicIntervals.lean) · [Integer anchor intervals](DegreeOneCubicBins.lean)
