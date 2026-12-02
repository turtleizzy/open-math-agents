# Positive lower harmonic density of failed cancellations at a counterexample

Fix an integer $n\not\equiv\pm4\pmod9$. Write $E_n$ for the primes $p>\max(3,|n|)$ admitting a positive squarefree $q$ coprime to $pn$, all its prime factors smaller than $p$, for which $n(pq)^3$ is a sum of three integer cubes and $nq^3$ is unrepresented. Lean proves that if $n$ is unrepresented, there is a constant $c_n>0$ such that for every sufficiently large $X$,
\[
  \sum_{\substack{p\le X\\p\in E_n}}\frac1p\ge c_n\log\log X.
\]
If $n$ is represented, $E_n$ is empty by scaling. Thus zero upper harmonic density of $E_n$ is equivalent to representability. Finding an upper bound of this strength for every admissible $n$ remains open. [Fixed-target theorem](PositiveDensityCubeCancellation.lean)

The underlying result holds for every integral binary cubic $F$ with coprime endpoint coefficients, nonzero leading coefficient and irreducible $F(T,1)$ over $\mathbb Q$. Suppose that for some fixed $K$, a set of primes $E$ meets the prime divisors of every nonzero squarefree $|F(u,v)|$ with $u,v$ coprime and all prime factors exceeding $K$. Then $E$ has positive lower harmonic density. For the fixed-target application a tangent chart gives integral representations of $nF(u,v)^3$. Among the divisors of a surviving $|F(u,v)|$, take the least $d$ such that $nd^3$ is represented. Its largest prime divisor produces an element of $E_n$. [Blocking sets for a cubic](CubicHarmonicBlockingDensity.lean) · [Chart and divisor argument](HarmonicCubeCancellation.lean)

For the counting argument take a square $[X,2X)^2$, $X=t^{7000}$. Among the projective root primes in $(t^{8000},t^{9000}]$, each prime has a root lattice with covering radius at most $t^{6600}$ for large $t$. A grouped sieve deletes divisibility by the primes up to $Y=Z^7$, where $Z\le t<Z^8$. The same independent-model survival product $V$ appears in both the lower and upper estimates for the number of remaining points on a root lattice. For every translated root lattice with that covering radius and determinant $p>Y$, the count lies between $X^2V/(40p)$ and $21X^2V/p$. The proof uses a finite upper Bonferroni weight on the same modulus support as the lower weight, translated lattice counts, and the pinned Mertens reciprocal-prime estimate. The normalization satisfies $ZV\ge1$ for large $t$. [Uniform lattice estimates](CubicHarmonicCalibration.lean) · [Weight error](CubicHarmonicLatticeWeight.lean) · [Upper sieve](CubicHarmonicUpperWeight.lean) · [Mertens source bridge](SquarefreeMertensReference.lean)

The cubic height bounds the number of distinct anchor primes per value by two. Any obstructing prime at an anchored pair is below $t^{13001}$. The contribution of pairs sharing a parameter factor or having a square divisor costs at most $3t^{11000}+32X^2/Y$. For the remaining primes, each good root lattice contributes at most $21X^2V/p$, with at most three roots per prime. Across all root lattices below the cofactor cutoff, the total primitive population on exceptional lattices is at most $13001\cdot81 X^2/t^2$. A failure of the radius bound yields a short integer vector on its line. Sorting the primes by $\lfloor\log_t p\rfloor$ bounds the number of such lines, and separation between primitive fractions bounds the population per line. [Anchor count](CubicHarmonicRoughAnchor.lean) · [Square tail](CubicHarmonicRoughDeletion.lean) · [Exceptional lattices](CubicHarmonicBadLines.lean)

Let $H_F(T)$ denote the reciprocal sum of the projective root primes up to $T$. The count implies, for any $\epsilon>0$ and all sufficiently large $t$,
\[
 H_F(t^{9000})-H_F(t^{8000})
 \le5040\sum_{\substack{p\in E,\;t<p^8\\p\le t^{13001}}}\frac1p+\epsilon.
\]
Number-field ideal counting gives the required cumulative lower bound for $H_F$. Summing over overlapping windows and interpolating between double-exponential cutoffs gives the claimed lower bound for every sufficiently large $X$. Every analytic input has a Lean proof. Run the research checker with the single root module named below to rebuild its dependencies, verify the external source pins and audit the transitive axioms. [Cumulative root-prime estimate](DegreeOneCubicBins.lean) · [Overlap and interpolation](CubicHarmonicIntervalOverlap.lean) · [Research checker](check_research_corpus.sh)

```sh
bash research/SumOfThreeCubes.isSumOfThreeCubes_iff_mod_9/check_research_corpus.sh PositiveDensityCubeCancellation
```
