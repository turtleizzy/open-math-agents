# Sum of three cubes, 2 December 2026

The general conjecture remains open. The project checker accepted a Lean proof that reduces the original declaration to two assertions about integer representations. One removes $p^3$ from $p^3(27m)$ for a prime $p\equiv1\pmod3$. The other removes 27 from $27n$ when $n\not\equiv4,5\pmod9$. The locally checked file matches Git blob `7851dd4abd1c1ce99abd98a63136162472731816` in the public submission. [Lean reduction](https://github.com/turtleizzy/open-math-agents/blob/34906aa82daff833e5b0069f9d8d12b6d6fa3bdb/reductions/SumOfThreeCubes.isSumOfThreeCubes_iff_mod_9.R2.lean) · [Reduction PR](https://github.com/lefttosolve2/open-math-agents/pull/166299)

| Modulus and target | Coordinates required | Guaranteed fraction of all congruence solutions | Equality cases |
|---|---|---:|---|
| $3^h,\ h\ge5$, target $27n$, admissible $n$ | All divisible by 3 | $1/7$ | Every $n\equiv3,6\pmod9$ |
| $p^h,\ h\ge4$, target $p^3n$, prime $p\equiv1\pmod3$ | All divisible by $p$ | $1/3$ | $p=7,\ n\equiv2,3,4,5\pmod7$ |

Both bounds include every depth indicated. For cancellation of an entire $p^e$ from the coordinates, the lower bounds are $1/(6e+1)$ at three and $1/(2e+1)$ at the split primes, at depths at least $3e+2$ and $3e+1$ respectively. [Proof at three](SharpThreeCancellation.lean) · [Proof at split primes](SharpSplitPrimeCancellation.lean) · [Equality at seven](SmoothPrimeCancellationSeven.lean) · [Prime powers](GeneralCancellationPowers.lean)

An explicit two-parameter family also admits genuine integral cancellation. For integers $r,s$ prime to three, set $u=3r+s$ and $v=3r-s$. The target $n=3(rs)^3u(u^2+72v^2)$ has the integral triple $rs(u-6v,u,u+6v)$. The construction provides another triple with cube sum $27n$ and a coordinate prime to three, and verifies the elliptic tripling relation. [Family and both cube identities](RamifiedTripling.lean) · [Fixed-target division tests](ramified_fiber_saturation.md)

For arbitrary $n$ the open step is to reach a divisible triple over the integers. An integer triple in that subset divides coordinatewise to give exactly the representation sought. Even imposing the full Brauer–Manin condition leaves an adelic point in the required subset for every admissible nonzero $n$. [Counting argument at three](cancellation_local_mass.md) · [Counting argument at split primes](split_prime_cancellation_mass.md) · [Adelic calculation and literature](adelic_cancellation_mass.md)

A further constraint applies to attempts to construct integer points with polynomial families. For $n\equiv 3,4\pmod7$, a nonconstant rational polynomial triple with constant cube sum $n$ and an integral specialization at a rational parameter must have a coordinate of degree at least 12. This argument uses a separate exhaustive finite-field computation in C++. [Argument and verifier](fixed_target_polynomials/degree_nine_mod_seven.md)

## Reproduce the verification

The new modules compiled individually in Lean 4.33.1. The aggregate audit checked 1,057 named declarations across the 360-module research build. Every printed dependency was among `propext`, `Classical.choice`, and `Quot.sound`. The reproduction script builds the modules from source and checks the dependencies against this list. [Reproduction script](check.sh) · [Lean axiom reports](lean-axioms.txt) · [Project checker verdict](reduction-verdict.json)

With the project’s pinned Formal Conjectures checkout available, run the following commands from the repository root. Set `OMA_FC` if that checkout is outside the project’s default `.oma/formal-conjectures` directory.

```sh
bash research/SumOfThreeCubes.isSumOfThreeCubes_iff_mod_9/check.sh
bash tools/check.sh reductions/SumOfThreeCubes.isSumOfThreeCubes_iff_mod_9.R2.lean /tmp/three-cubes-r2-verdict.json
```

## General denominator descent, 2 December at 11:10 UTC

For every admissible integer $n$ and every cutoff $L$, Lean proves that there is a positive squarefree $D$ with at most 42 prime factors, all greater than $L$, for which $D^3n$ is a sum of three integer cubes. An integral representation permits $D=1$. The original conjecture is equivalent to a single outstanding assertion. For all sufficiently large primes $p$, if $|m|<p^{124}$, every prime factor of $m$ is smaller than $p$, and $p^3m$ is represented, then $m$ is represented. The exponent and factor bound use the formalized Mertens theorem. [Lean equivalence](SquarefreeBoundedCancellationTheorem.lean) · [Definitions of both statements](SquarefreeCancellationWindow.lean) · [Quantitative proof](quantitative_squarefree_cancellation.md)

There is a separate result on exact denominators. For every admissible $n$, every positive modulus $M$ and every unit class $r$ modulo $M$, there are arbitrarily large squarefree exact denominators $D\equiv r\pmod M$ with all prime factors above any prescribed cutoff. The 42-factor bound above and the residue prescription are separate existence theorems. [Exact denominators](SquarefreeDenominatorProgressions.lean)

The direct descent starts at $a^3+b^3+c^3=nd^3$. If $M\mid a^3+b^3$ and $\gcd(M,b^2d)=1$, the single congruence $b^2d\,s\equiv ac^2t\pmod M$ forces $M^2$ to divide all four coordinates of the tangent construction. After that division the new denominator is the value of an integral binary cubic. The first bound on a nonzero value depends on the starting point. A proof of descent still needs a new denominator smaller than $|d|$ at a hypothetical least denominator $|d|>1$. The three possible coordinate pairings, whenever their chart hypotheses hold, give bases of one common lattice of tangent directions. [Square divisibility](QuarticTangentSquareLattice.lean) · [Quantitative bound](QuarticTangentShortDescent.lean) · [Intrinsic lattice](TangentBoundaryLattice.lean)

The analytic route also has an unconditional input. For each irreducible denominator cubic and integers $0<h<k$, there is a constant $c>0$ and arbitrarily large $t$ such that the primes $t^h<p\le t^k$ where the cubic has a root carry reciprocal sum at least $c$. The formal proof uses ideal counting and degree-one prime ideals. The separate formalization of the Heath–Brown–Moroz theorem on prime values of a translated binary cubic still needs its analytic estimates. [Interval theorem](DegreeOneRichIntervals.lean) · [Degree-one prime counts](DegreeOnePrimeGrowth.lean) · [Prime-values formalization](hbm_translated_formal_progress.md)

A polynomial identity of the form $x(T)^3+y(T)^3+z(T)^3=mT+n$ over $\mathbb Q$, with $m\ne0$, requires at least one coordinate of degree greater than five. The kernel checked both coefficient charts and every elimination identity in an independent rebuild. This restriction concerns polynomial families. The integral conjecture remains open. [Degree-five theorem and reproduction instructions](polynomial_degree_five/degree_five.md)

The source replay covered 496 top-level research modules. The Lean audit inspected the transitive axioms of all 8,087 exported theorem and axiom declarations in those modules. Every dependency was among `propext`, `Classical.choice`, and `Quot.sound`. The generated degree-five proof has a separate clean build and axiom check. The project checker also accepted the standalone R3 implication from its two explicitly stated prime-power cancellation hypotheses to the original declaration. [Corpus checker](check_research_corpus.sh) · [Degree-five checker](polynomial_degree_five/check_lean.sh) · [R3 reduction](../../reductions/SumOfThreeCubes.isSumOfThreeCubes_iff_mod_9.R3.lean) · [R3 checker verdict](r3-reduction-verdict.json)

Run the following from the repository root with the pinned Formal Conjectures checkout available. For the full corpus, set `BV_PROJECT` to a prepared checkout of `kimihiro64/bombieri-vinogradov` at `7a1748306e026825ed6a5555516cc2f28989b2ac` with its Lake dependencies and the LeanArchitect and checkdecls libraries built. The script verifies the pins and recompiles the two original PrimeNumberTheoremAnd arithmetic modules it needs. Positional module names select a smaller import closure. [External dependency pins](prepare_mertens.sh) · [Bombieri–Vinogradov checkout](https://github.com/kimihiro64/bombieri-vinogradov/tree/7a1748306e026825ed6a5555516cc2f28989b2ac)

```sh
bash research/SumOfThreeCubes.isSumOfThreeCubes_iff_mod_9/check_research_corpus.sh
bash research/SumOfThreeCubes.isSumOfThreeCubes_iff_mod_9/polynomial_degree_five/check_lean.sh
bash tools/check.sh reductions/SumOfThreeCubes.isSumOfThreeCubes_iff_mod_9.R3.lean /tmp/three-cubes-r3-verdict.json
```

## Failure primes and pairs of exact denominators, 2 December at 12:50 UTC

Fix an admissible integer $n$. A failure prime is a prime $p>\max(3,|n|)$ for which there is a positive squarefree $q$ coprime to $pn$, with every prime factor of $q$ smaller than $p$, such that $n(pq)^3$ is a sum of three integer cubes and $nq^3$ is unrepresented. If $n$ is an integral counterexample, its failure primes satisfy
$$
\sum_{\substack{p\le X\\ p\text{ a failure prime}}}\frac1p\ \ge\ c_n\log\log X
$$
for a constant $c_n>0$ and all sufficiently large $X$. If $n$ is represented, scaling its triple shows that its failure set is empty. Thus it would suffice to find arbitrarily large cutoffs at which the normalized sum tends to zero for each admissible $n$. That upper bound remains open. Lean also proves the positive lower bound after restricting to primes with a root of one fixed irreducible chart and witnesses with $q<p^{24001}$ and at most 24,001 distinct prime factors. [Fixed-target density and equivalences](PositiveDensityCubeCancellation.lean) · [Bounded witnesses](BoundedDensityCubeCancellation.lean) · [Counting argument](positive_density_cube_cancellation.md)

For every admissible $n$ and positive modulus $M$, there is a positive gap $K$ and arbitrarily large $D$ such that $D$ and $D+K$ are exact denominators of two rational representations of $n$. They are coprime to each other and to $M$. The same coordinate witnesses both denominators. At a counterexample all three coordinates can be required to be individually reduced. The construction uses units in a real quadratic field to preserve a polar quadratic and the difference of two values of the denominator cubic. The gap may depend on $n$ and $M$. [Lean theorem](CubicDenominatorGaps.lean) · [Construction and numerical example](coprime_denominator_gaps.md)

A separate operation on the elliptic curve obtained by fixing one coordinate gives an explicit formula for the change of denominator. Its algebra is checked in Lean. The argument producing arbitrarily large decreases at selected starting points uses elliptic-curve specialization outside the formal proof. Applying a decrease to a point of least denominator greater than one is still open. In the Heath–Brown–Moroz formalization, the primitive Type I estimate for regular squarefree ideals and a progression that forces all squarefree divisors into that family have been verified. The prime-producing estimate still requires further analytic work. [Elliptic construction](fiber_ratio_tangent_contraction.md) · [Type I theorem](HBMTranslatedRegularTypeI.lean) · [Sifted progression](HBMTranslatedSiftedProgression.lean)

An independent source replay accepted all 562 top-level research modules in this checkpoint. Lean inspected the transitive axiom dependencies of all 8,735 exported proof declarations. Every dependency belonged to `propext`, `Classical.choice`, and `Quot.sound`. The general conjecture remains open. [Corpus checker](check_research_corpus.sh)

## Removing all old primes with chords, 2 December at 13:53 UTC

For every hypothetical admissible counterexample and every fixed nonzero modulus, Lean constructs pairs of rational points with arbitrarily large, coprime exact denominators at a fixed positive distance from each other. Each denominator avoids the given modulus and is reduced in all three coordinates. Join the first point to each of the six coordinate permutations of the second and take the third intersection with the cubic surface. In every case this gives a finite rational point whose displayed denominator is coprime to the full product of the two old denominators. The new denominator can contain larger primes. A bound that makes this operation decrease a denominator of least size would contradict the counterexample hypothesis. [Point-level theorem](CubicGapCounterexampleChords.lean) · [Construction and size calculation](cubic_gap_pencil_chords.md)

For every admissible target, a separate construction gives arbitrarily large clusters of any fixed number of pairwise coprime exact denominators. For a cluster of size $h$ with smallest denominator $D$, its width is at most $C_{n,h}D^{1/3}$, uniformly in all finite prime exclusions. Particular two-pole rational curves also admit an explicit deletion of any first-power prime in a fixed progression away from the constant prefactor. Their existence with sufficient coverage of the denominator primes is an open issue. [Denominator clusters](coprime_denominator_clusters.md) · [Prime deletion](TwoPolePrimeDeletion.lean) · [Scope of the curve estimates](failure_curves.md)

Lean now verifies Vaserstein’s rational endpoint coefficient restriction for polynomial sections of the linear target in every degree. A normalized family invariant under cubic rotation would yield such a section. The parallel Heath–Brown–Moroz formalization verifies the large-denominator Fourier estimate in its source range. The small-modulus coefficient cancellation, geometric reduction and final sieve comparison are among the open formalization steps. [Vaserstein’s lemma in Lean](polynomial_flex_alignment.md) · [Fourier bounds and remaining hypotheses](hbm_translated_formal_progress.md)

Independent source verification and a Lean axiom audit covered all 624 top-level modules in this checkpoint and all 9,243 exported proof declarations. Each theorem used only axioms from the allowed set. The separate degree-five certificate and upstream reductions retain their own reproduction commands above. [Corpus checker](check_research_corpus.sh)

## Squarefree clusters and prescribed cancellations, 2 December at 15:12 UTC

For every admissible target and every positive integer $h$, Lean produces arbitrarily large sets of $h$ pairwise coprime **squarefree exact denominators**. Their width is at most $C_{n,h}D^{2/3}$, where $D$ is the smallest member. The constant works for every additional finite set of primes to avoid. At a hypothetical counterexample one can extract a **different genuine cancellation failure** from each member of such a cluster. All the extracted primes can exceed any chosen cutoff. An independent reproduction of these theorems and their imports checked 162 modules and 2,024 proof declarations. [Clusters and failure extraction](squarefree_denominator_clusters.md)

On any fixed rational chart with one repeated rational pole and a simple linear denominator factor, a single residue condition on a squarefree denominator suffices to remove the **entire** denominator. A finite collection of such charts shares a progression. At a counterexample every chart in the collection misses all exact denominators in that progression, despite their unconditional existence on the surface. Other repeated rational factors admit elementary size bounds. A repeated separable nonrational pole of degree at least two contributes only logarithmically many squarefree denominators up to any bound. [Deletion, counting, and hypotheses](repeated_pole_denominators.md)

On the exceptional conics in the tangent pencil, the kernel-checked steps include rational parametrization, approximation on the parameter line, local lifting, uniform projective elimination, and the real lower height estimate. The accompanying argument constructs arbitrarily strong decreases at selected points. Its application to a point of least denominator remains open. [Exceptional conics and the precise descent gap](cubic_gap_exceptional_contraction.md)

The analytic argument produces prime companions in prescribed residue classes and allows independent cubic splitting fields for the successive choices of tangent pencil. The Lean files verify the local polynomial identities and the finite counting implications. Translating the full analytic estimate of Heath-Brown and Moroz into Lean remains work in progress. New verified pieces include the small-cross-product bound and the field norm, trace, and logarithmic unit boundary counts. [Companion progressions](semiprime_progressions.md) · [Independent fields](independent_companion_charts.md) · [Analytic formalization](hbm_translated_formal_progress.md)

The independent source replay verified all 699 top-level modules in this checkpoint. The kernel audit examined all 9,952 exported proof declarations and found only the three permitted axioms. [Corpus checker](check_research_corpus.sh)
