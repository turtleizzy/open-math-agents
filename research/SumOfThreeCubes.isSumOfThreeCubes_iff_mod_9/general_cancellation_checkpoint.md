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

## Prescribed denominator factors, 2 December at 15:50 UTC

For any integer \(n\), positive \(D,M\), unit class \(r\bmod M\), and \(L\ge3\), the precise condition for an exact denominator \(Dq\) with \(q\equiv r\bmod M\) and a rough squarefree cofactor is \(3\mid D\) or \(n\not\equiv4,5\bmod9\). All prime factors of \(q\) exceed \(L\), \(q>L\), and \(\gcd(D,q)=1\). The kernel also verifies that \(q\) can have at most 42 prime factors with **all these conditions holding simultaneously**. In rational coordinates the exact statement identifies every integer that clears all three coordinates as a multiple of \(Dq\). The general conjecture still requires exact denominator one. The stronger prime-cofactor statement uses the translated prime-values theorem as an explicit Lean hypothesis. [Proof and verification links](scaled_denominator_criterion.md)

The exceptional-conic construction now supplies its auxiliary nonsquare prime and an actual finite-field point beyond any cutoff, for each irreducible integral denominator cubic and the specified exclusions. Separate results produce a contracting Pell orbit from a suitable rational seed and identify the output with the third intersection on the original surface. Uniform descent from a point of least denominator remains open. [Auxiliary point](CubicGapExceptionalAuxiliaryPoint.lean) · [Contracting orbit](CubicGapExceptionalContractingOrbit.lean) · [Chord comparison](CubicGapExceptionalExactResidual.lean)

In the prime-values formalization, the kernel checks the weighted truncation of the trace-wedge content and a finite Fourier energy estimate for trace matrices with arbitrary nonzero determinant. These are two estimates used in the published argument. The global prime-producing comparison remains a separate obligation. [Weighted truncation](HBMTranslatedMobiusSource.lean) · [Finite-index energy estimate](HBMTranslatedIndexedEnergy.lean)

An independent source replay accepted all 737 research modules in this checkpoint. The kernel audit covered 10,253 exported proof declarations and found only the three permitted axioms. A separate clean reproduction of the elementary scaled-denominator criterion and its imports checked 103 modules and 1,396 proof declarations. [Corpus verification script](check_research_corpus.sh)

## Four prime denominators on one surface, 2 December at 16:45 UTC

At any hypothetical admissible counterexample \(n\), four distinct primes satisfying \(p_1+p_4=p_2+p_3\) occur as exact denominators of rational points on **one** cubic surface \(x^3+y^3+z^3=nq^3\) with no integral point. Every prime among the four, and every prime in the squarefree multiplier \(q\), can exceed a prescribed cutoff. A single set of primes of positive lower harmonic density has this simultaneous realization property for each of its finite subsets, with a multiplier depending on the subset. Arbitrarily many disjoint pairs with the same sum occur within an interval of length \(O((\log p)^2)\) at arbitrarily large primes. [Four-point criterion and compatible witnesses](common_prime_denominators.md) · [Dyadic counting argument](additive_cancellation_patterns.md)

A second theorem puts any prescribed number \(h\) of prime denominators on an unrepresented \(m=nq^3\), with \(\omega(q)\le41h\) and \(|m|<p^{126h+1}\) for every selected \(p\). These bounds use an unconditional binary cubic sieve at a scale on which finitely many further prime exclusions can be chosen after that scale. The additive relation uses the first theorem. Deriving an integral representation from the simultaneous prime-denominator points remains open. [Bounded multiplier](BoundedCommonPrimeTwists.lean) · [Sieve theorem](RoughCubicFiniteExclusions.lean)

The tangent construction now gives, on every admissible nonzero target, a rational point of the moving cubic meeting simultaneous prescribed local neighborhoods for the exceptional conic argument. For a fixed affine source on a noncube target, explicit Jacobian identities certify smoothness of its quartic of tangent directions. The Hecke formalization supplies the finite residue characters as actual ideal characters in odd degree, an angular truncation estimate, and Euler product nonvanishing for real part greater than one. The required uniform prime-ideal estimate near one remains open. [Moving points](CubicGapExceptionalEveryTargetMoving.lean) · [Fixed-source quartic](FixedSourceTangentQuartic.lean) · [Hecke results and remaining estimates](hbm_translated_formal_progress.md)

The source replay accepted all 805 research modules. Lean audited the transitive axioms of 10,760 exported proof declarations, with every dependency in the allowed set. A separate clean run of the four-prime criterion with individual bounded witnesses checked 106 modules and 1,309 declarations. [Reproduction script](check_research_corpus.sh)

## Finite chords with large common factors, 2 December at 17:44 UTC

On the common unrepresented cube multiple forced by a hypothetical counterexample, \(h\) disjoint equal-sum pairs of prime denominators in \((P,2P]\) can be chosen so that each ordinary third point is finite and its four homogeneous coordinates share a factor \(\ell^3\). Here \(\ell\gg_{n,K,h}\sqrt P/(\log P)^2\) is prime, and all the pairs lie in one interval of length \(O(P/(\log P)^2)\). A second choice gives factors \(3^{3b-1}\) for growing depths \(b\) at three. For any two actual prime-denominator points, a primitive direction \(V\) and one explicit integer polar determine which prime powers outside the two input primes cancel. A bound forcing an integral third point remains open. [Theorems and arithmetic test](matched_prime_chords.md)

For primes at which \(2,m,m/3\) are all noncubes, at least two coordinate permutations give a finite third point whose denominator avoids both input primes. Lean proves this for any supplied pair meeting the residue hypotheses. The separate argument producing many such primes draws on the external analytic estimates of Heath-Brown, Moroz, and Maynard. [Two-prime chord theorem](PrimeChordTwoPlace.lean) · [Analytic supply argument](kummer_prime_chord_supply.md)

The fixed-source elliptic construction includes four marked points whose reduction characters form an invertible matrix modulo \(13\) on an explicit smooth fiber. The kernel verifies these certificates. The rank and specialization deductions use classical elliptic-curve results. Separately, the Hecke formalization proves divergence of the reciprocal sum for degree-one prime ideals on which a given nontrivial ordinary class character is nontrivial. For the principal character it proves a leading asymptotic for the exponentially weighted reciprocal sum uniformly over polylogarithmic moduli. Short-interval prime counts and the required nonprincipal angular estimate remain open in Lean. [Fixed-source certificates](fixed_source_exceptional_fibers.md) · [Denominator heights](fixed_source_exceptional_heights.md) · [Prime-ideal results](hbm_translated_hecke_boundary.md)

The independent source replay covered 850 modules. Its audit checked 11,092 exported proof declarations and found only the three permitted axioms. A separate build from fresh objects checked 2,241 proofs in the 185 modules supporting the earlier common-twist and bounded-multiplier theorems. [Corpus verification script](check_research_corpus.sh)

## Denominator-three descent by a split quadratic

For a reduced input at denominator three the residual equation of a line is a quadratic. If its leading coefficient after dividing a common content is a prime, an integer-square discriminant gives an integer triple for the original target. The parity correction uses a raw leading coefficient twice a prime when all normalized input coordinates are odd. For any admissible input and any prescribed finite set of places, the paper construction using the Heath-Brown–Moroz prime theorem gives infinitely many candidate prime directions whose quadratic splits at those places, at infinity, and at the varying prime as well. The implication from a global square to an integer triple, the parity identities and the chart calculations are kernel-checked. Finding the global square remains open. [Local prime supply and explicit families](ramified_prime_direction_square.md) · [Cancellation of the content](RamifiedParityContent.lean)

A real height inequality excludes global splitting for large primes from bounded real sectors. An explicit unimodular change of variables and a lower sieve give candidate directions of the required height with a bounded number of prime factors. A fixed smooth plane permits only finitely many globally split directions in these shrinking sectors. Two exact local calculations on the tangent chart of the surface with target nine exclude both aligned directions for some inputs. Another family gives two integral points after changing the direction on the same input. [Size bounds and direction construction](ramified_direction_cusp_supply.md) · [Same-source obstruction and examples](cusp_split_directions.md)

The cycle construction can discard all eight input primes on one target. Its paper argument does not control the remaining denominator. Separately, the Hecke formalization now gives a true smoothed nonprincipal ideal sum of order at most a constant times $qY^2$, and holomorphy of its Mellin transform in the cubic case for real part greater than $2/3$. The prime asymptotics needed from Heath-Brown–Moroz remain external. [Eight-prime construction](semiprime_chart_cycles.md) · [Hecke bounds](hbm_translated_hecke_boundary.md)

The full research replay at this checkpoint covered 909 source modules and audited 11,598 proof declarations with only the three permitted axioms. A second clean build from this snapshot recompiled the seven selected roots covering the parity repair, local charts, composite denominator and cusp examples. It audited 161 declarations in their 14-module dependency closure. [Corpus verification script](check_research_corpus.sh)

## One explicit starting point for every target

For each admissible noncube $n$, an explicit Richmond point of exact denominator $3(9n^2-3n+1)$ gives a single sufficient test. Choose an integer offset so the remaining quadratic has prime leading coefficient and integer-square discriminant. One root then gives an actual integer triple of cube sum $n$. Lean checks the implication with the exact type of the original declaration. The prime and the global square still need to occur together. The same argument works from any reduced denominator, including both cancellations in the open reduction PR. [Explicit formulas](richmond_prime_square_criterion.md) · [Arbitrary denominators and local prime directions](arbitrary_denominator_prime_directions.md)

At each fixed source, a single integer determined by the source bounds every common factor of the two polars and the direction's cube sum, including prime powers. At good primes the full congruence solutions come from pairs of source cubes that cancel. This limits how much the leading coefficient can be reduced by dividing out common factors. [Polar resultant and the local classification](fixed_source_polar_content.md)

There is also a paper construction of genuinely split chords on each prescribed admissible noncube surface. For infinitely many selected points of prime denominator $p$, the two other rational points have exact denominators with product smaller than $p/\Lambda$, for any fixed $\Lambda>0$. The selected sources vary, and both new denominators grow. A proof that the operation can restart at an arbitrary resulting point would be needed for an iteration to denominator one. [Nodal plane and ideal factorization](nodal_torus_prime_source_factorization.md)

For nonquadratic finite characters in cubic number fields, the Hecke formalization now proves a zero-free region of logarithmic width uniform in the modulus, archimedean frequency and height. The estimates for real characters and the prime-ideal asymptotic used in the sieve remain open in Lean. Other new calculations give rank and height bounds on smooth planes and obstructions to square discriminants on explicit affine slices. [Hecke estimates](hbm_translated_hecke_boundary.md) · [Smooth plane heights](three_pole_trisection_heights.md) · [Affine slices](prime_direction_affine_slices.md)

The independent source replay passed 952 modules. The kernel audit checked 11,956 exported proof declarations with only the three permitted axioms. A separate build using fresh research objects checked all 252 declarations in the 21-module dependency closure of the explicit criterion, local choices, polar lifts and nodal example. [Reproduction script](check_research_corpus.sh)

## Prime directions and prescribed cubic levels

Using a primitive direction and an arbitrary reduced old parameter recovers seven exact prime-and-square certificates, one example in each admissible residue class. At $n=2$ the old denominator is 93, one residual point is $(49,-47,-24)$, and the other has exact denominator 911. From an arbitrary admissible Richmond source the prime-value construction can also make the three direction coordinates pairwise coprime. An equal-level identity then gives a quadric. Weak approximation on it produces integral triples and two other points of exact denominators $d,q$ on infinitely many target cube classes congruent to the original target to arbitrary prescribed precision. On the exact target the additional cubic equation gives an intersection that is locally soluble at all places for one direction. Finding its global integral point remains open. The equal-level identity, the smooth residue lemma and the seven examples are kernel-checked. The prime supply, Hasse–Minkowski, weak approximation and the uniform point count in this argument are external. [Prime directions on the full lattice](projective_prime_directions.md) · [Midpoint quadric and fixed-level local points](pairwise_prime_midpoints.md) · [Prescribed local quadratic fields](prime_direction_quadratic_fields.md)

For every denominator-three source in the four residue classes $\pm2,\pm3\bmod9$, a finite Lean certificate supplies an actual prime $q>10^6$ with positive residual discriminant and a square root in $\mathbb Z_3$. One certificate achieves $H^3\le q^2\le4H^3$ for the parameters' specified height $H$, between the extreme regimes ruled out on portions of the affine family. An independent example in this height range has a square over the integers. [Interior prime theorem and explicit example](interior_prime_directions.md) · [Second height range and bounded source checks](high_prime_directions.md) · [Fixed-source height bounds](prime_direction_runge_bound.md)

On the original target the nodal construction gives fully split trees of every fixed finite depth with denominators decreasing down both branches. The sources vary with the depth. Uniform coprimality estimates also construct a prime-denominator companion for each fixed rational point, with specified common factors controlled; they do not bound the entire third denominator below the starting one. The analytic formalization now includes a sharp count for degree-one prime ideals for nonquadratic finite characters, and an exceptional-real-character alternative for pairs of distinct nontrivial quadratic finite parts. The sieve theorem supplying prime values of binary cubics still has inputs outside Lean. [Descent trees](nodal_torus_prime_source_factorization.md) · [Prime companions for an arbitrary source](polylogarithmic_prime_companions.md) · [Smooth elliptic plane descent](smooth_plane_half_chords.md) · [Checked analytic estimates](hbm_translated_hecke_boundary.md)

The independent replay passed all 1,007 source modules in this snapshot. Its axiom audit checked 16,251 exported proof declarations and accepted only `propext`, `Classical.choice` and `Quot.sound`. A separate build of the midpoint identities, seven examples, interior-height prime certificates and polar identities rebuilt their 36-module dependency closure from fresh objects and checked 4,425 declarations. [Reproduction script](check_research_corpus.sh)

## The exact level and squarefree multiples

Every admissible noncube level now gives a fixed-direction K3 surface with an integral starting point over every local field and globally abundant points of degrees two and three. Additional choices at eleven and over the reals exclude all rational and real quadratic boundary points. Consequently each fixed algebraic curve on this affine surface has only finitely many points in a bounded-denominator lattice. Lean verifies the characteristic-eleven elimination and the real inequalities. The geometric deductions use classical theorems. [Fixed-level cover, index and integral curves](fixed_level_midpoint_cover.md)

For every prescribed modulus $M$, the midpoint construction also gives infinitely many positive squarefree multipliers $k\equiv1\pmod M$ coprime to $nM$. On the levels $nk$ one fixed direction supplies two integral points on a line whose third point has exact denominator $dq$. Another direction supplies three integral points on one line for infinitely many such levels. The sextic squarefree sieve and the global choices are paper deductions. Reaching $k=1$ on the prescribed level remains open. [Two and three integral representations on squarefree multiples](midpoint_squarefree_multipliers.md)

On the exact target, every rational source lies on a positive-rank smooth plane on which each ordinary rational chord through that source contains an integral lattice point. The point of the lattice can have a different cube sum. A separate elliptic construction removes all old denominator primes on a Zariski-dense orbit of rational outputs, with new primes still unrestricted. Some split nodal planes give the exact denominator change $qJ\longmapsto(J,J)$ on infinitely many admissible cube-free targets. For a fixed positive-rank plane and source, bounded residual denominator gives only finitely many directions. [Integral origins through every rational point](integral_origin_planes.md) · [Elliptic denominator deletion](elliptic_orbit_denominator_deletion.md) · [Nodal plane sections](ordered_parallel_prime_sections.md) · [Explicit conjugate-ruling trace](midpoint_elliptic_ruling_traces.md)

The analytic development treats the principal cubic Dedekind zeta pole and the possible unique simple real zero in the uniform strip for real finite characters. The prime-value sieve used for the direction construction still has external inputs. A geometric obstruction also restricts polynomial lifts of previously known prime-producing forms. [Analytic development](hbm_translated_hecke_boundary.md) · [Polynomial lift obstruction](prime_lift_few_components.md)

The independent source replay passed 1,037 modules and checked 16,515 proof declarations with only the three permitted axioms. A second build from fresh research objects compiled the finite-field boundary, squarefree-pencil identities, small-prime integral-origin tests, nodal sections and explicit ruling trace. It audited all 262 declarations in their 23-module dependency closure. [Reproduction script](check_research_corpus.sh)

## Fixed directions and deletion of every old denominator prime

For a given rational source $(a,b,c)/d$ with $\gcd(d,6nabc)=1$, an explicit tangent and chord construction on the exact surface produces two rational points whose denominators are both coprime to $d$. Lean verifies this implication for all prime powers at once. For noncube $n$ a paper refinement takes one new denominator prime, with all three denominators pairwise coprime. The other new denominator need not be smaller than the starting one. [Old-prime deletion](cycled_tangent_old_denominators.md)

A fixed finite list of directions now supplies locally integral pairs on every nonzero admissible level and many squarefree multiples with two inequivalent integer triples and one fixed prime denominator. At the direction prime $q$ the exact criterion for all three endpoints to be integral is $v_q(n)=1$ or $v_q(n)\ge3$ for sufficiently large $q$. In the real chamber used for these directions, the compactness argument proves that only a density-zero set of targets can have a pair of integer points on any member of the finite list. For each given target there are infinitely many individual directions exhibiting failure of the integral local-global implication. This auxiliary obstruction permits other directions and other integer representations. [Finite choices](finite_midpoint_directions.md) · [Prime criterion](midpoint_integral_prime_fiber.md) · [Height obstruction](compact_chamber_height.md)

A separate polynomial construction simultaneously represents $nk$ and $nk^2$ as three integer cubes for infinitely many squarefree $k$ for each nonzero $n$. The squarefree specialization and almost-prime count use published sieve results. The bounded-prime-factor refinement on the midpoint conics is also a paper deduction. The analytic formalization now controls all compatible ideal harmonics in the nonreal zero-free region under the stated Euler-factor hypothesis; the full prime-values theorem for binary cubics still uses external inputs. [Reciprocal twists](reciprocal_squarefree_twists.md) · [Rough squarefree multipliers](midpoint_rough_multipliers.md) · [Analytic formalization](hbm_translated_hecke_boundary.md)

The source replay passed 1,074 modules and its audit checked 16,741 proof declarations with only the three permitted axioms. A separate build from fresh research objects checked 274 declarations in the 27 modules supporting the new chord, reciprocal-twist, local-prime and real-chamber identities. [Reproduction script](check_research_corpus.sh)

## A locally soluble Thue equation on the exact target

For each nonzero admissible $n$ and modulus $M$, the split quadric construction gives an irreducible binary cubic $G$. An integral solution of $G(u,v)=1$ represents $n$. This equation is soluble over every $\mathbb Z_p$. The same form takes infinitely many positive prime values $k\equiv1\bmod M$, giving two inequivalent integer triples for $nk$ and a third rational triple of universally bounded denominator. A fixed direction suffices for infinitely many cubic fields of signature $(1,1)$ with successively disjoint normal closures. The exact remaining condition amounts to a generator for one cubic order. Further parameter restrictions can preserve the local and prime conclusions while excluding all small nonzero integral values. The global ruling and prime arguments use external theorems. Lean checks the ruling and cubic-order identities, including a case with three integer triples at $n=127$. [Prime multipliers and the exact-target equation](split_midpoint_prime_multipliers.md)

For odd $n=3m$ with $m\equiv\pm1\bmod9$, the prime multiples can have three inequivalent integral representations on the single direction $(1,1,-2)$. Other work gives a fixed-curve obstruction on suitable noncompact directions and a finiteness restriction on prime multipliers from the reciprocal shift. The Hecke formalization verifies a two-coordinate logarithmic angular prime estimate in totally real cubic fields. The exceptional zero, the additional complex phase for mixed signature, and the final binary cubic sieve still require external work. [Three integer triples](cyclic_midpoint_six.md) · [Noncompact real directions](noncompact_midpoint_inert_flex.md) · [Reciprocal prime restriction](reciprocal_prime_classification.md) · [Analytic proof boundaries](hbm_translated_hecke_boundary.md)

The independent Lean replay passed 1,095 modules. The audit checked 16,857 proof declarations using only the three permitted axioms. A separate build from fresh research objects checked 180 declarations in the 19 modules supporting the split ruling, index form and fixed-direction local certificates. The project checker also accepted the current public reduction again, with its two stated cancellation hypotheses. [Reproduction script](check_research_corpus.sh)

## Positive rank on the prescribed level

For each nonzero admissible $n$, another choice of split ruling yields an irreducible cubic $H$ for which $H(u,v)=nw^3$ has a rational marking of prime denominator and positive Mordell–Weil rank. The affine equation $H(u,v)=n$ is soluble in every $\mathbb Z_p$. This gives infinitely many rational configurations of inequivalent triples on one fixed direction of the exact level. At the marking's denominator prime $q$, its tangent construction reduces to a flex at infinity. All nonintegral rational points at $q$ form a subgroup for the group law with this origin, so a rational point reducing outside the boundary subgroup is needed to remove $q$. Other primes could then enter the denominator. The prime supply and elliptic argument are paper proofs. Lean verifies the order-13 marking certificate modulo 31, the good reduction example modulo 17 and the ruling identities. [Marked genus-one curve, rank and denominator obstruction](marked_positive_rank_ruling.md)

The independent source replay passed 1,096 modules and its audit checked 16,876 proof declarations using only `propext`, `Classical.choice` and `Quot.sound`. A separate build from fresh research objects checked 181 declarations in the 18 modules supporting the marking. The original theorem remains open.

## Rank two and coprime marked denominators

For each remaining admissible noncube $n$, changing to the plane through the affine origin and a line of prime-denominator companions gives infinitely many smooth exact-level plane cubics of rank at least two. Each contains three rational points with pairwise coprime denominators. At every prime at least two of these actual rational points are integral. They can be different points at different primes. The rank-two deduction uses the trace of the three companion markings in a degree-three base change and specialization of the canonical-height pairing. Lean checks the order-19 reduction supporting independence. Reaching one globally integral point, or forcing its new denominator below a least existing denominator, remains open. [Rank-two paper argument and checked certificate](coprime_rank_two_planes.md)

The complete source replay and axiom audit passed 1,097 modules and 16,879 proof declarations. A fresh build of the new finite-field certificate passed independently.

## Simultaneous denominator removal through a prescribed rational point

Fix any rational triple $T$ on a nonzero admissible noncube level and any positive integers $M,N$. There are infinitely many rank-at-least-two planes through $T$ containing a chord $T,B,C$ and $N$ additional points. The denominator of $B$ is prime. The additional denominators are pairwise coprime and coprime to $M D(T)D(B)D(C)$. Each additional point also agrees with $B$ coordinatewise modulo $M D(T)D(C)$ in the local integral coordinates at those primes. This applies to a hypothetical point of least denominator. The prime-value and elliptic arguments are on paper. [Prescribed-source proof](rank_two_simultaneous_denominator_deletion.md) · [Lean collision and separation lemmas](RankTwoDenominatorSeparation.lean) · [Bounded-coefficient reduction criteria](collinear_mark_order_clearing.md)

On an open set of the original cycled tangent pencils, every fixed elliptic combination other than the fixed mark and the moving companion eventually has a larger denominator than the companion in every real direction. The proof controls pole multiplicities with the two invariant differentials on a constant elliptic curve after a sixth-root base change. Lean verifies the finite polynomial witness and the possible low degrees. [Denominator growth on a fixed pencil](radial_rank_two_pole_bound.md)

A separate counting argument constructs many admissible cube-free targets for which every possible integral representation has all three coordinates larger than $X^{3/5}\exp(-C(\log\log X)^3)$ for $X/2<n\le X$. This is a lower bound on the size of possible witnesses. The same note constructs an explicit irreducible cubic with an actual unit witness for a family containing $\gg X^{2/3}$ squarefree targets. [Height bounds and squarefree family](split_ruling_height_barriers.md)

A clean pinned Lean build of these five new modules and their dependencies audited 451 proof declarations in 27 modules. The accepted reduction still requires both cancellation hypotheses. The general proof needs a way to reach one integral point or strictly decrease a least denominator.

## A rank condition for reaching an integral point

For every nonzero admissible noncube level, infinitely many smooth radial planes have two marked points \(T,B\) of prime denominator, with \(q=D(B)>D(T)\). The subgroup generated by their difference and \(\mathcal H-3[T]\), using \(T\) as origin, contains precisely \(T,B\) at denominators at most \(q\). This allows the two integer coefficients of a candidate to vary with the plane. On infinitely many of these same planes the subgroup is saturated in the rational Mordell–Weil group and the rational torsion is trivial. An integral point on any of those planes would give a third independent rational point. These conclusions use paper arguments in height theory, elliptic logarithms and the large sieve. [Second smallest denominator](radial_rank_two_second_denominator.md) · [Saturation and rank condition](radial_marked_saturation.md)

In a different construction one can end two successive strict denominator decreases at any prescribed rational triple \(C\). For every fixed \(\Lambda>1\) there are arbitrarily large starting prime denominators \(q\) and intermediate points \(P\) with \(D(C)<D(P)<q/\Lambda\). At level 36, the checked example goes from 9103 to 1289 to 5. The remaining problem concerns a decrease starting from a prescribed point of least denominator. [Prescribed terminal point](prescribed_tangent_chord_descent.md)

The binary cubic \(9u^3+(71u+101v)^3=10\) illustrates the distinction between local and global integral solutions on a fixed model. It has rational points with infinitely many pairwise coprime denominators and no integral point. This specific model restricts the integral lattice of a plane of \(X_{10}\) to index 101. The original level 10 has the integral triple \((1,1,2)\). [Arithmetic, other models and proofs](fixed_plane_coprime_cosets_and_thue_models.md)

A fresh pinned build of the four supporting Lean modules audited all 86 proof declarations with only the three permitted axioms. The global arithmetic and geometric conclusions in these notes go beyond those formal certificates.

## Three independent points and a finite integrality test

For every nonzero admissible noncube target, a Zariski-dense set of rational centers lies on infinitely many radial planes with three independent marked classes. The three marks on each selected chord have pairwise coprime denominators. The ratio of the smallest to another denominator tends to zero, with a saving of at least a square root of its logarithm. These are strict decreases for the points selected by the construction. On levels admitting a split rational node, a related argument allows a prescribed center outside a proper closed set. [Three independent points and the height comparison](radial_split_trisection_descent.md) · [Prescribed centers](radial_split_node_prescribed_centers.md)

On a saturated radial plane through a rational boundary flex, at every integer level $n\ne0$, two coprime multiples satisfy $D(P)\mid\operatorname{lcm}(D(aP),D(bP))$. This yields a finite test for an integral multiple of a given nontorsion point. A torsion calculation extends the test to the entire group when the rational rank is at most one. For each such plane, there is an integral point if every finite list of primes admits one rational point integral at all the listed primes. Applying this to every admissible level still requires finding a plane and rational points satisfying that hypothesis. [All-prime local argument](radial_arbitrary_level.md) · [Cyclic finite test](cyclic_flex_integral_sieve.md) · [Rank-one test with torsion](rank_one_flex_integrality.md)

An inverse-tangent quartic gives a computable decrease when a specified coordinate of a sufficiently large prime-denominator point passes. At level 114 the three coordinates of $(55956937,-14232281,-55648340)/2$ all fail this particular quartic. An independent approach uses the roots of $z^3\equiv n\bmod d$. It constructs a family of moduli with a divergent main term and isolates a one-sided exponential-sum estimate that would give a triple. That estimate remains open. Another calculation shows how a given integer triple yields a monic cubic Thue witness; when $v_7(n)=1$ or $2$, a transverse witness is necessary and sufficient. [Inverse test and level 114](prescribed_inverse_ratio_descent.md) · [Angular criterion and Pell examples](angular_root_frequency_criterion.md) · [Integral Thue witnesses](split_ruling_integral_converse.md)

Two builds from fresh research objects audited 238 declarations in 24 modules and 74 declarations in five modules, respectively. Each audit allowed only the three mathematical axioms. The Lean files check the named algebra, index arguments, congruences and examples. The global height, elliptic-curve and prime-distribution arguments are written proofs. The original theorem and the two hypotheses in the public reduction remain open.

## Clearing specified primes and testing an entire radial plane

For a nonzero noncube level and a prescribed rational triple with nonzero coordinate sum and an unequal pair, three successive multiplications on radial elliptic curves can simultaneously clear any finite set of primes \(p>3\) with \(p\nmid n\) at which \(n\) is a cube. They can also approximate independently prescribed points \((a,-a,\sqrt[3]{n})\) there and at the real place. At level 7 the point \((-2,4,21)/11\) gives successive denominator exponents \(1,1,3,0\) at 11. PARI reproduces these four exponents. At a good prime where the target is a noncube, the contact of two coordinates in the original reduction determines whether any sequence of radial multiplications can clear that prime. [Three moves and example](three_flex_switch_local_descent.md) · [Simultaneous approximation](flex_switch_approximation.md) · [Individual-prime classification](flex_switch_local_classification.md) · [Several contact types](flex_switch_mixed_contact.md)

At every rank, a saturated radial plane \(Jz=I(x+y)\) contains an integral point exactly when one of finitely many signed divisors of \(n\) passes an explicit square and parity test. An equivalent adelic test uses finitely many abelian characters depending on the plane. For any fixed abelian number field there are infinitely many planes on which the corresponding tests admit an integral adele although every signed divisor fails. A separate finite calculation handles all possible points of a fixed denominator sharing a marked plane with an integer triple. For the known denominator-two point at 114, Lean rules out every integral point on each of its three radial planes using just divisibility. [Finite character test](flex_character_integrality.md) · [Fixed abelian field](flex_fixed_abelian_lifts.md) · [Fixed denominator](radial_fixed_denominator_integrality.md) · [The three planes at 114](HalfPointRadialPlanes.lean)

For each admissible level an arithmetic progression of fixed-total-sum planes has a local integral point at every prime. The analytic criterion combines several quadratic-residue conditions. Its diagonal has a positive contribution in each sufficiently large dyadic interval. Terms of low joint conductor are too small to cancel that contribution. Establishing an adequate lower bound for the high-conductor terms would imply an integer triple. [Local planes](total_sum_local_progression.md) · [The remaining character sums](total_sum_dense_mask.md)

Fresh pinned Lean runs audited 288 declarations in 17 modules, 46 in four modules, and 18 in two modules, with overlaps between the runs. Each passed the transitive axiom check. These counts cover the supporting certificates. The three-move approximation, adelic character arguments and analytic estimates above use written mathematical proofs. A bound on new denominator primes or the outstanding analytic estimate would be needed to turn these approaches into a general existence proof.

## A global restriction on multiplication and an integral sum at every prime

For almost every admissible integer level, no sequence of radial multiplications from a nonintegral rational triple can enter the integral locus. Two facts give this density statement. Levels admitting an integral nontorsion double have density zero by the prime divisors of two linear forms in its rational parameter. For each fixed cube part \(t\), only finitely many cubefree \(n_0\) admit an integral nontorsion multiple of index at least three on \(n=n_0t^3\). The latter argument combines a height estimate on a fixed elliptic curve, the Ably–Gaudron bound for elliptic logarithms, and finitely many Thue and Mordell equations. It also bounds the index of any successful multiplication in terms of \(t\). A second fixed-level proof gives an effective finite test for arbitrary indices and denominators. PARI independently verified all eight Thue computations used to exclude indices five and seven at every cubefree level. [Density of doubles and an explicit represented prime](radial_double_level_density.md) · [Uniform index and denominator bounds](radial_cubefree_terminal_indices.md) · [Independent fixed-level proof](radial_integral_multiple_all_indices.md)

For every admissible \(n\), Lean proves that there is an \(S_0\) such that **every** integer \(S\equiv S_0\bmod1890\) occurs as the total of a triple in \(\mathbb Z_p^3\) with cube sum \(n\), at **every** prime \(p\). For \(9\mid n\) the modulus can be reduced to 210. On one smooth sum plane two explicitly computable cyclotomic characters applied to complementary pair sums decide global integrality. For any preassigned finite abelian field, a full progression on a real half-line passes all its unit-character tests. At level 114 the total of the known half yields a positive-rank, everywhere locally integrally soluble plane with no global integral point, as witnessed by the prime 53. Separately, on every radial plane at 114 the existence of an integer point excludes *every* rational point of denominator exactly two. Lean proves both exclusions. [All-prime theorem](TotalSumLocalProgression.lean) · [Two global characters and the 114 sum](total_sum_abelian_characters.md) · [All radial halves at 114](RadialHalfPlane114.lean)

At a single sufficiently large prime \(p\equiv2\bmod3\) away from \(n\), six radial multiplications can approximate every integral local point with unit total from any rational source with an unequal pair and nonzero total. The proof uses two simultaneous elliptic generators in a finite-field fiber product. Separate analytic estimates narrow the unsolved sum-plane counting problem to a signed correlation on high-complexity directions involving many auxiliary primes. [Six-move local theorem](flex_inert_orbit.md) · [Near-tangent estimate](total_sum_near_tangent_conductors.md) · [Bandlimited test](total_sum_bandlimited_rays.md) · [Conductors with few prime factors](total_sum_random_prime_support.md)

Fresh Lean audits covered 292 proof declarations in 13 modules, 167 in three modules, and 494 in 21 modules. The runs share dependencies. Each passed using only the three permitted axioms. These formal results include the full all-prime progression and both 114 exclusions. The general density, height, character and Fourier arguments are written proofs. The public reduction still has two open hypotheses.

Addition of two independent rational points can succeed globally. At level 798, two points with coprime denominators 5052 and 100933 add to the integer triple \((20,-19,-7)\). Every nonzero multiple of the first still has a denominator at 421, and every nonzero multiple of the second still has one at 7. A family on the fixed plane \(z=-7(x+y)\) gives at least \(c_\epsilon X^{1/3-\epsilon}\) distinct positive squarefree levels up to \(X\) in each of the residue classes 3 and 6 modulo 9 with the same behavior. A separate fresh Lean audit covered 29 declarations for the parameter identities and seed. The construction produces its levels together with their witnesses. Applying addition at a given target requires constructing suitable independent points on that target. [Independent rational summands](radial_independent_integral_sums.md)

There are also infinitely many squarefree levels at each of which a Pell construction gives arbitrarily large integral sums in the everywhere locally soluble progression with a nontorsion rational mark. A distinct counting argument at \(S=0\) supplies rank-one planes on a positive proportion of levels even after requiring everywhere local integral solubility and failure of global integrality on that plane. Higher rank or a local solution alone therefore does not decide the original problem. An alternative analytic criterion requires a strict bound for correlations of ordinary quadratic characters at products of two primes. Its combinatorial transfer and second-moment identity passed a 31-declaration audit in three modules. [Positive-rank families and scope](integral_sum_rank_families.md) · [Two-prime character criterion](total_sum_semiprime_test.md)

## One integral coordinate at almost every admissible level

For all but \(O_A(X/(\log X)^A)\) admissible \(|n|\le X\), there are many integer \(z\) of size \(O(X^{1/3})\) for which \(x^3+y^3=n-z^3\) has rational rank one and an integral solution over every \(\mathbb Z_p\). The residual can be a signed prime. This uses the 2026 preprint proving Sylvester's conjecture with the corrected almost-all theorem on polynomial prime values. At the same heights all but \(O(X^{5/6})\) targets have no integer pair on any prime fiber. A second argument, using Selmer averages and Weyl's inequality, gives order \(X^{1/3}\) integer coordinates on squarefree residual fibers for almost every squarefree admissible target. Both rank and counting results are written deductions. A Pell construction moves each qualifying prime onto other targets with actual integer triples. At 5903 the rational coordinates \((197/43,-126/43,18)\) can be replaced by \((-6,15,14)\). [Signed prime fibers and integer obstruction](sylvester_integral_coordinate.md) · [Squarefree fibers](cube_shift_rank_density.md) · [Pell construction and fixed-target test](sylvester_different_fiber.md)

For **every** multiple \(n=9u\), the classical affine-coordinate formula supplies two rational triples with integral third coordinates \(u-1,u+1\) and coprime denominators. Intersecting three choices of scale instead gives an explicit family of rank-two fixed-coordinate fibers with three rational pairs of pairwise coprime denominators. At \(n=-1296\) the three pairs at \(z=-13\) have denominators \(61,133,313\) and Lean excludes every integer pair on that fiber. For a variable target there is also a restriction on its total. No nonconstant affine choice of \(x+y+z\) admits rational-function coordinates at all. This follows from the height lattice and reduction to the quotient of the Fermat cubic at infinity. [Intersecting affine coordinates](intersecting_affine_coordinates.md) · [All affine total sums](affine_total_sections.md)

For each prescribed admissible \(n\ne0\) and modulus \(M\), there are \(\gg_{n,M} X^{1/3}/(\log X)^4\) positive squarefree \(k\le X\), congruent to one modulo \(M\), whose prime factors exceed \(X^\eta\), on which one integral triple of level \(nk\) is the sum of independent rational points on one radial plane. The first has exact denominator 11, the second a denominator prime at 5 and prime to 11. Both primes persist under scalar multiplication on that plane. Another construction gives two independent integral marks with prescribed local data. A separate application of Wooley's sixth-moment bound and a sieve gives \(\gg_{n,M,\epsilon}X^{0.91709477\ldots-\epsilon}\) squarefree multipliers with at most 12 prime factors and an actual primitive representation in each sufficiently large dyadic interval. A quadratic displacement construction reaches many levels \(n+108dM^2t^2\) with integral witnesses as well. None of these counts forces the prescribed level itself to occur. [Universal denominator 11](radial_universal_prime_summand.md) · [Two integral marks](prescribed_radial_independent_multipliers.md) · [Dyadic and short-interval bounds](wooley_prescribed_cofactors.md) · [Quadratic displacements](prescribed_quadratic_neighbors.md)

In fresh pinned runs the checker audited 344 declarations in 17 modules, 36 in two, 458 in 22, 297 in 16 and 31 in two. Some dependencies occur in several runs. These certify the specified finite, algebraic, local and Fourier lemmas. The elliptic surface and analytic arguments above remain paper proofs. The full theorem and the two public reduction hypotheses remain open.

## Deleting a specified prime on the original surface

On certain pairs of rational planes a linear change of coordinates preserves the given cube sum and changes the exact denominator from \(d\) to \(d/\gcd(d,p)\) for every rational point on the first plane. The first examples use \(p=17,47,257\). A choice among eight explicit switches works simultaneously over every completion for every admissible nonzero target. One switch in that covering clears the squarefree product \(11\cdot101\). The existence of a suitable global point on at least one plane at each target remains open. A squarefree sieve does give integral endpoints on many levels \(nk\), and elliptic rank results give global deletions for positive proportions of levels. [Exact change of denominator](radial_quadratic_plane_switch.md) · [Coverage at every place](radial_absolute_switch_coverage.md) · [Rank estimates and their hypotheses](radial_switch_rank_density.md)

For a fixed noncube rational target, a rational family can have varying total of degree two exactly when the target has a rational representation with two equal coordinates. Otherwise the minimum degree is three. When the target itself varies quadratically in the total, an explicit coefficient test classifies all rational-function sections. Their smooth integral specializations miss the residue classes \(3,6\bmod9\). For a prescribed nonzero integer total and a smooth elliptic curve of integral \(j\)-invariant, twelve normalized rows exhaust all possibilities. Five contain an integer triple at some scale. Two of these require the scale to be divisible by 3 and 95, respectively. The classification of sections uses elliptic surfaces and descent. The twelve rank and torsion calculations use PARI and certified number fields. Lean checks the modular parameter, the divisibility and exclusion certificates, and the displayed triples. [Degree on a fixed target](quadratic_total_base_change.md) · [Quadratic targets](quadratic_total_sections.md) · [Twelve integral modular invariants](integral_j_total.md)

A finite class-group computation supplies a sufficient rank-one test at an integer third coordinate and works on individually certified composite residuals. A separate quadratic construction gives \(\gg\sqrt X\) squarefree levels in the difficult classes with an explicit integer coordinate and two rational companions. The pinned checker audited 490 declarations in 19 modules in a fresh run on the integral modular invariant and the local switches. The other new algebraic and arithmetic checks also use only `propext`, `Classical.choice` and `Quot.sound`. The general theorem and both prime-cancellation hypotheses remain open. [Pointwise class-group test](ramified_cube_shift_odd_class.md) · [Quadratic coordinate family](hard_quadratic_coordinate.md)

## Reaching an integer point by changing the marked slice

From an input \((x,y,m)\) with \(m\) integral, a cubic constructed from \(x,y\) gives an explicit sufficient test for a second rational point whose chord clears the whole denominator. At \(n=183\) the input \((361/61,-179/61,1)\) passes. One companion has denominator 31, and the chord gives \((-2201,2200,244)\), even though the original slice \(z=1\) has no integer pair. A binary cubic family yields \(\gg X^{2/3}\) distinct squarefree hard levels with such a conversion. A separate exact Thue computation at \(n=6612949176\) finds only two integer coordinates in a given residual cube class. Every rational pair at 1877 has denominator divisible by 5, while the other coordinate gives \((-451,1826,851)\). On a fixed fiber, dyadic division also removes an entire marked denominator under a finite class-group test and a numerator divisibility condition. [Constructing the companion](mixed_slice_resolvent_chord.md) · [Coordinate switch with exhaustive Thue certificate](inert_cube_class_coordinate_change.md) · [Division test](dyadic_integral_fermat_descent.md) · [Split and inert denominator factors](dyadic_double_support.md)

Two fixed prime-deleting planes have opposite elliptic root numbers at every nonzero target. Their moves can remove a factor of 17 or 37 and force a residual factor of three at hard levels. Other planes give global deletions with both denominators prime to three at a positive proportion within each hard class, using the October 2026 low-corank converse. On the integer-total family, sign equidistribution and the Bhargava–Ho average give a positive proportion of levels in every signed admissible progression with \(\gg X^{1/3}\) distinct nonzero totals of full two-primary Selmer corank one. Every rational triple on the selected planes has denominator exceeding \(X^{1/3}/(\log X)^5\), even though integral points exist everywhere locally. The same external converse gives actual rank one. At each fixed level the three-isogeny Selmer difference is unbounded in both directions as the total varies. [Opposite signs](radial_opposite_switch_pair.md) · [Three-integral deletions](radial_ternary_integral_rank_marks.md) · [Many nonzero totals](nonzero_total_rank_density.md) · [Isogeny Selmer ratios](total_isogeny_selmer_ratio.md)

If two **different integer totals** on the same nonzero target have smooth curves isogenous over \(\mathbb Q\), the target already has a symmetric integer triple. In fact outside \(O(X^{1/3})\) targets \(|n|\le X\), all the smooth rational totals at each target are pairwise nonisogenous. The proof uses the modular degree classification. Lean checks the single three-isogeny cube restriction, the obstruction to consecutive steps via Fermat's theorem, the eight exceptional modular rows, the five even-degree constants, and the integrality of symmetric points. Fresh pinned audits on this batch checked 519 declarations in 19 modules, 489 in 21, 451 in 27, 335 in seven, and 39 in two, with overlap. Only the three allowed axioms appeared. The full conjecture, and the supply of a successful terminal chord at every target, remain open. [Fixed-level isogenies](fixed_level_total_isogenies.md)

## Rational slopes and the limits of a fixed coordinate

For every \(n\equiv3,6\bmod9\), one can choose the same integer coordinate \(m\) at all primes so that the mixed resolvent has integral solutions everywhere locally. Lean proves this statement. Even after the three Brauer classes of the resolvent surface are included, infinitely many choices of \(m\) pass the simultaneous test. The fixed curve can still obstruct integrality. At \(n=21,m=-29\), a character of order seven modulo 29 detects that obstruction. For integer slopes, the number of distinct positive hard levels up to \(X\) reached by the resolvent has order \(X^{2/3}\log X\). The upper bound uses an external height theorem. [All-prime Lean theorem](MixedResolventEverywhere.lean) · [Surface Brauer classes](mixed_resolvent_brauer.md) · [Fixed-curve character](mixed_resolvent_fixed_brauer.md) · [Counting proof](mixed_terminal_global_density.md)

For \(m(n-m^3)\ne0\), an exact divisor calculation exhausts every rational slope from the prescribed coordinate. At \(n=2571,m=-7\), the unique slope up to exchanging the first two output coordinates is \(3/5\). It yields \((35,-10,-34)\). Lean checks the chord and excludes every integer slope at this coordinate. A sieve constructs many more squarefree levels with integral endpoints and a prescribed common prime in the two input denominators. For all rational slopes together, a cap \(|m|\le M\) reaches at most \(O((X+M^3)^{2/3}\log^2(2X+2M^3))\) positive hard levels, regardless of the sizes of the endpoint coordinates. [Reconstruction and examples](mixed_resolvent_rational_slopes.md) · [Exhaustive search](mixed_rational_slope.py) · [Growing denominator family](mixed_terminal_global_fractional_examples.md) · [Size bounds](mixed_terminal_global_rational_bounds.md)

On the original equation, every fixed nonzero \(n\) has only finitely many cube classes occurring among \(n-z^3\) at two distinct integer coordinates with nonzero residuals. An effective argument uses Evertse's and Siegel's Thue inequalities. For every sufficiently large integer \(z\) the same class contains infinitely many rational coordinates. A separate prime-value argument supplies integral chord endpoints on many levels with a prime-coordinate starting slice of rank one and no integral pair. The levels can belong to any prescribed congruence class of an odd hard target. A lower bound on how closely the pair sum can approach certain cubic directions further restricts the angular search. [Repeated cube classes](repeated_coordinate_cube_classes.md) · [Prime coordinates and integral endpoints](prime_coordinate_cube_shifts.md) · [Angular restrictions](angular_cubic_cofactors.md)

Four fresh pinned Lean audits covered 491 declarations in 23 modules, 431 in 11, 678 in 24, and 22 in one, with shared dependencies. The transitive audit admitted only the three mathematical axioms. The density, height and Brauer group calculations use additional written mathematics. The full conjecture and the two prime-cancellation hypotheses remain open.

## An exact-level cubic passing the original surface's reciprocity tests

For every admissible nonzero integer $n$, the fixed direction $(1,27,-28)$ gives an irreducible binary cubic $H$ for which $H=1$ has integral solutions at every prime. These can be chosen so all three marks on the original surface pass its Brauer–Manin tests simultaneously. An integer solution of $H=1$ produces an integral representation of $n$ and two other collinear triples of exact denominators 27 and 28. The construction leaves open whether such an integer solution exists. The other direction $(76,81,-112)$ fails for denominators 133 and 1089 at 11 and 33, and with any denominators at 17. [Universal local construction](translated_chord_flex_brauer.md) · [Obstructions at 11, 17 and 33](translated_chord_brauer.md) · [Prime multiples](translated_chord_levels.md)

For each prescribed prime $q>3$ there are infinitely many positive squarefree targets in each of the classes $3,6\bmod9$ with two positive representations sharing the same integral third coordinate. The first has exact denominator $q$ and multiplication by $-3$ on the two-cube curve takes its integral preimage to that first point. These targets can have at most five prime factors. For an arbitrary prescribed target a sieve also supplies represented multiples in short intervals. The exact inclusion–exclusion test on counts of dilated levels proves integral representability when the corresponding signed combination is positive. [Positive prime removal and denominator profiles](positive_prime_division_and_denominators.md) · [Short-interval multiples](diminishing_box_cofactors.md) · [Count comparison and squarefree levels](coprime_twist_count_intersection.md) · [Formal inclusion–exclusion](MobiusTwistCountIntersection.lean)

For every fixed $\theta<1$ with $\theta>0$, in each admissible residue class there are $\gg X\exp(-C(\log\log X)^3)$ cubefree $n\in(X/2,X]$ for which *all* coordinates of every prospective integer triple have absolute value above $X^\theta$. For a further family of size $\gg_\epsilon X^{1-\epsilon}$, any rational triple either obeys this height bound or has common denominator above $\exp(c\sqrt{\log X}/\log\log X)$. These counting conclusions are written proofs. [Projective height estimate](original_projective_height_barrier.md) · [Flex range](original_cusp_huxley.md) · [Rational denominators](rational_denominators_and_coordinate_size.md)

At any $n\equiv3,6\bmod9$, a rational triple is integral at three exactly when the six tangents from its projective coordinates to the boundary Fermat cubic form one local Galois orbit. Their splitting field in that case is always the same totally ramified $S_3$ extension of $\mathbb Q_3$, with discriminant exponent seven. With a pole at three the contacts separate into two groups of three. Lean proves the sextic's arithmetic and rational irreducibility in the integral case. Its local field identification uses Hensel's lemma in a written argument. [Contact fields and the converse](ramified_boundary_tangents.md) · [Lean certificate](RamifiedBoundaryTangents.lean)

The official checker accepted the public R3 reduction again with exactly `propext`, `Classical.choice` and `Quot.sound`. Each of its two prime-cancellation hypotheses remains open.

## Exact prime levels and division on a prescribed total

For every positive integer $n$, Lean constructs positive integers $x,y,z,d$ with $x^3+y^3+z^3=nd^3$ and $d^3\le10^{75}n^5$. Another construction makes two of the three rational coordinates smaller than any prescribed $1/k$, with $d^3\le10^{96}n^8k^{27}$. On a hard target the original rounded parametrization always leaves a factor of three in a coordinate denominator. For every fixed prime $q>3$ and any reduced arithmetic progression for $p$, a separate argument gives $\gg_{q,M,\epsilon}X^{2/3-\epsilon}$ distinct levels $3p\le X$ with a positive integral triple and a positive triple whose two nonintegral coordinates have exact denominator $q$. This counting statement uses the Heath-Brown–Moroz theorem for prime values of binary cubics. [Rounded denominator proof](rounded_richmond_common_denominator.md) · [Two small coordinates](rounded_richmond_two_small.md) · [Actual levels $3p$](positive_integral_three_prime_levels.md)

For a supplied point of denominator three on a smooth plane of integer total $S$, a rational cube test leaves a cyclic cubic obstruction. Its conductor divides nine times the product of primes $p\equiv1\pmod3$ dividing $9n-S^3$. At $n=57$, $S=3$, a single local division succeeds and recovers $(4,1,-2)$. At $n=417$, $S=15$, the curve has rank one and integral local points at every prime, yet every affine rational point has denominator divisible by three. Independently, on every fixed noncube level and for every $\eta<1/40$, almost every integer total $S$ has no triple of denominator at most $|S|^\eta$. The density statement holds on the everywhere locally integral progressions. [Conductor, rank calculations and finite certificates](total_third_conductor.md) · [Small denominators at a fixed level](fixed_target_total_denominators.md)

At every admissible level $n$ there is a single explicit pair sum $s=\pm1$ for which $x^3+(s-x)^3+z^3=n$ has integral points at every prime. Lean proves this. For any prescribed finite set of primes one can further construct many $z$ with independent integral conjugate pairs over quadratic fields on the same curve $x^3+y^3=n-z^3$. Every selected prime splits in every field. For a single pair, the fundamental discriminant has at most four prime factors. At $n=24$, $s=1$, the curve has no affine rational point. A separate argument at each hard target constructs infinitely many genuine cyclic cubic fields with integral adeles passing the full Brauer–Manin test on the cube-trace surface. It characterizes trace-zero integral conjugate triples via a primitive rational two-cube representation of $n/3$ and gives an infinite squarefree family. [Quadratic pairs, independence and level 24](quadratic_integral_pair_fibers.md) · [Cyclic cube traces](cyclic_field_cube_trace.md)

For the original integer equation at a fixed noncube, distribution of roots of $z^3\equiv n\bmod d$ gives a divergent constant term in a square-recovery test with frequency cutoff $O(d/(\log d)^{1/60})$. Bounding its nonconstant terms from below remains open. On the fixed-direction cubic construction, a reducible ruling with a ramified denominator cannot supply a hard level. Fresh pinned Lean audits on this checkpoint checked the algebraic identities, local lifting, explicit certificates and stated rational height bounds. The sieve, density, class-field and rank arguments cited above use written proofs and independent calculations. The full theorem remains open. [Root distribution and remaining inequality](angular_root_endpoint.md) · [Reducible rulings](translated_chord_flex_brauer.md)

## Denominator descent on one plane and the cost of changing planes

At every prescribed nonzero admissible noncube \(n\), almost all prime-denominator sources in the stated Heath-Brown–Moroz parameter boxes admit same-level chords with pairwise coprime denominators \(p,d_1,d_2\) and \(d_1d_2<p/\Lambda\), for any fixed \(\Lambda>1\). For a prescribed exceptional fraction, one child can be chosen from a fixed finite set. Related trees give strict product decrease at all forks and can make their terminal denominators pairwise coprime. The estimates concern the selected chart and boxes. The terminal step to denominator one remains open. [One-step proof and coprime terminal denominators](near_all_coprime_secant_denominators.md) · [Trees and finite-place conditions](near_all_small_terminal_secants.md)

At level \(15=2^3+2^3+(-1)^3\), take \(P=(-29,-29,37)/5\). The least denominator of a different rational affine point that shares **any rational tangent plane** with \(P\) is \(1441\). The point \((2639,4466,-3970)/1441\) attains it. Moreover no sequence of two such affine moves connects \(P\) to \((2,2,-1)\). The two tangent planes share a point at infinity. Lean checked the denominator gap and attaining point. Certified PARI two-descents rule out other tangent planes through the two specified endpoints. [Proof, affine qualification and scaled family](tangent_leaf_fifteen.md)

For any prescribed denominator \(d\ge2\) and positive \(M\) coprime to \(6d\), infinitely many exact targets \(3M\ell\), with \(\ell\) prime, have a primitive integral triple whose elliptic double has denominator precisely \(d\). For a specified source at a good prime \(p\), a division index that removes a \(p\)-pole must contain a prime factor strictly smaller than \(p\). [Families and good-prime obstruction](prescribed_double_denominator.md)

Every fixed nonzero admissible \(n\) is also the cube trace of an algebraic integer in infinitely many cubic fields of fundamental discriminant with at most four prime factors. The trace itself is fixed, and any prescribed finite list of primes can split completely in the normal closure. On the same sum plane a square discriminant yields an ordinary integer triple if its cubic has a local root at the conductor primes specified in the proof. For \(S=15+19845j\), \(n=S^3+24\), the plane is integral at every prime and has an integer square discriminant value whose cubic has no root modulo \(49\). Lean excludes every integer triple with this total. [Discriminant, class groups and the local test](fixed_total_cubic_discriminants.md) · [Lean counterfamily](FixedTotalSquareNearCube.lean)

Among cubic fields unramified outside \(2,3\), precisely \(\mathbb Q(t)\), \(t^3+3t+2=0\), can give integral conjugate triples with a conjugate boundary tangent for a target \(3k\) with \(3\nmid k\). Such integral endpoints exist exactly when \(k\) is odd or \(8\mid k\). This field supplies endpoints of denominator two in all remaining cases. For arbitrary fields admitting such an endpoint, the completion at three is uniquely determined and the field discriminant divides 36 times the linear slope. Exact slope enumeration up to 30 gives just four possibilities. The local-field and sieve arguments are written proofs. The finite tables, multiplication-matrix trace and the positive line identity have pinned Lean certificates. [Classification and computation](cubic_trace_tangent_fields.md)

## Ordinary returns and integral roots on the original cubic surface

For every \(n=3k\) with \(3\nmid k\), an explicit calculation starts with the previously constructed cubic-conjugate point and returns an ordinary rational triple of the same level integral at both two and three. A further ordinary chord adds any chosen prime while preserving all those already cleared. At \(n=21\), the exact replay removes 5, 7, 1009 and 1327 together. On the original progression the multiplier can remove 1327, while a reduction on the elliptic curve shows that 1009 persists. Further primes can divide the returned denominator. The formal groups, valuations and iteration are justified in written proofs; Lean checks the chord, residue and primitive-coordinate identities. [Return from the cubic field](cubic_trace_quadratic_return.md) · [Two and three](cubic_trace_two_return.md) · [Arbitrary finite sets](richmond_finite_prime_return.md) · [Local obstruction to a single quadratic chord](even_quadratic_line_return.md)

The original ordered surface also admits a monic cubic on which a single rational root yields an ordinary integral triple. Local roots at the primes dividing \(6n\) and at a finite auxiliary set suffice if the associated localized quadratic class group has no quotient of order three. At \(n=12\) one extra prime kills a genuine 3-class and the root yields \((7,-11,10)\). At every hard target there are infinitely many other choices giving an actual integral triple over a non-Galois cubic field, ramified at three and at most five further primes, while this class obstruction persists. The local Hensel steps, finite tables, identities and integrality of a rational root have pinned Lean certificates. [Class group test and field construction](monic_line_cubic_fields.md)

For the quadratic field obtained from Cardano’s formula, a principal-ideal and fundamental-unit test can also prove an ordinary triple. The single field \(\mathbb Q(\sqrt7)\) gives at least a constant times \(X^{1/3}\) positive squarefree hard levels up to \(X\). Restricting to imaginary quadratic fields on this side loses at least \((3/(2\pi^2)-11/108)X-o(X)\) squarefree hard levels. Separately, many actual levels \(3p\), in every reduced prime progression, have a positive pairwise coprime integer triple whose line cubic splits over \(\mathbb Q(\sqrt{-3})\). The field counts and distribution theorems include external written mathematics. The prescribed-target conjecture remains open. [Quadratic ideal test](monic_line_mirror.md) · [Fixed real field](monic_line_mirror_seven.md) · [Prime levels with fixed splitting field](MonicDirectionEisenstein.md)

## Squarefree integer levels and simultaneous prime removal

In every fixed reduced cofactor progression compatible with \(3\nmid k\), there are \(\gg_{M,\varepsilon}X^{5/6-\varepsilon}\) distinct positive **squarefree** levels \(n=3k\le X\) with a positive, pairwise coprime integer triple. The associated ordered monic cubic has an integer root and an imaginary quadratic factor field with ordinary class number prime to three. At \(15627=1^3+25^3+1^3\) this field has discriminant \(-939\) and class number eight. The counting proof uses quadratic-form equidistribution, class-group averages, and a squarefree sieve. Lean checks its coordinate and local polynomial identities. [Squarefree theorem](MonicDirectionSquarefreeDensity.md) · [Underlying quadratic forms](MonicDirectionClassDensity.md)

For an arbitrary nonzero noncube \(n\), at most two ordinary chords with permuted Richmond points remove every prime above three in any prescribed finite list from the denominator of an input rational triple. They can preserve integrality at two and three. On infinitely many squarefree hard levels admitting positive pairwise coprime integer triples, there are starting points for which **every** single Richmond chord retains at least one of the poles \(11,23,47\). The construction gives an absolute polynomial height bound in the input height, level and product of the requested primes. On any hard level \(3k\), four rational charts give a denominator at most \(10^{462}(1+|k|)^{23}\), prime to three and also prime to two for odd \(k\). The first coordinate on each of these charts is nonintegral at every integer parameter before the extra chords. [Two chords and sharpness](richmond_two_chord_avoidance.md) · [Kernel-checked initial bound](bounded_three_return.md) · [Chart integrality](bounded_three_return_integrality.md)

Over the ring of integers of \(\mathbb Q(\sqrt[3]{2})\), one boundary tangent plane has infinitely many integral triples at every nonzero level \(3k\). Requiring a lateral coordinate rational with a genuinely nonrational half-difference forces \(|k|\) to be powerful. On the resulting mixed-coordinate family the rational trace has exact denominator \(3|u|(13u^6+5u^3v^3+v^6)\) in each of its last two coordinates at primitive hard parameters with \(uv\ne0\). This trace has no rational third on its Fermat elliptic curve. The minimum degree for an integral boundary-tangent source on a hard level is three. [Fixed cubic field, classification and ordinary trace](fixed_pure_cubic_sections.md) · [Division obstruction](pure_trace_third.md) · [Field degree](fixed_quadratic_tangent.md) · [Quadratic conjugates at three](fixed_quadratic_trace_three.md)

For one fixed monic direction a residual splitting field \(\mathbb Q(\sqrt{-3})\) is impossible when \(v_{13}(n)=1\). Another fixed direction and a four-element menu for one coordinate yield positive integer representations whose levels approximate any admissible target modulo every requested modulus. Exact equality on any one fixed-coordinate family occurs on at most \(O(X^{2/3})\) levels up to absolute value \(X\). Existence for each individually prescribed admissible \(n\) and the two prime-cancellation hypotheses remain open. [Thirteen and the original direction](MonicDirectionLocalClosure.md) · [Construction for all moduli](MonicDirectionUniversal.md)

## Polynomial heights for a prescribed target and at most two denominator primes

For every admissible integer \(n\), every reduced class \(r\bmod M\), and every \(Y\ge(2+|n|+M)^{C_\varepsilon}\), a written sieve argument gives a rational triple whose exact positive denominator is a prime or a product of two distinct primes above \(Y\), congruent as a whole to \(r\bmod M\). Each numerator and the denominator have absolute value at most \(Y^{3+\varepsilon}\). For nonzero \(n\) each individual coordinate has this same reduced denominator. A hypothetical counterexample would give at least \(c_\varepsilon Y/(\log Y)^3\) distinct failed prime-cancellation steps in this polynomial window, each on \(n\) itself or on \(q^3n\) for one smaller prime \(q\). The coefficient bounds, geometric distribution and analytic sieve are written arguments. Lean checks the finite prime-counting weight, its definite integral, and the cancellation implication. [Denominator theorem and failure count](uniform_semiprime_denominators.md) · [Bounded cubic pencil](uniform_progression_chart_height.md) · [Formal weight and cancellation](UniformSemiprimeWeight.lean) · [Parity limits of the inert-only sieve](uniform_inert_parity_barrier.md)

Over the local field \(\mathbb Q_3(\sqrt[3]{2},\zeta_3)\), reduction on the singular cone explains why certain integral boundary-tangent points cannot give an ordinary rational point integral at three by repeated chords. A different construction supplies the missing residue at every hard level after adjoining a cube root of \(n/3\). On the binary family \(n=v^3-4c^3\) with \(v\equiv c\ne0\bmod3\), a rational return has integral third coordinate \(-v\) and is integral at three. An independent square condition \(j^2=20v^2-100vc+161c^2\) produces an ordinary integer triple, with at least a constant times \(X^{1/3}\) distinct squarefree levels up to absolute value \(X\) by a published count for binary forms. The square condition and coordinate identities have Lean proofs. Supplying an integer point at an arbitrary individual admissible level remains open. [Cone reduction](pure_cubic_cone_chords.md) · [Fixed-plane restriction](pure_cubic_flex_plane_return.md) · [Integral return](pure_cubic_opposite_labels.md)

## Integral levels in shorter intervals and exact tests on a single level

For every fixed compatible progression for the cofactor of three and every fixed $\varepsilon>0$, each sufficiently large interval $[X,X+X^{14/15+\varepsilon}]$ contains squarefree levels with positive pairwise coprime integer triples and ordinary residual quadratic class number prime to three. A mean-square comparison on the ternary discriminant form proves the short-interval assertion after averaging over discriminants. At an individual level $n$, put $u=rv$, $A=n-3u(r+v)$ and suppose $A^2-32u^3=d m^2>0$ with $d$ squarefree. The ordered line polynomial has an integer root precisely when $m=d b^3+6ub$ for a positive integer $b$, necessarily $d b^3\le4m$. In the range $m<2d$ this is equivalent to $m=d+6u$. Lean checks the full equivalence, which gives $(-4,8,-7)$ at $105$. Finding a passing pair for every $n$ remains open. [Interval proof](MonicDirectionSquarefreePowerIntervals.md) · [Exact test](MonicDirectionIndex.md)

At any prescribed admissible level, squarefree exact denominators with every prime above $Y$ in the kernel of any varying cubic character exist with coordinates at most $Y^A$ once $Y$ exceeds a fixed power of $2+|n|+M$. This also holds for each fixed quadratic character, including the split primes $1\bmod3$. A different construction produces infinitely many prime inputs $p$ in each reduced progression and exact denominators $p^{2j+1}S^2$ at the same nonzero target, with $S$ squarefree outside any prescribed list. Every point of that quartic parameter map retains $p$, including on the already integrally represented level $57$. The scaled rational formula in the pinned upstream file has its own explicit squareclass classification. A prime $p\ge5$ occurring once in the target occurs to odd order in the denominator throughout that formula. The local valuations and quartic identities have Lean proofs. The complete squareclass spectrum and the analytic counts include written mathematics. [Uniform subgroup theorem](uniform_subgroup_denominators.md) · [Quartic cover and exact example](squareclass_denominator_covers.md) · [Scaled rational family](ryley_square_denominator.md)

For every supplied primitive rational mark on the fixed curve $r^3-4s^3=n f^3$ at a cubefree hard level, the tangent predecessor can be tested by one rational-root calculation on a quartic. Each successful step strictly reduces the ordinary trace denominator and removes a prime. At $n=12$ one step reduces $327740$ to $7$. On a squarefree family with at least a constant times $X^{1/3}$ distinct levels up to $X$ in absolute value, arbitrarily long such chains can finish at the earlier square test for an ordinary integer triple. The original target need not supply a starting mark or a successful final square test. The coordinate and finite identities have Lean proofs, and valuation estimates and the two complete Thue calculations are documented separately. [Trace predecessor and exact denominator](pure_cubic_trace_predecessor.md)

## Exact scalar monomial sections and a divisor test for integer witnesses

A nonzero rational target admits an identity $x(t)^3+y(t)^3+(bt^m)^3=n$ over $\mathbb Q(t)$ with $m>0$ and $b\in\mathbb Q^\times$ exactly when $n$ is a rational cube times $1$, $2$ or $100$. No level $n\equiv3,6\pmod9$ occurs. The necessity proof bounds the possible rotations of a cyclic curve, then uses inertia and Cartier operators at five explicit primes. The degree-ten family attaining cube class $100$ has a direct polynomial identity in Lean over the rational-function field. Lean also checks positive sufficiency for all three classes, their exclusion on the hard levels, and the finite rotation and Cartier arithmetic. The necessity argument on Jacobians is a written proof. [Classification and certificates](monomial_section_cube_classes.md)

At every prescribed noncube integer $n$, fixing $q=T^2-8rv>0$ gives a finite list of all integer triples with that value. Test the signed divisors $u$ of $n^2-q^3$, the square $q+8u=T^2$, divisibility by $3u$, and a second square. For $n=105,q=97$ the list contains just $(-4,8,-7)$ and its first-coordinate swap. Lean checks the reconstruction equivalence and new bounds on the index. The possible $q$ remain unbounded. [Divisor reconstruction](MonicDirectionIndexFactors.md)

On a fixed irreducible cubic denominator pencil, prescribing an exact denominator of the form $d w^2$ reduces to finitely many conics and residue tests for each positive squarefree $d$. The test also permits $w$ squarefree and prime to a chosen modulus. Each successful squarefree test gives order $X^{1/6}$ distinct denominators up to $X$, with constants depending on the fixed data. The number-field descent and counting argument are written proofs; the algebra, sample denominators and local obstruction have Lean certificates. [Fixed-pencil decision and example](fixed_pencil_squareclass_conics.md)

## Exact square denominators and a sixth-power reduction

For every integer $n$, put $K=648n-1$. Three explicit rational coordinates sum in cubes to $n$, and their reduced denominators are $36K^2$, $K^2$ and $36|K|$. Their least common denominator is exactly $(6|K|)^2$. An integer parameter gives infinitely many squarefree roots of exact square denominators at every nonzero level. On this family the best square denominators can avoid any prescribed prime except two when $v_2(n)\in\{1,2\}$ and three when $9\nmid n$. A written sieve argument gives at most ten additional primes at any hard level. An independent specialization gives every multiple of nine an exact square denominator prime to three. The formula, its reduced denominators and the multiple-of-nine construction have direct Lean proofs. [Universal formula](universal_exact_square_denominator.md) · [Local conditions and counts](square_denominator_local_support.md) · [Multiple-of-nine specialization](quartic_linear_square_pole.md)

The general integer conjecture is equivalent to the conjunction of two transfer statements. First remove the fixed cube $6^3$ at an admissible target. Second, on levels divisible by $72$, remove the whole sixth-power contribution $p^{6e}$ of a sufficiently large prime coprime to the remaining level. The second statement alone is equivalent to representability of every multiple of $72$. Elementary identities give $I(72nd^6)$ with $d$ avoiding any prescribed finite set at every integer $n$. Lean verifies the construction and both equivalences with no open assumptions beyond the two named transfer statements in the forward proof. Both remain open. A local argument at three also explains why moving along a single squareclass conic on a rational tangent plane cannot take a square-denominator pole to a 3-integral point on a hard level. [Transfer equivalence](rough_sixth_power_transfer.md) · [Tangent-plane separation](square_anchor_tangent_separation.md)

For prime $p\ge29$ the conjugation-invariant Cardano ideal construction gives an integer triple at level $6p$ exactly when $p=36j^3-6j\pm1$ or $p=36j^3+12j\pm1$. The ordinary triple and the arithmetic equivalence have Lean proofs. [Classification of this one ideal construction](MonicAmbiguousSixPrime.md)

## A pointwise counting criterion for multiples of 72

For a fixed multiple \(m\) of 72, count primes \(p\le T\) for which \(mq^6\) is unrepresented and \(m(pq)^6\) is represented for some product \(q\) of at most nine distinct smaller primes, with \(pq\) coprime to \(m\). Representability of \(m\) is equivalent to this count being \(o(T^{1/3}/(\log T)^2)\). If \(m\) is unrepresented, each sufficiently large interval \((Y,Y^C]\) contains \(\gg_m Y/(\log Y)^2\) such primes with every factor of \(q\) above \(Y\). Lean checks the finite extraction and counting inequalities. The analytic proof uses Booker and Browning's sieve for a quartic with one linear and one irreducible cubic factor. [Counting criterion and proof](sparse_sixth_power_failures.md)

## Restricting cancellation to power-residue primes

For every \(h\), the multiplier \(d\) giving \(I(72h\,d^6)\) can avoid any finite list of primes while \(h\) is a cube modulo every prime dividing \(d\). Thus on multiples of 72 the prime-cancellation step only needs primes at which the normalized level is a cube. For each prescribed \(r=3N\), an explicit additional fixed scaling gives a Lean-verified equivalence requiring an \(r\)-th power residue at every allowed cancellation prime. For a fixed nonzero target, a Chebotarev calculation in the written proof lets this set have arbitrarily small prime density as the scaling changes. A second elementary construction keeps the level fixed and identifies \(h-1\) as the only possible source of primes in a given exclusion set. The fixed and prime cancellations remain open. [Constructions, Lean equivalences and density calculation](power_residue_prime_support.md)

The same cube-residue construction reaches \(9h\) for every odd \(h\), with arbitrary finite prime exclusions. Combining this with \(8\mid h\) removes the fixed factor of two at every odd target. In the resulting equivalence the fixed cube root \(s(n)\) contains \(2\) exactly when \(n\) is even but not divisible by eight, and \(3\) exactly when \(9\nmid n\). In particular at an odd target the fixed step is \(I(27n)\Rightarrow I(n)\) if \(9\nmid n\), and is automatic if \(9\mid n\). [Lean equivalence](ParitySixthTransfer.lean)

## Polynomial descent, prescribed rational ranks and the integral abscissa

[Irreducible residuals](Dec26CyclicResidual.md) now have a Lean-checked descent over $\mathbb Q(t)$. If $f$ has cube leading coefficient and is irreducible over $\mathbb Q(\zeta_3)$, then being a sum of two rational-function cubes is equivalent to representing $f$ by $U^3-9UV^2-9V^3$. The latter pair can be chosen without rational poles. In particular if $x^3+y^3+H^3=T$ with $H,T$ polynomials and $\deg T<\deg(H^3)$, an integral specialization of $H,T$ with $3\mid T$, $9\nmid T$ forces the residual $T-H^3$ to factor over $\mathbb Q(\zeta_3)$.

At any fixed nonzero target and any fixed run length, the parity of the rational ranks on the consecutive coordinate slices starting at a prime can be prescribed independently. The [paper argument](Dec26IntegerCoordinateBSD.md) combines the squarefree tail for fixed cubics, independent valuations at inert primes, three-isogeny parity and the external December finiteness theorem. For every admissible nonzero target one can also choose a signed prime coordinate with infinitely many rational companions and integral local pairs at every prime. On a separate sifted family of integer coordinates for noncube targets the [new Selmer bound is five](Dec26WeightedCubeShift.md). Lean checks the prime progression and local points, the finite weight and Selmer calculations, the implication from positive rank to infinitely many rational pairs, and the [exact integral condition](Dec26IntegerCoordinateDivisor.lean). With $D=n-z^3\ne0$, an integral pair is equivalent to a rational point on $Y^2=X^3-432D^2$ with $X=12u$ for some integer divisor $u$ of $D$. Forcing such a point at one coordinate for each admissible target remains open.

## 2026-12-26, when the denominator two is forced

For an odd residual $D\equiv\pm2\pmod9$ which is a rational norm from $\mathbb Q(\sqrt[3]2)$, every rational pair on $x^3+y^3=D$ has both reduced denominators even. The [Lean proof and examples](Dec26DyadicObstruction.md) include unbounded residuals with integral local pairs at every prime and minimum rational denominator two. The fixed-coordinate examples at $114$ and $627$ do not exclude other coordinates. On an unbounded Pell family in the hard residue $6$, the obstructed coordinate admits an integral replacement exactly twelve below it. The change of coordinate has yet to be forced at a prescribed level.

## 2026-12-26, cubic reciprocity for a list of primes

If $D$ is odd and congruent to $\pm2\bmod9$, a rational pair of odd denominator $t$ forces $2\prod_i q_i$ to be a noncube at some split prime dividing $D$ for **every** list of inert primes $q_i$ taken from $t$ and the cubefree part of $D$. This [Lean-checked product criterion](Dec26InertRelations.md) uses two applications of Frobenius at each inert prime. When $D$ has just one split prime, all of the indicated inert primes must be cubes modulo that prime. Examples $D=5(400+27k^6)$ for $k\equiv1\bmod490$ show the criterion forces denominators even on unbounded locally soluble residuals outside the previous norm obstruction. The minimum rational denominator is two.

## 2026-12-26, rational reciprocity and least denominators

For $a^3+b^3+z^3=nt^3$ with $n\equiv\pm3\bmod9$, $3\nmid t$ and $\gcd(n,a^2-ab+b^2)=1$, the [cubic symbol product](Dec26RationalReciprocity.md) over the primes of $|n|$ equals one. The Lean proof includes all primes, repeated prime factors and nonprimitive pairs. It recovers Cassels's congruence for rational triples integral at three and the equivalence $a\equiv b\bmod9\iff2\mid z$ at level six with at least one odd numerator.

For a prime residual $p\equiv7\bmod9$ with a rational pair, its least denominator is even exactly when $2$ is a cube modulo $p$. A second theorem concerns $\ell p$ with $\ell\equiv5\bmod9$ prime and a noncube modulo $p$. The least denominator is then prime to three. The [arithmetic and frequency argument](Dec26Image63Frequency.md) describes further simultaneous restrictions on small denominator primes for almost every admissible level. Lean checks the arithmetic implications. The frequency estimates use written proofs, including an external finiteness theorem in the two-prime case. No uniform elimination of the remaining denominator follows.

## 2026-12-26, a small positive multiplier at every nonzero integer

For every $n\ne0$ there exist integers $t,x,y,z$ with $1\le t\le648\sqrt{|n|}$, $\max(|x|,|y|,|z|)\le6\sqrt{|n|}$ and $x^3+y^3+z^3=nt$. The [elementary construction](Dec26Global63Small.md) uses a short vector in the kernel of a map to a group of order $|n|$ after removing square divisors. The [Lean theorem](Dec26Global63Small.lean) uses only the three permitted axioms. This gives no control over the prime factors of the multiplier, and $t=1$ remains open for general admissible $n$.

## 2026-12-26, all levels and a missed residue class

The [complete reciprocity test](Dec26AllLevels.md) is now proved in Lean for every integer level, every nonzero denominator and every ordered pair from a solution. It includes the correction when a prime divides both the level and the norm. At every admissible noncube $n$ there are fixed residues of two coordinates modulo $9|n|$ that admit solutions modulo every positive integer, yet admit no rational solution with denominator coprime to $9|n|$. The obstruction concerns those residues only. The proof uses an injection of one cubic coset into itself to handle split primes. The joint audit checked 810 declarations in 66 modules with the three permitted axioms.

## 2026-12-26, rational pairs, integral multiples and pointwise tests

The [independent replay](Dec26ShaReplay.md) rebuilt the 4,946-module source closure of the comparison theorem for finiteness of the Tate–Shafarevich group over the rationals. The final Lean declaration uses only the three standard axioms. This verification uses Lean 4.34.1 in isolation. The slice arguments invoking it remain paper arguments. For this checkpoint the 53 new project Lean modules also passed a separate source rebuild and axiom audit on the project's original Lean 4.33.1.

* **Every fixed admissible noncube.** The [descent matrix and sieve](Dec26PrimeReview.md) give many integer coordinates with rational companions under the finiteness input. Without prescribed auxiliary factors at most seven divisor square tests per sufficiently large candidate are needed. A [second construction](Dec26AnalyticEveryNormAlmostPrime.md) uses squarefree prime or semiprime coordinates with the inert factors of the residual confined to a fixed square. The [analytic review](Dec26AnalyticReview.md) gives bounds for the number of rows before the final square condition. None forces a row to pass.
* **Removing primes on one curve.** The [strong divisibility law](Dec26DescentThueReview.md) makes separate rational witnesses at each prime sufficient on certain infinite cyclic pair-sum curves. The same note gives a corrected prime-square estimate on [the seven torsor](Dec26DescentSevenTorsor.md). The [single-index criterion](Dec26Endpoint63Review.md) concerns the whole cyclic group of a given mark. [Forward deletions](Dec26Endpoint63LocalCube.md) can introduce new primes.
* **Averages.** The [power-saving exceptional set](Dec26PowerSaving.md) allows simultaneous restrictions at primes up to a small multiple of the logarithm, with exceptions at three and seven. The [height estimates](Dec26ImageHeightReview.md) show how large the remaining denominator may have to be. [Two-place localization](Dec26Image63TwoPlaces.md) and [removal of a moving pair-sum prime](Dec26ThuePairSumDensity.md) have their own ranges and hypotheses. Each pair is attached to its particular coordinate.
* **Multiples of a level.** The [uniform estimate](Dec26Global63Uniform.md), [squarefree cofactors](Dec26Global63Rough.md) and [review](Dec26Global63Review.md) use the stated external height results. No estimate obtained here forces a cofactor of one.

The review notes refer to line numbers before the textual corrections. In particular the Pell boundary has the factor 27, the sign in the split-norm condition concerns the absolute residual, and the strengthened Weyl estimate uses a pointwise divisor bound. The integer existence direction of the main problem remains open.

## 2026-12-26, simultaneous integrality and a companion obstruction

For any integer \(M\), a [companion point](Dec26NormTriple.md) with \(v^2-a^3=M e^6\), \(a\equiv2\bmod4\), and \(\gcd(v,6a)=1\) forces an even denominator on **every** rational pair of cubes summing to \(2M\). This includes both signs. The entire implication, its version on a prescribed third coordinate, and the example with \(2M=34\) are proved in Lean.

At any fixed integer residual, rational pairs separately integral at two and at three give a [single pair integral at both](Dec26SRChord.lean). For cubefree \(D>0\) congruent to \(\pm2\bmod9\), other than 2, the [two ray groups](Dec26StrictReview.md) test whether both required bits can occur on one 2-Selmer class. A [sufficient condition](Dec26StrictThree.md) gives a rank-one curve with controlled generator denominator under the cited rank input. Only the stated local calculations and the rational chord argument have Lean proofs in this part. The two PARI files check the group and pair examples.

The geometric notes cover [low-degree polynomial and two-pole curves](Dec26GeoSuffBoundary.md), [the pencil through a flex](Dec26GeoSuffPencil.md), and [irreducible boundary sections](Dec26GeoSuffIrreducible.md). The [monomial pair sum classification](Dec26UAMonomial.md) limits the noncube integer levels accessible by this construction to \(4r^3\) with \(108\mid r\). These are paper results with partial Lean certificates. All tests leave open the existence of an integral triple at every admissible level.

## 2026-12-26, a signed prime test with a logarithmic cutoff

At any fixed noncube integer \(n\), the [short-prime estimate](Dec26ShortSign.md) recovers the weighted mass of squares using a single character at primes \(P<p\le2P\) where \(P=\lfloor\log^{12}(3+T)\rfloor\). Each of the pruned rows with candidate value \(a\) carries its full weight \(1/\sqrt a\), including repetitions. One seed makes the mean eventually strictly negative if there are no solutions, while a single solution makes it eventually strictly positive. The proof uses the classical quadratic large sieve and uniform point counts. No December conjecture input is required.

[Lean checks](Dec26ShortCriterion.lean) the implication of the analytic estimates and an explicit sign lower bound to the original theorem, as well as the reverse implication to the lower bound under those estimates. The finite [amplification](Dec26PrimeProducts.lean) and [exceptional-class bounds](Dec26PrimeBias.lean) also have Lean proofs. The analytic estimates are proved on paper. Obtaining the sign lower bound for each admissible noncube is open.

## 2026-12-26, a bounded list of norm equations at every noncube

The [integral norm equations](Dec26Grid.md) are equivalent to the signed integer problem at each noncube. Every triple of height \(H\) gives nine scalar coefficients of size \(O_n(H^{1/3})\), plus an Eisenstein integer \(q\) with norm at most \(2239488n^2\). Three cubic equalities and two fixed divisibility tests suffice in reverse. [Lean proves both implications](Dec26GridCriterion.lean) by lattice pigeonholing and adjugate identities valid also at the primes of \(3n\).

For every admissible noncube a [single fixed q](Dec26GridFixed.lean) gives exact simultaneous solutions with scale \(d\) squarefree and arbitrarily large, \(d\equiv1\pmod M\) for any requested modulus, and all prime factors of \(d\) arbitrarily large. Only the linear coefficient in the product changes from \(q\bar q\) to \(dq\bar q\). The two homogeneous equations remain exact. At \(n\equiv\pm3\pmod9\), the [constant coefficient of q](Dec26GridThree.lean) in the Eisenstein basis must be divisible by three for any such scale prime to three. Reaching \(d=1\) is open.

The full independent replay at this checkpoint passed 1,465 research modules with 22,637 proof declarations. The norm-equation results alone and their dependencies account for 1,913 proofs in 142 modules.

## 2026-12-26, integral lines and a restriction on matrix directions

Two short lifts give an [equivalent system](Dec26RSQuadratics.md) of fifteen scalar homogeneous quadratics in 21 coordinates with one cubic normalization and congruences. The [trace identities](Dec26RSTwists.md) describe its associated matrix algebra. For each admissible noncube, the [linear lift](Dec26RSLinear.md) realizes irreducible binary scale cubics in one fixed split algebra and integral lattices, with a leading value congruent to one modulo any prescribed modulus. These statements include paper proofs with partial Lean certificates.

For the original surface at a rational noncube, [Lean proves](Dec26RankLine.lean) that a cubic pencil meeting the flex at infinity exists exactly when \(2a^3+b^3=n\) has a rational solution. A [singular matrix direction](Dec26RankLine.md) with nonconstant output would give such a pencil. Even \(21=16^3-14^3-11^3\) admits none. Obtaining scale one for the general case remains open.

The independent source replay and axiom audit now cover 22,703 proof declarations in 1,476 research modules.

## 2026-12-26, integral triples fixed by one automorphism

For every integer \(n\) and every automorphism \(\sigma\) of an algebraically closed field of characteristic zero, there are three algebraic integers fixed by \(\sigma\) whose cubes sum to \(n\). The [proof](Dec26FixedPoint.md) in [Lean](Dec26FixedPoint.lean) combines a [unit-cube identity](Dec26UnitSpan.md), a cubic character, two explicit liftings and a quadratic composition. The [bounded list and polynomial interpolation](Dec26GCIntersect.md) are additional paper results. They give an integral polynomial curve meeting the surface locally at every admissible level while missing it at every integer parameter.

The order of the quantifiers matters. Even \(4\) works for one automorphism at a time. On the algebraic closure of the rationals, a single triple working for all automorphisms would give an integer solution. Establishing this for every admissible level remains open.

The independent replay and axiom audit passed 22,825 proof declarations in 1,491 research modules.

## 2026-12-26, variable levels and fixed cofactors

At the variable level \(3(1+T)\), the [odd-product theorem](Dec26QuadProduct.md) excludes a polynomial construction by a common discriminant square test. At **every nonzero integer level** the [fixed-cofactor theorem](Dec26PellReturn.md) excludes all exact rational families with \(h=x+s(y+z)\) nonconstant, \(h^3-n=e(y+z)\), and \(s,e\) fixed rational numbers with \(e\ne0\). The latter proof allows arbitrary characteristic-zero constant fields, any pole locations and any degrees. It also characterizes necessary conditions on a constant normalized error. The proofs include an elementary rational descent for \(y^2=t^3+1\) and a degree bound on squarefree double covers.

The independent source replay and axiom audit passed for 23,106 declarations in 1,519 research modules, including both theorems. Neither obstruction applies to isolated integral triples. General existence at admissible levels remains open.

## 2026-12-26, Effective lifting for the two quadrics

[Proof and statements](Dec26LiftStrong.md) · [Application to all admissible levels](Dec26LiftApplications.md)

Lean proves that for nonzero \(n,m\), solving both nonconstant coefficients of \(B\bar B=\theta-z\), with \(\theta^3=n\), modulo \((24nm)^2\) suffices to solve them integrally while preserving all six coefficients of \(B\) modulo \(m\). The new determinant can always be made nonzero. The projected theorem preserves the required congruence on \(X+Y\) and gives \(z^3+P(X^2-XY+Y^2)=n\) exactly. A cumulative clean Lean 4.33.1 replay and dependency audit through these nine modules covered 23,285 proofs in 1,540 modules with only propext, Classical.choice and Quot.sound.

The further written argument handles each admissible nonzero \(n\) up to sign with \(P=1\) and an infinite family of products of primes. For any fixed \(M>0\), it gives unbounded solutions with \(X+Y\equiv P\bmod M\) and \(|X+Y|=O_{n,P,M}(\max(|X|,|Y|)^{7/9})\). The development still requires a way to make the linear condition exact for some choice of \(P\).

## 2026-12-26, A geometric progression of target pair sums

[Statement and proof](Dec26TriSigned.md) · [Signed Lean equivalence](Dec26TriSigned.lean)

For each admissible signed integer \(n\), Lean proves that there are a sign \(s\) and an integer \(p>1\) such that for every \(j,k\ge0\), setting \(P=sp^j\), there exist integers \(x,y,z\) with \(z^3+P(x^2-xy+y^2)=n\) and \(3^k\mid x+y-P\). The base can be composite. For nonzero levels it is coprime to \(24n\). Conversely these conclusions force admissibility. The proof includes a separate construction of primitive Eisenstein factors with prescribed residues and a cube root of \(n\) modulo the norm. The cumulative Lean 4.33.1 replay through this group checked 23,465 proofs across 1,558 modules with only propext, Classical.choice and Quot.sound.

The quantifiers still allow different witnesses at every precision. The desired equality \(x+y=P\) for some pair sum has not been proved.

## 2026-12-26, Plane identities and the integral conic parameters

Two [families of norm identities](Dec26Hesse.md) come with extra linear equations. In the pure cubic case a stationary zero of the source gives an explicit tangent point on the target, with two possible signs resolved by a factorization.

A separate [family of conics](Dec26Line.md) gives a sufficient criterion for the exact integer triple. All three rational parameters become integral. The unrotated choice misses every odd target and both other unit rotations miss the classes three and six modulo nine. These restrictions concern those constructions only. General existence remains open.

Independent source replay and an axiom audit passed for 23,604 proof declarations in 1,570 research modules. Only the three permitted axioms occurred.

## 2026-12-26, linear factors and a quartic obstruction

[One congruence for a linear multiple](Dec26Adj.md) determines exactly when a cubic algebra factor divides \(d\theta-z\). Once a multiple with \(d=1\) exists, the same residue controls every \(d\). This gives a divisibility test inside the nine-coordinate system.

[The quartic obstruction](Dec26HQ.md) concerns \(n=Z^3+P(A^2-AB+B^2)\) with constant integer \(P\), quartic \(Z\), and pair sum of degree at most three over the rationals. At \(n\equiv3,6\bmod9\) every integral specialization at a rational parameter fails \(A+B\equiv P\bmod3\) and \(A^3+B^3+Z^3\equiv n\bmod9\). This rules out a proposed way of controlling the pair sum. General integral representations are still open.

The two results were checked in Lean. The latest cumulative replay includes 1,603 research modules and 24,035 audited proof declarations, including further work in progress.

## 2026-12-26, sextic families at every admissible noncube level

[Controlling odd inert prime divisors](Dec26Primitive.md) and the [sextic construction](Dec26Sextic.md) give the following written result. For each noncube \(n\not\equiv4,5\bmod9\) and each positive modulus \(M\), infinitely many multipliers \(m\) admit polynomial families of integers solving \(Z^3+m(X^2-XY+Y^2)=n,\ X+Y\equiv m\bmod M\). The degrees of \(X,Y,Z\) are \(9,9,6\), with \(\deg(X+Y)\le6\). Thus the sum grows at most as the two-thirds power of the height. The multiplier and family can depend on the modulus.

Lean checks the prime avoidance step given an initial integral solution, the family identities and the equivalence to a scalar cube equality at integral specializations. The local choices and global existence proof are on paper. Two scripts check the small primes and five polynomial examples. The cumulative source replay reached 1,619 modules and 24,252 audited proof declarations, including additional work in progress. Forcing the scalar equality on every admissible level remains open.

## 2026-12-26, the exact image of the free sextic family

The [image theorem](Dec26SexticImage.md) recovers the parameters from a point on an auxiliary cubic. For \(s=-(x+y)\ne0\) and \(r=x-y\), the extra condition is
\[
 U^3-(z/s)UV^2+(r/(3s))V^3=-n,\qquad U,V\in\mathbb Q.
\]
The theorem applies for a noncube level and \(2s^3+9n\ne0\). The exceptional integer levels have direct solutions. The same condition, with the negative of the multiplier in place of \(s\), holds on all the [sextic approximations](Dec26Sextic.md) even before the exact equality is imposed.

The [integer test](Dec26SexticTest.lean) requires just one final congruence after the two cube conditions. It uses a specialization of the [binary cubic covariants](Dec26GUCovariant.md). It reaches infinitely many levels of exact valuation two at three, beyond the [split construction](Dec26GUSplit.md). The [valuation test](Dec26SexticValuation.lean) excludes all orderings of the particular triple \((3,2,-1)\) at level 34. Finding a suitable point at every admissible level remains open.

The cumulative clean Lean replay checked 24,483 proof declarations in 1,641 modules with only the three standard axioms allowed. The count includes other ongoing research.

## 2026-12-26, a 3-adic bound for polynomial formulas

A [polynomial cover](polynomial_residue_certificate.md) must attain levels with 3-adic valuation one. For a nonconstant triple with cube sum of degree at most one, a single such integral specialization forces maximum degree at least 24. The [written proof](Dec26Wild.md) also applies to curves on fixed levels. It places no restriction on isolated integer points.

Lean verifies the [critical face algebra](Dec26WildFace.lean) forcing a denominator divisible by nine and the [small shape, coefficient and weight calculations](Dec26WildSmall.lean) from their residue equations. The valuation and lifting arguments remain on paper. The cumulative clean replay checked 24,668 proof declarations in 1,653 modules, including work in progress, using only the allowed axioms.

## 2026-12-26, a unique signed multiplier after fixing the third cube

The [norm divisor test](Dec26Divide.md) is equivalent in Lean to the full integer conjecture. For \(R=n-z^3\ne0\) there is a unique signed squarefree integer \(m\) supported on primes \(2\bmod3\) with \(R=mN(A)\) for an Eisenstein integer \(A\). All possible sums of the remaining two coordinates are \(m\) times a norm. Conversely one needs
\[
           N(L)\mid N(A),\qquad \ell(A\bar L)=mN(L)^2,\qquad L\ne0 .
\]
The quotient \(A/L\) is then automatically integral. For primitive \(L\) of norm prime to three the divisibility follows from the scalar equation alone.

The new classification, division lemma and equivalence passed clean Lean replay and the axiom audit, now covering 24,833 proofs in 1,669 research modules. Finding a passing \(z\) for every admissible noncube remains open.

## 2026-12-26, Integral tangent families and rotations

After choosing a sign at each admissible noncube, the [primitive tangent construction](Dec26UnitTangent.md) gives a single quadratic \(Z\) with arbitrarily many distinct cubic sums \(X+Y\equiv1\bmod M\) for every modulus, all satisfying \(Z^3+X^2-XY+Y^2=n\). Both the seed and every output are primitive. Prescribed prime factors may also be removed, yielding \(Z^3+s(X^2-XY+Y^2)=n\) and \(X+Y\equiv s\bmod M\). The [rotating conic](Dec26RSRotation.md) gives infinitely many multipliers. For varying levels there are [exact families](Dec26RSRotationExact.md), and [comparison with the free sextic](Dec26RSCompare.md) separates the images in both directions.

These constructions are on paper. The indicated Lean files check the tangent formulas, content and shear restrictions, the product test for removal, and specific rotation identities, bounds on denominators and examples. All passed the 1,678-module replay and audit. The unresolved equality is \(X+Y=s\) at one integer specialization for each prescribed level.

## 2026-12-26, Quartic roots and transfer from a split cubic

The [two tests](Dec26Flex.md) are each equivalent in Lean to the full conjecture. At fixed nonzero pair sum a positive primitive root of a monic quartic and a congruence recover the integers. The same quartic gives a double intersection on a Mordell cubic. The cube class of its coefficient explains the restriction of the free sextic construction.

A different cube class always works after choosing an ordering, or another elementary triple on the exceptional levels. Consequently it suffices, and is necessary, to find rational \(c,k,w\) and a nonzero integer \(s\) satisfying (6) of the note, including the one congruence on \(D_+\). The split cubic is \(n=c_0^3+ab(a+b)\), with \(a+b=s\). The conditions impose no integrality on \(c_0,a,b\). Existence for each admissible level is open.

The ten Lean modules passed clean replay and the cumulative audit of 25,109 proofs in 1,696 modules.

## 2026-12-27, A lift at the cusp and complete local tests

For fixed \(s=x+y\), the [integral lift](Dec26Cusp.md) gives a divisor \(F\) of \(T=s^3-4n\) with \(T/F\mid4F^2\). It yields a norm equation with a prescribed first coordinate, plus a congruence. Lean proves the resulting criterion equivalent to the full theorem, even when a prime larger than any given bound must occur to odd exponent in the discriminant.

For \(F=T\) there is also a primitive equation \(Q=-1\). Lean proves necessary and sufficient conditions for it to be soluble over all \(\mathbb Z_p\) with one parameter fixed. At every nonzero admissible level, a positive density of signed prime choices pass this test and have squarefree \(T\), so the primitive condition on a representation at such a sum is automatic. The density argument uses Helfgott's theorem on paper. Integral existence remains open.

The [branch test](Dec26Branch.md) provides a separate sufficient criterion via a quadratic. Its linear variant is restricted to finitely many rational cube classes by a genus-two argument. Lean verifies the algebra and the implication from finiteness of the rational points on that curve. The geometric input is on paper.

The cumulative clean replay checked 25,688 proofs in 1,754 research modules, including ongoing work, with only the three allowed axioms.

## 2026-12-27, Sharp denominators and a quartic for every multiple of three

The [interpolation theorem](Dec26Rem.md) concerns \(s=x+y,\ d=x-y,\ F=T^3-4n\). Interpolate \(d,z\) at \(s\) by \(D,Z\) of degrees at most three and two with \(F\mid3TD^2+4Z^3\). When \(3\mid n,\ 9\nmid n\), every admissible interpolant through an actual triple has a cubic coefficient in \(D\) with denominator divisible by three. Under \(\gcd(F(s),2z)=1\) the minimal denominator is exactly three for these levels and one otherwise. The polynomial \(Z\) may always be integral under this hypothesis.

For \(n=3N\) an [explicit quartic](Dec26RemQuartic.md) gives integer triples at every integer root. At fixed \(s\) these are exactly the triples with \(x+y=s,\ \gcd(F(s),z)=1\) and either odd \(s\) or three odd coordinates. The normalization \(3a+sb=1\) retains every such triple. The existence of a root for each \(N\) remains open.

These results passed clean Lean replay and a transitive axiom audit, now covering 26,173 proofs in 1,803 research modules including ongoing work.

## 2026-12-27, Simultaneous norm representations and cubic-coordinate obstruction

For each fixed admissible noncube \(n\), there are [simultaneous integral norm representations](Dec26RSBalanced.md) with \(Z^3+s_i(x_i^2-x_i y_i+y_i^2)=n\). For any fixed modulus the errors \(x_i+y_i-s_i\) can all vanish modulo it and have size \(O(|Z|^{1-1/(72r)+\epsilon})\) for \(r\) prescribed real directions. [Two Pell branches](Dec26RSCoupled.md) give a separate construction with two independent points on a companion curve. The [binary cubic](Dec26RSSyzygy.md) gives an exact test and lower bounds on the sizes needed for an exact transfer. Exact integral existence for an arbitrary target remains open.

For a rational noncube, [quadratic polynomial coordinates](Dec26RSQuadraticCoordinate.md) with arbitrary rational-function companions are possible precisely at levels twice a rational cube. For \(v_3(n)=1\), [the cubic-coordinate proof](Dec26RSCubicCoordinate.md) together with [the new trace argument](Dec27Trace.md) excludes **every cubic polynomial coordinate** attaining a 3-integral value at a rational argument. In the trace argument the labels at three preimages sum to zero, which removes the extra prime assumption. The exclusion concerns identities in a parameter.

The global and function-field proofs are on paper. Lean verifies the stated algebraic parts, including the genus-four step for quadratic coordinates, and the base-curve calculation and polynomial trace criterion for cubic coordinates. The cumulative clean replay and axiom audit accepted 26,389 proofs in 1,825 research modules including ongoing work, using only the three permitted axioms.

## 2026-12-27, Cubic multiplication tables at an arbitrary level

For every fixed \(z\), the [cubic table calculation](Dec27Order.md) gives an exact test for a rational trace pair to be integral, and a table with \(L=3\) or \(9\) recovers every integral pair. Lean verifies the test, the constructions for both cases, and the equivalence with the full conjecture. The argument includes \(n=z^3\). Finding a suitable table as \(z\) varies is open.

On paper the image at a nonzero residual consists exactly of the rational pairs with \(3(x^2-xy+y^2)\) integral. The least possible \(L\) is explicit in terms of the denominator and the sum at three. The cumulative clean replay and axiom audit accepted 26,519 proofs in 1,836 research modules, including ongoing work.

## 2026-12-27, Four chords and locally soluble plane sections

[Four chords](Dec27FourChords.md) give a level formula and an integrality test from three power sums. [Cayley planes](Dec27Cayley.md) give a polynomial family, its inverse and square divisors of all three opposite sums. Lean verifies these identities and implications.

For every admissible noncube and arbitrary finite local data, the [sieve argument on paper](Dec27CayleyPlanes.md) yields \(\gg B^3/((\log B)^3\log\log B)\) different everywhere locally soluble planes of primitive height \(\asymp B^7\) on which every integral solution must have \(|X+Y+Z|\gg B^6/(\log B)^2\). The boundary splitting fields can avoid a prescribed finite Galois extension. The remaining issue is to force a global integral solution on some plane. The cumulative clean replay and axiom audit accepted 26,925 proofs in 1,866 research modules, including ongoing work.

## 2026-12-27, Primitive global binary solutions and exact matching

For every $n=z^3+d$ with $d$ a noncube and any nonzero $m$, the [primitive binary theorem](Dec27Reciprocal.md) gives $u^3+dv^3=n(da^3-c^3)$ with $nm\mid a$, $ac\ne0$, and both pairs primitive. Lean proves the cubic unit theorem used here and the finite divisor test for every nondegenerate order element. A successful match produces three integers of the required level.

For every admissible integer noncube, the [supply argument](Dec27ReciprocalSupply.md) gives many $d$ with both reciprocal twists of positive rank at most five. Their slopes can approximate primitive global solution slopes to arbitrary simultaneous precision at any finite set of places. This argument uses the stated external rank input on paper. Lean verifies the all-prime binary equation under the indicated congruences. Forcing a successful integral match at every prescribed level remains open. The cumulative replay and audit passed for 27,318 proofs in 1,912 modules.

## 2026-12-27, Simultaneous local matching and a global obstruction

For every nonzero admissible target, the [local matching theorem](Dec27TurnLocal.md) yields arbitrarily large shifts. Each gives infinitely many primitive slopes with a global binary solution and full matching points at every place. Lean verifies this using an elementary simultaneous cubic-residue bound at all primes above 3,000,012.

The [separation theorem](Dec27TurnSeparation.md) proves that even with infinitely many rational points on both twists, those hypotheses alone do not force an integral match. For every $z$, a family of order elements with $d=187$ and $n=z^3+187$ rules out every divisor by a descent and a parity obstruction. This is a counterexample to a proposed implication within the method. The original existence problem remains open. The independent replay and axiom audit passed 27,715 proof declarations in 1,959 research modules, including ongoing work.

## 2026-12-27, Exact local test for a family of diagonal sections

The [seven-direction calculation](Dec27Sixth.md) forces $n$ to be a cube at every prime of $u(v^6-u^6)$ for an explicit family of coprime $u,v$. For each fixed parameter there are integral local solutions at all primes away from $6n$. Lean proves an exact criterion for solubility at all places on cube-free levels. The family misses even $7$ at the prime $7$, so it cannot handle all targets. The cumulative clean replay and transitive axiom audit passed 27,889 proofs in 1,979 research modules.

## 2026-12-27, A common binary equation at every prime

For every integer \(n\equiv\pm1,\pm2\bmod9\), there are primitive pairs \(u,v\) with \(|u|\) arbitrarily large, \(3v=1+u\), for which the binary form \(l^3+uvk((mk+3l)^2+3l^2)\), \(m=3u^2-2uv+3v^2\), represents \(n\) in every \(\mathbb Z_p\). One pair works simultaneously at all primes. An integral solution would give three cubes. All these planes satisfy \((x+y+2z)^2+8(x-y)^2=w^2\), and for any integer triple with this extra property, a cube sum divisible by nine is divisible by 27. Hence these planes cannot cover every admissible target. [Argument](Dec27FourDirections.md) · [Unbounded supply](Dec27FourSupply.lean) · [Whole cone obstruction](Dec27FourSquare.lean)

## 2026-12-27, A sharp integral matrix approximation theorem

For every nonzero signed \(n\), admissibility is equivalent to the following condition. For every positive integer \(m\), integral \(3\times3\) matrices \(U\) exist with \(\det U=n,\ \operatorname{tr}U=\operatorname{tr}(U^2)=0\) and \(\operatorname{tr}(U M(e_i))=(t,t,0)_i\), with \(m^2\mid t\) and \(|t|\) unbounded. A single such \(U\) with \(9\mid t\) implies admissibility. The construction can also match a prescribed rational triple entrywise modulo \(m\) subject to nonvanishing and denominator conditions. A zero of \(t\) would be exact. The simple large inert factor in the chosen frame determinant prevents this on the constructed frames. [Argument](Dec27MxApprox.md) · [Equivalence](Dec27MxNine.lean) · [Obstruction](Dec27MxBound.lean) · [Matrix criterion](Dec26GCMatrix.md) · [Conic coordinates](Dec26GUCone.md)

## 2026-12-27, Exact recovery on the frame cubic

At a fixed nonzero frame parameter \(k\), use \(T=w^3-(n+3k)y^3-3(n+2k)wy-(n^2+3nk+3k^2)\) and \(d=w+y^2\). Integer points of \(T=0\) with \(d>0\) give triples of exact common denominator \(d/\gcd(d,k)=d/\gcd(d,n-y^3)\). Only primes \(1\bmod3\) divide this denominator. The product \(n=y^3+N(L)\ell(LC^3)\) over Eisenstein integers describes the whole intermediate locus, with \(N(C)\mid\ell(LC^3)\) sufficient for integrality. Here \(\ell\) adds the two coefficients. The condition still has to be met for every admissible \(n\). [Argument and sample](Dec27MxHesse.md) · [Equivalent statement](Dec27MxExact.lean) · [Factorization](Dec27MxProduct.lean) · [Examples](Dec27MxExamples.lean)

## 2026-12-27, One frame through every modulus

For $k(n+3k)\ne0$ the two simultaneous congruences $F\equiv n$ and $K=-(x+y)(x^2-xz+z^2)\equiv k$ at every modulus are equivalent to integral matrix approximations with exact determinant $n$, exact frame determinant $-k$, prescribed reduction to the triple space and arbitrarily divisible residual trace. For every nonzero admissible $n$ there are arbitrarily large such frames with **no** exact triple of that frame. The proof works through a Taylor correction at nonunit factors and an explicit nonsquare estimate for sextics over prime fields. Choosing a frame carrying an exact triple remains open. [Proof and Lean links](Dec27MxFixed.md)

## 2026-12-27, Enlarging the split part

For every nonzero admissible signed $n$ one can fix $b\ne0$, choose a signed inert prime $p$ arbitrarily large, and then choose arbitrarily large positive primitive norms $R$ supported on primes $1\bmod 3$, with $n$ a cube modulo $R$ and $3p^2<16|bR|$. The frame $k=bRp$ passes every simultaneous congruence and the exact matrix approximation theorem. This removes the previous size obstruction. Exactness still requires a global return. [Construction and Lean links](Dec27MxBalanced.md)

## 2026-12-27, Three sextic factors with controlled sum

For every nonzero admissible signed $n$ and $m\ne0$, [three-factor approximation](Dec27Dickson.md) gives $3xyz=S^3-n$ exactly and $x+y+z\equiv2S\bmod m$, with arbitrarily large $|S|$, integral solutions over every $\mathbb Z_p$ at that total, and $(x,y,z)/S$ in any open set meeting $3XYZ=1$. Lean checks that the normalized error can enter any open interval and relates the absolute error test to the original predicate. The clean replay and axiom audit passed for 29,918 proofs in 2,171 modules including ongoing work.

For fixed $m$, on paper we get $\gg H^{1/12}/\log H$ distinct totals at each sufficiently large dyadic height with error $O(H^{1-5/108+\epsilon})$, on either side and in any fixed open set meeting the real target directions. A proof of an error smaller than $|m|$ is still needed.

## 2026-12-27, Square gaps, congruences and exact returns

For every signed $n$, the [split cubic transfer](Dec27IDSplit.md) gives arbitrarily large integral rows $3cK=4(n-x^3)-c^3$ with $K\equiv c^2\bmod 4$, $K+4j=A^2$ and an explicit nonzero $j$ of order $|A|^{4/9}$. Lean verifies the exact formulas and the deduction of a three-cube representation when $j=0$. [Comparable rows](Dec27GERows.md) have a smaller power saving with additional prescribed congruences. Their analytic estimates are on paper.

[Two-prime cubic roots](Dec27ID.md) show how to control the real interval for a cube root divided by its modulus. The [ruled quadric](Dec27CRRuled.md) gives levels of both signs in every admissible class modulo any fixed modulus, of size at most a constant times the two-thirds power of the coordinate height. See also the [earlier arbitrary coordinate classes](Dec26GUNear.md).

The [common scaling](Dec27Cusp.md) gives a constant error before scaling and a finite-search restriction on integral returns. The [generic denominator at three](Dec27CRGauss.md) and [directions at infinity](Dec27CRNewton.md) restrict other families. None excludes solutions outside the respective family. The clean replay and axiom audit passed for 30,005 proofs in 2,180 research modules including ongoing work.

## 2026-12-27, An approximation with a growing divisor at a fixed level

The [quartic construction](Dec27Marked.md) gives a square displacement divisible by every successive power \(M^k\) in one fixed polynomial family for each allowed \(n,M\). Either sign may be chosen. The displacement has size \(H^{4/9}\), while \(M^k\) has size \(H^{1/9}\). Here \(H\) is the absolute pair difference. Every admissible \(n\) works when \(3\nmid M\). For \(3\mid M\) the proof covers admissible levels with \(9\nmid n\). The lift keeps the requested level in the exact row equation. In this sequence the error eventually places the row strictly between squares. The full three-cubes conjecture remains open.

Lean verifies the local solutions, the integer lift, the derivative bound, the roots at every precision and the leading terms. Clean replay and axiom checking passed for 30,159 proofs in 2,194 research modules including work in progress.

## 2026-12-27, Six coefficients and one slope

The [linked norm equations](Dec27Linked.md) give three cubics in six coefficients for each fixed slope. A paper argument gives a single slope working at every modulus for each admissible nonzero level. It can be prime for even levels and twice a prime for odd levels.

Lean checks the implication to the original predicate, the field calculations for the split product and the zero slope, the necessary parity and the exact restriction when the two nonconstant parts are proportional. This last case requires the level to be a sum of two rational cubes. A general integral construction remains open. The local argument at all primes has not been formalized in full. Clean replay and axiom checking passed for 30,304 proofs in 2,204 research modules including ongoing work.

## 2026-12-27, An exact criterion with three quadratic equations and one cubic

The [Hermitian criterion](Dec27Hermitian.md) replaces the two norm factors by one triple of Eisenstein integers. It preserves every integral solution at a noncube and the original finite bound on the twist. A single divisibility test suffices, and the equations alone suffice if three times the proposed pair sum is squarefree.

Lean proves both directions, including the equivalence to the stated universal conjecture, and supplies squarefree dilations arbitrarily close to one at every finite set of places with one twist. Existence at scale one for general admissible noncubes is still required. The clean replay and axiom audit passed for 30,375 proofs in 2,210 research modules including ongoing work.

## 2026-12-27, A quantitative theorem for every admissible level

For $n\not\equiv\pm4\bmod9$ and $m>0$, the [sextic section](Dec27IDTwist.md) gives a representation of $nd^3$ with $0<d\le9(|n|+1)^4(108m)^{15}$ and $\gcd(d,6m)=1$. The [Lean proof](Dec27IDAvoid.lean) includes bounds on the three coordinates and the construction at the small primes. Existence at $d=1$ remains open.

Two low-degree restrictions help distinguish the useful families. A [section with at most cubic numerators](Dec27IDSection.md) misses the classes $\pm2,\pm3\bmod9$ at integral outputs. At a [fixed level with $v_3(n)=1$](Dec27CurveDegree.md), suppose the total, the third coordinate and the reciprocal pair sum are polynomials. If the last has degree one through three, no integral specialization is possible. These two restrictions include paper arguments. Lean checks the auxiliary cubic obstruction for the first and the global polynomial degree and divisibility bounds for the second. The clean replay and axiom audit passed for 30,602 proofs in 2,223 research modules, including ongoing work.

## 2026-12-27, two cubic norms with a bounded parameter denominator

For every signed noncube, [the two-norm criterion](Dec27TwoNorm.md) replaces integral representation by equality of two cubic forms in four integer arguments and two divisibilities. The common parameter denominator \(e\) divides \(n\) and \(e^3\le |n|\). One can even require infinitely many different numerators for a single \(e\). The necessity proof uses [the inverse twist progression](Dec27IDMenu.md), and sufficiency uses a monic cubic to recover the total. A [second test](Dec27CurveTest.md) frees the denominator of the earlier sextic section.

The new equivalences and implications passed Lean. The independent replay now covers 30,788 proof declarations across 2,239 research modules. Constructing a matching pair with the divisibilities for every admissible noncube remains open.

## 2026-12-27, binary cubic equations and lifts through prime powers

The [variable criterion](Dec27Binary.md) uses two equations linear in a pair sum \(U\) and the last coordinate \(z\), one rational square and \(U\mid n-z^3\). A change of the two rows reduces the degrees in the extra parameter to three and one. Lean verifies the polynomial identity and the implication to the exact signed integer predicate.

For \(p\ge5\) dividing \(n\), a regular congruence modulo \(p\) suffices for the two equations and all their unit and square tests modulo every power of \(p\). This recovers all three choices of last coordinate in the example excluded by the [fixed frame at 59](Dec27NormSquare.md). These lifts leave open how to meet the global criterion over the rationals with integral \(U,z\). A clean replay and axiom audit passed for 31,066 proof declarations in 2,260 research modules.

## 2026-12-27, a quartic and a binary quadratic at every signed level

For any signed integer \(n\), Lean proves that a sum of three cubes exists exactly when there is one of height at most \(64n^2\) or the [quartic square test](Dec27Pencil.md) succeeds at \(n\) or \(-n\). The square can equivalently be replaced by a nontrivial rational zero of a binary quadratic. Matching the leading terms by the four elementary parabolas only recovers triples with two equal entries. Producing a witness for each admissible integer remains open.

The [divisor test](Dec27IDDivisor.md) gives another exact equivalence on a specified row. For a noncube the associated [lattice bound](Dec27Factor.md) forces \(s^4\le244|n|(|a|+|b|)^3\) on every nonzero vector in the stated range. A clean replay and axiom audit passed for 31,248 proof declarations in 2,279 research modules.

## 2026-12-27, degrees of polynomial factors and two integral specializations

[Dec27Index](Dec27Index.md) proves a descent for a ternary cubic over any field presented as a weighted sum of cubes of linear forms. A prime polynomial of degree prime to three with a projective zero forces a zero over the ground field. Consequently, unless \(2a^3+b^3=n\) has a rational solution, every divisor of \(4(n-Z^3)-U^3\) in \(\mathbb Q[T]\) has degree divisible by three. This rules out the quadratic remainder in a proposed Pell equation for an infinite family of admissible levels. The lower bound for a nonconstant remainder is sharp. Two integral examples and a rational family reducing to a cubic square test are checked, including a level divisible by three exactly once. The necessary sextic condition for this particular family leaves the general conjecture open.

A fresh source replay and transitive axiom audit covered 31,395 proof declarations in 2,296 research modules at this checkpoint.

## 2026-12-27, three pure cubic norms and two bounded multipliers

[Dec27Tri](Dec27Tri.md) gives an exact criterion for every signed noncube, using three integral cubic equations in nine coefficients and two divisibilities. Each multiplier lies between \(1\) and \(6|n|\). The weighted pigeonhole argument also covers pair sums with common factors. At each admissible noncube, every reduced progression contains arbitrarily large squarefree denominators shared by all three individually reduced coordinates. One fixed pair of multipliers gives exact balance at such scales approaching one and a progression at scale one with the first two factors unchanged and the third matched coefficientwise to any specified modulus. A separate approximation gives arbitrarily small nonzero relative errors. The two pairs need not be chosen identically by the proofs. The missing step is exact balance at scale one.

Clean replay and transitive axiom audit passed for 31,608 proof declarations in 2,317 modules, including other ongoing work.

## 2026-12-27, scale one with both multipliers one

[Unscaled integral norm approximation](Dec27Unscaled.md) gives $ABC=S-\theta$ and $3m\mid E=3NA+3NB+NC-6S$ in the pure cubic order for every admissible signed $n\ne0$ and every $m\ne0$. Both $NA,NB$ are units modulo $3m$. The triple of norms divided by $S$ can approach any real point of $XYZ=1$ at unbounded $|S|$. An adjusted parameter at 3 and two independent exchanges of primitive divisors remove the two bounded multipliers from the approximation. Lean verifies the equivalence of the relative-error statement to admissibility, as well as the strict absolute test and the relation to the original signed statement. The exact-zero step remains open. [Chord identities](Dec27TriChord.md) track the product and norm factors under projective secants.

Clean replay and transitive axiom audit passed for 32,093 proof declarations in 2,369 modules, including other ongoing work.

## 2026-12-27, short points on auxiliary conics

[The conic bound and the local tests](Dec27Ray.md) give an equivalence for all signed levels via a finite alternative and a short integral vector in a ternary form. For a family of square pair sums $s=q^2$ in a smaller range, a modified conic always has two points with $d=q$. The minimum positive $d$ is exactly 1 or $q$. For every admissible noncube up to sign, arbitrarily large rows in this family pass any prescribed modulus and every power of the same pair sum. One can also force an obstruction at a different prime, leaving the minimum at $q$. Finding a row with the smaller minimum, or a short vector for a general pair sum, is open.

Clean replay and transitive axiom audit passed for 32,447 proof declarations in 2,409 modules, including other ongoing work.

## 2026-12-27, bounds on rational inputs for tripling

[Three coordinate tripling](Dec27Trip.md) now has explicit finite input bounds when the input pair sum becomes integral after multiplication by the denominator of the third coordinate, or when that coordinate cubed is less than $-n$ at a positive level. In particular the first range includes every pair difference with denominator supported on primes other than $1\bmod 3$. For all nondegenerate moving inputs $a=A/h$ with $a^3\ne-n$ the integral third output $Z$ must satisfy $(nh^3-A^3)^2\le12n^5|hZ-A|^3$. The bounds concern a single rational construction. Existence in general is open.

Clean source replay and transitive axiom audit passed for 32,858 proof declarations in 2,471 research modules, including other ongoing work.

## 2026-12-27, a determinant and two choices of the total

[One determinant](Dec27Cy.md) gives an exact criterion at every noncube and a second expression in terms of an order-three matrix. When three divides the level exactly once, a nonconstant integral line through a solution cannot make the first determinant affine. At every nonzero admissible level, the matrix cube can be a rational scalar as close to one as desired. Changing the total and the third factor while keeping the first two factors fixed lets us cancel both candidate denominators to every prescribed power. Doing this while retaining the required real bound remains open.

Clean source replay and transitive axiom audit passed for 33,114 proof declarations in 2,508 research modules, including other ongoing work.

## 2026-12-27, primitive directions with unbounded leading coefficient

For every signed nonzero admissible $n$ there are primitive integer directions $R$ with $D=F(R)$ arbitrarily large for which the following holds. For every positive modulus $M$ one can choose an integral base $H$ so that $(F(H+qR)-n)/D$ is a monic integral cubic in $q$ with constant coefficient divisible by $M$. A rational root suffices for an integral triple. The base depends on $M$ and an exact root remains open. The same monicity forces $D\mid3n$ for primitive directions in geometric progression. Two rotated ninth-root norms also give a test for removing all denominators of a rational point. [Results and proofs](Dec27Ninth.md)

The local source replay and transitive axiom check covered 33,333 declarations in 2,542 research modules. The [audit generator](corpus_audit.py) now constructs the module list at run time to avoid the elaboration depth limit on large array literals.

## 2026-12-27, matrix orbits and split cofactors

For every signed level, [one integral similarity class](Dec27Eq.md) has all three trace tests equal to one and a quadratic family of common tests with an exact classification of dividing moduli. These tests stay positive. For every admissible level one can instead [annul the three tests](Dec27GETransverse.md) with half the trace of the square equal to $1,3$ or $9$. The two results use different matrices.

At $n=3m$ with $m>0$ prime to three, [arbitrarily large even coordinates](Dec27CRSplit.md) satisfy $W^3-3m=mA$ with all primes of $A$ congruent to one modulo three and above any prescribed bound. One can reserve eligible split prime powers with specified residues before imposing this condition on the remaining cofactor. The required exact two-cube representation of the residual remains open.

The clean Lean replay reached 2,578 modules and the axiom audit covered 33,747 proof declarations. The general sufficiency implication remains open.

## 2026-12-27, wholly split residuals and exact tests

[Wholly split residuals](Dec27CRWhole.md) gives arbitrarily large signed
cube differences supported on split primes above any bound, also allowing
prescribed factors. Since this holds even at excluded levels, the new
task is to choose a norm factor whose coefficient sum equals its cofactor.

[Equal-test factorization](Dec27EqFactor.md) gives a cubic identity and
obstructions to a linear construction. [Absolute norm](Dec27IDWeightNorm.md)
reduces the weighted determinant condition to a scalar test.
[Unit shifts](Dec27IDShift.md) supplies arbitrarily many independent
Pell directions on a larger norm equation. The single-step height bound
there uses an external theorem and is separate from the Lean results.
None of these results establishes sufficiency in the original conjecture.

## 2026-12-27, an exact divisor with a congruent coefficient sum

The [transfer theorem](Dec27Transfer.md) is a Lean equivalence for a
modified left side. At every admissible signed level one can fix a sign.
For any positive modulus M and prime cutoff P, one fixed d > 0 then
works for arbitrarily large Y, with

    Y^3 - sign*n = d*(X^2 - X*Z + Z^2),   X+Z = d (mod M).

All primes of the residual exceed P and split in the Eisenstein ring.
The exact remaining error is the signed norm times X+Z-d.
The [final Lean file](Dec27Transfer.lean) proves that an absolute bound
|X+Z-d| < M suffices. Such a bound is missing. This does not settle the
original theorem. An independent rebuild and axiom audit covered 34,576
proof declarations in 2,654 research modules.

## 2026-12-27, simultaneous primitive and relative approximation

[Primitive approximation](Dec27TransferApproximation.md) proves that at
every nonzero admissible level, one cofactor d chosen before all tolerances
and heights can be used to achieve

    T^2 * (X+Z-d)^2 <= X^2-X*Z+Z^2

for arbitrarily large T, keeping the exact divisor, prescribed congruence
and split prime conditions. The coordinates are coprime and the two
divisors are coprime. The proof uses exact prime multiplicities, a finite
set of pairwise coprime representatives, and an elementary angular argument.
It leaves open the passage from a relative bound to an absolute error
below the modulus. The latest independent build and audit passed for
34,814 proof declarations in 2,682 research modules.

## 2026-12-27, prescribing the sum at a norm divisor

[Simultaneous sums](Dec27TransferSimultaneous.md) lets us fix one
positive cofactor d before prescribing an eligible divisor m of the
norm and any precision. One residual supports primitive representations
in every unit sum class modulo a prescribed power of m and near every
prescribed direction. The [theorem](Dec27TransferSimultaneous.lean)
works at every admissible nonzero signed level.

[Three classes](Dec27TransferThreeClasses.lean) already force a lower
bound on the common norm. If p is a prime above three dividing the
norm and G is a positive power of p, the classes 1, 1+G, 1+2G modulo
pG with sum bounded by the square root of the norm divided by T
force the norm to be at least $36T^4G^2$. This limits the approach
using a common norm. The single exact sum remains open.

The independent source build and axiom audit passed for 35,001 proof
declarations in 2,712 modules.

## 2026-12-28, a bounded integral lift in four Eisenstein variables

[The matrix construction](Dec28Spin.md) gives an [exact Lean equivalence](Dec28SpinSystem.lean) to two integer quadratics and one Eisenstein cubic with a divisibility condition. For every solution on a signed noncube level, the auxiliary scale can be taken nonzero of absolute value at most $4|n|$. This follows from [a small cyclic index](Dec28SpinSmall.lean). The [middle coefficient](Dec28SpinTotal.lean) gives an integer total automatically by a monic equation. Simultaneous exact existence for every admissible noncube remains open.

## 2026-12-28, two exact quadratics and an arbitrary cubic modulus

For every nonzero admissible level, [Lean proves](Dec28SpinTower.md) simultaneous approximation at scale one with both quadratics exact. After choosing a modulus $m>0$, we can fix a prime $q$ as large as desired, and a signed determinant $k$ of magnitude $q$ or $2q$, before requiring the cubic modulo $mq^j$ for arbitrary $j$. [The converse](Dec28SpinApprox.lean) recovers exactly the two exclusions modulo nine. A [single pairing](Dec28SpinError.lean) vanishing would suffice to recover an integer solution. The argument controls divisibility of this pairing and leaves its vanishing open.

The independent source replay and axiom audit passed for 35,210 proof declarations across 2,742 research modules, including work in progress.

## 2026-12-28, large cube divisors and short congruences

For every nonzero admissible signed $n$, the [polynomial construction](Dec28CubeFamily.md) gives $n=x^3+d^3r$ with $d$ arbitrarily large and coprime to $42n$, $nx<0$, $|x|^{57}\le C_nd^{119}$, and $r$ a sum of two cubes over every $\mathbb Z_p$. The [Lean proof](Dec28CubeFamily.lean) also shows the sufficient global condition. One such $r$ must be represented by two rational cubes with common denominator dividing $d$ for this route to succeed.

The [fixed prime construction](Dec27CRGreedy.md) gives short solutions in translated boxes modulo $p^{19j}$ at radius $p^{9j}$ for $p\equiv2\bmod3$ away from the level and coefficients. With moving moduli, the [four-cube identity](Dec27CRTaxicab.md) gets down to scale $m$ modulo $m^3$, with all three coordinates of absolute value below $11m/12$ and compatible reductions along a nested sequence. Its quotient is exactly one at every stage. These estimates leave the zero quotient open.

The independent source replay and axiom audit passed for 35,543 proof declarations across 2,761 modules. The supplementary pairwise gcd bound for the four-cube family is a paper argument.

## 2026-12-28, two fixed coordinates and a restriction at three

The [two-coordinate construction](Dec27IDGridThird.md) gives every nonzero signed $n$ as $x^3+y^3+L^3R$ with $L$ arbitrarily large and coprime to $42n$, $nx,ny<0$, and $\max(|x|,|y|)^{207}\le C_n L^{238}$. A further lift gives arbitrarily large moduli $M$ with a translated third coordinate at exponent $119/326$. With two translated coordinates, [the related construction](Dec27IDGrid.md) retains the everywhere local binary condition at admissible levels and gives exponent $357/823$.

The [rational obstruction](Dec28PairJet.md) applies to every starting triple at $n\equiv\pm3\bmod9$. Affine changes in the first two coordinates with the indicated three equal coefficients and a common dilation in the third can be integral only when they leave the triple unchanged. The [Lean proof](Dec28PairJet.lean) uses descent on the common denominator and on two numerators. Other changes of variables remain possible.

The independent source replay and axiom audit passed for 35,665 proof declarations across 2,773 modules.

## 2026-12-28, local roots and two obstructions to an integer cube

The [binary construction](Dec28Binary.md) gives every admissible nonzero signed integer as $n=t^3+b^3(U+\ell r^3)^3+(br)^3R_\ell$. The [exact local equivalence](Dec28BinaryProgression.lean) permits an arbitrary positive modulus $M$ and makes $R_\ell$ a unit cube over every $\mathbb Z_p$ with $p\mid 3Mbqr$, throughout arithmetic progressions in both $t$ and $\ell$.

For a prime $|q|\equiv2\bmod3$ away from $r$, [no integer shift](Dec27CRBinaryInert.lean) yields an integer cube. Even when all primes dividing $q$ are $1\bmod3$, the [height and cube gap argument](Dec28BinaryStop.lean) excludes every fitted shift when $r\equiv-1\bmod bq$, $|b|\ge4$ and $q>\max(64|b|,|n|)$. This rules out inferring an integer root from these local tests. It leaves general representations open.

The independent source replay and axiom audit passed for 35,838 proof declarations across 2,793 research modules.

## 2026-12-28, two ways to remove a fourth cube

[Dec28Compress.md](Dec28Compress.md) gives a family of primitive
triples reaching every admissible residue modulo every positive
modulus with arbitrarily large parameters. Lean proves that the same
family misses the represented level 21 and that nonzero parameter
products miss levels with exactly one factor of three dividing
$3p^k$ for prime $p$ away from three. A second family reaches an
explicit level $3p$ beyond that obstruction, with a checked primality
certificate. Neither family supplies arbitrary prescribed levels.

The independent replay and axiom check passed for 35,962 proof
declarations in 2,810 modules, including the 17 modules in this batch.

## 2026-12-28, separating local lifts from secant criteria

[The fixed slope construction](Dec27GEOrbit.md) gives arbitrarily
large pair sums for each admissible level of absolute value above
one. A single row works at all prescribed primes and at every prime
dividing the additional shift. A global solution on these rows has
to distribute that shift over the two missing entries.

[The secant criterion](Dec27IDSecant.md) proves that two rational
points with the indicated denominators and prime difference of
scaled abscissas give an integral point at the same level. It also
realizes prescribed coprime denominators as the level varies.
The fourth-power-free sieve at the end is on paper. Separately,
[an affine construction](Dec27IDGeneralTransfer.md) and
[its repeated slope obstruction](Dec27IDMoment.md) delimit the
fourth-power condition for a different family.

None of these results proves existence of the required global data
for an arbitrary fixed level. Independent Lean replay and the axiom
audit now pass for 36,771 proofs across 2,874 modules, including two
preliminary files for the new sixth-power construction.

## 2026-12-28, primitive congruences with the plane fixed

[Dec28Six.md](Dec28Six.md) constructs integral planes depending on
the signed target $n$ and an arbitrary integer $j$. The new coefficient
and denominator introduce only primes at which $n$ is a unit cube.
With $j$ fixed before the modulus, primitive congruence coverage is
equivalent to admissibility, $4\nmid n$, $9\nmid n$ and two being
a cube modulo each prime divisor of $n$ above three. Lean also proves
necessity. These conditions are specific to the construction.
Exact equality on such a plane remains a binary cubic equation.

The independent replay and axiom audit passed for 36,846 proof
declarations in 2,889 modules.

## 2026-12-28, two factors of the cubic difference

[Dec28Cyclo.md](Dec28Cyclo.md) proves a size obstruction for one family
of attempts to pass from a rational seed to an integer representation.
With notation as in that note, compatible signs on the two factors imply
$p^2\ll r^3$ for large $r$. In particular if $r^2\le b|p|$ and the two
factors are prime powers times bounded integers, then $r$ is bounded.
The application to integer triples includes the proof of the auxiliary
congruence after scaling. This excludes a strategy for selecting roots
and leaves arbitrary triples and both cancellation problems open.
The separate source replay passed 36,966 proof declarations in 2,910
research modules, including the 21 new ones.

## 2026-12-28, three norm divisors and a fixed monic plane

[Three quadratic divisibilities](Dec28Tri.md) gives a Lean equivalence
for the full conjecture. After extracting a cube factor and ordering
a primitive triple, the three tests together with one power of two
force equality. The power depends only on the ratio of the two
largest absolute coordinates and can be 512 if that ratio is at
most two. Producing all three divisibilities at once remains open.

[Primitive congruences on a monic plane](Dec27CRMixed.md) removes the
extra local restrictions of the earlier diagonal family. For every
admissible nonzero level it gives a progression of irreducible monic
binary cubics, each fixed before the modulus. Each has arbitrarily
large coprime inputs giving the requested residue for every modulus.
The [next diagonal plane](Dec27CRHesse.md) is a paper calculation
of the saturated lattice and its prime conditions.

[Mixed chords](Dec27CRChord.md) gives primitive triples on levels
in every admissible progression together with two rational points
on a line with large coprime denominators. The
[Eisenstein switch](Dec27GEHesseSwitch.md) is a separate sufficient
criterion for the exact level. The [Kummer transfer](Dec27GEKummerTransfer.lean)
restricts one attempt to change a nonsquare discriminant by multiplying
by a square in a cubic algebra. None supplies a solution for every
admissible level.

Independent replay and axiom audit passed for 37,227 proof declarations
in 2,942 research modules.

## 2026-12-28, both coordinates and one remaining quadratic divisor

[Simultaneous pairs](Dec28Orient.md) prescribes both coordinates
modulo powers of any eligible divisor and keeps the valuations at
that divisor fixed before precision is chosen. For the same norm
one can split the divisor between the sum and both coordinates.
Applied to the three quadratic tests, this yields candidates at every
admissible nonzero level. After choosing the test with smaller common
factor, one more divisibility suffices, even allowing a bounded
multiplier. Its full modulus depends on the output and the existence
of a candidate passing it remains open.

[Weighted chords](Dec27GEHessePell.md) give unbounded represented
levels congruent to three modulo nine, including a recurrence checked
in Lean. [Necessary conditions](Dec27GEHesseInverse.md) restrict
the rational inputs of the earlier switch. The
[grid calculation](Dec27IDGridCut.md) bounds the coefficients in
one special family of two-column directions at fixed twist.

Independent replay and axiom audit passed for 37,391 proof declarations
in 2,967 research modules.

## 2026-12-28, a moving norm divisor of degree six

[Balance](Dec28Balance.md) constructs arithmetic progressions in a
parameter giving exact $Y^3-n=dQ(X,Z)$ at a choice of sign of every
nonzero level. Now $Y,d,X,Z$ can grow together with explicit leading
coefficients. A local lifting rule allows replacing the norm factor by
a multiple under stated coprimality and root conditions. The outstanding
condition is $X+Z=d$. The [split pencil](Dec27CRPencil.md) and
[flexible denominator law](Dec27IDTotalAnyLaw.lean) supply separate
tools. The independent rebuild and axiom audit covered 37,605
declarations in 3,001 modules with this batch.

## 2026-12-28, arbitrarily small relative sum error

[Relative approximation](Dec28Relative.md) gives, at every nonzero $n$
and for every $L>0$, arbitrarily large $d$ with
$Y^3-n=d(X^2-XZ+Z^2)$, $Y>Ld$, $L|X+Z-d|<d$.
The proof combines a [split quadratic progression](Dec27CRTarget.md)
with two dilations chosen in fixed prime residues and a resultant.
The conclusion includes the inadmissible levels, so it cannot give
equality on its own. Independent replay and axiom audit passed for
37,779 proof declarations in 3,025 research modules.

## 2026-12-28, cancellation and a height obstruction

[Removing a power of the denominator](Dec28Single.md) gives integral
rows at $A\mid r$. For the normalized seeds the
[height bound](Dec27CREstimate.md) shows exact closure would force
$0<|r|<A$ if $D^3|T|^2\le 2C^3$. This rules out the entire new
progression in that range. Separately, the
[split trace recurrence](Dec27IDTrace.md) realizes an auxiliary
factorization for positive multiples of three. Its final scalar
equation is open. Independent replay and axiom audit passed for
39,012 proof declarations in 3,171 research modules.

## 2026-12-28, simultaneous relative and congruence approximation

[Explicit equivalence](Dec28Marked.md) at every integer $n$.
Admissibility modulo nine holds exactly when a fixed sign $s$ permits
$Y^3-sn=d(X^2-XZ+Z^2)$ with arbitrarily large $d$, $Y>Ld$,
$0<L|X+Z-d|<d$ and $M\mid X+Z-d$ simultaneously, for every prescribed
$L,M>0$. In particular $L,M$ can both diverge with a strictly nonzero
integer error. Independent replay and axiom audit passed for 39,101
proof declarations in 3,192 research modules.

## 2026-12-28, the remaining multiplier sizes

[Large multipliers](Dec28SkewReturn.md) gives a paper argument for
finiteness of exact rows at fixed $|n|>1$ on the normalized
single-denominator progression, allowing arbitrary integral multipliers.
Lean proves that three cannot divide their coordinate sum, the
quantitative approach to the zero-sum line, and a lower bound on
the inner parameter. The paper uses two further cancellations and a
rational approximation to finish. This concerns just one construction
of triples. Independent replay and axiom audit passed for 39,128 proof
declarations in 3,198 research modules.

## 2026-12-28, degree growth for rational polynomial sections

[The calculation](Dec28Cremona.md) gives a restriction on one possible descent for a rational polynomial identity $f^3+g^3+h^3=T$. After ordering so that $f,g$ have maximum degree $d$, the sum $f+g$ has degree $b\ge2$ and $d=3(d-\deg h)+b$. A birational plane map of degree $m>1$ preserving the Fermat cubic takes the image curve to a curve of degree at least $d+(m-1)(b-1)$. Lean proves the polynomial relation and the weighted inequality with the intersection hypotheses explicit. The interpretation by normalization and blowups is on paper. Existence of a polynomial section and the universal integer theorem remain open here.

The independent replay and axiom audit covered 39,140 proof declarations in 3,200 modules.

## 2026-12-28, a Lean finiteness theorem with either sign

[The proof](Dec28SAProof.md) of the [large multiplier estimate](Dec28SkewReturn.md) now covers the full integral tuple with either choice of the normalized vector and no auxiliary sieve hypotheses. For every fixed integer $|n|>1$, there are only finitely many tuples subject to the explicit size, splitting and coprimality conditions on $k$, the indicated normalized chart, $A\mid r$, the row equations, and $d=\ell(MV)$. The proof allows unrestricted Eisenstein multipliers. It gives an existential bound, leaving the branch with $A\nmid r$ and the general integer question open.

The independent replay and axiom audit covered 39,855 proof declarations in 3,221 modules.

## 2026-12-28, moving families with two conjugate poles

For $N$ indeterminate, a rational parametrization over $\mathbb Q(N)$ of a curve on $x^3+y^3+z^3=N$ with just two conjugate poles must have pole order at least 15 at each. [The argument](Dec28PoleSlope.md) studies the changes of the leading power as the parameter is scaled near $N=0$. Lean verifies the determinant identity, the integer multiplicity bounds and the impossibility of a slope chain under the derived conditions. The Laurent series and geometric steps are on paper. The conclusion concerns families with a varying level. It gives no such lower bound on isolated levels.

An independent replay and axiom audit covered 39,905 proof declarations in 3,225 modules.

## 2026-12-28, a second divisibility and a neighboring slope

[The additional argument](Dec28PoleFifteen.md) rules out common pole order 15 as well. In a family over the variable level with two conjugate poles the degree is therefore at least 36. The Lean proofs include a differentiated divisibility identity, the order comparisons and a monomial version of the endpoint theorem. The use of these in series and the geometry of the family are on paper. Neither the estimate nor its proof applies to arbitrary individual integer triples.

An independent replay and axiom audit covered 39,941 proof declarations in 3,230 modules.

## 2026-12-28, arbitrary inner arguments and coherent dyadic approximations

[The variable denominator theorem](Dec28SABranch.md) gives necessary and sufficient conditions for integral rows at arbitrary inner argument, and unbounded reduced denominators at every nonzero level. The [exact return test](Dec28SACriterion.lean) still requires an additional equality.

[Dyadic recovery](Dec28XSRecovery.md) holds for a coherent sequence with bounded digits whose surplus precision tends to infinity. [A finite window](Dec28XSWindow.md) proves exactness on centered odd triples at surplus $J+1$, and shows by construction that surplus $J-O(\sqrt J)$ can fail even on the entire tail. [A logarithmic derivative](Dec28GRAffine.md) also rules out one way to clear a denominator divisible by three via a shared quadratic cover. These results leave the original existence problem open.

An independent replay and axiom audit covered 40,462 proof declarations in 3,263 modules.

## 2026-12-28, independent local orders on integral rows

[The local order theorem](Dec28SALocal.md) chooses arbitrarily large split primes $p$ for every nonzero level. Given any positive $e,m$, there are arbitrarily large $Y$ with $Y^3-n=dQ(X,Z)$, $v_p(Q)=e$ and $v_p(d-X-Z)=m$. One fixed progression also realizes every residue of the error at every precision. This works even at forbidden levels. The missing step for admissible levels is still exact equality over the integers.

An independent replay and axiom audit covered 40,580 proof declarations in 3,279 modules.

## 2026-12-28, marked rows in every real direction

[An integral quotient](Dec28Fraction.md) allows the direction $(X/Y,Z/Y)$ to tend to any real pair with $\xi^3+\zeta^3=1$, for every nonzero admissible level at a suitable sign. One can prescribe any fixed modulus of the error $E=X+Z-d$, its sign and a rate $|E|\asymp Y^{1-\lambda}$ for $0<\lambda<1/72$ in every sufficiently large dyadic interval. Lean verifies the integral progression, including division in both coordinates, and the short interval sieve. The estimates and count are on paper. The gap to integer equality remains.

An independent replay and axiom audit covered 40,634 proof declarations in 3,294 modules.

## 2026-12-28, a second rounding step and exact criteria

[Correcting one complex cube by another](Dec28Double.md) extends the preceding exponent range to $0<\lambda<5/216$. The integral part, including the correction bounds and the exceptional primes, is verified in Lean. The rate is proved on paper. These positive approximations still have a growing absolute error.

Two other tests characterize exact representability. [One coupled divisibility between Pell equations](Dec28GRCriterion.md) can be decisive even for [a direction with solutions at all lower precisions](Dec28GRMiss.md). [Coherent dyadic triples](Dec28XSShell.md) permit bounded clusters of failures at each precision. Neither test supplies the required witnesses for general admissible integers.

[The two-coordinate quartic contact](Dec28EBContact.md) misses all levels divisible by three and not nine, even allowing rational inputs. [A characteristic-three obstruction](Dec28GRWronskian.md) also constrains certain polynomial sections. These are limitations of specific approaches.

An independent replay and axiom audit covered 41,240 proof declarations in 3,345 modules.

## 2026-12-29, an exact lower bound for fractional multipliers

[The nine-point interpolation argument](Dec28Sample.md) proves that every exact return on a fixed nonzero seed has $Y\ll b^4+4D^6m^3 b$, where $b$ and $m$ are the denominator and numerator norms. The proof and the determinant calculation are now in Lean. At bounded $m/b$, one needs $b\gg Y^{1/4}$. In particular using the preceding rounding schemes at $b,m\asymp Y^{1/12}$ cannot remove the error at large heights. Other parameters and other families remain open.

An independent replay and axiom audit covered 41,369 proof declarations in 3,369 modules.

## 2026-12-29, exact returns, common directions and finite rows

[The numerator divisor](Dec29SampleDivisor.md) gives the stronger
paper estimate $\gcd(b^2,m)^5Y^3\ll m^8b^3$ for noncube levels at a
fixed seed. It uses the previous Lean interpolation result.
[Polynomial correction](Dec28EBQuadratic.md) excludes a proposed
identity with an affine cubic correction for all levels divisible
by three just once. The Lean result allows arbitrary degree.
[Common directions](Dec28GRRay.md) bounds the number of levels
allowing certain transfers from $27n$ to $n$ on paper.
[Total zero](Dec28GRZero.md) gives an exact family within this class.
[The radius test](Dec28GRArtin.md) further restricts polynomial
sections. [Finite tests](Dec28XSBinary.md) include a Lean criterion
using a single unrestricted update. [A logarithmic allowance](Dec28XSFinite.md)
is a separate paper argument. Existence of suitable rows for all
admissible levels is still open.

The independent Lean replay and axiom audit now cover 42,032 proof
declarations in 3,410 research modules. No general cancellation or
counterexample has been established.

## 2026-12-29, a fixed list of congruence depths

[Finite recovery](Dec29Finite.md) gives a Lean equivalence for each signed
level. Choose any integer $a\ge2$. The number of depths depends only on
$a$. Use a common base $B\ge\max(10,|n|)$, with no upper bound, and
coherent triples up to depth $L$. Each checked depth $j$ needs a cube
sum correct modulo $B^{j+\lfloor j/a\rfloor}$. There are two extra
size conditions. At a noncube target one of three explicitly specified
triples in the row solves the integer equation. The proof uses the
changes between successive triples to find a line or a plane. On
the line one can recover a multiple root. On the plane three linear
congruences recover the coordinate squares. Producing such rows for
all admissible targets remains open.

The independent replay and axiom audit now cover 42,201 proof
declarations across 3,422 modules.

## 2026-12-29, an optimal local scalar and restrictions on cancellation

For a nonzero integral scalar the simultaneous norm equations imply
the three-cube identity. [A uniform scalar](Dec28EBGrid.md) proves
in Lean that 27 gives solutions at every modulus exactly for admissible
targets, and likewise over all the $p$-adic integers. Testing levels
3 and 108 alone forces 27 to divide every universal scalar. The integral
existence question remains open.

[Moving rational directions](Dec28GRMoving.md) bounds on paper how
often triples at $n$ and $27n$ can share the same direction up to
scaling other than three. [Level three](Dec28GRThree.md) and the
[divisor test](Dec28GRDivisor.md) give exact Lean results.
[The Pell gap](Dec28GRSparse.md) shows why the auxiliary solutions in
one exact criterion can be very large.

Independent replay and the transitive axiom audit passed for 42,525
proof declarations across 3,454 modules.

## 2026-12-29, integral operations and the precision of ternary rows

[Secants and tangents](Dec28EBSecant.md) preserve integral lifts with
an explicit scalar. [Dividing powers of three](Dec28EBRamified.md)
bounds that scalar under iteration when $3\parallel n$. Compare the
[linear tangent law](Dec27CRNormLinear.md) for the three pure cubic
norms. This does not control the fourth coordinate of the point.

[Balanced ternary](Dec28XSTernary.md) gives eventual exactness on
one row with arbitrarily high eventual surplus. [Block construction](Dec28XSBlocks.md)
gives a separate row for every fixed surplus at every admissible level.
The distinction between these quantifiers remains. [Sparse failures](Dec28XSClusters.md)
treats another variant on paper.

[Outer radius](Dec28GROuter.md), [root multiplicities](Dec28GRMultiplicity.md)
and the [degree bound](Dec28GRSixty.md) concern a different approach.
They rule out a polynomial identity of degree below 66 giving values
integral at three at even one level of valuation one. The valuation
arguments are on paper, with several algebraic steps checked in Lean.

Independent replay and the transitive axiom audit passed for 43,387
proof declarations across 3,525 modules.

## 2026-12-29, simultaneous lifts at prime denominators

For cube-free $n$ divisible by three exactly once, the
[paired norm construction](Dec29Ryley.md) gives two systems of
cubic norms with the same first factor at an arbitrarily large
prime denominator. It builds on the [primitive pure lifts](Dec27CRNormPrimitive.md)
and [prime argument](Dec27CRNormPrime.md). The existence proof is on
paper and uses a theorem of Heath-Brown and Moroz. Lean verifies
the starting family, the quadratic relation between the two rows,
the seed residues and the split calculation at two. The denominator
one problem remains open.

Independent replay and the transitive axiom audit passed for 43,436
proof declarations across 3,529 modules.

## 2026-12-29, three coefficients of cyclic sums

The [cyclic equations](Dec29Cycle.md) ask for three elements $X,Y,Z$
of the pure cubic order. In $X^\#Y+Y^\#Z+Z^\#X$ require constant
coefficient zero and linear coefficient nine. In the reversed cycle
require quadratic coefficient zero. There are additional fixed
congruences modulo three. Lean verifies that solvability at every
positive modulus is equivalent to admissibility for all signed levels.
An exact solution gives the desired integer triple. At valuation one
this test is equivalent to the integral norm system at scalar 27.
The implication from finite to exact solubility remains open.

Independent replay and the transitive axiom audit passed for 43,535
proof declarations across 3,539 modules.

## 2026-12-29, a determinant constraint at valuation one

[The coefficient matrix](Dec29CycleMatrix.md) of any exact solution
of the cyclic test for $3\parallel n$ and $d=1$ has three primitive
rows and determinant $-3\bmod9$. Already the first two equations
modulo 27 with the stated lattice conditions force the determinant
congruence. More generally the determinant is $-3d\bmod9$ if $3\nmid d$,
and exact rows are primitive if $d$ is coprime to the reconstructed
second coordinate. These are Lean proofs. Construction of such a
matrix satisfying the exact equations is open.

Independent replay and the transitive axiom audit passed for 43,592
proof declarations across 3,543 modules.

## 2026-12-29, a linear equation for the diagonal

[Fourier coordinates](Dec29Orbit.md) give a sufficient test for
every signed level. Choose a nonzero integer $m$, an Eisenstein
integer $c$ and a factorization of a prescribed Eisenstein integer.
One linear equation determines the remaining integer parameter
unless its coefficient vanishes. There is a cubic level condition
and a divisibility in the Eisenstein order. Lean proves the output
identity, the automatic third divisibility, and an explicit family
with a free parameter. The paper derives the parameters from the
cyclic lift at valuation one. Existence for every admissible level
is still open.

Independent replay and the transitive axiom audit passed for 43,653
proof declarations across 3,551 modules.

## 2026-12-29, a fixed first factor has sparse output

[The two projections](Dec29OrbitLines.md) restrict the third factor
to finitely many lines for each fixed first Eisenstein factor.
A divisor identity isolates the free parameter case on an equality
of binary cubics. Lean verifies the reduction, the projection bound
and the equations on each line. The paper argument then covers
the levels at a fixed first factor by finitely many cubic or sextic
polynomial sequences and finitely many exceptions. Any proof using
this construction alone must let the first factor vary without bound.

Independent replay and the transitive axiom audit passed for 43,716
proof declarations across 3,559 modules.

## 2026-12-29, a signed cube plus norm with a complete divisor test

[One cube plus an Eisenstein norm](Dec29CubeNorm.md) is possible
at every integer with arbitrarily negative cube coordinate. The
polynomial identity also gives a test equivalent to the three-cube
predicate when one allows a variable multiplier and imposes a divisor
condition with one equation for its coordinate sum. For noncube levels
the remaining searches at any fixed pair of distinct integer parameters
are finite. The first divisor involution swaps two coordinates on
the canonical lift. These are Lean proofs. Finding a successful pair
for every admissible noncube is open.

Independent replay and the transitive axiom audit passed for 43,790
proof declarations across 3,567 modules.

## 2026-12-29, a degree bound of 72 for polynomial families

The [written argument](Dec29WildNine.md) raises the earlier bound of 24 to 72 whenever a nonconstant polynomial triple with constant or linear cube sum passes through an integral point at a level of 3-adic valuation one. The first critical weight has reduced denominator divisible by 27. The proof projects to degrees divisible by three and controls the discarded terms of the total using a difference of cubic norms with the same scalar.

Lean checks the [denominator from the residue equation](Dec29WildNineFace.lean), [norm and projection calculations](Dec29WildNineShift.lean) and related algebra. The valuation and lifting arguments remain on paper. The independent replay and axiom audit passed for 43,820 proofs in 3,572 modules. The result gives no exclusion for an isolated integer triple and the conjecture remains open.

## 2026-12-29, an infinite descent for the outer congruence

The [new descent](Dec29WildStop.md) excludes the minimum valuation \(-1/2\) at every weight \(\rho\ge1/2\) with \(6\rho\) integral, for either target as in the degree bound. There is no upper restriction on degree. This extends the earlier multiplicity calculation. The [Lean theorem](Dec29WildStopOuter.lean) starts from the two residue equations and rules out any nonconstant leading half-difference by strong induction. The passage from valuations to those equations is on paper.

The independent replay and axiom audit checked 43,839 proofs in 3,576 modules. This excludes one possible valuation for a polynomial family. The general three-cubes conjecture remains open.

## 2026-12-29, divisibility of three power series

Set \(\pi=\sqrt3\). For three series over \(\mathbb Z[\pi]\) whose constant terms are all \(\pi^2u\bmod\pi^3\) with \(\pi\nmid u\), divisibility of their cube sum by \(\pi^8\) forces every coefficient of every series to be divisible by \(\pi\). The entire statement is [checked in Lean](Dec29WildOneCubes.lean), including a [concrete power series model](Dec29WildOneModel.lean). The [application](Dec29WildOne.md) excludes minimum valuation \(-1\) for the polynomial families at positive half-integer weights. Larger negative valuations remain possible.

Independent replay and axiom audit passed for 43,912 proofs in 3,585 research modules. No obstruction for isolated integer triples is implied.

## 2026-12-29, a polynomial counterexample at the next order

The [explicit polynomials](Dec29WildThree.md) refute the unrestricted extension of the preceding power series theorem from order two to three. Their center values are \((\pi^3,\pi^3,-2\pi^3)\) for \(\pi=\sqrt3\), and \(\pi^{11}\) divides the sum of their cubes. The first polynomial is nonzero modulo \(\pi\). Lean verifies the [counterexample](Dec29WildThreeExample.lean) and the [variation of the quotient](Dec29WildThreeVariation.lean). This only refutes an auxiliary divisibility rule and leaves the conjecture open.

The independent replay and axiom audit passed for 43,951 proofs in 3,590 modules.

## 2026-12-29, local restrictions on regular maps

For nonzero rational levels \(a,b\), a dominant regular map \(U_a\to U_b\) over \(\mathbb Q\) of reduced coordinate degree \(d\) requires \(b/a^d\in 3^{\mathbb Z}\mathbb Q^{\times3}\). Such a map preserves integrality at three when both valuations belong to \(\{0,1\}\). See the [geometric proof](Dec29AGITransfer.md). The [change of coordinates and local arithmetic](Dec29AGITransfer.lean) and [cube class from the local conditions](Dec29AGICube.lean) are verified in Lean. The existence of maps giving integer triples for all admissible levels is open.

Independent replay and axiom audit passed for 43,986 proofs across 3,592 research modules.

## 2026-12-29, a sharp exponent for a restricted approximation

The [integer exchange](Dec29ICN.md) gives arbitrarily large rows \(n=z^3+d(X^2-XY+Y^2)\) with \(X+Y-d=3(X+z)\) at each fixed noncube integer \(n\). The error \(|X+Y-d|\) grows on the order of \(|z|^{\sqrt5-2}\) on the constructed sequence. The [checked inequalities](Dec29ICNSlice.lean) show this exponent is optimal under that linear restriction. The [restriction on repairs](Dec29ICNGap.lean) rules out preserving both \(z\) and a bounded ratio \(|x+y+z|/|Y-X-z|\) on sufficiently large selected rows. No general representation follows.

Independent replay and axiom audit passed for 44,146 proofs in 3,600 modules.

## 2026-12-29, two conjugate poles at fixed level

The [two-pole calculation](Dec29AGIEndpoint.md) extends the earlier [nonsplit argument](noncompact_midpoint_inert_flex.md) to split primes. If \(p\ne3\) and \(3\nmid v_p(n)\), distinct endpoint reductions require a split prime and common pole order at least 15. The [numerical and group implications](Dec29AGIEndpoint.lean) are verified in Lean. The valuation and intersection arguments, including the genus bound for the curve ordering the poles in a dominant family with a rational base point, are on paper. This does not exclude isolated triples.

Independent replay and axiom audit passed for 44,162 proofs in 3,601 modules.

## 2026-12-29, the cube class from a pencil of conics

For a dominant regular map \(U_a\to U_b\) over the rationals of reduced degree \(D\), suppose \(b\) is outside the classes of \(1,3,9\) modulo rational cubes. Then \(3\nmid D\) and \(b/a^D\) is a rational cube. The [conic proof](Dec29MapThreePencil.md) uses a single prime from the earlier reduction result. Lean proves the [pencil restriction](Dec29MapThreePencil.lean) and [arithmetic conclusion](Dec29MapThreeGlobal.lean). Producing the pencil data and the local valuation hypothesis from the regular map remains a paper step. This restricts possible source levels without furnishing a map or an integer triple.

Independent replay and axiom audit passed for 44,207 proofs across 3,608 research modules.

## 2026-12-29, the local test at three

For a dominant regular map \(U_a\to U_b\) with degree \(D\) and elliptic boundary multiplier \(m\), if \(v_3(b)\equiv2\bmod3\) or \(3\nmid Dm\), then \(v_3(a)\equiv v_3(b)\bmod3\) and \(3\nmid Dm\). In particular there is no dominant regular family \(U_{T^2}\to U_T\) over \(\mathbb Q(T)\). The [argument](Dec29MapThreeTame.md) derives a polynomial identity and a Jacobian equation in characteristic three. The [Lean implication](Dec29MapThreeCondition.lean) starts with those two identities, nonvanishing and two small-coefficient tests. The geometric and valuation steps remain on paper. A fixed target at valuation one still permits the opposite cube class when \(3\mid m\).

Independent replay and axiom audit passed for 44,293 proofs in 3,619 modules.

## 2026-12-29, a test using the coefficients of a cubic

For integers \(a,b,c\) set \(n=a+b+c,\ e=ab+bc+ca\). They are all cubes exactly when \(abc=h^3\) for some integer \(h\) and both \(\gcd(n^2,e,h^2)\) and \(\gcd(e^2,nh^3,h^4)\) are sixth powers. Lean proves the [content equalities](Dec29FXContent.lean) and [test](Dec29FXSieve.lean), including zeros. The [matrix interpretation and Fourier calculation](Dec29FXTrace.md) are on paper. The remaining challenge is positivity for each admissible trace in the range forcing triangular matrices.

Independent replay and axiom audit passed for 44,324 proofs across 3,621 modules.

## 2026-12-29, prescribing both Hesse inputs modulo powers of three

[The marked construction](Dec29ICNThird.md) gives coprime integers \(T,S\) in any prescribed unit classes modulo a power of three with \(3\mid T+S\), \(T+S=3U\), \(n=U^3-DTS\), for every nonzero signed level \(n\). In particular \(z=U-3D\) can be specified to arbitrary precision at three, or one can impose the coefficient match for the six nonzero admissible residues modulo nine. The transformations starting from PrimeInput are checked in Lean. The supply of the primes uses a sieve theorem on paper. The resulting congruence does not establish an integer equality. Independent replay now covers 44,510 proofs in 3,631 modules.

## 2026-12-29, a degree bound for a change of cube class

Given a dominant regular map \(U_a\to U_b\) over the rationals and \(R=\prod_{p\ne3,3\nmid v_p(b)}p>1\), write \(D\) for its reduced degree and \(m\) for the boundary multiplier. If \(a\) belongs to the cube class of \(b^2\), then \(R\mid Dm\) and \(R^2\le D^3\). If \(R\nmid Dm\), the map instead comes up to scaling from a homogeneous triple \(G\) over the integers with \(F(G)=F^D\), \(D\equiv1\bmod3\), and \(G\) modulo three equal to a permutation of the coordinates times \(F^{(D-1)/3}\), where \(F\) is the sum of three cubes. See the [comparison by first variation](Dec29RegDegree.md). The geometric argument is on paper. Lean checks the tangent space and coefficient computations, degree inequality and permutation test. This leaves the general point problem open.

The independent replay and axiom audit passed for 44,557 proofs in 3,635 modules.

## 2026-12-29, the first change of scale in the matrix test

At trace \(n\ne0\), the [matrix count](Dec29FXTransition.md) at the scale where the first two subdiagonal entries can be units consists of eight explicitly evaluated terms and the weighted count of representations by three cubes, up to an error of order \(H^{-1+\epsilon}\) after normalization. The sieve and estimates are on paper. Lean checks the block factorization and coordinates. Proving a positive surplus over the eight terms for all admissible levels is open.

Independent replay and the transitive axiom audit passed for 44,591 proofs in 3,638 modules.

## 2026-12-29, simultaneous control of a norm and a congruence

For every admissible noncube integer \(n\) and positive integer \(m\), the [degree six construction](Dec29AGIPencil.md) gives \(n=z^3+hQ(X)\) over the integers with \(m\mid h-F(X)\) and \(X/(1-\omega)\) a relative norm from the cubic extension of the Eisenstein field obtained by adjoining a cube root of \(n\). For any fixed \(\xi\) with \(Q(\xi)F(\xi)=1\) the parameters can be chosen so that \(|z|\asymp m^{294}\), \(X/z=-\xi+O(1/m)\) and \(|h-F(X)|\ll |z|/m\). Lean checks the polynomial identities and the exceptional prime calculation. The sieve, local choices and quantitative bounds are on paper. The bound on the absolute error remains too large to force equality.

Independent replay and the transitive axiom audit passed for 44,612 proofs across 3,640 modules.

## 2026-12-29, the common divisor on a Hesse sequence

For integral points on \(t^3+s^3-n=tsu\) with \(\log|t|=\rho\log|s|+O(1)\), \(\rho=(3+\sqrt5)/2\), the [divisor estimate](Dec29ICNGCD.md) bounds the logarithm of the gcd of two fixed polynomial values by \(O(\sqrt{\log|s|})\) when their common zero set is finite. At a noncube level a fixed rational function yielding integers on an unbounded such sequence must be regular. Three such outputs of fixed nonzero cube sum either are constant or run on a single polynomial family. The matrix bounds and subpower criterion are checked in Lean. The ring, density and image arguments are on paper.

Independent replay and the transitive axiom audit passed for 44,720 proofs in 3,649 research modules.

## 2026-12-29, two ways to prescribe local data

The [refined pencil](Dec29AGISwitch.md) works for every height exponent greater than 150. It gives bounded gcds, local pairs for \(D=n-z^3\) and a choice of the common root number of the curves for \(D,D^2\). An external rank theorem gives rational points in the negative sign case. Obtaining integral points remains open. The [cubic order construction](Dec29FXMonic.md) produces arbitrarily many fields with prescribed discriminant and local power bases for suitable pair sums. The exact local discriminant condition has an exception at three when the reduced level has valuation two. A global power basis in the exact case would give an integer triple. The sieve, local constructions and arithmetic geometry are on paper. Lean checks the new algebra including the reconstruction from a monic polynomial.

Independent replay and the transitive axiom audit passed for 44,751 proofs in 3,652 research modules.

## 2026-12-29, necessity of the exact rational cube class

For any nonzero rational \(b\) outside the cube classes of \(1,3,9\), there is a dominant regular map \(U_a\to U_b\) over the rationals exactly when \(b/a\) is a rational cube. The [generic plane argument](Dec29BallNorm.md) also shows that the degree is one modulo three and the elliptic multiplier is prime to three. At unit levels congruent to one modulo three the map reduces to a coordinate permutation on the full special fiber. Lean checks the norm and dimension calculations including multiplicities, coefficient bounds, the product contradiction and permutation tests. Passage from the map to those hypotheses is on paper. Isolated integer solutions and formulas with poles remain possible.

Independent replay and the transitive axiom audit passed for 44,817 proofs in 3,667 research modules.

## 2026-12-29, algebraic functions on the Hesse sequence

At a fixed noncube level the [regular approximation and Runge argument](Dec29ICNRunge.md) shows that at all sufficiently large integral points in the specified range, an irreducible polynomial which splits into smaller factors over the completion at the irrational weight cannot specialize to a polynomial with a rational root. Integral values along infinitely many lifts also require integrality over the coordinate ring. The residue lifts and division steps have Lean checks. The series estimates and specialization arguments are on paper. The restriction concerns a fixed algebraic recipe.

Independent replay and the transitive axiom audit passed for 44,909 proofs in 3,674 research modules.

## 2026-12-29, index forms and the denominator of a pair

The [Selmer construction](Dec29FXSelmer.md) gives arbitrarily large subgroups of classes locally trivial at a prescribed finite set, on a positive proportion of the chosen prime levels. The covariants of each form recover a rational pair from a point of the covering. For a primitive point the positive denominator of its first pair coordinate is exactly the square of the covering coordinate divided by its gcd with the radical of \(3u\). Integrality thus requires the covering coordinate to be a unit. Existence of a global unit representation remains open. Lean checks the covariant and denominator algebra. The local field and Selmer arguments are on paper.

Independent replay and the transitive axiom audit passed for 44,929 proofs in 3,676 research modules.

## 2026-12-29, one strict inequality for six determinants

The [six determinant tests](Dec29GridDet.md) use a quadratic extension of discriminant minus eight to encode the three integral grid equations. The exact product test works for all noncube levels. There is also a sharp strict inequality with congruence conditions at an arbitrary power of two at least four. Lean checks both implications for the original signed statement, the matrix calculation and the rigidity arguments. Forcing a row below the bound at all admissible noncube levels remains open.

Independent replay and the transitive axiom audit passed for 45,055 proofs in 3,693 research modules.

## 2026-12-29, removing all primes of a degree six factor

The [elliptic construction](Dec29AGISeven.md) removes all the old primes of a factor accounting for asymptotically six sevenths of the logarithm of the denominator of the prescribed coordinate. A single rational multiple of one explicit point sets the simultaneous local orders. New denominator primes are uncontrolled. Lean verifies the transformation, parameter identities and tangent calculation. The local lifting, rank and density arguments are on paper and the latter conclusions use the cited external arithmetic results.

Independent replay and the transitive axiom audit passed for 45,107 proofs in 3,695 research modules.

## 2026-12-29, the matrix orbit above a rational point

The [matrix analysis](Dec29FXGridOrbit.md) classifies the rational grid lifts of the same ordered projective point at fixed twist by multiplication on both sides by cubic field elements. The cofactor operation exchanges two coordinates and scales the whole projective tuple by the determinant. These operations preserve its primitive denominator. Lean verifies the polynomial formulas including the determinant and permanent. The algebra interpretation and orbit argument are on paper.

Independent replay and the transitive axiom audit passed for 45,129 proofs in 3,697 research modules.

## 2026-12-29, two universal companions of the determinant

The [companion cubic forms](Dec29TensorField.md) attached to a determinant for three cubes both represent every integer. For a target outside the cube classes of \(1,3,9\), no nonzero rational level of either companion admits a dominant regular map to the target. Lean verifies the determinant formulas, the diagonalization, the independence of the required cube classes and the contradiction between the pencil degree and leading valuation. Supplying these last two hypotheses from a regular map is a paper argument. Transfers at individual points remain possible.

Independent replay and the transitive axiom audit passed for 45,194 proofs in 3,705 research modules.

## 2026-12-29, a single orbit over three and a conic at fixed level

For the [integral matrix orbit](Dec29ICNTensor.md) starting at \((1,1,1)\), Lean proves \(3^{k+2}\mid n_j-n_i\) exactly when \(3^k\mid j-i\), where \(n_j\) is the sum of the three cubes after \(j\) steps. This gives exactly one match for each residue of the form \(3+9m\) at indices below \(3^k\). The index can depend on precision, so this does not give a representation for every such integer. In the [grid construction](Dec29FXGridConic.md) a conic at 847 passes local integrality tests at every prime but has no integral output at any rational parameter. The level itself has an integral triple. Lean verifies the scalar and polynomial steps. The interpretation of the orbit and the geometry of the conic are on paper.

Independent replay and the transitive axiom audit passed for 45,341 proof declarations in 3,716 research modules.

## 2026-12-29, short solutions in all translated boxes at powers of three

The [Lean criterion](Dec29Stationary.md) proves the two exclusions modulo nine are exactly the obstructions to solving the congruence in every translated box of radius \(310001\cdot3^{4j}\) modulo \(3^{7j+1}\) for every \(j>0\). For the residue classes \(0,\pm1,\pm2\bmod9\), radius \(310001\cdot3^k\) suffices modulo \(3^{2k}\). Neither bound forces equality. In the construction for \(n\equiv\pm3\bmod9\) the residual is nonzero by a checked last digit.

The [conic family](Dec29FXGridHit.md) gives primitive integral points at a sequence of levels in the cube class of 5. No rational parameter on the rescaled conic gives an integral point at 135. The separate [degree six obstruction](Dec29AGISix.md) uses a genus estimate and Faltings' theorem for once-punctured elliptic sources. The geometry is on paper, with algebra checked in Lean and an independent exact elimination in SymPy.

Independent replay and the transitive axiom audit passed for 45,450 proof declarations across 3,728 research modules.

## 2026-12-29, mixed differences on balanced ternary rows

The [mixed difference construction](Dec29MixedDiff.md) gives a coherent balanced ternary row with any fixed surplus \(r+1\), starting by depth \(4r/3+O(\log^4(2+r))\), uniformly at every admissible signed level. This reduces the square-root error in the previous bound. Lean proves the valuation for arbitrary positive increments and the implication from a finite coefficient bound to an infinite row. The asymptotic estimate uses the external Belov–Konyagin theorem on decreasing cosine coefficients and is on paper. The starting depth and the row can depend on the surplus. Obtaining one row for all surpluses remains open.

The [pure cubic coordinates](Dec29ICNPure.md) give reciprocal unit actions on the determinant pairing and an integral recurrence preserving the coordinate sum. Lean checks the formulas. The field interpretation is on paper.

Independent replay and the transitive axiom audit passed for 45,699 proof declarations in 3,749 research modules.

## 2026-12-29, simultaneous arithmetic on two twists and a Fourier identity

The [character construction](Dec29AGICharacters.md) gives rank one on the two curves \(X^3+Y^3=D,D^2\) with \(D=v^3-nu^3=qp\) for primes \(q,p\). When \(3\parallel n\), the construction accepts arbitrary prescribed positive depths of \(u\) at three and any finite set of other primes. Points outside the image of multiplication by three are integral at those primes on both curves. The transfer to the three-cubes surface at level \(n\) can introduce new denominators. The rank argument on paper invokes the external weak BSD theorem. Lean verifies the algebraic identities, a finite-field implication and an example of the transfer.

The [matrix Fourier transform](Dec29FXWitt.md) identifies a self-reciprocity for a sum of determinant characters on six coordinates. Lean checks the finite-field identity, the trace calculation over a finite commutative ring with a primitive additive character and the integral norm-one construction. The prime-power recurrence and Gaussian transformation are on paper. Positivity for small representatives at fixed level is still needed.

Independent replay and the transitive axiom audit passed for 45,794 proof declarations in 3,754 research modules.

## 2026-12-29, splitting at denominator primes and local integral formulas

The [splitting construction](Dec29AGISplit.md) gives a Zariski dense collection of rational points for every admissible noncube. One can require every denominator prime to admit a root of a prescribed pure cubic and a prescribed quadratic, and simultaneously exclude any finite set of primes. Taking the two constants to be \(n,-3\) forces all denominator primes to split completely in the splitting field of \(X^3-n\). The proof on paper uses the prime-values theorem of Heath-Brown and Moroz twice. Lean verifies the algebraic and local calculations. Removing the remaining split primes remains open.

The [finite-field count](Dec29FXPencil.md) and [local integral formulas](Dec29FXLocalTransfer.md) relate the complete determinant sums to one-dimensional sums on the Fermat cubic. The paper arguments include the geometric counts, prime-power lifting and real integral. Lean verifies the matrix identities and the finite elimination of a transverse pair of variables. These identities do not bound the error from restricting to a small box.

Independent replay and the transitive axiom audit passed for 45,850 proof declarations in 3,758 research modules.

## 2026-12-29, sparse scalar congruences and small nonzero errors

The [radix criteria](Dec29Radix.md) allow an arbitrary finite bound on the steps of a coherent dyadic sequence. Given precision surplus tending to infinity, one short residue of \(x_r^2+w y_r^2\) for each of an unbounded set of primorial indices suffices for an integer representation. Lean verifies both implications. For every nonzero admissible level and each finite initial interval of indices, Lean also constructs one sequence of twice the precision, with the same weighted residue valid at all depths for each index in that interval. It proves that this particular sequence fails every sufficiently large index. Constructing a sequence passing an unbounded set remains open.

The [primitive Davenport paths](Dec29ICNHall.md) approach prescribed levels in the two classes \(\pm3\bmod9\) with both signs and error of order \(H^{6/25}\) at height \(H\). The [degree bound](Dec29ICNHallBarrier.md) treats rational parameters in the moving chart. Its main polynomial degree estimates are verified in Lean. The normalization, counting argument at additional primes and finite computation are separate.

Independent replay and the transitive axiom audit passed for 46,098 proof declarations across 3,788 research modules.

## 2026-12-29, a prime pair sum and local Fourier calculations

[Pfaffian kernels](Dec29AGIPfaff.md) gives a family of rational points
with prime numerator of a pair sum and a kernel vector controlled by
a binary cubic. The resulting determinant is a fixed multiple of the
common denominator on each curve. The prime-values and geometric
arguments are on paper. The matrix and lift identities are checked in Lean.

[Wild](Dec29FXWild.md), [Split](Dec29FXSplit.md) and [Axis](Dec29FXAxis.md)
cover the remaining prime-power cases of the complete determinant
transform and the Fourier coefficients of a quadratic statistic on
the primitive fixed level for conductor exponent at least two. The
algebraic identities are checked in Lean. The local lifting and
summation arguments are on paper. These results leave integral
existence open. The independent replay and axiom audit passed for
46,179 proof declarations across 3,792 research modules.

## 2026-12-29, recovery with growing steps

[Stride](Dec29Stride.md) proves an exact equivalence for every signed
integer. With \(Q_j=2^j\prod_{h=1}^j(1+v_2(h))\), a single sequence
of triples coherent modulo \(Q_j\) with cubic error divisible by
\(Q_j^2\) eventually and size at most \(Q_j2^{o(j)}\) gives an integer
solution. The proof uses discriminants to preserve approximate tangent
directions across arbitrarily long intervals of parallel steps, followed
by recovery from common squared coordinates at all primes.
[The Lean criterion](Dec29StrideCriterion.lean) and the more general
[recovery theorem](Dec29StrideRecover.lean) are included in the
independent replay and axiom audit of 46,543 proof declarations in
3,822 research modules.

## 2026-12-29, constructing compatible sequences for each fixed rate

[Splice](Dec29Splice.md) uses a rational tangent line with coprime
endpoint denominators. For every admissible signed target and each
fixed positive integer \(c\), it gives one sequence coherent modulo
\(Q_j\), with cubic error divisible by \(Q_j^2\) at all depths and
size at most \(Q_j2^{\lfloor j/c\rfloor}\) eventually. No hypothesis
on prime values is used. [Lean](Dec29SpliceThreshold.lean) proves
both the fixed-rate equivalence with admissibility and the common
sequence equivalence with integral solubility. The order of the
quantifiers over sequences and rates remains the gap. The independent
replay and axiom audit passed for 46,598 proof declarations in 3,830
research modules.

## 2026-12-29, a restriction on all rational sections

[Section values](Dec29ICNSection.md) proves that integer triples
obtained from rational functions representing the variable target
have density zero uniformly over translated boxes. The functions
can vary with the triple. The [Lean proof](Dec29ICNSectionDensity.lean)
uses a norm constraint on pair sums and a sieve over primes congruent
to four modulo nine. This density is measured among triples and
leaves coverage of admissible target integers open. The independent
replay and axiom audit passed for 46,764 proof declarations across
3,846 research modules.

## 2026-12-29, recovery at one fixed size allowance

[Block](Dec29Block.md) changes the moduli so that each prime receives
arbitrarily late intervals with high precision. On this chain a single
fixed exponential allowance in the size of representatives suffices.
The proof uses the dyadic part of Stride and a fifth-power identity
to remove each denominator prime at one sufficiently late depth.
[Lean criterion](Dec29BlockCriterion.lean) ·
[General sufficient condition](Dec29BlockRecover.lean)
The construction in Splice applies with its smaller bound on a
different chain. The fixed bound on the new chain is still open for
general admissible levels. Independent replay and axiom audit passed
for 46,876 proof declarations in 3,860 research modules.

## 2026-12-29, equal denominators and the third point

[Shared denominators](Dec29AGIShared.md) constructs pairs on a fixed
tangent chart with the same reduced denominator. One variant controls
the primes that remain in the denominator of the third point, allowing
a prescribed exponent at a split prime. The unit and ray class arguments
are on paper, with the determinant, primitivity, Hessian and cancellation
identities [checked in Lean](Dec29AGIShared.lean). Primes outside the
common denominator can still appear. Independent replay and axiom audit
passed for 46,885 proof declarations across 3,861 research modules.

## 2026-12-29, square multipliers of irreducible binary cubics

[Binary square multipliers](Dec29ICNSquare.md) gives a paper argument
reducing polynomial identities with an irreducible cubic leading form
to univariate identities. Lean verifies the univariate order argument
and the indicated coefficient and Jacobian calculations. The linked
earlier notes on linear and reducible square multipliers are included,
along with their previously replayed Lean dependencies. The finite
squarefree multiplier script passed 8,356 small prime unit checks and
its tests at three. Independent replay and axiom audit passed for
46,917 proof declarations in 3,865 research modules.

## 2026-12-29, compatible representatives for every modulus

[Quadratic lifting](Dec29QuadLift.md) gives one family for all
positive moduli at each nonzero admissible level. It has compatible
residues, precision modulo \(q^2\), and height \(O(q\sqrt{B(q)})\),
where \(B(q)\) is the part supported on the primes of one fixed
denominator avoiding any prescribed finite set. The two simultaneous
tangent directions come from a square root of a fixed negative
integer at these primes. On the block chain the resulting height
is \(O(q^{5/4})\), still too large for recovery. Independent replay
and axiom audit passed for 47,035 proof declarations in 3,889
research modules.

## 2026-12-29, paths with separated gradients

[The lattice argument](Dec29FXMesh.md) studies a different choice of
local solution. The Lean theorems include the prime digit step for
a sufficiently large set of admissible digits, finite covering bounds,
and matching \(q_j^{4/3}\) upper and subsequential lower estimates
given a compatible sequence of regular classes on the block chain.
Local availability and assembly are proved on paper. The accompanying
[metric argument](Dec29FXMeshMetric.md) is also on paper and leaves
exceptional classes open. Independent replay and axiom audit passed
for 47,164 proof declarations in 3,898 research modules.

## 2026-12-29, dyadic denominators of normalized polynomial sections

[Dyadic denominators](Dec29ICNDyadic.md) treats polynomial triples
over the dyadic field with constant terms \(1,-1,0\) and cube sum
\(T\). The paper proof excludes an integral opposite pair sum and
forces a coefficient of valuation at most \(-6\) in each of the
first two coordinates. Lean checks the characteristic two descent,
coefficient identities and final root multiplicity obstruction. The
passages involving Gauss valuations remain on paper. This does not
exclude integer solutions at individual levels. Independent replay
and axiom audit passed for 47,276 proof declarations in 3,906
research modules.

## 2026-12-29, counting small triples across dyadic depths

[The prime tests](Dec29DyadicCount.md) count the mixed moduli
\(2^j b\) where \(b=p^h\) and the triple has size at most
\(2^j b K\). A mismatch with the rational dyadic limit forces
\(O(bK^2)\) such indices per interval of length \(b^2\), with a
constant depending on the initial mismatch. For every admissible
signed target any finite set of tests can be passed at once.
Passing all of them with the same compatible row is equivalent to
an integer solution. The Lean bridge checks this remaining implication
against the exact Formal Conjectures type. Independent replay and
axiom audit passed for 47,359 proof declarations in 3,926 modules.

## 2026-12-29, twice-punctured cubic maps of degree six

[The degree-six calculation](Dec29AGICircle.md) classifies maps
from a diagonal cubic with its two conjugate nonrational points at
infinity deleted, for nonzero levels outside twice the rational
cubes. For signed integer levels it gives an effective finite
enumeration of integral images across these maps and excludes
valuations exactly one at 3. The classification and size estimates
are on paper, with a reproducible symbolic elimination. Lean checks
the circle identities, divisibility obstruction and arithmetic
reductions to quadratics. Independent replay and axiom audit passed
for 47,376 proof declarations in 3,928 modules.

## 2026-12-29, elliptic quotients and cubic norms in a moving pole field

[The endpoint argument](Dec29ICNTorus.md) forces an elliptic quotient
of the quadratic pole field for a two-pole formula at indeterminate
level. The [genus-one calculation](Dec29ICNTorusGenusOne.md) studies
the resulting isogenies and determines exactly when the endpoint
norm conditions hold. These tests have surviving cases. They do not
construct an integral point. Lean checks the determinant and norm
identities and specified obstruction arguments, with the geometry
and field arguments on paper. Independent replay and axiom audit
passed for 47,426 proof declarations in 3,934 modules.

## 2026-12-29, a local obstruction on a norm plane

[The pure cubic calculation](Dec29AGINormPlane.md) excludes an
equality of norms on a specified rational plane when the Eisenstein
norm has unit second coefficient and unit sum modulo three. A
related Kummer parametrization has a monic constraint on its
parameter at integral outputs and misses every level with valuation
one at three. These restrictions apply to the two constructions.
Lean verifies the cleared identities and integer obstructions.
Independent replay and axiom audit passed for 47,454 proof
declarations in 3,936 modules.

## 2026-12-29, exponent seven fifths for all moduli at once

[One family](Dec29Seven.md) at every admissible signed level has
compatible residues and square precision at all positive moduli
with size \(O_\varepsilon(q^{7/5+\varepsilon})\). For almost every
choice of the local parameters in this construction, the
[matching exponent](Dec29SevenLower.md) is necessary for rows with
those fixed residues. This does not rule out smaller representatives
with other local data. Lean verifies the finite lattice counts,
transference, double-precision reduction and the obstruction at a
small multiple. The probability estimates and asymptotic theorems
are on paper. Neither argument provides a general integral solution.
Independent replay and axiom audit passed for 47,551 proof
declarations in 3,953 modules.

## 2026-12-29, excluding genus one for a moving pair of poles

[Translating the parameter](Dec29ICNTorusTranslated.md) to a
pole of a leading coefficient ratio gives a ramification bound at
a nonsplit end. It excludes every genus-one pole field for the
moving two-pole identity, including the models that pass the norm
tests. The series and geometric arguments are on paper. Lean
checks the two order relations and the arithmetic contradiction.
Independent replay and axiom audit passed for 47,564 proof
declarations in 3,955 modules.

## 2026-12-29, recovery at exponent four thirds

[The all-moduli converse](Dec29FXMeshConverse.md) is checked in Lean.
For a nonzero level choose 40,000 primes at most \(M\) outside \(3n\).
If a compatible row at square precision eventually has maximum norm
at most \(q^{4/3}/(8|n|M^{12})\), then the level has an integral point.
The proof uses overlap of affine spans on a subdivided simplex,
comparison across scales and removal of the resulting denominator.
The sparse versions are on paper. Constructing a row with this
constant at every admissible level remains open. Independent replay
and axiom audit passed for 48,076 proof declarations in 3,983 modules.

## 2026-12-29, monomial pair sums

[The elliptic surface argument](Dec29AGIMonomial.md) rules out a
Laurent monomial as the sum of any two coordinates of a rational
section at level \(A t^k\) with \(3\nmid k\). The rank argument and
deductions for polynomial sections are on paper. Lean checks the
conversion to elliptic curve coordinates, explicit section identities
and the quartic calculations. This places no restriction on individual
signed levels. Independent replay and axiom audit passed for 48,102
proof declarations in 3,984 modules.

## 2026-12-29, simultaneous restrictions at two and three and linear denominators

[The marked-section theorem](Dec29ICNFlex.md) gives joint conditions on the same permutation of the three coordinates. Lean checks that no rational functions of \(t\) whose cubes sum to \(t\) can specialize to \((1,4,-2)\) at 57 or \((-4,-1,5)\) at 60. [The linear-denominator calculation](Dec29AGILinear.md) rules out a degree-one pair sum for reduced \(F(P,Q,R)=Kt(t-1)^3\) over the rationals. Lean checks the key identities and coefficient eliminations for this latter argument. Independent replay and axiom audit passed for 48,209 proof declarations in 3,994 modules.

## 2026-12-29, growth of a compatible family with a rational center

[The growth threshold](Dec29RootBarrier.md) applies to any choice of exceptional local points at a noncube level. If the row agrees with a fixed rational center on the moduli \(1+Er\), then a bound \(O(q^{1+\eta})\) for any \(\eta<(\sqrt3-1)/2\) forces that center to be integral. The Lean proof uses small linear forms at three possible scales, then detects a nonzero projection at a small multiple. [The target](Dec29RootBarrierTarget.lean) identifies the open implication from exponent \(3/2\) to any such smaller rational exponent with the exact signed statement in Formal Conjectures. Independent replay and axiom audit passed for 48,368 proof declarations in 4,018 modules.

## 2026-12-29, cubic numerators over a quadratic denominator

[The classification](Dec29AGIQuadratic.md) gives a two-parameter family for all reduced sections of the specified degrees. Its inverse satisfies a monic cubic excluding integral specializations whenever \(3\parallel n\). Lean checks the algebraic identities, rational-root step and contradiction at three. Endpoint alignment and the passage from degrees to the coefficient equations are on paper. This restricts the section method only. Independent replay and axiom audit passed for 48,409 proof declarations in 4,020 modules.

## 2026-12-29, several directions at a fixed center

[The simultaneous determinant bound](Dec29ICNCenter.md) forces a fixed rational center at any noncube level to be integral below exponent \(1+(\sqrt{73}-7)/4\). [The rational function argument](Dec29ICNGraph.md) reaches \(7/5\) when a projected lattice has minimum \(p^{h/2+o(h)}\), including the irrational algebraic case. Both proofs use a choice of powers and limiting arguments on paper. Lean checks the finite determinants, affine relation, denominator and box estimates, exponent arithmetic and polynomial transfer. Independent replay and axiom audit passed for 48,459 proof declarations in 4,027 modules.

## 2026-12-29, lower-degree sections and smaller rational denominators

[Four explicit charts](Dec29AGIShort.md) give a Lean proof that every \(3k\) with \(3\nmid k\) has a rational triple with denominator prime to three at most \(10^{17}|k|^{11}\). The coefficient generator reproduces all sixteen lists. [The degree restriction](Dec29AGIQuartic.md) excludes numerator degree at most four for integral specializations at three of valuation-one inputs. [The density argument](Dec29AGIDensity.md) gives denominator \(O_\varepsilon(n^{11/9+\varepsilon})\) for almost every positive level using a different chart. Lean checks the norm and congruence identities for the restriction and the simultaneous cancellations for the density argument. The valuation and counting arguments remain on paper. Independent replay and axiom audit passed for 48,974 proof declarations in 4,063 modules.

## 2026-12-29, heights and the range of the split cubic transfer

[The uniform estimates](Dec29ICNThue.md) restrict the levels produced by [the split cubic](Dec26GCRotate.md) for integer parameters even with unrestricted input heights. The paper proves an upper bound of order \(M^{2/3}\log(2M)\) for distinct nonzero levels up to \(M\) in absolute value. Lean checks the independent linear forms in every degree, integrality under divided differentiation and examples attaining the height exponents. The asymptotic estimates use paper arguments including Roth's theorem. Independent replay and axiom audit passed for 48,974 proof declarations in 4,063 modules.

## 2026-12-30, compatible representatives at the logarithmic threshold

[Moving](Dec29FXMoving.md), [Cluster](Dec29FXCluster.md), [Log](Dec29FXLog.md) and [Critical](Dec29FXCritical.md) study representatives at every modulus, with level accuracy modulo the square. Their paper arguments give the upper bound \(O_n(q^{7/5}(2+\log q)^{2/5})\) for one compatible family at each admissible level and describe the logarithmic loss for typical parameters. [Algebraic local points](Dec29ICNAlgebraic.md) give an explicit alternative with exponent \((17-\sqrt{33})/8+\epsilon\). Lean checks finite chart, determinant, counting and exponent calculations. The metric, analytic and prime-value arguments remain on paper. Independent replay and axiom audit passed for 48,974 proof declarations in 4,063 modules.

## 2026-12-30, defect at a small third coordinate

For \(Y^3-n=d(X^2-XZ+Z^2)\) the exact equation \(X+Z=d\) would give three cubes. [Reciprocal](Dec29FXReciprocal.md) bounds the discrepancy from below at exponent \(\sqrt5-2\) when \(n\) is a noncube and \(|Z|=o(|Y|^{2/3})\). [RecFive](Dec29FXRecFive.md) imposes arbitrary precision at five on sequences attaining the sharp asymptotic constant when \(5\nmid n\). Lean checks the finite reductions, a construction with fourth-power control, congruence calculations and finite orbits. The asymptotic results and extension to arbitrary powers of five use paper proofs. Independent replay and axiom audit passed for 48,974 proof declarations in 4,063 modules.

## 2026-12-30, dependencies for the arithmetic constructions

The notes on the [circulant return](Dec26MACirculant.md) and [Hesse incidences](Dec26MACluster.md) supply background for [Hesse pairs with denominator three](Dec29ICNThird.md). The referenced work on polynomial pairs, reciprocal totals and line sections includes [the quadratic pair test](Dec27CRQuadraticPair.md), [cyclic base changes](Dec26RSMonomialTotal.md), [quartic pair sums](Dec27GEQuartic.md) and [independent points](Dec26GCTotal.md). These earlier notes are included with their linked finite computations and Lean lemmas. The proofs and computational scope are specified in each note. All Lean dependencies here passed the independent replay and axiom audit.

## 2026-12-30, quintic sections and integral specializations

[Quintic sections](Dec29AGIQuintic.md) give numerator degrees \(5,5,4\) and a cubic denominator. Lean proves an admissible integer has a rational triple with denominator prime to three. The sieve on paper gives simultaneous integrality at any prescribed finite set of primes. [Degree restrictions](Dec29AGIQuinticEdge.md) explain the role of three at valuation one. [Odd ranks](Dec29AGIRows.md) and [balanced pairs](Dec29AGIBalance.md) concern elliptic curves associated to the remaining exact equation. The degree, rank and sieve arguments are on paper, with finite computations and algebraic identities checked separately. The two Python verifiers and the PARI/GP calculations passed. Independent replay and axiom audit passed for 50,832 proof declarations in 4,233 modules.

## 2026-12-30, fixed pair sums, unitary matrices and local families

[Fixed coefficients](Dec29FXFixedIndex.md) distinguish a pair sum at every finite precision from one attained in the integers. At \(n=-30\), the mark 1 is attainable to every finite precision in the relaxed norm equation and impossible as an exact rational pair sum on the three-cube surface. [Unitary matrices](Dec29FXUnitary.md) and [norm approximations](Dec29FXNormHeight.md) supply complementary conditions. [The metric test](Dec29FXAllMetric.md) and [affine rigidity](Dec29FXAffineRigid.md) examine representatives at all moduli. [The successive logarithmic improvements](Dec29FXTiers.md) are conditional on the Vojta input specified there. The notes identify the finite calculations proved in Lean and the arguments on paper. Independent replay and axiom audit passed for 50,832 proof declarations in 4,233 modules.

## 2026-12-30, elliptic curves with an integral coordinate and recovery at three primes

[The construction index](Dec29ICNIndex.md) links the arguments. [A Pell orbit](Dec29ICNPell.md) gives infinitely many integral \(u\) at each positive admissible level with \(m=n-u^3\), positive odd rational rank on the two-cube curve at \(m\), and local integrality there. An integral point on one such two-cube curve is still required. Other routes include [descent from a unimodular Hessian](Dec29ICNHessian.md), [two independent integral points on a companion curve](Dec29ICNSextic.md) and [recovery from sufficiently small compatible representatives](Dec29ICNOctant.md) using moduli supported on at most three primes. The notes give the scope of the finite Lean verifications and of the paper arguments. The finite Kummer test passed on 2,579 local cases. Independent replay and axiom audit passed for 50,832 proof declarations in 4,233 modules.

## 2026-12-30, the fixed-center threshold in Lean

[The complete proof](Dec29Switch.md) shows that a noncube level has an integral center whenever a centered compatible family grows with exponent strictly below \(693/500\). The [exact target equivalence](Dec29SwitchTarget.lean) leaves a single improvement to prove, from the available exponent \(3/2\) to any such smaller rational exponent, which may depend on the level. The construction of a family below that threshold remains open. All 36 new modules passed independent replay. The axiom audit passed for 51,020 proof declarations in 4,269 modules.

## 2026-12-30, an unavoidable prime for the quintic chart

[The denominator obstruction](Dec30QCObstruction.md) treats all rational values of both parameters of the quintic formula. At level three, any common denominator prime to three has a prime divisor congruent to 1 modulo three at which 3 is a noncube. Thus the chart misses integral points at every level \(3\cdot 8^d\) even though each level has the triple \((2^d,2^d,2^d)\). The [final theorems](Dec30QCObstruction.lean) and their arithmetic dependencies passed Lean. Independent replay and axiom audit passed for 51,231 proof declarations in 4,283 modules.

## 2026-12-30, Pell orbits and isotropic vectors

[Two cubes in positive characteristic](Dec30IXArtin.md) characterizes
rational representations of \(X^p-X\) over an algebraically closed field.
[The local obstruction](Dec30IXTorus.md) and [the integer-value
argument](Dec30IXPellIntegral.md) explain why a single pair of rational
functions cannot finish certain Pell constructions. The characteristic
\(p\) theorem and the linked arithmetic lemmas are checked. Parts of
the application to Pell orbits remain on paper.

[Isotropic vectors](Dec30NXFlag.md) give a different pointwise test.
[The exact reduction](Dec30NXCriterion.lean) treats the full signed
conjecture, using a norm equation and two divisibility tests for each
noncube. The existence of the required vectors remains open.

Independent replay and axiom audit passed for 51,497 proof declarations
in 4,315 research modules.

## 2026-12-30, a pair of integral invariants

[The coefficient test](Dec30Form.md) turns a prescribed first
coefficient into two polynomial equations in seven integers. With
nonzero pivot and vanishing quartic, the binary discriminant is an
integer multiple of the squared pivot. Bounding that multiple
strictly between zero and two suffices for integral recovery.
Every primitive triple with nonzero coordinates gives such a
certificate via a basis adapted to its squared coordinates.
[The equivalence](Dec30FormTarget.lean) checks against the full
signed conjecture after allowing a common scale and the two-cube
case. Producing the coefficients for every required level remains
open. Independent replay and axiom audit passed for 51,579 proof
declarations in 4,330 research modules.

## 2026-12-30, six quintic sections at three and the lattice at a primitive flag

[Six fixed sections](Dec30QCSix.md) cover all integer levels with
exactly one factor of three by rational triples integral at three.
Lean checks the precise congruence criterion for the rotated secant
and the cover. The degree-five lower bound uses the earlier paper
argument. [Another family](Dec30QCWidth.md) attains the same width
on a component over a curve of genus two.

[The index calculation](Dec30NXIndex.md) and the
[constraint on correcting a row](Dec30NXRigid.md) are checked in Lean.
[The degree-two exclusion](Dec30IXQuadratic.md) concerns a variable
level and one polynomial coordinate with zero constant term. Its
finite-field and polynomial steps are checked, with the geometry on
paper. These results leave the general integer problem open.
Independent replay and axiom audit passed for 51,996 proof declarations
in 4,363 research modules.

## 2026-12-30, inverting the rotated secant

[The inverse test](Dec30Secant.md) gives a ninth-degree equation and
square divisibility at both ends. At each level modulo 17 there is a
triple missed by all permutations of the rescaled quintic, even
with rational inputs. [The lifting theorem](Dec30SecLarge.lean)
produces arbitrarily large represented levels in every admissible
progression with such a triple. Other triples of the same level
remain possible. Independent replay and axiom audit passed for
52,130 proof declarations in 4,377 research modules.

## 2026-12-30, the exact quintic test

[The descent and norm calculation](Dec30QCBox.md) settle the exceptional
branch in the inverse test. Suppose the level is neither a cube nor twice
a cube and has no prime cube factor at a prime congruent to one modulo
three. For a given ordered integer triple at this level, [membership in
the rotated quintic](Dec30QCSecChart.lean) is equivalent to a rational
root of the degree-nine polynomial. Finding an integral triple remains
open. The independent replay passed for 52,258 proof declarations in
4,395 research modules.

## 2026-12-30, two successive cube divisors

[The polynomial construction](Dec30IXRank.md) produces a divisor
\(d^3\mid n-Z^3\) with \(d\) of order \(|Z|^{501/2041}\) along
the stated progressions. [The integer branches](Dec30IXRankProgress.lean)
and both interpolation identities are checked. The degree estimates,
one additional prime lift and the local and rank conclusions are paper
arguments. Producing a rational pair with denominator dividing \(d\)
is still open. Independent replay and axiom audit passed for 52,338
proof declarations in 4,400 research modules.

## 2026-12-30, approaching the square test

For each nonzero signed level, [the fractional construction](Dec30NXFraction.md)
gives rows with \(K=H^2-4j\), \(H\) arbitrarily large and
\(0<|j|^{13}\le C H^5\). [The theorem](Dec30NXQuantitative.lean)
allows either sign and gives an additional estimate with prescribed
divisibility of \(j\). For large \(H\) the constructed \(K\) is strictly
between consecutive squares. Reaching a square remains open.
Independent replay and axiom audit passed for 52,439 proof declarations
in 4,415 research modules.

## 2026-12-30, the balanced threshold at seven fifths

[The higher degree determinant](Dec30Ladder.md) gives one rational
function across consecutive prime powers. A height estimate makes
it linear. For a noncube level, a reduced rational center with
[balanced projections](Dec30LadderBalanced.lean) at denominator
primes must be integral if the excess growth exponent is strictly
below two fifths. [The target module](Dec30LadderTarget.lean)
checks the resulting equivalence for all signed levels. Establishing
such an improvement in general is open. Independent replay and
axiom audit passed for 52,737 proof declarations in 4,446 research
modules.

## 2026-12-30, the two-thirds scale at fixed error

[The polynomial theorem](Dec30IXCusp.md) rules out nonconstant
\(Y^3-n=(X+Z-e)(X^2-XZ+Z^2)\) at constant error with
\(3\deg Z\le2\deg Y\) whenever an odd prime has valuation of \(n\)
outside \(3\mathbb Z\). [The degree restrictions](Dec30IXCuspBalanced.lean)
are checked. Finiteness of the integer rows in a fixed width at this
scale is a paper argument. Independent replay and axiom audit passed
for 52,812 proof declarations in 4,451 research modules.

## 2026-12-30, secant tests, near squares and local cube classes

[The secant test](Dec30QCExact.md) reduces integral returns at a
fixed nonzero rational input on the indicated cube-free levels
to a finite divisor test. The [pole analysis](Dec30QCPole.md) uses
geometry on paper and two C++ checks. The finiteness assertion
on the full parameter plane assumes an external effective inequality.
On a separate branch with a rational auxiliary root the
[subquadratic bound](Dec30NXRunge.md) is formalized, while the
[stronger exponent](Dec30NXJets.md) uses a third C++ check.
All three computations passed here with assertions and undefined
behavior checks enabled.

For the pair sum test, the displacement from a square has exponent
[194/553](Dec30IXHall.md) at every nonzero multiple of three,
[2/9](Dec30IXDavenport.md) at multiples of six and
[1/3](Dec30IXCross.md) on infinitely many odd cube classes.
The displacement stays nonzero. On the [toric cubic](Dec30NXToric.md)
the [quintic gap](Dec30NXTGap.md) allows us to avoid any finite list
of global cube classes while preserving the specified local tests.
Existence in the trivial global class remains open. Independent
Lean replay and axiom audit passed for 54,251 proof declarations
in 4,607 research modules.

## 2026-12-30, crossing the grid of mixed prime powers

For a centered row below exponent \(7/5\), two distinct denominator
primes with a common unit coordinate force an
[unbounded connected set of good moduli](Dec30AxesGrid.md).
At those moduli the shortest projected vector has length
greater than \(B^{1/2-1/(4m)}\). The [grid proof](Dec30AxesGood.lean)
uses both primes. [A separate paper argument](Dec30IXBridge.md)
crosses the gaps at one prime assuming the local laws are linear.

On the toric cubic, a [degree 42 identity](Dec30NXFortyTwo.md)
gives simultaneous local cube conditions at the primes dividing
every level divisible by three exactly once, with a common multiplier.
A [restriction modulo nine](Dec30NXKlein.md) explains a limitation
of the earlier cyclic polynomial construction. The general signed
equation is open. Independent replay and axiom audit passed for
54,504 proof declarations in 4,638 research modules.

## 2026-12-30, simultaneous local cubes at all admissible nonzero levels

[The local criterion](Dec30NXLocal.md) is now equivalent to the
residue condition for signed nonzero \(n\). On the toric cubic it
provides one multiplier \(s\equiv 1\bmod n\) coprime to \(3n\),
equal to one outside \(n\equiv\pm6,\pm12\bmod27\).
A dense family has all three scaled entries cubic modulo
\((3n)^k\) for every \(k\), even after excluding finitely many
global classes of \(A/C\). This leaves open the existence of the
trivial global class. Separately the [finite comparison of two
linear laws](Dec30IXBridgeFinal.lean) checks the key arithmetic
of the [single-prime argument](Dec30IXBridge.md) under its stated
bounds. Independent replay and axiom audit passed for 54,618 proof
declarations in 4,654 research modules.

## 2026-12-30, reduction to one denominator prime below exponent 7/5

[The denominator theorem](Dec30Axes.md) proves that a centered row
with growth exponent strictly below \(7/5\) on a noncube level has
reduced denominator one or a prime power. On a hypothetical missing
level the [only remaining denominator](Dec30AxesLast.lean) is a
positive power of a single prime, and balance fails at that prime
for every unit first coordinate. [The exact reduction](Dec30AxesTarget.lean)
thus requires a balance hypothesis only on prime-power denominators.
It does not give the required general construction. Independent
replay and axiom audit passed for 54,746 proof declarations in
4,677 research modules.

## 2026-12-30, one exceptional prime and a prime progression step

[The support theorem](Dec30Support.md) proves that on a noncube
level below exponent \(7/5\), at most one prime can have a power
where the row differs from its rational center, even if several
primes divide the progression step. After reducing a nonintegral
center we can take the step to be the unique prime in its
denominator. The [signed reduction](Dec30SupportTarget.lean)
isolates the remaining unbalanced case and still needs a general
construction. Independent replay and axiom audit passed for
54,819 proof declarations in 4,690 research modules, including
the downstream modules of the generalized two-prime argument.

## 2026-12-30, quadratic graphs and arithmetic of polynomial families

[Midpoint precision](Dec30IXApex.md) improves the single-prime paper
argument to growth strictly below \(q^{1.390}\). Combined with
[the prime-step reduction](Dec30Support.md), it would force a reduced
center at a noncube level to be integral in this range. The identities
and finite comparisons are checked in Lean. The asymptotic argument
is on paper and the smaller representatives have yet to be constructed.

[Polynomial rigidity on the toric cubic](Dec30NXWRigid.md) and
[the degree forty-two classification](Dec30NXZExact.lean) are
checked in Lean. Separately, [the 3-adic boundary argument](Dec30QCJetNinety.md)
gives degree at least 90 for the specified polynomial triples on
paper, with Lean checks for the local obstruction and arithmetic.
It does not exclude isolated integral representations.
Independent replay and axiom audit passed for 55,193 proof
declarations in 4,727 research modules.

## 2026-12-30, local cubes at six and bounded unitary similitudes

[Two norm steps](Dec30NXSeven.md) give primitive integral points
on the toric cubic with all three entries individually cubes modulo
every power of \(3n\), now also at \(n\equiv\pm6\bmod27\). The
[precise criterion](Dec30NXJGrid.lean) allows a common multiplier
only in the two classes \(\pm12\bmod27\). The global cube class remains open.
[The unitary formulation](Dec30QCOrbit.md) gives each ordered solution
of noncube level an integral conjugating similitude with multiplier
at most \(2239488 n^2\), and an [exact test](Dec30QCOrbitTest.lean)
on a single row, including a divisibility condition.

[Transport of quadratic graphs](Dec30IXTransfer.md) gives a paper
threshold of \(\sqrt{46}/2-2\) for the single-prime argument.
Lean checks the stated finite comparisons and identities. The
asymptotic result and the size observation about the similitude
are on paper. Independent replay and axiom audit passed for
55,334 proof declarations in 4,747 research modules.

## 2026-12-30, simultaneous local conditions and integral constraints

[Common norm equations](Dec30NXCommon.md) hold with one integer \(z\)
for every finite choice in the stated arrays of coefficients. The proof
uses a [finite-field estimate](Dec30NXStep.md). The [local pair
theorem](Dec30NXSync.md) controls the sums of the pairs modulo a chosen
integer. Equality of the sums with the coefficients is still required for
a three-cube representation. A separate [Pell construction](Dec30PellGridBlock.lean)
gives simultaneous conditions on a grid of primitive toric points
subject to a two-binomial lemma.

[Integral lines](Dec30QCLine.md) provide simultaneous interpolation.
For a noncube level the [quotient bound](Dec30QCFlux.md) constrains
linear relations involving the sum of the three coordinates.
[Width bounds](Dec30IXUpper.md) further restrict changes under the stated
hypotheses. The asymptotic argument is on paper, with the indicated
finite inequalities and identities checked in Lean.

The larger independent replay audited 60,288 proof declarations across
5,378 modules. A second audit restricted to the 5,136 modules in this
fork at this checkpoint verified 57,542 proof declarations.
The general integral implication remains open.

## 2026-12-30, cubic residue counts and three rational limits

[The two-binomial estimate](Dec30PellGrid.md) proves the finite-field
input of the preceding Pell result. For \(p=3k+1\) prime, \(e>0\)
and \(10^6 e^2<p\), at least \(p/26\) parameters give simultaneous
nonzero cubes for the two specified translates.

[Three rational limits](Dec30QCTunnel.md) suffice to force a coherent
row at the critical growth exponent to encode an integral solution
at a noncube level. Existence of the required rows remains open.
A [quadratic pencil](Dec30CBPencil.md) supplies a separate transfer by
two divisor choices. [Fixed-slope finiteness](Dec30CBFixed.md) and
the [four-run argument](Dec30IXChain.md) include paper arguments
in addition to the linked formal results.

The independent replay audited 60,743 proof declarations in 5,457 modules.
The separate audit of the fork verified 58,223 proof declarations
in all 5,249 published research modules at this checkpoint.

## 2026-12-30, long periods and an infinite set of primes

[The sieve](Dec30Sieve.md) supplies arbitrarily large primes in the
class one at which exceptional divisors of the shift exceed any fixed
multiple of the square root. It applies to positive sequences of at
most exponential growth.

[The Pell application](Dec30PellGridInfinite.md) removes the previous
prime selection hypothesis. For each nonzero admissible level there
is one infinite set of primes supporting all finite prescriptions of
the cube multipliers. The grid may simultaneously avoid any finite
list of rational cube classes, including the class that would give an
integral representation. Existence in that class remains open.

Independent source replay audited 61,017 proof declarations across
5,497 modules. The separate audit of the 5,289 published research
modules verified 58,497 proof declarations.

## 2026-12-30, detecting a prescribed global noncube

[The progression theorem](Dec30CubeDetect.md) provides arbitrarily
large primes at which a prescribed rational noncube stays a noncube,
with the long-period estimate for any positive sequence of at most
exponential growth. The proof combines a degree-one prime ideal count
with the two-variable sieve.

[Quadratic division](Dec30CBNextLift.md) gives the full local grid
from a rational point of a specified slice in the cube-free case.
The examples also show why that grid need not yield a primitive
cube lift on the starting conic.

The [slope](Dec30IXTent.md) and [component](Dec30IXPresence.md)
arguments constrain changes at a cubic. The
[extreme](Dec30IXExtreme.md) and [monomial](Dec30IXMonomial.md)
cases give further restrictions. The asymptotic deductions are on
paper, with their specified finite calculations checked in Lean.

The independent replay audited 61,257 proof declarations across
5,537 modules. The separate audit for this fork verified 58,737
proof declarations in its 5,329 research modules. General integral
solubility remains open.

## 2026-12-30, a single prime sequence at all signed levels

[A universal sequence](Dec30Monitor.md) gives finite interpolation at
every admissible nonzero level. On the same sequence, a fixed primitive
row passing every sufficiently late test gives an integer solution.
The exact criterion also allows a common cube divisor and the two-cube
case. Passing from finite interpolation to the criterion remains open.

[Two Pell tests](Dec30CBTurn.md) address individual local cubes at the
exceptional levels modulo 27. A [resultant bound](Dec30IXExtremeBlock.md)
on the first intervening law gives a paper restriction on its degree
and repetition, with finite inequalities checked in Lean.

The independent replay audited 61,436 proof declarations in 5,553
modules. The separate audit for this fork verified 58,916 proof
declarations across its 5,345 research modules.

## 2026-12-30, finite precision at the critical exponent

[The effective integrality theorem](Dec30QCPatch.md) recovers a triple
from one bounded rational center at finitely many moduli, conditional
on a compatible row with growth of order \(q^{4/3}\) beyond the
stated threshold. For an unrepresented level, all sufficiently short
gradient vectors in the indicated interval of moduli satisfy a joint
affine rank bound. The [criterion](Dec30QCPatchCriterion.lean) uses
the pinned signed three-cube predicate. The existence of the required
row and center at all admissible levels remains open.

The independent replay audited 61,732 proof declarations across
5,594 modules. The separate audit for this fork verified 59,212
proof declarations in 5,386 research modules.

## 2026-12-30, simultaneous cubic characters and weighted detection

[One prime](Dec30AP.md) rejects strictly more than two thirds of
any finite positive weight on rational noncube integers. We also
realize the zero set of any prescribed additive character of cube
classes on a finite list of units, while keeping the necessary long
periods for interpolation. The list can be built into the initial
block of the universal sequence.

[Changing the level](Dec30CBBlock.md) allows arbitrary even products
from an infinite set of primes for a finite list of mixed toric rows.
[The bound on pure cubic strings](Dec30IXHinge.md) is a paper
argument under its two stated hypotheses, with finite steps in Lean.

The independent replay audited 61,944 proof declarations across
5,616 modules. The separate audit for this fork verified 59,424
proof declarations in 5,408 research modules. The general three-cube
conjecture remains open.

## 2026-12-30, a finite block with a bound on shared primes

[The weighted sequence](Dec30WT.md) yields simultaneous exponential
bounds for nontrivial cube classes on every interval of tests.
A primitive row passing a sufficiently long block relative to
the gcd of its three pair products gives an integral solution.
The [exact criterion](Dec30WTWindow.lean) uses the pinned predicate.
Grids passing arbitrary finite blocks exist, with the trivial class
optional to exclude. Obtaining the required size bound remains open.

The [slope test](Dec30CBTune.md) covers the whole conic at slope
\(-1/2\) and allows a correction at a split prime for a family
of levels. The [width argument](Dec30IXWidth.md) restricts both
outside orders in pure cubic strings on paper, with finite steps
verified in Lean.

The independent replay audited 62,140 proof declarations across
5,634 modules. The separate audit for this fork verified 59,620
proof declarations in 5,426 research modules.

## 2026-12-30, recurrent gradient bounds and two noncubes

[Recurrent gradient bounds](Dec30QCReturn.md) show that under the critical height bound and independence at one prime, sufficiently short gradient observations at every large depth force an integral representation. [Prime recurrence](Dec30CBSupply.md) proves that a pair of compatible noncube tests in the norm-six construction recurs infinitely often. It gives a family of squarefree levels with both sign corrections available.

The independent replay audited 62,697 proof declarations in 5,689 modules. The separate audit for this fork verified 60,177 proof declarations across 5,481 research modules. The general representation problem remains open.

## 2026-12-30, rationality of local limits

[Local rationality](Dec30QCLocal.md) proves in Lean that on a compatible row of critical growth at a noncube level, a rational relation between the three squared coordinates at a prime forces a rational limit there. Relations at three distinct odd primes force a common integral solution. Whether every admissible level has the required row remains open. [Bounds at two outside directions](Dec30IXJet.md) give a separate restriction on changes of polynomial laws. The cited local inequalities have Lean proofs. Their limiting argument is on paper.

The independent replay audited 63,013 proof declarations in 5,718 modules. The separate audit for this fork verified 60,493 proof declarations across 5,510 research modules.

## 2026-12-30, reciprocal slopes and a coefficient test

[Two reflections](Dec30CBReflect.md) show that positive integers admitting a three-cube solution with \(yz\mid x^2\) have natural density zero. [The finite test](Dec30CBScreen.md) decides local cube conditions on the toric surface over every integral reciprocal slope together. Both results have Lean proofs. [An auxiliary prime](Dec30IXAuxGap.md) restricts coefficient gaps in a product of polynomials. The stated finite reductions are formalized and the characteristic-zero application is on paper.

The independent replay audited 63,294 proof declarations in 5,730 modules. The separate audit for this fork verified 60,774 proof declarations across 5,522 research modules. None of these restrictions rules out unrestricted representations.

## 2026-12-30, a sequence attaining critical height on finite sets

[Logarithmically many rows](Dec30RN.md) suffice for each group of
at most \(k\) positive moduli up to \(2^j\). One of the first \(j\)
rows works throughout the group with cubed norm at most \(E_k q^4\).
The [exact equivalence](Dec30RNShort.lean) with admissibility holds
for all signed integers. The same infinite sequence serves every
\(k\), and for nonzero targets [the exceptional fraction](Dec30RNTariff.lean)
can be made arbitrarily small by increasing the constant.

[Simultaneous recurrence](Dec30QCLeap.md) gives restrictions on any
single row of critical growth if the target has no representation.
Over every fixed finite support of irrational local points, intervals
of mixed moduli have a uniform power lower bound on nonzero gradient
observations with exponent arbitrarily close to one half.

The [spacing](Dec30IXSpacing.md), [delayed drop](Dec30IXDelay.md) and
[contact](Dec30IXContact.md) notes are paper arguments with finite
steps in Lean. The [pure string argument](Dec30IXHinge.md) now includes
the equality case of the multiplicity bound.

The independent replay audited 64,075 proof declarations in 5,845
modules. The separate audit for this fork verified 61,555 proof
declarations across its 5,637 research modules. The general integral
representation problem remains open.

## 2026-12-30, mixed intervals and denominator bounds

[The simultaneous recurrence](Dec30QCSurge.md) now gives exponents
tending to \(2/3\) for every fixed finite set of active primes.
The hypotheses are critical height and nonrepresentation. A key
[elimination of a rational tangency](Dec30QCSurgeTangent.lean)
uses the third intersection or a triple root.

[Denominator bounds](Dec30CBCatalan.md) and the
[Wronskian argument](Dec30CBWronskian.md) are paper results on
representations of almost all signed levels. Lean checks the
[effective height bound](Dec30CBCatalanCutoff.lean) in a more
restricted range. The [degree lower bound](Dec30IXDropBound.md)
for long pure cubic strings is a paper argument with finite parts
verified in Lean.

The independent replay audited 64,526 proof declarations across
5,873 modules. The separate audit for this fork verified 62,006
proof declarations across 5,665 research modules. The full
three-cube conjecture remains open.

## 2026-12-30, simultaneous bounds on prime-supported windows

[The window theorem](Dec30QCSwell.md) replaces each fixed power loss
by an exponential in the square root of the logarithm. Under the
critical height bound and nonrepresentation it controls every
modulus on the given finite active support in the same windows.
The [resulting representation criterion](Dec30QCSwellCriterion.lean)
uses three disjoint finite sets of odd primes and one compatible row.
Producing such a row with the required failures of the bounds
remains open.

[Signed midpoint tests](Dec30IXDropPhase.md) give a paper lower
bound of [41 for an intervening degree](Dec30IXDropJet.md) in
long pure cubic strings. The linked Lean modules verify the
specified finite calculations.

The independent replay audited 64,723 proof declarations across
5,897 modules. The separate audit for this fork verified 62,203
proof declarations across 5,689 research modules. The full
three-cube conjecture remains open.

## 2026-12-30, collinear sets of short lifts

[Two short directions](Dec30LB.md) gives an explicit Lean reduction
from one planar and one spatial approximation statement to
[small second minima](Dec30LBSecond.lean). For a critical row on
a level with no representation it gives
[collinearity of entire bounded residue classes](Dec30LBAnywhere.lean)
at arbitrarily large moduli outside any fixed finite set of primes.
This includes [arbitrarily long lists at successive multiples](Dec30LBCells.lean).
The two approximation inputs rely on the earlier paper rigidity
argument. The [comparable minima refinement](Dec30LBBalance.md)
is also on paper.

The independent replay audited 64,881 proof declarations across
5,928 modules. The separate audit for this fork verified 62,361
proof declarations across 5,720 research modules. The existence
of a suitable critical row and the general three-cube conjecture
remain open.

## 2026-12-30, the critical height criterion

[The affine lower tail](Dec30LCAffine.md) gives a paper argument
that a **single** compatible row of growth \(O(q^{4/3})\) suffices
for a signed integral representation. It combines the
[single-prime window](Dec30SCritSingle.md), the
[homogeneous tail estimate](Dec30SCritTail.md) and the earlier
[affine density argument](Dec29FXAffineRigid.md). These inputs
and the full implication remain outside Lean. The new
[finite recurrence](Dec30LCStep.lean) is Lean-verified for
actual cubic residue classes on arbitrary sets of prime bits,
including primes already dividing the starting modulus.

An independent [marked-lattice argument](Dec30BAStarCusp.md)
concerns the uniqueness of local data under a hypothetical
counterexample. It uses [two comparable small minima](Dec30LBBalance.md).
The [cubic-field obstruction](Dec30BACubic.md) also applies to
a bound restricted to prime triples. Both arguments are on paper.

The independent replay audited 64,929 proof declarations across
5,940 modules. The separate audit for this fork verified 62,409
proof declarations across 5,732 research modules. Constructing
one such row for every admissible signed level remains open.

## 2026-12-30, verified windows and the affine count

The [one-prime window](Dec30SCritWindow.lean) now holds in Lean.
Assuming a critical row on a nonrepresented level, at any
active prime there are arbitrarily large integer scales \(b\)
where throughout \(2^{660b}\le q\le 2^{670b}\) the shortest
nonzero vector parallel to the squared coordinates modulo \(q\)
has cubed size greater than \(q^2/b^{1400000}\), whenever \(q\)
has a power of this prime of size at least \(2^{650b}\) as a
divisor.

On the counting side the [homogeneous tail](Dec30SCritTail.lean)
and [clipped moment](Dec30SCritMoment.lean) now feed into the
[affine estimate](Dec30LCFinite.lean). The latter proves a
lower bound of one quarter for a simultaneous separation
event under the stated finite hypotheses. This includes the
[extra prime estimate](Dec30LCExtra.lean), each iteration step
and the averaging over arbitrary finite mixtures of cubes.

The [local argument](Dec30BAAffine.md), [compact group proof](Dec30BAEntropy.md)
and [prime estimates](Dec30BAInert.md) offer alternatives for
parts of the density argument. The [third moment extension](Dec30BAMoment.md)
uses an additional measure classification theorem. All four are
paper arguments. The full critical implication and the original
existence question remain open in Lean.

An independent replay audited 65,439 proof declarations in
5,990 modules. The separate audit for this fork verified
62,919 proof declarations in 5,782 research modules.

## 2026-12-30, the common multiplier and the signed criterion

[The common multiplier theorem](Dec30LCDensity.md) now follows in
Lean from the original height condition and the absence of an
integral representation. At every sufficiently large fixed scale,
at least a quarter of any finite list of eligible moduli have
simultaneous separation after multiplication by one common,
arbitrarily large factor. [The signed criterion](Dec30LCCriterion.lean)
leaves the construction of a critical row and the stated finite
density test. The paper argument for the latter uses the
[affine density theorem](Dec29FXAffineRigid.md).

The [rational anchor construction](Dec30BAAnchor.md) on paper gives
two fixed rows reaching exponent \(5/4\) with a pointwise choice.
[Sharpness](Dec30BAAnchorSharp.md), [rare transitions](Dec30BAMixing.md)
and [the clipped moment](Dec30BATruncated.md) concern limitations of
this approach and of independent sampling. On the homogeneous side
see the [verified input summary](Dec30SCritVerified.md) and the paper
arguments about [finite lists](Dec30SCritMenus.md) and
[exceptional moduli for a rational center](Dec30SCritDensity.md).

The [independent cube classes](Dec30VT.md) give a separate
[Lean-verified Pell reduction](Dec30VTFinal.lean) for every fixed
length, with an [auxiliary quartic family](Dec30VTQuartic.md).
Forcing the required early hit remains open.

The independent replay audited 66,033 proof declarations in
6,042 modules. The separate audit for this fork verified 63,513
proof declarations in 5,834 research modules. The full signed
three-cubes theorem is unresolved.

## 2026-12-30, two rows and a limit over finite samples

[The fixed list theorem](Dec30HA.md) is now Lean-verified. For
every admissible signed integer, two fixed coherent rows attain
height \(O(q^{5/4})\) with a choice of row at each modulus.
Given \(k\) positive moduli, one of the first \(k+1\) rows works
simultaneously at every product of their powers. The construction
uses the [earlier quadratic chord](Dec29QuadLiftUniversal.lean).
The [one-prime refinement](Dec30SCritJet.md) is a paper argument.

[The real density test](Dec30LCAverage.md) reduces the required
limit to uniform distributions on finite sets. The
[total variation bound](Dec30LCAverage.lean) is uniform over
functions between zero and one, and the
[representation theorem](Dec30LCAsymptotic.lean) uses the
asymptotic density claim as a hypothesis. Proving this claim in
Lean and constructing one critical row on every admissible level
remain open. The two-row result permits the selected row to vary.

An independent replay audited 66,118 proof declarations in 6,054
modules. The separate audit for this fork verified 63,598 proof
declarations in 5,846 research modules.

## 2026-12-30, a finite scalar test for one coherent row

[Finite phase tests](Dec30LF.md) give a Lean-verified equivalence
with a single coherent row of height \(O(q^{4/3})\). The
[Fourier argument](Dec30LFLinear.lean) finds a small solution to a
linear congruence from one-dimensional phase inequalities.
[Cubic lifting](Dec30LFRadius.lean) and
[compactness](Dec30LFProfile.lean) give the
[equivalence](Dec30LFSufficient.lean) at every signed level. The
density implication remains an explicit assumption of the criterion
for the original conjecture. A construction passing every finite test
with one constant on each admissible level remains open.

[Multiple rows at quadratic anchors](Dec30HASharp.md) attain an exact
power at every sufficiently large multiplicative scale in a family of
examples. The [grid lemma](Dec30HAGrid.md) gives a way to force a common
hit under a uniqueness condition. Both results are checked in Lean.

The [sparse criterion](Dec30SCritSparse.md),
[finite version](Dec30SCritFinite.md) and
[endpoint characterization](Dec30SCritEndpoint.md) are paper arguments
depending on the affine density input. They identify a critical
exceptional count of order \(X^{1/3}\) for a single coherent row.

An independent replay audited 66,422 proof declarations in 6,096
modules. A separate check of this fork audited 63,902 proof
declarations in 5,888 research modules.

## 2026-12-30, agreement away from a finite prime set

[The chord construction](Dec30HAChordSelector.lean) gives two rows at
each admissible signed level. They agree at every prime power outside
the support of one squarefree number with all prime factors above any
prescribed starting bound. A pointwise choice attains \(O(q^{4/3})\)
and is compatible on each of two regions. Compatibility across the
regions at the exceptional primes remains open. The
[sharp quadratic estimates](Dec30HAPoles.md) now require only two
denominator primes per row in the multiple-row result.

[The paper pair](Dec30SCritPair.md) uses one exceptional prime.
[The common-prime criterion](Dec30SCritCommon.md) explains what extra
control over each separate row would suffice. The
[uniform estimate](Dec30SCritUniform.md), [moment bounds](Dec30SCritMoment.md)
and [logarithmic obstruction](Dec30SCritFifth.md) are also paper
arguments. The implications for arbitrary rows use the affine input.

For primitive toric rows, [the smallest gcd](Dec30VTEarly.md)
bounds the number of required prime tests along one sequence. The
[polynomial coding result](Dec30VTLog.md) gives a power saving in
terms of the support of the cube class. Its finite version and the
gcd criterion are Lean verified. There is no construction yet of
a passing row within either size threshold at every admissible level.

The independent replay audited 66,776 proof declarations in 6,139
modules. The check restricted to this fork audited 64,256 proof
declarations in 5,931 research modules.

## 2026-12-30, a finite list of congruences and four classes of primes

[The finite test](Dec30LFDual.md) for a compatible row of height
\(O(q^{4/3})\) now uses a list generated before choosing a point.
Simple roots for each primitive direction and each \(B\) exclude
points in at most \(12^{\omega(B)}\) classes modulo \(B\).
[One compatible row](Dec30LFFour.md) attains the bound on every
modulus supported on one of four classes of primes. An extra factor
\(s\) in the modulus costs \(s^{2/3}\) in the bound. The unrestricted
existence problem is open.

[The common-pole lower bound](Dec30HAPort.md) applies on a fixed
finite set of primes, and gives many moduli without this restriction.
[The two regions](Dec30HAChord.md) remain an example where a choice
between two rows suffices pointwise.
[The product argument](Dec30SCritProduct.md) and the
[first-digit criterion](Dec30SCritDigits.md) are on paper.

[One test sequence](Dec30VTStream.md) for cube classes now works
on every interval in Lean. [Individual cube tests](Dec30VTSolo.md)
improve the power in the toric criterion. Producing small enough
passing rows remains open.

The independent replay audited 67,168 proof declarations in 6,204
modules. The check restricted to this fork audited 64,648 proof
declarations in 5,996 research modules.

## 2026-12-31, grouping primes and recovering dot products

[Uniform bounds for partitions](Dec30LFGroup.md) work for any
division of the primes into disjoint groups of bounded size.
A finite labeling permits infinite groups as well. The bounds
use one row for all groups, and constants independent of the
partition. The cost of additional factors from other groups
is still present.

[The doubling argument](Dec30LGRead.md) recovers a dot product
at every small modulus from one isolated short direction and a
fixed gain in the product of two lengths. Both it and the grouping
result are verified in Lean. The [two-direction argument](Dec30SCritCross.md)
and [fixed-gain criterion](Dec30SCritCusp.md) are paper proofs,
using the [pole estimate](Dec30SCritCuspPole.md) and
[affine invariant measures](Dec30SCritHaar.md) for the global
criterion. See also [the product argument](Dec30SCritJoint.md),
[tail bounds](Dec30SCritWeakTail.md) and
[the logarithmic criterion](Dec30SCritSaving.md).

The Lean [finite-family theorem](Dec30HABand.md) gives a power
gap at a common denominator prime. Its
[exceptional set version](Dec30HABandDensity.md) allows each fixed
exponent strictly below one third. A pair satisfying the required
conditions for both rows at all admissible levels is still missing.

The independent replay audited 67,510 proof declarations in 6,245
modules. The check restricted to this fork audited 64,990 proof
declarations in 6,037 research modules.

## 2026-12-31, two directions and small residues

[LG.transport](Dec30LGTransport.md) is verified in Lean for all
nonzero signed levels. At a deep initial modulus and under the
stated fixed saving at its multiples, one shortest vector reads
all moduli through \(Y\). The argument treats both the isolated
direction and the plane case with maximum norms and the original
gradient. It does not supply the required row.

The [power estimates](Dec30SCritPowerBits.md) yield a
[one-prime criterion](Dec30SCritOne.md) for a finite list of
rows, with a [sparse version](Dec30SCritThin.md). The
[six-row construction](Dec30SCritPairwise.md) gets strong
agreement for each pair separately. These are paper results
using the earlier dynamical arguments.

[The quartic shape calculation](Dec30VTShape.md) classifies a
two-label identity. The [moving-level example](Dec30VTFork.md)
has one exact cube and lifts of all three entries modulo every
power of \(3n\). Its prescribed rational cube class obstructs
a global lift of that particular row.

The independent replay audited 67,836 proof declarations in 6,286
modules. The check restricted to this fork audited 65,316 proof
declarations in 6,078 research modules. The original unrestricted
claim remains open.

## 2026-12-31, a finite family of three-hit tests

[One base and one child for each small prime](Dec31FRStar.md)
gives a Lean equivalence to representation. Each modulus asks for
three noncollinear hits with two bounded displacements. The children
must agree with the base modulo that base. The [last Lean theorem](Dec31FRCriterion.lean)
checks the reduction against the signed statement. Constructing
the finite family at every admissible level remains open.

The separate [finite tests](Dec31FRFinite.md) and
[sparse sets of moduli](Dec31FRSparse.md) are paper arguments.
See [the two classes of rational points](Dec31FRCost.md) for the
cost comparison and [the pencil](Dec31FRPencil.md) for the
construction. Its polynomial determinant was verified separately.
[The local obstruction](Dec30SCritLocal.md) gives a lower bound
on growth for a single prime tower with fixed multipliers.

The [quartic progression](Dec30VTNorm.md) is verified in Lean.
It has arbitrarily long windows of mixed rows passing prescribed
local tests, with a global lift of exactly the starting row.
This concerns only those specified rows at their respective levels.

The independent replay audited 67,990 proof declarations in 6,301
modules. The check restricted to this fork audited 65,470 proof
declarations in 6,093 research modules.

## 2026-12-31, shared coordinates and adaptive tests

[Two rows](Dec31Shared.md) and [their finite comparisons](Dec31Digits.md)
give paper criteria for a signed representation. Lean checks
[the obstruction at a pole](Dec31SHPole.lean) and
[the bound of three primes](Dec31SHMain.lean) under the stated
finite hypotheses. Constructing rows satisfying the comparisons
and both height requirements at every admissible level remains open.

The paper arguments on [prescribed moduli](Dec30SCritLogTests.md)
and [a fixed gain](Dec30SCritLogGain.md) allow
[separate rows](Dec30SCritLinked.md) with
[a single residue exclusion](Dec30SCritDigit.md).
See [the adaptive test](Dec31FRGame.md) for a different criterion,
using [the index argument](Dec31FRIndex.md) and
[the prime window](Dec31FRWindow.md). The
[common factor](Dec31FRTag.md) and [query bound](Dec31FRQuota.md)
handle omissions. The dynamical inputs and full reductions
have no combined Lean verification.

For a separate calculation on [the companion point](Dec31FRCompanion.md)
Lean checks the integral factorization and the smoothness argument
for the plane quartic.

The independent replay audited 68,075 proof declarations in 6,315
modules. The check restricted to this fork audited 65,555 proof
declarations in 6,107 research modules.

## 2026-12-31, prime divisors in five polynomial constructions

The [density argument](Dec30VTBan.md) gives a Lean obstruction to
recovering three cubes by the specified paths from five families.
It extends to [arbitrary divisions supported on fixed primes](Dec30VTRay.md)
with integral intermediate triples, even after allowing cube multiples
of the levels. The [extension to a bounded number of variable primes](Dec30VTCount.md)
is a paper argument. These restrictions on the paths leave other
representations of the levels open.

For two particular starting points there are also
[pointwise exclusions](Dec30VTCurve.md) for one or two substitutions.
The [exponent restrictions](Dec30VTExponents.md) separate the checked
cases of the Pell tests from the additional paper estimates.

The independent replay audited 68,330 proof declarations in 6,339
modules. The check restricted to this fork audited 65,810 proof
declarations in 6,131 research modules.

## 2026-12-31, one opening modulus and a second list

[The explicit two-batch criterion](Dec31AC.md) is equivalent
in Lean to signed three-cubes representation. One chooses the first
triple at a squarefree modulus, then handles any list of at most
the number of primes through the stated cutoff plus two.
The cutoff is linear in the logarithm of the scale. The height is
smaller than the four-thirds power by a factor of order the
four-thirds power of the logarithm.

The proof uses [finite reconstruction at arbitrary moduli](Dec31ACRead.lean),
[the prime-power test](Dec31ACPole.lean) and
[an explicit estimate for the product of primes](Dec31ACMass.lean).
[The final Lean theorem](Dec31ACCriterion.lean) states what remains
open. For each admissible integer, one needs the prescribed answers
at just one allowed scale.

The independent replay audited 68,575 proof declarations in 6,371
modules. The check restricted to this fork audited 66,055 proof
declarations in 6,163 research modules.
