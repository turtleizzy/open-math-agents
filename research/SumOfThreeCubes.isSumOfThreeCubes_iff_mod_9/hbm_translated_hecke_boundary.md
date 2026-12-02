# Prime ideals detected by an ordinary class character

Let $K$ be a number field, $N$ its absolute ideal norm and $\chi$ a nontrivial character of the ordinary ideal class group. The following sum over prime ideals diverges.

$$
\sum_{\substack{\mathfrak p\\N\mathfrak p\text{ a rational prime}\\
\chi([\mathfrak p])\ne1}}\frac1{N\mathfrak p}.
$$

These prime ideals have unbounded norm. For a character of order two this selects the entire nontrivial coset of its kernel. For order greater than two the sum includes all nonidentity images together. [Checked divergence and unboundedness](HBMTranslatedHeckeDegreeOne.lean)

For each ordinary class, the counting asymptotic in Mathlib and Abel summation give the same residue for its partial zeta function as the real variable $x$ decreases to one. Summing with character weights gives $(x-1)L(x,\chi)\to0$. The Euler product equals the sum over nonzero integral ideals. In the proof of that identity, a finite box of prime exponents contains any prescribed finite set of ideals once the prime set and exponent bound are large enough. The same identity holds with primes at a finite modulus omitted, for arbitrary unitary fractional-ideal characters in $\Re s>1$. [Partial residues](HBMTranslatedHeckeClassResidue.lean) · [Class cancellation](HBMTranslatedHeckeClassCancellation.lean) · [Exact Euler product](HBMTranslatedHeckeWeight.lean)

Two Euler products with prime coefficients bounded by one can differ in absolute value by a factor of at most $\exp(4\sum 1/N\mathfrak p)$ if this sum is finite over primes where the coefficients differ. Applying this to the principal character and $\chi$ would contradict the positive Dedekind residue if the exceptional primes had finite reciprocal mass. The higher residue degrees have finite reciprocal mass. For norm at most $X$, their count is at most $[K:\mathbb Q]\lfloor\sqrt X\rfloor$, and summation over intervals $[4^k,4^{k+1})$ gives convergence. [Euler comparison](HBMTranslatedHeckeEulerComparison.lean) · [Prime divergence](HBMTranslatedHeckePrimeDivergence.lean) · [Higher residue degrees](HBMTranslatedHeckeHigherDegrees.lean)

Two bounds apply throughout the Hecke Euler half-plane. The 3–4–1 inequality holds for every unitary fractional-ideal character, every modulus and every real frequency. For each $C>\operatorname{Res}_{s=1}\zeta_K(s)$ and $x>1$ sufficiently close to one, $(x-1)|L(x+iy)|\le C$ simultaneously for every $y$ and every choice of prime coefficients bounded by one. Together with the vanishing residue of $\chi^2$, they imply $|L(x,\chi)|/(x-1)\to\infty$ when $\chi^2\ne1$. This excludes a first-order zero along the real axis if such a continuation is given. [3–4–1 inequality](HBMTranslatedHeckePositivity.lean) · [Dedekind majorant](HBMTranslatedHeckePoleBound.lean) · [Boundary growth](HBMTranslatedHeckeClassBoundary.lean)

For the principal character, the degree-one prime sum $\sum_{N\mathfrak p\text{ prime}} (N\mathfrak p)^{-x}+\log(x-1)$ has a finite, explicit limit as $x\downarrow1$. Its first term comes from the logarithm of the Dedekind residue. Its other terms sum the convergent local logarithm remainders and the prime ideals of higher residue degree. The leading coefficient is uniform in a moving modulus. Set $x=1+e^{-H}$. For any choice of nonzero integral ideals $Q(H)$ with $NQ(H)\le e^{AH}$ for a fixed $A\ge0$, the sum over degree-one prime ideals coprime to $Q(H)$, divided by $H$, tends to one. The proof bounds the reciprocal mass omitted at the modulus by $O_{K,A}(\sqrt H)$. Setting $H=\log\log X$ permits $NQ(H)\le(\log X)^A$. [Abelian limit](HBMTranslatedHeckeDegreeOneMertens.lean) · [Uniform excluded-prime bound](HBMTranslatedHeckeModulusLoss.lean) · [Moving moduli](HBMTranslatedHeckeUniformPrincipal.lean)

For a nonprincipal finite residue character on $\mathcal O_K/q\mathcal O_K$, there is a power-saving estimate on the full generator lattice of any cubic class ideal $J$. In integral coordinates $v=e(x)$, let $F(v/Y)$ be bounded by one, supported in the unit box, and Lipschitz with constant $L$. Include a genuine field archimedean unit twist with parameters $t$. If the support is separated from zero by $\delta>0$ in every archimedean embedding, the absolute value of the sum over all $x\in J$ is at most
$$216qY^2\left(L+\delta^{-1}\sum_w |\lambda_w(t)|\,b_w\right),\qquad Y\ge q.$$
Here $b_w$ is the sum of absolute values of the embedding of the three ideal basis vectors, while $\lambda_w(t)$ is an explicit linear combination of the parameters in the Dirichlet-unit basis. Exact cancellation in the $q^3$ coefficient residue classes gives the factor $q/Y$ compared to a volume of order $Y^3$. This estimates all generators. [Character of the residue grid](HBMTranslatedHeckeResidueGrid.lean) · [Genuine angular estimate](HBMTranslatedHeckeAngularSaving.lean)

The continuous tent product in the logarithmic unit coordinates has total weight exactly equal to the size of the torsion subgroup on the complete fiber of generators of each actual ideal. For any finite set of ideals and arbitrary complex coefficients, this unfolds the ideal sum into the full generator-lattice sum with an exact multiplicity. Relating a given ideal norm weight to a compact generator test with controlled Lipschitz constant is a further requirement for applying the preceding estimate. [Unit-orbit identity](HBMTranslatedHeckeUnitOrbits.lean) · [Finite ideal-sum unfolding](HBMTranslatedHeckeOrbitUnfold.lean)

The character transfer in `HBMTranslatedHeckeAllRatios.character` holds for every nonzero generator of an ideal coprime to the modulus, including all its unit translates. The radial logarithm and the compact unit window together bound every archimedean logarithm, including the omitted place. The real coefficient map of every integral ideal basis is a linear equivalence onto Minkowski space. Thus a bound on all embedding norms controls the full coefficient box. These two uniform bounds are checked in `HBMTranslatedHeckeLogWindowBounds.places` and `HBMTranslatedHeckeMinkowskiChart.reverse_bound`.

For every nonprincipal residue character $\chi$ modulo $(q)$ with $q>1$, one genuine ideal Hecke character works simultaneously in all ideal classes. Fix an integral ideal $J$ in a cubic number field and an integral basis of $J$. Write $\mathcal C_J$ for its inverse ideal class, $T(v)=\max(0,1-|v|)$, and let $\nu_q(I)$ be zero on ideals sharing a factor with $(q)$ and equal to the induced unitary Hecke character elsewhere. For every real $Y\ge q$, the estimate is

$$
\left|\sum_{I\in\mathcal C_J}\nu_q(I)\,
T\!\left(\frac{\log(NJ\,NI)}{3}-\log Y\right)\right|
\le C_{K,J,\mathrm{basis}}\,qY^2.
$$

The property `HBMTranslatedHeckePositiveLift.Realizes` states the precise relation between the original character $\chi$, its bounded unit-frequency correction, and $\nu_q$ on all positive-norm generators in every class. In odd degree these generators have half the unit-orbit mass. The signed norm polynomial gives a Lipschitz cutoff selecting exactly this half on every annular lattice source. The weight has finite ideal support. The proof includes generators at non-coprime ideals through `HBMTranslatedHeckeRamifiedScalars.omitted`. The existence of a regular base in each class follows from the two-generator theorem for Dedekind ideals in `HBMTranslatedHeckeRegularBase.exists_regular`. The estimate sums over all integral ideals in the specified class. Its Mellin transform at $-3s$ is holomorphic for $\Re(s)>2/3$, as verified in `HBMTranslatedHeckeAllClassUniform.simultaneous`. An identity relating that transform to the ideal L-series and a zero-free region are additional steps toward a count over prime ideals.

The remaining analytical estimate for the Heath-Brown–Moroz sieve is a prime-ideal asymptotic with error uniform in growing finite moduli and archimedean frequencies. Reciprocal divergence for ordinary class characters gives neither that error term nor distribution in the required shrinking regions. The published argument invokes a zero-free region and controls a possible exceptional real zero. Its small-modulus input and the final sieve assembly remain open in this formalization. [Heath-Brown, Lemma 9.4](https://archive.ymsc.tsinghua.edu.cn/pacm_download/117/6604-11511_2006_Article_BF02392715.pdf) · [Heath-Brown–Moroz, Section 7](https://ora.ox.ac.uk/objects/uuid%3Ae1fc87e1-42f5-4827-9b1e-acbc13c8bc99/files/m55653d0698350e03b318cdbb5ef1eccc)

From this directory, these roots and their full transitive declaration audits can be reproduced with the pinned Lean toolchain.

```sh
bash check_research_corpus.sh HBMTranslatedHeckeDegreeOne HBMTranslatedHeckeClassBoundary HBMTranslatedHeckeUniformPrincipal HBMTranslatedHeckeAllClassUniform
```
