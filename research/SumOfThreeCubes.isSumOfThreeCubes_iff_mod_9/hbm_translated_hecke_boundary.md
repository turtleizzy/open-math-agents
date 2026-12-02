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

The remaining analytical estimate for the Heath-Brown–Moroz sieve is a prime-ideal asymptotic with error uniform in growing finite moduli and archimedean frequencies. Reciprocal divergence for ordinary class characters gives neither that error term nor distribution in the required shrinking regions. The published argument invokes a zero-free region and controls a possible exceptional real zero. Its small-modulus input and the final sieve assembly remain open in this formalization. [Heath-Brown, Lemma 9.4](https://archive.ymsc.tsinghua.edu.cn/pacm_download/117/6604-11511_2006_Article_BF02392715.pdf) · [Heath-Brown–Moroz, Section 7](https://ora.ox.ac.uk/objects/uuid%3Ae1fc87e1-42f5-4827-9b1e-acbc13c8bc99/files/m55653d0698350e03b318cdbb5ef1eccc)

From this directory, these roots and their full transitive declaration audits can be reproduced with the pinned Lean toolchain.

```sh
bash check_research_corpus.sh HBMTranslatedHeckeDegreeOne HBMTranslatedHeckeClassBoundary HBMTranslatedHeckeUniformPrincipal
```
