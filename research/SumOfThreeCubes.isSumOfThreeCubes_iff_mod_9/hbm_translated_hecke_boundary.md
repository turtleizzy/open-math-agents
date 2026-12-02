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

The property `HBMTranslatedHeckePositiveLift.Realizes` states the precise relation between the original character $\chi$, its bounded unit-frequency correction, and $\nu_q$ on all positive-norm generators in every class. In odd degree these generators have half the unit-orbit mass. The signed norm polynomial gives a Lipschitz cutoff selecting exactly this half on every annular lattice source. The weight has finite ideal support. The proof includes generators at non-coprime ideals through `HBMTranslatedHeckeRamifiedScalars.omitted`. The existence of a regular base in each class follows from the two-generator theorem for Dedekind ideals in `HBMTranslatedHeckeRegularBase.exists_regular`. The estimate sums over all integral ideals in the specified class. Its Mellin transform at $-3s$ is holomorphic for $\Re(s)>2/3$, as verified in `HBMTranslatedHeckeAllClassUniform.simultaneous`. The Mellin multiplier $(e^z+e^{-z}-2)/z^2$ is nonzero for $\Re(z)\ne0$. The checked interchange of the integral and ideal sum identifies the normalized transform with the actual ideal-class Dirichlet series for $\Re(s)>1$. Summing over the finite class group yields a holomorphic continuation of the genuine imprimitive prime-ideal Euler product to $\Re(s)>2/3$ in `HBMTranslatedHeckeGlobalContinuation.continuation_of_nonprincipal`.

For $\chi^2\ne1$, `HBMTranslatedHeckeLineNonvanishing.nonzero` proves that the continued Euler product is nonzero at $s=1+iy$ for every real $y$. The statement covers every lift satisfying the positive-generator identity. Squaring this identity gives a compatible lift of $\chi^2$. The Euler-product inequality with exponents $3,4,1$, the Dedekind zeta residue estimate, and the continuation for each of these lifts imply nonvanishing. This conclusion holds at every height on the line.

For every compatible unit-frequency vector $t$, every ordinary-class twist and every $3/4\leq\Re(s)\leq2$, the continuation satisfies $|L(s)|\leq B_Kq(1+\|t\|)|s|^2$. Integer shifts of $t$ and all ordinary-class characters occur through compatible ideal characters. At a disk center $5/4+iy$, an inverse Dedekind zeta bound gives a positive lower bound for $|L|$ depending only on $K$. Write $P=q(1+\|t\|)(2+|y|)^2$. Jensen's formula bounds the number of zeros within $3/8$ of the center, counted with multiplicity, by $\log(A_KP)/\log(4/3)$. [Uniform frequency bound](HBMTranslatedHeckeFrequencyGrowth.lean) · [Integer harmonics](HBMTranslatedHeckeIntegerHarmonics.lean) · [Class harmonics](HBMTranslatedHeckeClassHarmonics.lean) · [Euler-product lower bound](HBMTranslatedHeckeEulerCenter.lean) · [Full-frequency zero count](HBMTranslatedHeckeFullModeJensen.lean)

For every cubic field $K$, there is $\kappa_K>0$ such that every compatible lift of a finite character $\chi$ with $\chi^2\ne1$ has $L(\beta+iy)\ne0$ whenever $\beta\geq1-\kappa_K/P^5$. Schwarz's lemma at a hypothesized zero controls the first-power twist at $1+\kappa_K/P^5+iy$. The uniform growth estimate bounds the squared twist. The Dedekind residue bounds the principal factor, and the Euler product inequality with exponents $3,4,1$ gives a contradiction. [Power-width zero-free region](HBMTranslatedHeckeEffectiveWidth.lean)

A second proof gives the logarithmic width needed for nonquadratic finite characters. For the same $P$, there is a field constant $c_K>0$ such that
$$
 L(\beta+iy,\nu)\ne0\qquad\text{whenever}\qquad
 \beta\geq1-\frac{c_K}{1+\log P},\quad\chi^2\ne1.
$$
The disk about $5/4+iy$ has radius $1/2$. The exact divisor of its inner disk of radius $3/8$ determines a polynomial consisting of all its zeros with multiplicities. Its quotient into $L$ is holomorphic across the outer disk and zero-free in the inner disk. Jensen bounds the degree, and Borel–Carathéodory bounds the logarithmic derivative of the quotient by a constant times $1+\log P$. The Euler half-plane places every zero on the same side of two real translates of $iy$. A hypothesized zero at $\beta+iy$ with $1-\eta/16\leq\beta\leq1$ therefore reduces the two-point comparison between $1+\eta+iy$ and $1+4\eta+iy$ by at least the multiplicative factor $17/64$. The weighted $3,4,1$ product decreases with the real argument. Removing Euler factors can only decrease the principal real ratio, which is controlled by the Dedekind residue. These inequalities contradict the claimed zero for a suitable $\eta$ of order $1/(1+\log P)$. [Logarithmic zero-free region](HBMTranslatedHeckeLogWidth.lean) · [Analytic factor and its bounds](HBMTranslatedHeckeLandauEstimate.lean) · [Euler monotonicity](HBMTranslatedHeckeEulerTwoPoint.lean) · [Principal ratio](HBMTranslatedHeckePrincipalComparison.lean)

The verified logarithmic derivative obeys $|L'/L(\beta+iy)|\leq C_K(1+\log P)^2$ throughout a slightly narrower strip from $\Re(s)=1-c'_K/(1+\log P)$ to $1+1/32$. On the right half-plane the logarithmic derivative equals its absolutely convergent von Mangoldt series over actual prime-ideal powers. Mellin inversion for the log-tent and Cauchy's theorem on a finite rectangle give a smoothed prime-ideal-power theorem. Specifically, put $X=e^{H^2}$ and $a(\mathfrak p)=\nu(\mathfrak p)$ away from the modulus, taking zero at omitted primes. For all sufficiently large $H$ with $q(1+\|t\|)\leq e^H$, uniformly in the character and all compatible harmonics,
$$
 \left|\sum_{\mathfrak p}\sum_{j\geq1}
 \log N\mathfrak p\,a(\mathfrak p)^j
 \max\!\left(0,1-\left|\log\!\frac{(N\mathfrak p)^j}{X}\right|\right)\right|
 \leq B_K X e^{-c_K H},\qquad \chi^2\ne1.
$$
The proof uses the vertical line $1+1/H^2$, truncates at height $e^H$, and moves the bounded part of that line into the zero-free strip. The tail estimate, the prime-power expansion and Mellin inversion are all included in the checked theorem. [Uniform smoothed prime-ideal-power bound](HBMTranslatedHeckeNonquadraticPrimePNT.lean) · [Full contour estimate](HBMTranslatedHeckePerronEstimate.lean) · [Smoothed Perron inversion](HBMTranslatedHeckeSmoothedPerron.lean) · [Von Mangoldt coefficients](HBMTranslatedHeckeVonMangoldt.lean) · [Logarithmic derivative on the contour](HBMTranslatedHeckeContourBound.lean)

The smoothing can be removed with the same order of error. For $0<b\le1$ the weight $G_b(v)=(1+b-v)_+-(1-v)_+$ equals $b$ for $v\le1$ and vanishes for $v\ge1+b$. Its Mellin transform is $((1+b)^{s+1}-1)/(s(s+1))$ and its vertical bound is uniform in $b$. At any integer height $m$, at most $[K:\mathbb Q]$ pairs $(\mathfrak p,j)$ satisfy $(N\mathfrak p)^j=m$. Indeed, $m$ determines the underlying rational prime, and each prime ideal above it determines $j$. The resulting interval estimate permits $b=e^{-d_K H}$. All higher powers and higher residue degrees together contribute $O_K(\sqrt X\log X)$. Under the same nonquadratic, frequency and modulus hypotheses, the unsmoothed degree-one sum satisfies
$$
 \left|\sum_{\substack{N\mathfrak p\le X\\N\mathfrak p\text{ rational prime}}}
 \log N\mathfrak p\,a(\mathfrak p)\right|\le B_K X e^{-c_K\sqrt{\log X}}.
$$
The constants can differ from those in the log-tent estimate. [Sharp prime ideals of prime norm](HBMTranslatedHeckeSharpDegreeOne.lean) · [Sharp prime-ideal powers](HBMTranslatedHeckeSharpPrimePNT.lean) · [Finite transition bound](HBMTranslatedHeckeSharpTransfer.lean) · [Power multiplicities](HBMTranslatedHeckePowerFiber.lean) · [Cutoff transform](HBMTranslatedHeckeSharpWeight.lean) · [Uniform test-function theorem](HBMTranslatedHeckeTestPrimePNT.lean)

For two real ideal characters $u^2=v^2=1$ of the same modulus $q$, suppose their finite parts $\chi,\psi$ and the product $\chi\psi$ are nonprincipal. Let $t,w$ be compatible frequency vectors. At most one of $L(s,u),L(s,v)$ has a real zero in
$$
 \beta\geq 1-\frac{c_K}{1+\log\!\left(4q(1+\|t\|+\|w\|)\right)}.
$$
In particular this applies to distinct nontrivial quadratic finite parts. At an unramified prime, the four local factors belonging to $1,u,v,uv$ multiply to $(1-a)^{-4}$ or $(1-a^2)^{-2}$ with $a=(N\mathfrak p)^{-s}$. Their product decreases for real $s>1$. Two hypothetical zeros would decrease the two individual ratios enough to contradict this monotonicity and the known principal pole ratio. This result allows one exceptional real character. The statement compares characters at a common modulus and does not assert uniqueness of a zero of a given $L$-function. [Same-modulus Landau–Page bound](HBMTranslatedHeckeLandauPage.lean) · [Four-character Euler product](HBMTranslatedHeckeQuadraticEuler.lean) · [Product of character realizations](HBMTranslatedHeckeMultiplyLift.lean)

For the principal character, each cubic ideal class has a radial count $M_JY^3+O_J(Y^2)$ for $Y\ge1$. The estimate follows by unfolding the unit orbits and integrating the test function over cubic lattice cells. Subtraction of $M_JY^3\mathbf1_{Y>1}$ exhibits the pole explicitly. Summing over classes gives a holomorphic function $Z_K$ on $\Re s>2/3$. On $\Re s>1$ it equals $(s-1)\zeta_K(s)$, and $Z_K(1)$ equals Mathlib’s positive Dedekind zeta residue. [Cubic class volume and error](HBMTranslatedHeckePrincipalClassVolume.lean) · [Pole subtraction](HBMTranslatedHeckePrincipalPoleMellin.lean) · [Dedekind continuation and residue](HBMTranslatedHeckeDedekindContinuation.lean)

For every nonzero ideal modulus $Q$, multiplication by the finite factors $1-(N\mathfrak p)^{-s}$ for $\mathfrak p\mid Q$ gives $Z_{K,Q}$, the pole-cleared omitted Euler product. It satisfies $|Z_{K,Q}(s)|\le C_K NQ(1+|s|)^3$ on $3/4\le\Re s\le2$ and has no zeros on $\Re s=1$. For a real ideal character with nonprincipal finite part, the associated $L$-function is nonzero at $1+iy$ for every $y\ne0$. [Omitted Euler product and uniform strip growth](HBMTranslatedHeckePrincipalOmittedContinuation.lean) · [Boundary nonvanishing](HBMTranslatedHeckeRealLine.lean)

The principal case also has a zero-free region at every height, with a field-only constant independent of the ideal modulus:
$$
 Z_{K,Q}(\beta+iy)\ne0\qquad\text{for}\qquad
 \beta\ge1-\frac{c_K}{1+\log((3+|y|)^3)}.
$$
For an ideal character $\nu$ with $\nu^2=1$ and nonprincipal finite part at $Q=(q)$, put
$$
 P=\max\bigl(q(1+\|t\|)(2+|y|)^2,\;NQ(3+|y|)^3\bigr).
$$
The entire region $\beta\ge1-c_K/(1+\log P)$ contains at most one zero of the associated $L$-function. Such a zero is real and has meromorphic order exactly one. The outer-height estimate follows from the three-factor Euler inequality. In a neighborhood of the real point the product of the principal factor and the real character factor decreases horizontally. Two nearby zeros, counted with multiplicity, would make this product increase, since each contributes a factor at most $1/3$ to the horizontal norm ratio. Complex conjugation preserves the genuine continuation and the region, forcing a unique zero to be real. The same-modulus result above restricts simultaneous exceptional finite parts. [Principal zero-free region](HBMTranslatedHeckePrincipalZeroFree.lean) · [Real and simple exceptional-zero alternative](HBMTranslatedHeckeRealExceptionalAlternative.lean) · [Count with multiplicity](HBMTranslatedHeckeSingleExceptional.lean) · [Conjugation](HBMTranslatedHeckeGlobalConjugation.lean)

For the principal ideal character, the sharp degree-one prime sum has a main term with a de la Vallée Poussin error. There are field constants $B,c>0$ and $H_0\ge1$ such that for every $H\ge H_0$, every nonzero integral ideal $Q$ with $NQ\le e^H$, and $X=e^{H^2}$,
$$
 \left|\sum_{\substack{NP\le X,\;NP\ {\rm prime}\\P\nmid Q}} \log NP-X\right|\le B X e^{-cH}.
$$
The prime-ideal-power count satisfies the same estimate with field-dependent constants. A shrinking ramp of width $b$ has exact pole contribution $b((1+b/2)X-1)$ on the initial Perron line. After removing this term, the zero-free region for the regularized imprimitive Dedekind product permits a contour shift with bounds uniform in both the width and the modulus. [Degree-one prime count](HBMTranslatedHeckePrincipalSharpDegreeOne.lean) · [Prime-ideal powers](HBMTranslatedHeckePrincipalSharpPNT.lean) · [Principal pole integral](HBMTranslatedHeckePoleInversion.lean) · [Contour estimate](HBMTranslatedHeckePrincipalTestEstimate.lean)

A single global generator estimate now covers compatible finite characters of every order, ordinary class characters and unit harmonics. Let $a$ be the imprimitive ideal character, with Euler factors outside $(q)$, and let $H_Y(I)$ be the compact logarithmic tent centered at $(NI)^{1/3}=Y$. If one Euler factor differs from the corresponding principal factor, the global ideal sum satisfies
$$
 \left|\sum_I a(I) H_Y(I)\right|\le C_K\,q(1+\|t\|)Y^2
 \qquad (Y>0).
$$
For each ideal class, restrictions on the actual generator lattice have a cubic volume term equal to the archimedean integral times the exact finite mean. Restricting to generators divisible by an auxiliary ideal $A$ with $(NA,q)=1$ divides that mean by $NA$. Rescaling the class windows by $(NJ)^{1/3}$ gives a common norm window. Multiplication by $A$ then takes the global count exactly to $a(A)$ times the count at $Y/(NA)^{1/3}$. A nonprincipal Euler factor supplies $A$ with $a(A)\ne1$, so uniqueness of the global cubic term forces it to vanish. The remaining bound is independent of the detecting ideal. The Mellin transform of this common window, with its explicit normalization, equals the genuine Euler product on $\Re s>1$. [Global harmonic saving](HBMTranslatedHeckeGlobalHarmonicSaving.lean) · [Euler-factor detector](HBMTranslatedHeckePrimeHarmonicDetector.lean) · [Uniform class volumes](HBMTranslatedHeckeFilteredClassVolume.lean) · [Global rescaling](HBMTranslatedHeckeGlobalRadialDilation.lean) · [Mellin identity](HBMTranslatedHeckeGlobalHarmonicMellin.lean)

For every compatible cubic-field Euler product whose prime-factor function differs from the imprimitive principal one, this saving gives a holomorphic continuation to $\Re s>2/3$. On $3/4\le\Re s\le2$, the continuation satisfies
$$
 |L(s)|\le B_K q(1+\|t\|)|s|^2 .
$$
Both the continuation and the strip estimate permit principal and quadratic finite components. The criterion applies directly to the actual Euler factors. [Complete harmonic continuation and growth](HBMTranslatedHeckeFullHarmonicContinuation.lean)

If the squared Euler-factor function differs from the imprimitive principal one, the continued $L$-function is zero-free throughout
$$
 \Re s\ \ge\ 1-\frac{\kappa_K}{1+\log\!\big(q(1+\|t\|)(2+|\Im s|)^2\big)} .
$$
The constant is uniform across all compatible angular and ideal-class frequencies, including those whose finite component has order one or two. The proof applies the two-point Euler inequality to the actual character and its square, with their global analytic continuations. [Full logarithmic zero-free region](HBMTranslatedHeckeFullLogWidth.lean)

For these same characters, the logarithmic derivative bound and a contour shift give a sharp prime-ideal theorem. If $H\ge H_0(K)$, $q(1+\|t\|)\le e^H$ and $X=e^{H^2}$, then
$$
 \left|\sum_{\substack{NP\le X,\;NP\ {\rm prime}\\P\nmid(q)}}a(P)\log NP\right|\le B_K X e^{-c_KH}.
$$
The analogous statement holds with all prime-ideal powers. On every interval $(X,Z]$ with $X\le Z\le 2X$, the principal sum has main term $Z-X$, and the harmonic sum has main term zero, with a uniform $O_K(Xe^{-c_K H})$ error in each case. All angular and class frequencies satisfying the actual squared-Euler-factor criterion use the same field constants. [Uniform short intervals](HBMTranslatedHeckeFullSharpAnnulus.lean) · [Degree-one harmonic prime count](HBMTranslatedHeckeFullSharpDegreeOne.lean) · [Harmonic prime-ideal powers](HBMTranslatedHeckeFullSharpPNT.lean)

Every nonzero logarithmic frequency gives a character with nonprincipal squared Euler factors. For an initial compatible finite lift with $0\le t_i<1$, every nonzero integral Fourier mode $k$ therefore has the degree-one prime estimate above with shifted frequency $t+k$, uniformly when $q(1+\|t+k\|)\le e^H$. To certify nontriviality, one prescribes an open direction in the real Minkowski space and approximates it by generators congruent to $1$ modulo $q$. Squaring the generator makes its norm positive without forcing the archimedean phase to be a root of unity. The coordinates here come from the logarithms of archimedean absolute values in the Dirichlet unit basis. A totally real cubic field has two such coordinates. A cubic field with a complex place has one, and the argument of that complex embedding requires a separate character. [Integral annulus modes](HBMTranslatedHeckeIntegralModePNT.lean) · [Logarithmic nonprincipality](HBMTranslatedHeckeAngularPrincipalCriterion.lean) · [Generator phase realization](HBMTranslatedHeckeArchPhaseSource.lean)

For two distinct unit-log coordinates the extensions can be chosen coherently. Choose one ideal character for each coordinate. The product of their integer powers realizes the joint character for every $(j,k)\in\mathbf Z^2$. The Fourier coefficient of the degree-one prime annulus in these two circle coordinates equals the sharp annulus sum for the corresponding single ideal-character twist. [Joint ideal characters](HBMTranslatedHeckeJointHarmonics.lean) · [Exact annulus Fourier spectrum](HBMTranslatedHeckePrimeAngles.lean)

This yields an actual shrinking-window estimate for the two independent unit-log coordinates of a totally real cubic field. Let $S$ be the degree-one prime sum over $(X,Z]$ for any compatible normalized finite lift, let $w_P=a(P)\log NP$ be its summands, and let $S_{\delta,A,C}$ weight each prime by the product of two periodic triangular windows of width $0<\delta\le1/2$ centered at any prescribed phases. If $H\ge H_0$, $X=e^{H^2}$, $X\le Z\le2X$, $M\ge1$ and $q(M+2)\le e^H$, then
$$
 |S_{\delta,A,C}-\delta^2S|
 \le B_KX e^{-c_K H}
    +\frac{4}{\delta\pi^2 M}\sum_{X<NP\le Z}|w_P|.
$$
The centering and both Fourier parameters use a single fixed choice of ideal characters. This identifies the whole localization error independently of the zero-frequency sum, even when that sum comes from a real character. [Two-angle prime localization](HBMTranslatedHeckePrimeLocalization.lean)

As an arithmetic consequence of the two checked estimates, the absolute mass in the error is $O_K(X)$. Indeed $|w_P|\le\log NP$, and the principal result for the unit ideal bounds the total over the annulus. For example, taking $M=\lfloor e^{H/2}\rfloor$, $q\le e^{H/3}$ and $\delta\ge e^{-H/4}$ at sufficiently large $H$ bounds the error by $O_K(Xe^{-c'_K H})$ with $c'_K=\min(c_K,1/4)$. This choice of parameters is a written corollary. The Lean statement retains the exact truncation term displayed above.

The remaining analytical requirements include a quantitative prime sum with the potential quadratic exceptional zero accounted for, and matching the remaining geometric angular variables of the source, including the complex argument in mixed signature. Reciprocal divergence for ordinary class characters does not give the required error term. The published argument invokes a zero-free region and controls a possible exceptional real zero. Its small-modulus input and the final sieve assembly remain open in this formalization. [Heath-Brown, Lemma 9.4](https://archive.ymsc.tsinghua.edu.cn/pacm_download/117/6604-11511_2006_Article_BF02392715.pdf) · [Heath-Brown–Moroz, Section 7](https://ora.ox.ac.uk/objects/uuid%3Ae1fc87e1-42f5-4827-9b1e-acbc13c8bc99/files/m55653d0698350e03b318cdbb5ef1eccc)

From this directory, these roots and their full transitive declaration audits can be reproduced with the pinned Lean toolchain.

```sh
bash check_research_corpus.sh HBMTranslatedHeckeDegreeOne HBMTranslatedHeckeClassBoundary HBMTranslatedHeckeUniformPrincipal HBMTranslatedHeckeSharpDegreeOne HBMTranslatedHeckePrimeLocalization HBMTranslatedHeckeLandauPage HBMTranslatedHeckePrincipalZeroFree HBMTranslatedHeckeRealExceptionalAlternative HBMTranslatedHeckeClassHarmonics HBMTranslatedHeckeFullModeJensen
```
