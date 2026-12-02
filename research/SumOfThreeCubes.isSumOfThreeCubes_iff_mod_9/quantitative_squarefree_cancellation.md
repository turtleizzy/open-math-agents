# A polynomial height window for a single prime cancellation

Fix an integral binary cubic $F$ irreducible over $\mathbb Q$, whose two endpoint coefficients are coprime and whose leading coefficient is nonzero. For all sufficiently large $Y$, put $X=\lceil Y^{14}\rceil$. There are
\[
 \gg_F X^2/(\log Y)^3
\]
coprime pairs $X\le u,v<2X$ for which $|F(u,v)|$ is squarefree and every prime divisor exceeds $Y$. These values have at most 42 prime factors. The form controls the implied constant and the threshold. The exponent 14 is absolute.

## A lower sieve in the square

Write $\rho(p)=\#\{(u,v)\bmod p:F(u,v)=0\}$ and $g(p)=\rho(p)/p^2$. The nonzero cubic modulo $p$ has at most three projective roots, counting a possible root at infinity. Thus $\rho(p)\le1+3(p-1)\le3p$. The endpoint assumption gives $g(p)<1$ even for the smallest primes. Extend $\rho,g$ multiplicatively to squarefree integers by CRT. Counting each residue class in the square gives
\[
 A_d=\#\{X\le u,v<2X:d\mid F(u,v)\}
 = X^2 g(d)+ O\big(\rho(d)(X/d+1)\big).
\]

Lean verifies CRT multiplicativity, both bounds on $\rho(p)$, and the explicit bound $|A_d-X^2g(d)|\le\rho(d)(2X/d+1)$ for every positive $d$. [Local densities](SquarefreeCubicDensities.lean) · [Integer-box distribution](SquarefreeCubicDistribution.lean)

Choose a sufficiently large fixed $P_0$. For $p>P_0$, use the disjoint blocks
\[
 {\cal P}_j=\{p>P_0:Y^{2^{-j-1}}<p\le Y^{2^{-j}}\},\qquad j\ge0.
\]
Mertens' estimate $\sum_{p\le t}1/p=\log\log t+C+O(1/\log t)$ gives $\lambda_j=\sum_{p\in{\cal P}_j}g(p)\le2.1$, since $3\log2<2.1$. For a clipped last block use the interval $(P_0,P_0^2]$. Increasing $P_0$ gives $\prod_{{\cal P}_j}(1-g(p))\ge e^{-2.11}$, by $-\log(1-g)\le g/(1-3/P_0)$. Include the primes below the cutoff by exact inclusion-exclusion. [Elementary proof of the reciprocal-prime estimate](https://web.williams.edu/Mathematics/lg5/mertens.pdf)

In each block put $r_j=6+2\lfloor j/3\rfloor$. Let $E_{j,s}$ be the elementary symmetric function of degree $s$ in the indicators $[p\mid F(u,v)]$ of that block. The even Bonferroni polynomial $U_j=\sum_{s=0}^{r_j}(-1)^s E_{j,s}$ bounds the indicator $I_j$ of survival from above. The odd truncation $L_j=U_j-E_{j,r_j+1}$ bounds it from below. In particular $U_j\ge I_j\ge0$. Telescoping the products gives the pointwise bound
\[
 \prod_j I_j \ \ge\ W:=\prod_j U_j-\sum_j E_{j,r_j+1}\prod_{i\ne j}U_i .
\]
Use only nonempty blocks. Multiply by the exact nonnegative indicator for survival at every $p\le P_0$.

Temporarily regard the divisibility indicators as independent Bernoulli variables of means $g(p)$. Then $\mathbb E[U_j]\ge\mathbb E[I_j]\ge e^{-2.11}$ and $\mathbb E[E_{j,s}]\le\lambda_j^s/s!$. The sum of the ratios $\mathbb E[E_{j,r_j+1}]/\mathbb E[U_j]$ is less than $0.95$. Indeed an upper bound is
\[
 3e^{2.11}\frac{2.1^7}{7!}\frac1{1-2.1^2/(8\cdot9)}<0.95.
\]
There are at most three blocks for each truncation, and successive factorial terms have ratio at most $2.1^2/(8\cdot9)$. Independence across blocks gives expected lower weight at least $0.05\prod_{p\le Y}(1-g(p))$. This product is $\gg_F(\log Y)^{-3}$, by $g(p)\le3/p$, Mertens' estimate, and convergence of $\sum g(p)^2$. Lean verifies both the required $2.1$ bound on each block and this lower bound for the large-prime product. The source imports the original `PrimeNumberTheoremAnd.IEANTN.Mertens` at commit `0f15a38c619298b5cd786d39a84dd4bb8997324c`, using the project-pinned Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. [Checked Mertens application](SquarefreeMertensReference.lean) · [Upstream Mertens proof](https://github.com/kimihiro64/PrimeNumberTheoremAnd/blob/0f15a38c619298b5cd786d39a84dd4bb8997324c/PrimeNumberTheoremAnd/IEANTN/Mertens.lean)

Expand the weight into squarefree divisors $d$. Each coefficient has magnitude at most one. In the product of even truncations every block contributes at most its truncation degree. In a correction term exactly one block contributes one more prime than its truncation degree, which determines the unique correction term. The cruder $O(\log\log Y)$ bound also suffices below. Lean checks the coefficient bound and its support alternatives for arbitrary finite blocks. [Coefficient bound](SquarefreeSieveCoefficients.lean) · [Partition expansion](SquarefreeSievePartition.lean) · [Boolean and independent-model evaluations](SquarefreeSieveWeight.lean) All such $d$ are bounded by
\[
 Q=C_{P_0}Y^{1+\sum_{j\ge0}r_j2^{-j}}
   =C_{P_0}Y^{13+4/7},
 \qquad C_{P_0}=\prod_{p\le P_0}p .
\]
Only one block contributes an extra factor bounded by $Y$ in a correction term. The displayed sum uses $\sum_{j\ge0}\lfloor j/3\rfloor2^{-j}=2/7$. For each $\epsilon>0$, $\rho(d)\le d\,3^{\omega(d)}\ll_\epsilon d^{1+\epsilon}$ by splitting primes at $3^{1/\epsilon}$. The total absolute discrepancy in replacing $A_d$ by $X^2g(d)$ is therefore
\[
 O_\epsilon\big((\log\log Y)(XQ^{1+\epsilon}+Q^{2+\epsilon})\big)
     =o\big(X^2/(\log Y)^3\big)
\]
at $X=\lceil Y^{14}\rceil$, for example with $\epsilon=1/100$. Lean proves the finite estimate $Q\,3^{3^e}V(2X+Q)$ for the absolute discrepancy of any weight with coefficients bounded by one, supported on moduli at most $Q\le V^e$, for positive integers $e$. This estimate applies to the original integer box and its actual divisibility indicators. [Prime-support arithmetic](SquarefreeSieveModuli.lean) · [Integer-grid moments](SquarefreeCubicMoments.lean) · [Total weighted error](SquarefreeCubicWeightedError.lean)

## The squarefree condition

Any common prime divisor $p$ of a surviving pair exceeds $Y$, since it divides $F(u,v)$. The number of nonprimitive survivors is at most $\sum_{Y<p<2X}\lfloor2X/p\rfloor^2=O(X^2/Y)$. Irreducibility gives $F(u,v)\ne0$ for each positive primitive pair. If $p^2\mid F(u,v)$ then $p\ll_F X^{3/2}$. For $Y$ above the fixed bad primes, such a pair lies in one of at most three slope classes modulo $p^2$. In each class distinct primitive fractions $u/v$ differ by at least $p^2/(4X^2)$, since $p^2$ divides their cross determinant. There are at most $1+8X^2/p^2$ such pairs in the square per class. Summing over $Y<p\ll_F X^{3/2}$ costs $O_F(X^2/Y+X^{3/2})$. Both removals fit in the error budget. Finally $|F(u,v)|\ll_F X^3\ll_F Y^{42}$. Its prime factors exceed $Y$, so it has at most 42 of them for sufficiently large $Y$. [Slope roots](SquarefreeCubicLocalRoots.lean) · [Primitive-fraction spacing](SquarefreeCubicSpacing.lean)

## Application to a fixed three-cube target

For a fixed admissible unrepresented $n$, choose the tangent cubic pencil from the bounded-family theorem. Take $Y>\max(3,|n|,|R|)$ where $R\ne0$ is its resultant bound. The sieve gives an exact positive denominator $D_0$, squarefree, with at most 42 primes, all above $Y$. Every numerator is coprime to $D_0$. Choose a least divisor $D\mid D_0$ for which $D^3n$ is represented. Then $D>1$. Let $p$ be its largest prime and $q=D/p$. The target $m=q^3n$ is unrepresented although $p^3m$ is represented. The integer $q$ is squarefree, coprime to $n$, and has at most 41 prime factors, all strictly between $Y$ and $p$. In particular
\[
  0<|m|<p^{124},\qquad
  \ell<p\quad\hbox{for every prime divisor }\ell\mid m .
\]
Here $|n|<p$ and $q\le p^{41}$. Increasing $Y$ also gives infinitely many such obstructions with pairwise disjoint denominator supports. Conversely, if the conjecture holds then every sufficiently large good prime cancels, by the necessary modulo-nine condition. Thus the original conjecture is equivalent, in ordinary mathematics, to the existence of a threshold beyond which cancellation holds for the indicated largest primes and lower targets of size $<p^{124}$. At a fixed admissible $n$, it suffices to cancel only on this cube class with at most 41 additional prime factors.

Lean verifies the 42-prime denominator census and the height-124 equivalence end to end. The checked proof selects a sequence of nested prime blocks with $Y=Z^7$ and $X=Z^{98}$ for unbounded $Z$. Its lower bound for the actual rough grid is $\kappa Z^{196}/(\log Y)^3-O(Z^{195})$ with fixed $\kappa>0$. Lean also verifies the removal of common factors and large squares before counting the prime factors. The stronger asymptotic in the opening paragraph for every sufficiently large real $Y$ is proved on paper. The theorem needed for the equivalence uses the unbounded sequence. [Prime-block construction](SquarefreeSieveLayers.lean) · [Bound for the genuine grid](SquarefreeSieveTowerBound.lean) · [Large-square removal](SquarefreeRoughTail.lean) · [42-factor cubic values](SquarefreeAlmostPrimeCubics.lean) · [Unconditional three-cubes endpoints](SquarefreeBoundedCancellationTheorem.lean)

The two final Lean declarations are `ThreeCubesResearch.SquarefreeCubicApplication.bounded_census_42` and `ThreeCubesResearch.SquarefreeCubicApplication.height_124_equivalence`. Both depend on `propext`, `Classical.choice`, and `Quot.sound`. From the research directory, `BV_PROJECT=/path/to/pinned/BombieriVinogradov ./check_squarefree_window.sh` recompiles the unmodified upstream Mertens proof and the entire local import closure. The script uses the existing pinned checkout and installed Lake dependencies offline. The remaining mathematical implication asks for an integer representation of $m$ given one of $p^3m$ under the specified prime and height conditions. [Cold source and axiom replay](check_squarefree_window.sh) · [Cancellation window](SquarefreeCancellationWindow.lean) · [Fixed-target obstructions](SquarefreeMinimalObstructions.lean)
