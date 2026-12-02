# The two endpoint coefficients of a polynomial section

Suppose three polynomials over the rationals satisfy
\[
 P(T)^3+Q(T)^3+R(T)^3=T .
\]
Let \(k\) be their maximum degree and let \(v_k\) be the vector of the three coefficients of \(T^k\), including zeros. The constant vector equals \(u^3 v_k\) for some nonzero rational \(u\). In particular the same coordinate vanishes at zero and at the leading degree. This is Vaserstein’s Lemma 5 over the rationals. The Lean proof works for arbitrary \(k\). [Vaserstein, *Sums of cubes in polynomial rings*, p. 353](https://doi.org/10.1090/S0025-5718-1991-1052104-3) · [Lean endpoint theorem](PolynomialFlexAlignment.lean)

A useful intermediate statement holds over any field. If \(H\ne0\) divides \(T-V^3\), then \(H(0)/\operatorname{lc}(H)\) is a cube in the field. In the quotient by \(H\), the image of \(T\) is the cube of the image of \(V\). Its algebra norm is therefore a cube. The norm of the image of \(T\) equals \((-1)^{\deg H} H(0)/\operatorname{lc}(H)\), and the sign is itself a cube. This argument applies to reducible \(H\) and to repeated factors. [Lean norm lemma](PolynomialFlexNorm.lean)

Apply this lemma to \(H=P^2-PQ+Q^2\), a divisor of \(T-R^3\), and likewise to the other pairs. Fermat’s theorem for exponent three makes both endpoint vectors permutations of \((a,-a,0)\) for suitable nonzero rational scalars. A different vanishing coordinate at the two ends would make the quotient of two of the norm ratios equal to nine. Its valuation at three is two, so nine cannot be a rational cube. After aligning the vanishing coordinate, say \(R\), use the factor \(P+R\) of \(T-Q^3\). Its constant-to-leading ratio is precisely the scalar between the endpoint vectors. [Endpoint calculation](PolynomialFlexAlignment.lean)

The relevance to denominator cancellation comes from curves parametrized by \((P_i(t)/t)_{i=1}^3\) on a fixed three-cube surface. If each numerator is invariant under replacing \(t\) by \(\zeta_3t\), every exponent with nonzero coefficient is divisible by three. Writing \(P_i(t)=A_i(t^3)\) gives \(\sum_i A_i(S)^3=nS\). For \(n\ne0\), replacing \(S\) by \(T/n\) produces the polynomial section above. Conversely, a polynomial section gives the rational points \((P(nt^3)/t,Q(nt^3)/t,R(nt^3)/t)\) on every rational target and at every nonzero rational \(t\). The endpoint restrictions and this correspondence are conditional on the indicated polynomial or curve identity. Existence of such a polynomial section over the rationals remains open. [Rotation and converse](TwoPolePolynomialTwist.lean) · [Contraction and target cube classes](TwoPoleCubicTwists.lean) · [Application to curves and prime cancellation](failure_curves.md)

The repository checker rebuilds these results using the pinned dependencies.

```sh
bash research/SumOfThreeCubes.isSumOfThreeCubes_iff_mod_9/check_research_corpus.sh PolynomialFlexAlignment TwoPolePolynomialTwist
```
