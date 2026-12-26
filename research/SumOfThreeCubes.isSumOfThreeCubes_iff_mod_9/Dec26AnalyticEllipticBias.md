# A positive elliptic prime bias on a fibre with a forced denominator two

Let \(D>1\) be odd, squarefree, congruent to 7 modulo nine, with every prime divisor congruent to 2 modulo three. There are infinitely many such \(D\), for instance \(D=5q\) with primes \(q\ne5\) congruent to 5 modulo nine. Set \(n=(1-D^2)/4\). This is an integer congruent to 6 modulo nine. On the plane \(x+y=1\) at this prescribed level:

* There are integral solutions over every \(\mathbb Z_p\) and real solutions.
* Every affine rational point has a pole at two in at least one coordinate. This conclusion requires no analytic or rank hypothesis.
* The root number is \(-1\). With the rank equality in the December 19, 2026 preprint, the fibre has positive odd rational rank, so it has infinitely many rational points subject to the stated pole.
* With the elliptic Riemann hypothesis in the same preprint collection, a complete prime sum testing the square discriminant has a strictly **positive** cumulative bias of at least \(\tfrac12\log\log X+O_D(1)\) outside a set of finite logarithmic measure. This sign can therefore occur while the integral count on that fibre is exactly zero.

For example, take D=565=5·113. The level −79,806 has the ordinary integer point (−46,−19,29), while its pair-sum-one fibre has no integer point. Both the unrestricted witness and the integer impossibility on the full family are [kernel-checked](Dec26AnalyticInertSlice.lean).

## The rational obstruction at two

Put \(u=x-y,\ w=-z\). The plane equation is \(D^2+3u^2=4w^3\). Take \(\omega=(-1+\sqrt{-3})/2\) and \(\alpha=(D+u\sqrt{-3})/2\). Then \(\operatorname{Tr}\alpha=D,\ \operatorname{N}\alpha=w^3\). The element \(\alpha\) is nonzero. In the Eisenstein integers every fractional ideal valuation of \(\alpha\) is divisible by three. At an inert prime the valuation of the norm is twice that valuation. At the ramified prime three the norm has the same valuation. At a split rational prime the two valuations sum to a multiple of three. If they are equal they are both multiples of three. If unequal the smaller must be zero because it is the valuation of the unit \(D=\alpha+\bar\alpha\) at that prime. This uses that \(D\) has no split prime divisor. The Eisenstein integers are a principal ideal domain, so \(\alpha=\varepsilon\beta^3\) in \(\mathbb Q(\omega)\), with \(\varepsilon\) one of the six global units. [Euclidean domain construction](EisensteinResidual.lean)

The units \(\pm\omega,\pm\omega^2\) cannot occur. In integral coordinates \(\gamma=a+b\omega\), write \(A=a^3+b^3-3ab^2,\ B=3ab(a-b)\); thus \(\gamma^3=A+B\omega\). The trace of \(\omega\gamma^3\) is \(-A-B\), and conjugation handles \(\omega^2\). Direct tables over \(\mathbb Z/27\) and \(\mathbb Z/9\) show, respectively, that a trace divisible by 27 requires \(3\mid a,b\), and that no trace is congruent to \(\pm2\) modulo nine. If a rational \(\beta=\gamma/e\) supplied trace \(D\) or \(-D\), then a factor \(3\mid e\) would divide both numerators and could be removed. For a denominator prime to three, \(e^3\equiv\pm1\bmod9\), yielding the excluded unit residue. [Kernel-checked denominator descent](Dec26AnalyticEisensteinObstruction.lean)

Accordingly \(\alpha=\pm\beta^3\). If \(x,y,z\) were integral at two then \(u=2x-1\) would be an odd 2-adic integer. Writing \(\alpha=(D+u)/2+u\omega\) shows that \(\alpha\), and hence \(\beta\), would be integral above two. The residue field is \(\mathbb F_4\). Its cubes lie in \(\mathbb F_2\), so their field traces to \(\mathbb F_2\) all vanish, even after the sign. This contradicts the odd trace \(D\). Equivalently
\(\operatorname{Tr}((a+b\omega)^3)=(a+b)(2a-b)(a-2b)\) is always even for integral \(a,b\), with the same implication over \(\mathbb Z_2\).

Everywhere local solubility follows from the existing [pair-sum-one theorem](QuadraticIntegralPairFibers.lean), since \(n\equiv6\bmod9\). The argument uses different local points. Over the reals take the cube root for \(z\) after fixing \(x=1,y=0\).

## Actual positive rank and the complete count

The change \(X=-12z,\ Y=36(x-y)\) gives the short Weierstrass curve \(Y^2=X^3-432D^2\), isomorphic over \(\mathbb Q\) to the Fermat curve of coefficient \(D\). The change is invertible on affine points. For odd squarefree \(D\equiv7\bmod9\) the root number is \(-1\). Thus its analytic rank \(r\) is odd. In particular \(r\ge1\) independently of the rank equality. Using the equality asserted in [the December 2026 BSD preprint, family 386](https://github.com/openai/math/blob/main/lean/docs/386.md), the actual rational rank equals \(r\). The root-number computation is in the [cube-shift discussion and references](fixed_cube_shift_bounded_selmer.md).

At each prime \(p\nmid 6D\) the number of affine points is
\[
 p+\sum_{t\bmod p}\left(\frac{(4(n-t^3)-1)/3}{p}\right)=p-a_p(E).
\]
Here division by three is taken in the finite field. One can equally run through one complete block of \(p\) **integer** parameters \(t\equiv n-1\bmod3\). Each resulting discriminant is then an integer congruent to one modulo four; use negative representatives if positive discriminants are desired. Denote the displayed character sum by \(S_p\). Fix the single curve first. Applying [*Euler products at the centre and applications to Chebyshev's bias*, Corollary 4.4](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/euler-products-at-the-centre-and-applications-to-chebyshevs-bias/1DA1AFD9BE7EBCF9D5B49FE792E55E81) gives
\[
                 \sum_{\substack{p\le X\\p\nmid 6D}}\frac{S_p}{p}
          =(r-\tfrac12)\log\log X+C_E+o(1)
\]
outside a set of \(X\) of finite logarithmic measure. Its hypotheses follow from elliptic RH and rank equality as stated in family 386. Omitting finitely many primes only changes \(C_E\). This is a complete prime sum over a parameter range that moves with the prime. Replacing it by the prime average on the [same fixed integral candidate list](Dec26AnalyticPrimeSigns.md) changes the arithmetic: the latter has zero limiting mean on this plane because every rational mark has a pole at two. In particular the positive rank and the positive logarithmic coefficient alone cannot supply even one fibre solution integral at two.

The unit traces, their no-pole-at-three descent, and the unrestricted-in-height **integer** impossibility on this plane form the pinned Lean results. The integer proof uses coprimality of the two Eisenstein coordinates: an inert prime dividing both would divide the trace to order at least two, by the norm-cube identity and anisotropy of the primitive norm. This contradicts squarefreeness. The prime three cannot divide the norm because the trace is a unit there. The prime asymptotic and positive Mordell–Weil rank here explicitly use external theorems. The argument with fractional ideal valuations and reduction of a rational cube at two is a paper deduction.
