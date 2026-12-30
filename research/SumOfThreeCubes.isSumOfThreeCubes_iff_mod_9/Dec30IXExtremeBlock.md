# A resultant bound on the first intervening law

**Paper theorem.** Use [Extreme](Dec30IXExtreme.md), with \(e\ge9\). The actual law \(S\) at the first intervening power has degree greater than \(2e+1\). Any later occurrence of that same physical law among the intervening powers is at half-distance \(t<H_1\) from its first frame. In particular the first and last intervening laws are different.

Here \(H_1\) is the logarithmic height of the primitive cubic in the first frame. The proof uses the two real **numerators** to bound a resultant of the first cross quotient with the cubic. In the other direction, transport to a later occurrence gives a large local order of this resultant at one root. The rational direction at the first actual gap provides a separate contribution.

## The price of the right law

Use \(P,R\) and the lengths of Extreme, so their degrees are \(a=2e,\ b=e+1\). The logarithmic height of the primitive cubic \(Q_1\) in frame 1 is \(H=H_1\ge2w\), and its height in frame 2 is \(H+D\), where \(D\) is the middle half-length. Let \(\beta\) be the price of \(R\) in the unscaled convention.

By (1), (2) and the last calculation of Extreme,
\[
      D>H,\qquad e(H+D)<(e+1/2)v,\qquad
                         5ev<(6e+3/2)(w+D).
\]
Hence \(2w+D<19v/18,\ w<v/4\). For the price \(\rho\) of the final shared rational value and the order \(J\) defined there we have
\[
      2ev<3\rho+J,\qquad J+\rho<(2e+1/2)(w+D)-ev,\qquad
                   \rho\le\beta+e(H+D-v).
\]
The last comparison uses the real cross at the final rational direction, as in [Monomial](Dec30IXMonomial.md). The left price is positive in scaled reduction so the right denominator and left numerator give the whole determinant on the real side. The evaluated cubic there has order \(v\).

These inequalities imply
\[
       2\beta>(e-8/3)v+2ew,\qquad
                    \frac{e-1}{e}\beta\ \ge\ \frac89\beta
                                        >2ew+D/2 .                \tag{1}
\]
For the first use \(2e(H+D-v)<v,\ 2w\le H\) and \(2w+D<19v/18\) in the price comparisons. For the second also use \(w<v/4\).

## The first quotient

In frame 1 use the two nonzero integral quotients
\[
   U=C(S,\widehat R)/Q_1^e,\qquad V=C(\widehat P,S)/Q_1^e,
   \qquad \tau=C(\widehat P,\widehat R)/Q_1^e .
\]
Here the hats are the normalized transports to this frame as in Extreme. Write \(r=\deg V=\deg S-e-1\); in particular \(\deg U=r-e+1\). We have
\[
        \log\|V\|< A=(2e+1/2)w-c-eH \le w/2
\]
with \(c=\phi(2w)\) as in Extreme. Thus \(Q_1\nmid V\), since \(Q_1\) is primitive with logarithmic height \(H\ge2w\). The nonzero integral resultant will satisfy
\[
       \log|\operatorname{Res}(Q_1,V)|
                     \le rH+3A-\frac{e-1}{e}\beta.                \tag{2}
\]

To prove (2), use the archimedean normalization in (35) of [Block](Dec30IXBlock.md). Let the logarithmic sizes of the outside pairs be \(a_1,b_1\), using the comparison in which the actual pair of \(S\) has nonpositive logarithmic size. Normalize the two outside pairs to size one by dividing by the corresponding factors. Denote the normalized numerators by \(A_P,A_R\), and normalize the denominator of \(R\) to size one separately, calling the result \(D_R\). Thus its size before the separate normalization, after dividing by the pair size, has logarithm \(-\beta\). We have \(\beta>0\) by (1), so both numerators have logarithmic size zero. Also use
\[
            V_0=p^{-(a_1-eH)}V,\qquad U_0=p^{-(b_1-eH)}U.
\]
Each has nonpositive logarithmic size by the cross bounds, and \(a_1-eH\le A\).

The normalized real \(A_P D_R\) differs from a nonzero scalar of logarithmic size zero times \((p^{-H} Q_1)^e\) by a polynomial with logarithmic size at most \(-\Omega(N)\). Indeed the price of the left law is strictly positive at the scaled level, while \(\beta=o(N)\). This also gives
\[
          \log|\tau|=a_1+b_1-eH-\beta,\qquad
               \log\|U_0 A_P+V_0 A_R\|\le-\beta
\]
by the numerator identity.

In the Sylvester map for \(A_P,V_0\), the two input degrees are \(r-1,a-1\). Use the \(e-1\) columns given by multiplying \((U_0,A_R)\) by all monomials of degree \(e-2\). Their images have logarithmic norm at most \(-\beta\), while their exterior product has logarithmic norm zero. For the latter, project on the \(A_R\) component and use compactness of the normalized polynomial sphere in fixed degree and injectivity of multiplication by each nonzero polynomial, just as for (2) of [Res](Dec30IXRes.md). After completing by bounded columns the determinant bound gives
\[
                   \log|\operatorname{Res}(A_P,V_0)|
                              \le -(e-1)\beta .
\]
Multiplication of \(A_P\) by \(D_R\) preserves this upper bound by the product formula for the resultant. Replacing the product by a unit scalar times \((p^{-H} Q_1)^e\) preserves it too since the determinant is polynomial in bounded coefficients and the error is \(\ll p^{-\Omega(N)}\). Taking the \(e\)-th power relation and undoing the normalizations gives (2).

## Local order and transport

Choose any later occurrence of \(S\) as in the theorem, at half-distance \(t\), allowing \(t=0\). Let \(\delta\) be the order gained in the sense of the entire content of \(V\) after the substitution \(Y\mapsto p^{2t}Y\) in the local coordinates, including any original content. Then
\[
  \nu\operatorname{Res}(Q_1,V)\ge 2w+\delta,\qquad
              \delta\ge0,\qquad \delta\ge rt-A-(e+1/2)t .         \tag{3}
\]

Indeed \(V\) vanishes at the first rational direction \(E_1\). Its primitive rational linear factor has unit value in the forward direction at the prime, since \(E_1\) has \(X\)-order \(w\) and \(Y\)-order zero. This factor contributes \(2w\) to the resultant order, since at \(E_1\) the \(X^2Y\) term in \(Q_1\) has order \(2w\), strictly below the other terms by \(y_1>w\) of Extreme. Removing the linear factor does not change \(\delta\). The cubic has a root in the forward direction with \(X=1\) and \(Y\)-order \(\gg N\), by the simple scaled zero there. Evaluating the remaining polynomial on this root gives order at least \(\delta\) since \(t=o(N)\). The argument by a linear divisor of the resultant is as in [Chain](Dec30IXChain.md).

For the last bound of (3), the cubic height in the later frame is \(H+t\) since its unique finer leading term in frame 1 is \(X^2Y\). There is no further gain in \(\phi\) after frame 1 by Extreme. The quotient of the cross of \(P,S\) there by the \(e\) copies of the cubic therefore has logarithmic height at most
\[
              (2e+1/2)(w+t)-c-e(H+t)=A+(e+1/2)t.
\]
It is proportional to the transported \(V\) over the rationals. The normalized changes of pairs and primitive cubic affect only powers of the prime, since the basis changes are invertible away from it. The raw transport gives logarithmic height at least \(rt\) by homogeneity and the bounded condition number after real scaling. At most \(\delta\) can be removed while retaining integrality. This proves (3).

Let \(B=(e-1)\beta/e\). From (2), (3) we have \(\delta+2w+B\le rH+3A\). If \(r\le e\), this already contradicts (1) since \(eH+3A\le(2e+3/2)w\). Thus \(r>e\). If \(t\ge H\), (3) gives
\[
     B\le 4A-2w+(e+1/2)t-r(t-H)
       \le 4A-2w+eH+t/2\le 2ew+D/2 ,
\]
again impossible. This proves the theorem.

## Verification scope

The [Lean checks](Dec30IXExtremeBlock.lean) verify the price arithmetic and the final comparison given the two resultant estimates. The estimates themselves, normalization, root evaluations and assembly remain on paper. Several different intervening laws are still possible in this argument. Neither the centered-row question nor the three-cube theorem is settled here.
