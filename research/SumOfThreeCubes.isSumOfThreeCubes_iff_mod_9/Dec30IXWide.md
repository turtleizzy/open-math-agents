# Scaled samples and the interval between quadratic changes

**Theorem on paper.** Under the hypotheses of [the one-prime theorem](Dec30IXJetGap.md), a denominator prime \(p\) with exceptional modulus \(E\) a power of \(p\) is impossible for
\[
                  \eta_0<981/2500=0.3924 .
\]
The row bound is \(O(q^{1+\eta_0})\). The proof improves the [previous threshold](Dec30IXTransfer.md) by controlling the degree on dilated families of samples and then using the size of the shared value on each side of an interval of equal graphs. The result does not reach \(7/5\), and the construction of suitable rows is open.

## Constants and basic estimates

Use the notation of the preceding proof with \(\eta=981/2500,\ a=1-\eta\),
\[
 \begin{aligned}
 L&=1/(2\eta)-1,& \sigma&=1/2-L,& \tau&=1-L,& c&=\eta/a,\\
 U&=(\eta-L)/a,& W&=(\eta-L)/(a/\eta-\eta),&
 \kappa&=(a/\eta-\eta)/a,&\Delta&=L-U,\qquad \rho_*=2U-L .
 \end{aligned}
\]
We will also use \(\chi=117/10000\) and \(e=(3-1/\eta)\chi>0\). The exact comparisons include
\[
 \begin{gathered}
     1/2+L+2L/4<1,\qquad 6\sigma+5\tau<5,\qquad 4U<3L,\\
     601(\sigma+a\chi/\eta)+600(\tau+\chi/\eta)<600,\qquad
                3(U-e/a)<2(L+e),\\
     2\sigma W<L-\sigma,\qquad 1+2U<2\tau,\qquad 1/2<c<1,\\
     1+2W<1.205,\qquad 1-3L<.1774,\qquad \rho_*<.115,\qquad
             (1+2W)\rho_* /(2c)<.108 .
 \end{gathered}                                                      \tag{1}
\]
[Lean arithmetic](Dec30IXWideScale.lean). All decimals denote exact rationals.

At a balanced \(B=p^h\), \(H=\sqrt B\), take a short basis of \(\Lambda_B\) of determinant \(B\). The scalar test, midpoint construction and basis choices of [the linear bridge](Dec30IXBridge.md) apply. Initially use the interpolation and primitive coefficient proof of [the quadratic argument](Dec30IXJetGap.md) with eleven columns of degrees up to five and four. The first line of (1) gives degree \(d\le5\) before using the resultant. The homogeneous pair \(A,D\) has degrees \(d,d-1\) and is primitive and coprime. For the marks \(S,T\) of the basis we have
\[
   A-(SX+TY)D\equiv0\bmod b,\qquad
   b=B/p^{z_0},\quad z=z_0/h,\qquad
   \|A\|\le B^{\tau-z+o(1)},\quad
   \|D\|\le B^{\min(\sigma-z,U-cz)+o(1)}                             \tag{2}
\]
with \(z_0\) minimal. Since \(b^{d-1}\) divides the resultant, \(4U<3L\) excludes every \(d\ge4\). We first eliminate \(d=3\).

## Dilating only the second basis vector

Fix an auxiliary prime \(\ell\ne p\) with \(\ell>5\). Starting with any short basis, choose a vector \(u\) with coefficients \((1,i)\), \(0\le i\le3\), at which at least one of the forms is nonzero modulo \(\ell\). This is possible by primitivity and the degree bound. Complete it using the old second basis vector \(v\). We can equally well use any \(v'=v+j u,\ 0\le j\le3\), as complement. In the following construction take any one of these complements and call it \(v'\).

Use the frames \((u,S_1 v')\) for \(S_1=\ell^j\le B^\chi,\ j\ge0\), at the **same** modulus \(B\). For each vector \(w_i=u+i S_1 v'\) in a chosen fixed menu the width is \(O(H S_1)\) and the first coordinate is nonzero as \(H S_1=o(B)\). The Dirichlet split now uses length \(\lfloor B^L S_1^{-1/\eta}\rfloor\) and cutoff \(B^\sigma S_1^{a/\eta}\). The large case gives a coprime multiplier \(G\asymp B^L S_1^{-1/\eta}\) and both costs
\[
            O(B^{1/2+L}S_1^{-a/\eta})=O((BG)^a),
\]
contrary to the scalar test. The first inequality of the second line of (1) ensures the cutoff is smaller than the length. The small case gives
\[
      K_i\equiv G_i z(w_i)\bmod B,\qquad
      0<G_i\ll B^\sigma S_1^{a/\eta},\qquad
      |K_i|\ll B^\tau S_1^{1/\eta}.                                 \tag{3}
\]
Here \(z(w_i)\) is the mark of the vector, as distinct from the exponent \(z\). All estimates are uniform in these frames. The menu can grow slowly by the same diagonal choice as in (2).

In each frame interpolate with \(1201\) columns of degrees up to \(600\) and \(599\). The determinant estimate follows from (1), (3) and divisibility by \(B^{600}\) after subtracting the mark columns. At most \(600\) samples are lost to cancellation. At adjacent frames the samples of indices \(\ell i\) and \(i\), respectively, use the same vector. Their ratios agree by the cross-difference estimate, since the product of the bounds for \(G_i,K_i\) in (3) is \(o(B)\). Once the fixed menu is large enough, agreement on more than \(1200\) retained directions identifies the two rational functions after the change of basis. The law at \(S_1=1\) agrees with the original one by the same comparison, using the original congruence and the \(\sigma\) bound in (2) after the bounded unimodular basis change. Indeed the cross-difference with the primitive pair is then \(o(b)\) and divisible by \(b\). Thus every frame has the original function expressed in its own coordinates.

The transformed pair \(A(Xu+YS_1v'),D(Xu+YS_1v')\), with vectors written in the original basis, is still primitive. Away from \(\ell\) the change is invertible, and at \(\ell\) we chose \(u\) precisely for this purpose. Its minimal loss of precision at \(p\) is unchanged. The primitive coefficient argument for (2), using just (3) without the \(U\) bound, therefore gives
\[
  |A(v')| S_1^d\le B^{\tau-z+o(1)} S_1^{1/\eta},\qquad
  |D(v')| S_1^{d-1}\le B^{\sigma-z+o(1)} S_1^{a/\eta}.
\]
Take \(S_1\asymp_\ell B^\chi\) and use all four complements to interpolate the coefficients. If \(d=3\), we get
\[
            \|A\|\le B^{\tau-z-e+o(1)},\qquad
            \|D\|\le B^{\sigma-z-e+o(1)}.                            \tag{4}
\]

Apply the scalar test at the reduced modulus \(b\) to fixed short directions of the original basis where \(D\) has bounded \(p\)-valuation. Such directions exist in any sufficiently large fixed menu except at most two, by (2), primitivity and Vandermonde inversion. Use \(D\) and \(A\) evaluated there as multiplier and lift, negating both if necessary, and take the full prime-to-\(p\) part of the multiplier as coprime divisor. The two costs are bounded by \(B^{\tau-z-e+o(1)}\) and in particular the horizontal cost has a fixed power saving relative to \(b\). Hence the multiplier is bounded by \(B^{U-cz-e/a+o(1)}\). Interpolation gives this bound for \(\|D\|\). The resultant would now require \(2(L+e)\le3(U-cz-e/a)\), contrary to (1). This proves \(d\le2\).


## Which changes remain possible

Use [the transfer argument](Dec30IXTransfer.md) through its display (8), replacing its parameter bounds by (1). In particular the unchanged-interval argument itself uses no numerical exponent. To recall why it applies, at consecutive balanced powers \(B<B'=BPQ\) the adapted bases are \((u,v)\) and \((Pu,l u+Qv)\), \(P\asymp Q,\ |l|\ll Q\). Write \(w=\log_B Q\) in the limit, \(0\le w\le W\), and normalize valuations by \(\nu=v_p/h,\ h=\log_p B\). The same shared value and first-coefficient arguments work by \(2\sigma W<L-\sigma\). A change with a quadratic graph on the left and unit denominator at the shared direction on the right is impossible, even if the right graph is linear. The comparison uses only the same coarse inequality. Thus the eventual degree is constant. Degree one is impossible by the linear bridge. If the degree is two and there are only finitely many changes, the fixed-law height contradiction applies.

Suppose there are infinitely many changes of the quadratic laws, expressed in the original coordinates. After any sufficiently large change the incoming first basis vector is divisible by \(p\) and its denominator value is divisible by \(p\). Immediately before the next change the outgoing first vector is primitive with \(p\)-unit first coordinate. Thus the denominator at the latter vector is a unit, the intervening graph pair transforms by exact composition up to sign, and its resultant changes by the square of the determinant, as in (8) of the transfer argument.

In particular at each sufficiently large change we can take \(s=\nu(D_0)=0\) on the left. Here \(D_i\) is the coefficient of \(Y^i\) of the left denominator in the adapted basis. Put \(s'=\nu(D'_0)\), \(t=z'_0/h\) for the right loss of precision, and write
\[
    \rho=\nu(R)-1+z,\quad
    \rho'=\nu(R')-1-2w+t,\quad
    \mu=z-\rho,\qquad R=A_0D_1^2-A_1D_0D_1+A_2D_0^2 .
\]
Thus \(0\le\rho\le\rho_*-2cz,\ 0\le\rho'\le(1+2w)\rho_*-2ct\). All primed quantities here use the left scale. We continue to take limits on subsequences as in the transfer argument. Every changing sequence has \(w>0\) in the limit, since \(w=0\) forces the entire cross polynomial to vanish.

## The minimal multiplier and the extra integer

Write \(M=A_0/D_0=A'_0/(P D'_0)=k_0/g_0\) in lowest terms, with \(g_0>0,\ p\nmid g_0\). The shared value is the ratio given by the midpoint lift at \(BQ\). Let \(S,T\) be the left marks and put
\[
 m=\nu(M-S)-1,\quad g=\log_B g_0,\quad
 \gamma=\max(0,w-m),\qquad
 \lambda=\log_B\max(1,|M|/\sqrt B).
\]
At each finite level use the **least** multiplier \(G\) making \(GM\) integral and \(G(M-S)\) divisible by \(BQ\). This is \(g_0\) times a power of \(p\) with normalized valuation tending to \(\gamma\). It divides the original midpoint multiplier, so both midpoint size bounds are preserved. Consequently
\[
 \begin{aligned}
       |k_0|&\le B^{\tau-2Lw-\gamma+o(1)},\\
       0\le g&\le U-\kappa w-c\gamma,\qquad
       \lambda\ge a-1/2+aw-\eta g-a\gamma .
 \end{aligned}                                                      \tag{5}
\]
Indeed use the scalar test at \(BQ/p^{v_p(G)}\) with multiplier and coprime divisor both \(g_0\). The cost has exponent \(1/2+g+\lambda\), since \(\|u\|\asymp\sqrt B\), and it is at most \(\tau-2Lw-\gamma\). This proves both inequalities on the second line.

In addition, writing \(D_0=f g_0,\ A_0=f k_0\), the integer \(R/f\) has normalized valuation \(1-z+\rho\) since \(s=0\). Its absolute value is bounded by the sum of \(|k_0D_1^2|,\ |g_0 A_1D_1|,\ |g_0 A_2D_0|\). Comparing with (2), (5) gives at least one of
\[
      2Lw+\gamma+(2c-1)z+\rho\le\rho_*,
      \qquad \kappa w+c\gamma+cz+\rho\le\rho_* .                    \tag{6}
\]
The separate integer \(J=Q g_0 D'_0 R/D_0^2\) of (10) in the transfer proof gives
\[
 s'\le\max\left\{\begin{array}{l}
         -\Delta+2Uw+g-ct,\\
         -\Delta+(2\tau-1)w+g+(1-c)z-t,\\
         \rho_*-2\Delta w-\gamma+(1-c)z-ct
       \end{array}\right. .                                        \tag{7}
\]
Use the upper bounds
\[
 \begin{aligned}
 H_0&=\max((1+2U)w-z-ct-\Delta,\ 2\tau w-cz-t-\Delta),\\
 H_1&=\min(H_0,\ 2\tau w-z-t-(L-\sigma)).
 \end{aligned}
\]
Every nonzero coefficient of the cross polynomial has normalized valuation at most \(1+w+H_1\), and \(H_1<w-\max(z,t)\) by (1).

## Vanishing of the second coefficient

Use \(n_1,n'_1,v_2,v'_2\) for the derivative and curvature orders of the transfer proof. In its notation \(v_2=-\mu\). In particular \(m,n_1,v_2\ge-z\), and
\[
 n'_1\ge\min(m,w+n_1),\qquad
 v'_2+s'\ge\min(2w-t,n'_1).
\]
The first comparison is equality for distinct orders. The two second-coefficient terms in (6) of the transfer proof have valuations
\[
                 1+2w+v_2+s',\qquad 1+w+v'_2+s'.
\]
The first exceeds \(1+w+H_1\). If \(v'_2+s'\le H_1\), then \(n'_1\le H_1\), hence \(m\le H_1<w-t\). The strict cases of the right residual comparisons give
\[
               n'_1+s'=v'_2+2s'=m+w.
\]
Since \(w+n_1>m\), we have \(n'_1=m\), so \(s'=w\) and \(m=\rho'-t\ge-t\).

This contradicts (7). In detail \(m\ge\max(-z,-t,w-\gamma)\), while \(m\le H_0\le 2\tau w-c(z+t)-\Delta\). Thus \(2\tau w\ge\Delta+(2c-1)\max(z,t)\). In the first two branches of (7), substitute \(g\le U-\kappa w-c\gamma\). The coefficients of \(w\) then rule out \(s'=w\) by the last lower bound on \(w\). In the third branch use \(\gamma\ge w-m\) as well. The [Lean comparison](Dec30IXWideSecond.lean) checks these three linear contradictions and the order implications. The second coefficient therefore vanishes.

## What a change costs

The curvature equality now gives \(v'_2=w+v_2\). By the exact determinant formula for the last coefficient and \(s=0\), a change forces
\[
                        -\mu+\min(w,s')\le H_1 .                    \tag{8}
\]
This implies \(s'<w\). We claim
\[
 \boxed{\qquad \mu>-.036,\qquad
     \lambda>.1072,\qquad \mu\le0\ \Longrightarrow\ \lambda>.139.\qquad}       \tag{9}
\]
Here is a derivation. When \(m\ge w-t\), we have \(\gamma\le t\) and \(v_2+2s'\ge w-t\). Hence
\[
             (w-\mu-t)/2\le H_0\le 2\tau w-c(z+t)-\Delta .
\]
In particular \(\mu\ge2\Delta-2(2\tau-1/2)W>-.036\), and
\[
                   (2\tau-1/2)w\ge\Delta+(c-1/2)\gamma .             \tag{10}
\]
With (5) this gives \(\lambda>.139\).

When \(m<w-t\), the strict residual case gives \(v_2+2s'=m=w-\gamma\), \(n'_1=m+w-s'>m\). Thus \(w+n_1=m\), and \(t<\gamma\le z\). From \(2w-t\le v'_2+3s'\) we get \(\gamma\le s'+t\), hence \(3\gamma\le w+z+2t\). Since \(z>t\), the second entry in \(H_0\) dominates. Comparing it with \(v_2+s'\) gives
\[
      \Delta+(c-1/2)z+t+\rho/2-\gamma/2\le(2\tau-1/2)w .             \tag{11}
\]
This again gives \(\mu>-.036\), using \(\gamma\le z\). If \(\mu\le0\), then \(\rho\ge z\) and (11) implies (10). In general (11), \(3\gamma\le w+z+2t,\ \gamma\le z\) and either alternative in (6) give \(\lambda>.1072\) by (5). These are linear inequalities with rational coefficients. [Lean proves (9)](Dec30IXWideCost.lean), including both alternatives of (6) and the stronger comparison from (10).

## The interval connecting two changes

Take two successive changes numbered \(i,i+1\), letting \(i\) tend to infinity. Normalize all logarithms by the base \(B=p^h\) immediately before change \(i\). Write \(B_a=p^{h_a}\) for the level immediately after change \(i\), \(B_b=p^{h_b}\) for the level immediately before change \(i+1\), allowing \(B_a=B_b\). Put
\[
 A_*=\frac{h_a}{h}=1+2w,\qquad B_*=\frac{h_b}{h}\ge A_*,
 \quad I=\frac{B_*-A_*}{2},\qquad
 Z=t,\quad R_*=\rho',\quad X=B_*\mu_{i+1}.
\]
Equalities involving exponents are in the limit. The unchanged-interval formula for the resultant gives
\[
                   X=Z-R_*-(B_*-A_*).                              \tag{12}
\]
The ratio \(B_*\) is bounded before extracting a subsequence. Indeed the exact version of (12) holds with the actual finite exponents \(h_a/h,h_b/h\), and the resultant bounds at \(B_b\) imply \(\mu_{i+1}\ge-\rho_*+o(1)\). Hence all the limits in use can be taken together.

Let \(u_a,v_a\) denote the size exponents of the denominator and numerator norms at \(B_a\), and let \(d_a,d_b\) denote the exponents of the absolute denominator values at the distinguished first directions in the incoming and outgoing bases. All are logarithms to base \(B\), even those at \(B_b\). By the resultant and height bounds
\[
              A_*-Z+R_*\le v_a+2u_a,\qquad v_a\le\tau A_*-Z .
\]
By (9) the shared value at \(B_a\), relative to \(\sqrt{B_a}\), has size exponent \(\lambda_i\). Indeed both the vector and the value were multiplied by \(P\) at the change, and \(P\asymp\sqrt{B_a/B}\). The corresponding exponent at \(B_b\) is \(B_*\lambda_{i+1}\). The numerator at \(B_b\) is the composition of the one at \(B_a\) up to sign, by the unit argument above. The change matrix has size \(O(\sqrt{B_b/B_a})\) by the short-basis inverse bound. Thus
\[
       d_a+\lambda_i\le v_a-A_*/2,\qquad
       d_b+B_*\lambda_{i+1}\le v_a-A_*/2+I .
\]

The lower left entry of the change matrix is a unit at \(p\), hence has absolute value at least one. Since the denominator is a linear form after the degree reduction, its second coefficient at \(B_a\) is bounded by a constant times
\[
         |D_{b,0}|+\sqrt{B_b/B_a}\,|D_{a,0}|.
\]
This gives \(u_a\le\max(d_a+I,d_b)\). Combining all these inequalities with (12), dropping the nonnegative terms \(Z+2R_*\), gives
\[
          2\min(\lambda_i,B_*\lambda_{i+1})+X
                       \le (1-3L) A_* .                            \tag{13}
\]

First, \(\lambda_i,\lambda_{i+1}>.1072\), while \(A_*\le1.205\) and \(1-3L<.1774\). Consequently \(X<0\). This proves that \(\mu_{i+1}\) is eventually negative, since otherwise one could pass to a subsequence with \(X\ge0\). Now (9) gives both \(\lambda_i,\lambda_{i+1}>.139\). Equation (12), \(Z\le.108 A_*\), and \(X>-.036 B_*\) give \(B_*<1.15 A_*\). These bounds contradict (13). [Lean verifies the combination of the inequalities and both final comparisons](Dec30IXWideInterval.lean).

This excludes an infinite succession of changes and proves the paper theorem. The asymptotic extraction, interpolation on scaled families, and use of the inequalities for the original row remain paper steps.
