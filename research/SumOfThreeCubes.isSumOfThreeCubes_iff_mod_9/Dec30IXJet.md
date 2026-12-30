# A bound for both outside rational directions in an arbitrary block

**Paper result.** Work in the limiting setup of [Switch](Dec30IXSwitch.md). Consider a change from a zero-price law \(P\) of degree \(a\) to a positive-price law \(R\) of degree \(b\), with cross a scalar times the \(e\)-th power of the cubic axial factor \(Q\). Assume
\[
                 e<a<2e,\qquad e<b-1<2e
\]
and full inheritance of \(Q^e\) in the two actual crosses next to \(P,R\). For example, the latter holds when the initial \(X\)-order of \(R\) is zero by (4) of Switch. By the doubled-height argument of Switch there is at least one actual intervening power. The first and last intervening laws \(S,T\) may be different. There is no restriction on how many intervening powers or laws occur.

The result gives simultaneous bounds (4) below. They do not contain the degrees of \(S,T\), and the terms involving the first and last rational multiplicities can be estimated using (5)–(7). The proof uses all the primes dividing a scalar from the two outside laws and the real place at the same rational direction. In particular it does not need a resultant for the internal laws.

## Notation

Use the two frames of [Block](Dec30IXBlock.md) with \(g=0\), dropping its single-law, multiplicity and gap-ratio hypotheses. As there, logarithmic sizes and orders are taken without scaling, modulo bounded errors. The size savings of all actual laws tend to infinity. The two frames correspond to \(S\) just after \(P\), and \(T\) just before \(R\). Write \(E_1,E_2\) for the respective adapted first vectors, \(w,v\) for the outer half-gap lengths, \(H_1,H_2\) for the logarithmic heights of the primitive cubic, and \(y_1,t_2\) for the local orders in Block. Thus
\[
             \nu Q_1(E_1)=w+y_1,\qquad
             \nu Q_2(E_2)=v+t_2.
\]
These two facts and \(H_1\ge w+y_1,\ H_2\ge v+t_2\) follow from the respective actual crosses alone.

At either frame use the primitive transports of the two outside pairs, writing hats on the transports. Put \(S_1=S,\ S_2=T\). In frame \(i\) put
\[
  U_i=C(S_i,\widehat R)/Q_i^e,\quad
  V_i=C(\widehat P,S_i)/Q_i^e,\quad
  \tau_i=C(\widehat P,\widehat R)/Q_i^e,\quad M_i=\nu(\tau_i).
\]
These are integral forms, with \(\tau_i\) a nonzero integer. Full inheritance in the other two crosses follows by (4) of Switch. The identity
\[
          U_i\widehat P+V_i\widehat R=\tau_i S_i                         \tag{1}
\]
holds for the pairs of rational numerators and denominators, and for \(\Phi=(YD,F)\) in the local coordinates of [Tent](Dec30IXTent.md). Use \(D=\bar D\) throughout.

In the scaling at the real place used for (35) of Block, write the logarithmic pair sizes of \(\widehat P,\widehat R\) as \(A_i+eH_i,\ B_i+eH_i\). These are the **actual** sizes, retaining the savings \(\gamma_P,\gamma_R\). In particular in our notation, with all the orders \(c,d,c_0,d_0,c_1,d_1\) as in Block,
\[
      A_1=(a+1/2)w-c-eH_1-\gamma_P,\qquad
      B_2=(b-1/2)v-d-eH_2-\gamma_R .
\]
The norm bounds are \(\log\|V_i\|<A_i,\ \log\|U_i\|<B_i\). Let \(\beta\ge0\) be the price of \(P\) in unscaled units, so \(\beta=o(N)\) in the notation of Switch. The price of \(R\) is \(\gg N\). By (35) of Block,
\[
        \chi=A_i+B_i+eH_i-M_i=L+\beta,\qquad
                   L=\log|\tau_i|-M_i\ge0.                              \tag{2}
\]
Indeed in the outside determinant the product of the left denominator and right numerator dominates. The value \(L\) is the same in both frames. At every prime different from \(p\) the basis changes are invertible, all content removals are by units, and the primitive cubics transform up to units. Hence the orders of the two scalars agree there.

Let \(n_1\) be the multiplicity at \(E_1\) of \(V_1\), and \(n_2\) the multiplicity at \(E_2\) of \(U_2\). These are positive by the shared rational values on the two actual gaps. Put
\[
       \alpha_1=\nu U_1(E_1),\qquad \alpha_2=\nu V_2(E_2).
\]
Both are finite by (1). Let \(\rho\) be the price of the shared rational value on the first gap, as in (13) of [Cone](Dec30IXCone.md).

## A jet estimate

Here is an elementary local bound. Suppose that in an integral unimodular chart
\[
             UZ=\tau J+X^n W,\qquad \deg Z\le a,\quad n>0,
\]
for univariate integral polynomials, and \(Z\) has a unit coefficient at the prime \(\ell\). Let \(t=v_\ell(\tau)\). Then for every nonzero coefficient \(U_r\),
\[
                       n\,v_\ell(U_r)\ge(n-a-r)t .                       \tag{3}
\]
Indeed take the minimum of \(n\,v_\ell(f_j)+jt\) over the nonzero coefficients of a polynomial \(f\). This minimum is additive for products, by taking the first minimizing index in each factor. The minimum for the product is at least \(nt\), that for \(Z\) at most \(at\). This proves (3). The [Lean proof](Dec30IXJetPrime.lean) uses just the first \(n\) divisibilities of the product.

At \(E_1\), take the primitive integral coefficient direction and its bounded adapted complement as a chart. At a prime \(\ell\ne p\), at least one component of the transported integral numerator-denominator pair of \(P\) has a unit coefficient, by primitivity and the invertible transformations at this prime. Thus (1) gives (3) for \(U_1\) with \(n=n_1\), using whichever component works. In particular with \(u=\log|U_1(E_1)|\), summing the constant term estimates over the primes other than \(p\) gives
\[
                      n_1(u-\alpha_1)\ge(n_1-a)L .
\]

At the real place use the numerator identity. Divide \(U_1,V_1\) by their bounds of logarithms \(B_1,A_1\), and the numerators of \(\widehat P,\widehat R\) in the real scaling by the respective pair sizes. The sum of the resulting products has norm of logarithm at most \(-\beta\) by (1) and (2), and each factor has logarithmic norm at most zero. If \(\beta>0\), the normalized numerator of \(P\) has logarithmic norm zero. In the chart, replace \(X\) by \(p^{-\beta/n_1} X\). The normalized product involving \(V_1\) now has norm of logarithm at most \(-\beta\), since its first \(n_1\) coefficients vanish. The same holds for the other product. The normalized numerator of \(P\) still has logarithmic norm at least \(-a\beta/n_1\), since its degree is at most \(a\). Bounded-degree product norms are multiplicative up to bounded logarithms. Thus
\[
                         n_1(B_1-u)\ge(n_1-a)\beta .
\]
This also holds for \(\beta=0\) by the norm bound. At \(E_2\) the identical argument uses \(V_2\) and the numerator of \(R\), which has full size by its positive price. The local and real arguments there use \(n_2,b\) instead of \(n_1,a\).

There is a second upper bound at the real place for each of these evaluations. In \(C(S,\widehat R)(E_1)\) the two terms gain at least \(\rho\) and the price of \(R\), respectively, relative to the pair bounds. The smaller gain must be \(\rho\) by nonvanishing and the \(o(N)\) bound on the cross. At \(E_2\) the shared rational value has price \(\gg N\). Indeed the evaluation of \(Q_2^e\) loses only \(o(N)\) in logarithm by the integral cubic value, so the numerator of \(R\) has full size at this scale in the outside determinant. Thus in \(C(\widehat P,T)(E_2)\) the two terms gain at least \(\beta\) and a positive multiple of \(N\), respectively. Dividing the crosses by the powers of the cubic yields
\[
 \log|U_1(E_1)|\le B_1+e(H_1-w-y_1)-\rho,\qquad
 \log|V_2(E_2)|\le A_2+e(H_2-v-t_2)-\beta .
\]

Write \(X_i\) for any upper bounds on \(M_i-\alpha_i\). Combining the bounds and (2) proves
\[
\boxed{\begin{aligned}
 n_1(eH_1+A_1-X_1)&\le a\chi,&
 n_2(eH_2+B_2-X_2)&\le b\chi,\\
 n_1(e(w+y_1)+A_1-X_1+\rho-\beta)&\le aL,&
 n_2(e(v+t_2)+B_2-X_2)&\le bL .
\end{aligned}}                                                         \tag{4}
\]
No assumption that \(n_1\ge a\) or \(n_2\ge b\) is needed. See the [finite comparisons](Dec30IXJetWeights.lean).

## Estimating the inputs

Let \(\xi_i\) be the weighted order at the rational direction of the polynomial used for \(\alpha_i\), with respective weights \(w,v\) as in Block. Thus \(\alpha_i\ge\xi_i\). Below we take \(X_i\) to bound \(M_i-\xi_i\), so it is also valid in (4). The coefficient comparison from (7) of Cone, used for (25) of Block, gives
\[
\begin{aligned}
 I_1&=aw+c_0-c,& n_1w&>I_1+\xi_1-d_1-A_1,\\
 I_2&=bv+d_0-d,& n_2v&>I_2+\xi_2-c_1-B_2 .                        \tag{5}
\end{aligned}
\]
In particular these comparisons work with the actual \(A_1,B_2\) used here. They use the respective bounds on the quotients and \(M_1>A_1+d_1,\ M_2>B_2+c_1\), which follow as in [Content](Dec30IXContent.md). No comparison of \(S\) to \(T\) enters.

Write \(i_0,i_0+o\) for the least and greatest active slopes of \(\phi\) at \(w\), and \(j_0,j_0+o'\) for the corresponding slopes of \(\psi\) at \(v\). The two alternatives in the sparse coefficient argument of Content give
\[
\begin{aligned}
  M_1-\xi_1&\le\max\{ i_0w-(c-c_0),\ A_1+d_1+(o+1)w\},\\
  M_2-\xi_2&\le\max\{ j_0v-(d-d_0),\ B_2+c_1+(o'+1)v\}.             \tag{6}
\end{aligned}
\]
In the second alternative one uses the actual height budget again. The other alternative is what one gets when the top active index is outside the interval on its lower side.

There is a further useful bound under the following component hypotheses, in the scaled leading field of Switch. Suppose
\[
    D_P=d_P X^{a-1},\qquad
    F_R-\zeta YD_R=d_R Y^b,\qquad d_Pd_R\ne0
\]
in the respective outer frames, with the same normalization of directions after transport. This means the coefficient of the linear combination is taken in the coordinates at the start of \(R\) and transported by the substitutions on \(\Phi\). Put \(z=\nu d_P,\ W=\nu d_R,\ \kappa=\max(0,-\nu\zeta)\), setting \(\kappa=0\) for \(\zeta=0\). These finer orders are well-defined modulo bounded errors by choosing representatives of the nonzero leading coefficients. All the errors of order \(\gg N\) in the leading description remain negligible in the substitutions below. Then
\[
\begin{aligned}
 M_1-\xi_1&\le A_1+d_1+z-c_0+2w,\\
 M_2-\xi_2&\le B_2+c_1+W+\kappa-d_0+v .                          \tag{7}
\end{aligned}
\]

To prove this, take the weighted chart at \(E_1\). If the weighted leading polynomial of \(U_1\) has degree \(g\), then \(gw\le\xi_1\). In (1) use the denominator component without the factor \(Y\). In the product involving \(U_1\) the weighted order is
\[
                \xi_1+(a+1)w+z-c=\xi_1+I_1+z-c_0+w .
\]
Indeed the raw forward transport of the denominator includes a factor of order \(2w\). Its weighted leading polynomial has degree \(a-1\), with a nonzero root of multiplicity \(a-1\) from the factor \(X^{a-1}\) in local coordinates. The leading product thus has degree \(a-1+g\) with this same root of at least that multiplicity. All coefficients in the interval
\[
 I_1+\xi_1+z-c_0+w-M_1<kw\le I_1+\xi_1-d_1-A_1
\]
vanish there. Indeed the term involving \(V_1\) vanishes at all these indices by (5), and the term involving \(\tau_1\) has ordinary order at least \(M_1\).

Use the sparse test of Cone. Its upper endpoint is at least \(gw\), as in (9) of Content. If the highest index is no larger than the lower endpoint, we get \(M_1-\xi_1\le z-c_0+2w\) directly, since \(c\ge c_0\). Otherwise the interval has length less than \((g+1)w\). Use \(gw\le\xi_1\) to obtain the first inequality of (7).

At \(E_2\) take the component \(F-\zeta YD\) in (1). The weighted leading polynomial of the right outer component has degree \(b\) and a nonzero root of multiplicity \(b\). Its order is \(bv+W-d\). The right side of (1) has ordinary coefficient orders at least \(M_2-\kappa\) in this component. The same argument now uses the forbidden interval
\[
 I_2+\xi_2+W+\kappa-d_0-M_2<kv\le I_2+\xi_2-c_1-B_2 .
\]
If the highest index is at or below the lower endpoint, one gets \(M_2-\xi_2\le W+\kappa-d_0\). Otherwise the sparse test gives the second inequality of (7). The [Lean sparse tests](Dec30IXJetPure.lean) give the alternatives used in (6) and (7).

## Scope

This argument gives necessary inequalities for an arbitrary intervening block. It does not exclude all such blocks. The Lean modules verify the indicated local divisibility, comparisons and sparse coefficient tests. The limiting setup, construction of their inputs, archimedean norm arguments and assembly remain on paper. No centered row or integral solution of the three-cube problem is concluded.
