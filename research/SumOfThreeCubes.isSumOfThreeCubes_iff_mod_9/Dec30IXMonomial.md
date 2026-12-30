# A pure cubic with both denominators monomials

**Paper theorem.** Work in the setup of [Presence](Dec30IXPresence.md) with a pure cubic \(Q^e\) at a change \(P\to R\). Suppose the two denominators in scaled leading reduction are nonzero pure powers
\[
                          D_P\sim X^{a-1},\qquad D_R\sim Y^{b-1}.
\]
Then \(P\) has positive price, \(R\) has zero price, and the degrees satisfy
\[
                         a=e+2,\qquad b=2e-1.
\]
If \(e\ge10\), the first and last intervening actual laws are different. If \(e\ge78\), there must be **at least three actual balanced powers** strictly between the last power of \(P\) and the first of \(R\). The following estimate holds already for \(e\ge7\), with \(w,v,D,H_1,H_2\) the two outside half-widths, the middle half-length, and the two middle endpoint height logarithms as in [Extreme](Dec30IXExtreme.md).
\[
                    6e\,(v+2H_2/3-D)<31w+17v+7D.                 \tag{1}
\]

For example consider four runs \(A,P,R,B\), with the terminal \(X^{\deg A}\) term of \(F_A\) active and the initial \(X\)-index zero of \(\Phi_B\) active. Suppose \(R\) has zero price and \(P\to R\) is a pure cubic change. Then for \(e\ge78\) there are at least three intervening powers. Indeed on projecting the two outer laws as in [Tent](Dec30IXTent.md), the terminal denominator of \(P\) is inactive or a pure \(X\)-power and the initial denominator of \(R\) is a pure \(Y\)-power. For the latter apply (8) of [Switch](Dec30IXSwitch.md) to \(R\), so that the index zero of \(\Phi_B\) belongs only to the residual, and use Presence for the activity of \(D_R\). The two possibilities for \(P\) are covered by Extreme and this note.

## Notation and orders

The zero-price estimate (8) of Switch excludes that price for \(P\) because \(D_R\) has \(X\)-order zero. Thus \(R\) has zero price. By (9) of Switch the initial \(Y\)-order \(k\) of its residual satisfies \(3k-b-1\le e\le b-1\), whence \(k<b-1\) since \(b\ge5\). The \(Y\)-order of the cross is therefore \(e=k\). We obtain \(2k\le b+1\), so \(2e=b+1\) by \(2k>b\). The degree of the cross gives \(a=e+2\).

Use the unscaled comparisons of [Cone](Dec30IXCone.md). The left and right actual laws at the endpoints of the middle interval are \(S,T\), in frames 1 and 2. At least one such power exists because a direct actual change requires a rational zero. It is allowed that the two frames are the same. Both actual crosses with the two outside laws contain at least \(e\) copies of the cubic by (4) of Switch, since the right denominator has \(X\)-order zero. Write \(t_s,y_s\) for the orders of the \(X^2Y,XY^2\) coefficients of the primitive cubic \(Q_s\) in frame \(s\). Use the functions
\[
 \phi(u)=\nu(\Phi_P(X,p^uY)),\qquad
 \psi(u)=\nu(\Phi_R(p^uX,Y))
\]
with their originating frames. Put \(c=\phi(2w),\ d=\psi(2v)\) and
\[
         \bar c=\phi(2w+2D)-c,\qquad\bar d=\psi(2v+2D)-d .
\]

Transport \(P,R\) to each middle frame and remove the two pair contents, using hats for these normalizations. As in Extreme let
\[
 U_s=C(L_s,\widehat R)/Q_s^e,\quad
 V_s=C(\widehat P,L_s)/Q_s^e,\quad
 \tau_s=C(\widehat P,\widehat R)/Q_s^e,\quad M_s=\nu(\tau_s),
\]
where \(L_1=S,\ L_2=T\). Thus
\[
            U_s\widehat\Phi_P+V_s\widehat\Phi_R=\tau_s\Phi_{L_s}.     \tag{2}
\]
In frame 1 the logarithmic heights of \(V_1,U_1\) are strictly less than \(A_1,B_1\), respectively. In frame 2 the logarithmic height of \(U_2\) is strictly less than \(B_2\). Here
\[
\begin{aligned}
 A_1&=(e+5/2)w-c-eH_1,\\
 B_1&=(2e-3/2)(v+D)-d-\bar d-eH_1,\\
 B_2&=(2e-3/2)v-d-eH_2 .
\end{aligned}
\]
These are the cross bounds of Switch. As \(e\ge7\), the positivity of \(A_1,B_2\) gives \(H_1<2w,\ H_2<2v\). Using the adapted rational directions \(E_1,E_2\), in the conventions of [Block](Dec30IXBlock.md), gives
\[
 \begin{gathered}
     w+y_1\le H_1,\qquad v+t_2\le H_2,\quad
     c<(5/2)w,\quad d<(e-3/2)v,\\
        |H_1-H_2|\le D,\qquad t_1-t_2=D+H_1-H_2.                \tag{3}
 \end{gathered}
\]
The last line is (20) of Block.

Let \(z_P,z\) denote the orders in the original frames of the two pure coefficients of the denominators. In their respective scaled leading reductions the only terms are the two stated monomials, so all other terms remain absent in the comparisons at \(o(N)\) displacements. Define
\[
                  r_1=z_P+2w-c,\quad
                  r_2=z_P+2w+2D-c-\bar c,\quad m=z-d .
\]
The \(r_s\) are the orders of the normalized left first component, and \(m\) that of the normalized right first component in frame 2. We use \(m\) here only for this order.

In the outer determinant the term at \(X\)-index \(2e\) must come from the left first component times the right residual. Indeed the right first component is a pure \(Y\)-power and \(a<2e\). Thus the right residual contributes its \(X\)-index \(e-1\), which must occur also in its original scaled reduction. In particular
\[
\begin{aligned}
     M_1&\ge r_1+2(e-1)(v+D)-d-\bar d-e t_1,\\
     M_2&\ge r_2+2(e-1)v-d-e t_2.                                \tag{4}
\end{aligned}
\]
Only the two axes and middle terms of the cubic are involved here, and the \(X^{2e}\)-coefficient of \(Q_s^e\) has order \(e t_s\).

## A slope at the final midpoint

Move from frame 2 forward by \(v\), using just the local valuations, so that the remaining reverse displacement of \(R\) is \(v\). The \(X^2Y\)-coefficient of the primitive cubic now has order zero, since \(t_2<v\). At this point write \(r',m'\) for the two first-component orders after normalization of the pairs. The same comparison as (4) gives the order of their determinant at least
\[
                         r'+(e-1)v-\psi(v)>r'
\]
by (3). Since the two pairs are normalized, necessarily \(r'=m'\). Otherwise the product using the smaller first-component order would give the determinant with that smaller order. Divide by the common first-component order and take leading reduction, leaving the two residuals in their pair normalizations. On setting \(Y=1\), the leading left residual must be \(X^{a-1}\) times the leading right residual, up to a scalar, since the two first components have just the two monomials. This includes the case that both residuals are inactive.

Consequently **every active slope of \(\psi\) at \(v\) is at most one**. The first component has \(X\)-index zero. The other component cannot have an active index greater than one, since the degree of the left residual is \(a\). By concavity every later slope of \(\psi\) is at most one. We also have the following bounds on \(\phi\). Every active slope at \(w\) is at most two because \(\phi(w)\le c<(5/2)w\). At \(2w\) and later the bound is one. These two integral slope bounds use the initial value zero of \(\phi\).

## Two estimates at the rational directions

Set
\[
             \alpha=\nu(U_1(E_1)),\qquad J=\nu(V_2(E_2)).
\]
Both are finite by (2) and the rational zeros \(V_1(E_1)=U_2(E_2)=0\). The outside determinant does not vanish at either rational point. We will use
\[
                M_1<\alpha+A_1+4w,\qquad M_2<J+B_2+3v.            \tag{5}
\]
Here are details for both applications of the sparse argument in Cone.

In each frame take the substitution \(E+p^\ell Z E'\) in coefficient variables with a bounded complementary vector as there. Write \(\ell\) for the half-width, \(n\) for the degree of the pair on the near side, \(r\) for a bound on its active slopes at the midpoint and \(B\) for the strict height bound of the polynomial multiplying the other pair in (2). The data are
\[
\begin{array}{c|cccc|cc}
      &\ell&n&r&B&\text{near pair}&\text{near multiplier}\\ \hline
  1&w&a&2&A_1&\widehat\Phi_P&U_1\\
  2&v&b&1&B_2&\widehat\Phi_R&V_2 .
\end{array}
\]
The near pair has weighted order \(I\) between \((n-r)\ell\) and \(n\ell\). For instance in the second frame it is \(bv+\psi(v)-d\). In either case its leading reduction has a nonzero component divisible by the \((n-r)\)-th power of a linear polynomial with nonzero root. Indeed every active term has at least \(n-r\) copies of the coordinate vanishing in the leading direction, which under this substitution gives that linear polynomial. The other pair has weighted order \(O\le\ell\). For the first frame use the increase of \(\psi\) on an extra displacement of \(w\), and for the second that of \(\phi\) on the extra \(v\). These bounds follow from the slopes just obtained.

Write \(\xi\) for the weighted order of the near multiplier. Its leading polynomial has degree \(z_0\) with \(z_0\ell\le\xi\) and \(\xi\le\alpha\) or \(J\), respectively. If \(M_s>B+O\), the weighted order of the other product in (2) is at least \(I+\xi\). To see this, its top active index is at least that of its multiplier. The coefficient there has order less than \(B+O\) before weighting, by the height bound on the integral multiplier in bounded coordinates. It cannot be supplied by the right side of (2).

Thus the multiplier in the other product has no coefficients at indices \(i\) with \(i\ell\le I+\xi-O-B\), by its height. This gives a forbidden interval for the leading polynomial of the chosen near product component,
\[
                   I+\xi-M_s<i\ell\le I+\xi-O-B.
\]
The component has degree at most \(n+z_0\). We have \(r\ell+B+O\le I\) by the bounds \(A_1<(5/2)w,\ B_2<(e-3/2)v\) and \(e\ge7\). The [finite sparse test](Dec30IXMonomial.lean) yields
\[
                         M_s<\xi+B+O+(r+1)\ell,
\]
including the case \(M_s\le B+O\). This proves (5).

## Prices from opposite sides

Let \(\beta\) be the unscaled price of \(R\). First,
\[
                         \alpha+\beta<B_1+e(H_1-w-y_1).           \tag{6}
\]
Indeed at the real place the outer determinant in each frame is dominated by the numerator of \(P\) times the denominator of \(R\), since \(P\) has positive price on the scale of Switch. Evaluation on either unit direction \(E_s\) still loses at most \(e(H_1-w-y_1)\) or \(e(H_2-v-t_2)\), respectively, by the nonzero integral cubic values. In particular the numerator of the left law is of full size on the scale of Switch at \(E_1\). Its rational value shared with \(S\) has positive price at this scale. Thus the term in \(C(S,\widehat R)(E_1)\) using the denominator of \(S\) has a gain \(\gg N\), and the other term gains \(\beta=o(N)\). Using the order \(w+y_1\) of the cubic proves (6).

Combine (6), (5) and the first line of (4), using \(t_1-t_2=D+H_1-H_2\). The result is
\[
           \beta< e(D-H_2+t_2-y_1)+9w/2-z_P+(v+D)/2.             \tag{7}
\]

At the last rational direction let \(\rho\) be the price of the shared value on the left physical vector of the gap, and \(G_*\) the logarithm of its denominator in lowest terms as in Extreme. We have
\[
                         \rho\le\beta+e(H_2-v-t_2).
\]
Use the same real evaluation, now for the right denominator at \(E_2\), and the fact that moving the rational value between the left and right physical vectors respects its normalized absolute size.

Write \(h_T\) for the last intervening exponent. Let \(\mu\) be the minimum order of the original \(\Phi_R\) evaluated on the first vector in its own frame, with local orders \((v,0)\). Then \(\mu\ge\psi(v)\ge d-v\). The denominator value has order exactly \(z\), by its monomial in scaled reduction. Use the scalar test and the denominator estimate of Extreme, now with loss \(z-\mu\) and with \(Z\) the order of the denominator value of \(T\) at \(E_2\). By (2) this gives
\[
 \begin{aligned}
    \tfrac35(h_T+v-z+\mu+G_*)&\le h_T/2+G_*+\rho,\qquad
               Z+G_*+\rho<h_T/4,\\
      Z&=(2e-2)v+z-d+J-M_2 .
 \end{aligned}
\]
The reduced denominator is prime to the exceptional prime and the size condition follows from the midpoint lift as in (13) of Cone. Consequently
\[
                 (2e-2)v+J-M_2<3\rho/2+m/2 .
\]
Use the second bound of (5) and \(B_2=(2e-3/2)v-d-eH_2\) to obtain
\[
                \beta>e(v+t_2-H_2/3)-7v/3+(2d-m)/3.               \tag{8}
\]

We need \(m\le z_P+2w+2D\). In fact \(m=r_2\) by exactly the comparison at the final midpoint, this time made in frame 2 itself. The second inequality in (4) gives \(M_2>r_2\) by (3), so the two first-component orders in frame 2 agree.

Combining (7) and (8) proves (1). If \(D\le H_2\), then \(H_2\le2v,\ w\le H_2+D\le4v\). The right side of (1) is at most \(155v\), while the left side is at least \(2ev\). The [price and length bounds](Dec30IXMonomialPrice.lean) give a contradiction for \(e\ge78\). Thus \(D>H_2\). If there are just two intervening powers, the primitive cubic in frame 2 has a nonzero value of order at least \(D\) on the first vector of the internal gap, since its \(X\)-coordinate has that order. This is impossible. One intervening power gives \(D=0\) and is likewise excluded.

## Different laws already for smaller multiplicities

Suppose \(S=T\) as physical laws. Write \(n_2\) for the rational multiplicity of \(E_2\) in \(U_2\). In the second sparse argument, \(M_2>B_2+O\) by (3), (4). Therefore
\[
    I+\xi\le n_2v+B_2+O,\qquad
    \xi>M_2-B_2-3v,\qquad I\ge(2e-2)v,\quad O\le v.
\]
The first inequality uses the first nonzero coefficient of \(U_2\) before weighting and the weighted comparison. By (4) and \(H_2\ge v+t_2\) these give \(n_2>2e-5\), so \(n_2\ge2e-4\).

The two polynomials \(U_1,U_2\) then coincide in physical coordinates up to scalar. The rational factor of \(E_2\) costs height \(D\) in frame 1 and has unit value at \(E_1\), as in (27) of Block. This remains valid for \(D=0\). The two directions are distinct by their opposite local orders. Thus \(\alpha+n_2D<B_1\). The derivation of (7) consequently holds with \(\beta\) replaced by \(n_2D\). But \(w\le H_2+D\le2v+D\) and \(t_2+v\le H_2\) then give
\[
                    (e-9)D+(e-19/2)v<0.
\]
This [contradiction](Dec30IXMonomialBlock.lean) proves the assertion for \(e\ge10\).

## Verification scope

The linked Lean files prove the indicated finite polynomial and inequality statements. The setup, transports and comparison of leading terms, application of the scalar test and assembly remain on paper. The argument still allows several intervening powers carrying different laws and does not resolve the general centered-row question or the sum-of-three-cubes problem.
