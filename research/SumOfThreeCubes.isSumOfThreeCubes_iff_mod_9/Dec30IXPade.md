# A Padé argument at the internal rational direction

**Paper theorem.** Take the hypotheses of [WideZero](Dec30IXWideZero.md), including the scale choice there. For all sufficiently large \(e\), the change is impossible if the outer and internal half-widths satisfy
\[
                          80w\le161D .
\]
In particular the absolute size of the primitive cubic on the internal rational vector can have a loss. The proof also excludes a sequence for which the real comparisons below have limiting ratio \(w/D\le161/80\).

The setting has exactly two actual intervening powers, of distinct laws \(S,T\), different from the outer laws \(P,R\) of zero and positive limiting price respectively. Their outer cross is a scalar times \(Q^e\) for the cubic axial factor. The degrees are \(a=e+l,\ b=e+m+1,\ 1\le l\le m,\ l+m=e\). We retain the equalities of both outer half-widths and both internal cubic heights to \(w\), the positive middle half-width \(D\), and the slopes \(j=0,\ 1\le i\le \operatorname{ord}_X \bar D_R\) of [Window](Dec30IXWindow.md).

By [Loss](Dec30IXLoss.md) the only remaining possibility for large \(e\) is a **noncancelling** strict side tie as in [Tie](Dec30IXTie.md). For this tie we use small integer cross quotients as the inputs to a family of rational Taylor interpolation determinants. They are small at the real place. At \(p\) we get a large valuation by expanding along a family of approximate kernel columns. Both Laurent tails of the approximation contribute. Consecutive singular determinants give a rational function of small degree. A change to either of the two external weights then tests this function against a large power with a nonzero root.

## The noncancelling tie

Suppose we have examples with \(e\) unbounded. Use the normalization and limits of Loss and [Res](Dec30IXRes.md). We include the finite comparisons in this proof in the realization at each degree. Thus we include every determinant used at that degree, and whenever the necessary determinants vanish we include the coefficients and comparisons for the Padé relation used below. The inputs in the ordered group use only finite comparisons of sums and integer multiples. After realization in the reals take \(D\) as unit, divide degrees, polynomial orders and counts by \(e\), and pass to subsequential limits. Determinant orders use \(e^2\) in place of \(e\). We indicate explicitly when we use the actual degrees and orders. The weights themselves use units of \(D\) throughout.

Keep the first set of variables in Loss, including
\[
 W=w/D=2+z,\quad x=m-l,\quad L=(1-x)W/2,\quad B=(1+x)W/2,\quad
 N=M_1,\quad M=M_2,\quad h=\bar c .
\]
Use \(\rho\) for the price at the internal gap and \(\beta\) for the price of \(P\) in the unscaled comparison, now normalized. The estimates (1), (2) of Loss apply to this tie as well. We will use
\[
 \begin{gathered}
  N=M+x+h\ge 2B-d+x+i,\quad 0\le 32i\le3(1-z),\quad
  c\ge(2i+\omega)W,\quad d\ge\omega' W,\\
  \beta\ge W-B/2+3iW/2+d/2-b/2,\\
  u+i,\ v\ \le\min\big(B-d+i-\max(0,\rho-z),\
                 L-c-\max(0,\min(\rho,\beta)-z)\big),\\
               3s,\ 3t\le W+B-d+2\rho .
 \end{gathered}                                                     \tag{1}
\]
Here \(i+\omega,\omega'\) are the greatest active slopes at \(W\) in the two original outer frames, and \(u,v\) are the orders of \(U,V\) at the midpoint in Tie.

Write
\[
       H=s+u=t+v-i,\qquad \Delta=H+2i-W .
\]
If \(n\) is the multiplicity of the internal rational factor in the cross quotient \(J\) of \(S,T\), then
\[
                       W+H\le n\le2H+2i,\qquad \Delta\ge0 .
\]
The upper bound uses the term count in the two intervals of (5) of Tie and the [sparse lemma](Dec30IXConeSparse.lean). In fact if the leading polynomial of \(V\) at the midpoint has a root of multiplicity \(q_0\) at the internal rational direction, then
\[
                              q_0\le\Delta .                      \tag{2}
\]
Indeed its multiplicity is at most \(v\), the bound on its width. This is smaller than \(n\), so both products in the side tie have that factor in leading reduction. Remove it before applying the term count. Both widths decrease by \(q_0\), and the required multiplicity only decreases by \(q_0\). At finite degrees the term count has the constant offsets in Tie, which disappear in these inequalities.

We also have \(n\le3+u+v\). To see this even for the larger possible \(W\), the full-span bound gives
\[
       n\le3+u+v+\max(0,s-3+i)+\max(0,t-3).
\]
By (1), \(3s,3t\le W+3B+2z\le3W+1/2\), so each extra term is at most \(1/6\). Substituting this relaxed estimate in \(W+H\le n\) and using \(u+i,v\le W/2\) makes both extra terms zero. In particular \(2W-3-2i\le u+v\). If \(\rho\ge\beta\), (1) gives
\[
             u+v\le b-B-2c-d-3iW-i+2z ,
\]
which is too small since \(b-B\le 1/2-z/2\).

Set \(u+i=W/2-y-j_0,\ v=W/2-y+j_0\). Thus \(s,t=W/2+\Delta-i+y\pm j_0\), respectively. With \(\rho<\beta\), the last two lines of (1) give
\[
     c+xW/2+|j_0|\le y,\qquad
     3\Delta+y+5|j_0|+d+2c-3i+xW/2\le 2z .
\]
The following are the [bounds we need](Dec30IXPadeRange.lean).
\[
\begin{aligned}
   9i,\ 3\Delta&\le2z,\qquad i+(\omega+\omega')/2\le z/2,\\
   \Lambda:=(B-d-v+i)+(L-c-v)&\le4z,\qquad
   \delta:=N+s-b-v\ge1/2 .
\end{aligned}                                                       \tag{3}
\]
Thus when \(z\le1/80\) we can use \(i\le1/360,\ q_0\le1/120,\ \Lambda\le1/20\).

## The rational inputs

We return to finite degrees. Use the rational directions and chart of [Angular](Dec30IXAngular.md). Take the first frame. The adapted internal direction is \(E\), the first external direction \(E_1\), and the last external direction transports to \(\lambda E+P_0 E_1\), where \(P_0=p^D\) up to bounded rounding. We may rescale the directions by bounded rationals. The rational number \(\lambda\) is a unit up to bounded orders, with logarithmic height at most \(D\) and denominator of bounded logarithmic height. Use
\[
      E+P_0 Z E_1,\qquad \zeta=1-\lambda Z,\qquad L_0=W+1 .
\]
Thus \(Z=0,\ \zeta=1\) is the internal rational direction. At the midpoint the two changes of variables, from the monomials of the local weighted chart to the rational chart, and between \(Z\) and \(\zeta\), are invertible over the local valuation ring up to bounded orders.

In this affine chart take the two small integral quotients of (1) of Res. Define
\[
     A(Z)=p^{-D(b+v-i)} U_S(E+P_0 Z E_1),\qquad
     D_1(Z)=p^{-Dv}\zeta^b V(E+P_0 Z E_1).
\]
The letters \(b,v,i\) in powers here are their actual versions before division by \(e\). Choose the powers of \(p\) by rounding the corresponding orders in the original units. These two rational polynomials have midpoint order zero. Indeed the strict tie forces order \(b+v-i\) for \(U_S\), as in [WideFull](Dec30IXWideFull.md). The constant term of \(D_1\) is nonzero by WideZero. Its leading reduction has order at most \(q_0\) at \(Z=0\) by (2), allowing the finite-degree offsets.

For the coefficient of \(Z^j\) the real logarithmic bounds in units of \(D\) are
\[
 \begin{array}{ll}
       H_A+j,& H_A=B_1-(b+v-i),\\
       H_B+j,& H_B=A_1-v ,
 \end{array}                                                       \tag{4}
\]
respectively, with \(A_1,B_1\) as in WideFull. The coefficients have denominators away from \(p\) of bounded logarithmic size. In particular \((H_A+H_B)/e\to\Lambda\). This uses the bound on \(\lambda\), including in the expansion of \(\zeta^b\).

## The local Laurent relation

Let \(\mathcal P\) be the midpoint left residual divided by its content of order \(i\), and \(\mathcal C\) the midpoint right residual divided by its content and by \(\zeta^b\). Use the scalar unit factors making the residual component of (1) of Res read
\[
                \nu(A\mathcal P + D_1\mathcal C)\ge N+s-b-v.        \tag{5}
\]
Indeed the two products on the left before removing content have orders \(b+v\), and the right side has order at least \(N+s\). Both normalized residuals have order zero by Window. We need the following more precise statements.
\[
 \begin{aligned}
  \mathcal P&=\sum_{j=0}^{a} P_j\zeta^j,
    &\nu(P_j)&\ge L_0\max(0,j-i),\\
  \mathcal C&=\sum_{j=0}^{b} C_j\zeta^{-j},
    &\nu(C_j)&\ge L_0 j .                                        \tag{6}
 \end{aligned}
\]
Here \(C_0\) has order zero. The two outside weights also have binomial factors.

* At \(\nu(\zeta)=L_0\), \(\mathcal C\) has order zero. After multiplication by the \(b\)-th power of the scaled variable its leading reduction is a polynomial of degree \(b\) with a nonzero root of multiplicity at least \(b-\omega'\).
* At \(\nu(\zeta)=-L_0\), \(\mathcal P\) has order \(-iL_0\). Its leading reduction after removing that order is a polynomial of degree at most \(a\), divisible by the \(i\)-th power of the scaled variable and with a nonzero root of multiplicity at least \(a-i-\omega\).

To verify these facts write the local midpoint coordinates of a point of the rational chart as
\[
                   X=x_0+p^{(W+1)D}r Z,\qquad Y=y_0+s_1 Z ,
\]
with the four scalars of order zero, absorbing bounded rounding in them. These are the coordinates of Angular after removing \(P_0\) from the second entry. The order of \(s_1+\lambda y_0\) is **exactly** \(L_0\) in units of \(D\), since the last external direction has second coordinate of order \(W\) in frame 2 and the transition adds two. Thus in \(X,Y\) viewed as affine functions of \(\zeta\), the coefficient orders are respectively \(0,L_0\) and \(L_0,0\).

At positive weight \(L_0\), take \(\zeta=p^{L_0D}\xi\). Then \(X\) reduces to a nonzero constant and \(Y/p^{L_0D}\) to an affine linear form with **both** coefficients nonzero. In the original right residual the local substitution at the midpoint is \((p^{(2W+1)D}X,Y)\) with the content \(d\) removed. It now becomes the reverse displacement \(W\), with a scalar of order \(bL_0\) by homogeneity. The content removed is still \(d\), and \(\zeta^{-b}\) offsets the scalar. Before multiplication by \(\xi^{-b}\), the leading terms have original \(X\)-indices at most \(\omega'\), and include index zero by the constant slope beyond \(W\). This proves the first assertion.

At weight \(-L_0\), take \(\zeta=p^{-L_0D}\xi\). Then \(X\) reduces to an affine linear form with both coefficients nonzero and \(p^{L_0D}Y\) to a nonzero multiple of \(\xi\). The left residual originally uses the forward displacement \(2W+1\) with content \(c+i\) removed. It now uses displacement \(W\) with content \(c-iW\), giving order \(-iL_0\). The original \(Y\)-indices in this leading polynomial are in \([i,i+\omega]\), including index \(i\) by (5) of Window. Hence the stated factors. The two weighted orders, together with order zero at the midpoint and the degrees, give (6).

## The determinants

For each positive integer \(h_*\) take the matrix of the map
\[
 (U,V_*)\ \longmapsto\ A U+D_1 V_* \pmod {Z^{2h_*}},
              \qquad \deg U,\ \deg V_*<h_* ,
\]
in the monomial bases. We claim that for all sufficiently large \(e\) **every** determinant in the interval
\[
                     \lceil e/8\rceil\le h_*\le\lfloor3e/10\rfloor    \tag{7}
\]
is zero. Otherwise take one nonzero determinant per example along a subsequence with \(h_*/e\to m_*\). By (4) its order in units of \(D\) is at most
\[
                 h_*(H_A+H_B)+h_*^2 .
\]
Indeed it is a nonzero rational with denominators away from \(p\) of bounded logarithmic size. Each term in its expansion uses all the row indices \(0,\ldots,2h_*-1\) once, and the column shifts \(0,\ldots,h_*-1\) twice. The difference of their sums is \(h_*^2\).

Work locally at \(p\). For \(0\le j<h_*-i\), use the column given by the truncation of
\[
                 (\zeta^j\mathcal P,\ \zeta^j\mathcal C)
\]
to powers of \(\zeta\) in \([0,h_*-1]\) in each component. These columns have independent reductions, since the second components reduce to the distinct monomials times \(C_0\). They can be completed with integral columns to a basis of determinant order zero. Here the valuation and reduction ignore bounded errors, as for all fixed-degree operations in Res.

The image of each selected column is a sum of the following vectors, by (5), (6). Truncate all images to the \(2h_*\) Taylor coefficients in \(Z\). Negative powers of \(\zeta\) are regular there with coefficients of nonnegative order.

1. One vector of order at least \(N+s-b-v\).
2. Multiples of \(A\zeta^k\) for \(k\ge h_*\), with multiplier order at least \(L_0(k-i-j)\).
3. Multiples of \(D_1\zeta^{-k-1}\) for \(k\ge0\), with multiplier order at least \(L_0(k+1+j)\).

Expand in these columns by multilinearity. In each nonzero term, the \(k\)'s in the second list are distinct, and so are those in the third. If \(u_*\) second-list choices occur, the sum of \(k-i-j\) is at least \(u_*^2\). Indeed \(k-h_*\) and \(h_*-1-i-j\) are two lists of distinct nonnegative integers and we add one per choice. Similarly \(v_*\) third-list choices cost at least \(v_*^2\) before multiplying by \(L_0\). Write \(w_*\) for the number from the first list. All other columns have nonnegative orders.

Choose a nonzero term of minimum order. Dividing the counts by \(e\) and taking limits gives nonnegative \(u_0,v_0,w_0\) with
\[
  u_0+v_0+w_0=m_*-i,\qquad
  3(u_0^2+v_0^2)+\delta w_0\le m_*^2+\Lambda m_* .
\]
This is [impossible](Dec30IXPadeCost.lean) for \(1/8\le m_*\le3/10\) by (3). In fact the left side is at least
\[
                   3(m_*-i-w_0)^2/2+w_0/2 .
\]
For \(m_*\le3/20\) use the lower bound with \(w_0=0\), and for \(m_*\ge3/20\) use \((m_*-i)/2-1/24\). Both are strictly greater than \(m_*^2+m_*/20\) in their respective ranges.

## A single long contact

Since \(D_1(0)\ne0\), the consecutive vanishings give a pair of coprime rational polynomials \(U,V_*\) with
\[
  k_*=\max(\deg U,\deg V_*)<\lceil e/8\rceil,\qquad
                  Z^{k_*+\lfloor3e/10\rfloor+1}\mid A U+D_1 V_* . \tag{8}
\]
To see this, first remove the common divisor from a kernel pair at the first size \(m\) in (7). This loses at most the degree of that divisor in order of contact and gives order at least \(k_*+m+1\). If this holds at size \(m\), compare with a kernel pair \(U',V_*'\) at \(m+1\). The determinant \(UV_*'-U'V_*\) has degree at most \(k_*+m\) and vanishes through that degree by the two contacts and \(D_1(0)\ne0\). Thus the new pair is a polynomial multiple by a factor of degree at most \(m-k_*\). Its order at least \(2m+2\) proves the next step. The [polynomial proof](Dec30IXPadeJet.lean) and the [square matrix implication](Dec30IXPadeMatrix.lean) are in Lean.

Scale this pair to joint order zero at the midpoint. It is still polynomial in \(\zeta\), by the change of variables above. Consider the Laurent polynomial
\[
                   \mathcal E=V_*\mathcal P-U\mathcal C .
\]
Before normalization by \(e\) we have the identity
\[
 D_1\mathcal E=\mathcal P(AU+D_1V_*)-U(A\mathcal P+D_1\mathcal C).
\]
If \(w_*\) is the order of \(\mathcal E\) and \(w_*<N+s-b-v\), the leading reduction of the left side has a zero at \(\zeta=1\) of multiplicity at least \(k_*+\lfloor3e/10\rfloor+1\). By (6) the leading reduction of \(\mathcal E\) has support in
\[
                   [-w_*/L_0,\ k_*+i+w_*/L_0].
\]
The multiplicity of \(D_1\) in reduction is the one controlled in (2). Thus in normalized limits, writing \(w_2=\lim w_*/e,\ r=\lim k_*/e\),
\[
     w_2<\delta\quad\Longrightarrow\quad
       r+3/10\le q_0+r+i+2w_2/L_0 .                             \tag{9}
\]
We establish the finiteness and upper bound on these orders next.

## The two angular tests

Use finite degrees first. If \(w_*=0\) there is nothing to prove for the upper bound. Otherwise the midpoint reductions satisfy
\(\overline V_*\overline{\mathcal P}=\overline U\overline{\mathcal C}\).
Both \(U,V_*\) have order zero by (6) and the joint normalization. Let \(l_0\) be the least active exponent of \(U\) in \(\zeta\), and \(k_0\) the largest active exponent of \(V_*\). Since \(\overline{\mathcal C}\) is constant,
\[
                            l_0\le k_0+i .
\]

At weight \(L_0\), \(U\) has order at most \(l_0 L_0\) and leading degree \(d_0\le l_0\). The leading reduction of \(U\mathcal C\), after clearing the negative power \(\xi^{-b}\), has degree between \(b\) and \(b+d_0\) and a nonzero root of multiplicity at least \(b-\omega'\). We have \(d_0+\omega'<b\) eventually by (3) and \(k_*/e\le 1/8+o(1)\). Thus some coefficient of this polynomial at an index in
\([b-(d_0+\omega'+1),b-1]\) is nonzero. Indeed the degree bound and multiplicity permit at most \(d_0+\omega'\) missing coefficients. This term has **negative** exponent before clearing and cannot be cancelled by \(V_*\mathcal P\). Undoing the weight gives
\[
                   w_*\le L_0(2l_0+\omega'+1).                   \tag{10}
\]
This also proves \(\mathcal E\ne0\).

At weight \(-L_0\), \(V_*\) has order at most \(-k_0 L_0\), and its least active exponent is at least \(k_0\). Now use \(V_*\mathcal P\), of order at most \(-(k_0+i)L_0\). Its leading reduction has degree at most \(k_*+a\), least exponent \(t_0\ge k_0+i\), and a nonzero root of multiplicity at least \(a-i-\omega\). In particular its degree exceeds \(k_*\) eventually. Some coefficient with index \(k\) satisfying
\[
                   k_*< k\le 2k_*-k_0+i+\omega+1
\]
is nonzero. Indeed if \(t_0>k_*\), use \(t_0\le k_*+i+\omega\). Otherwise remove \(\xi^{t_0}\) and use the same missing-coefficient bound above \(k_*\). The other product \(U\mathcal C\) has no such exponent. Undoing the weight gives
\[
                   w_*\le L_0(2k_*-2k_0+\omega+1).               \tag{11}
\]
Adding (10), (11) and returning to the limits gives
\[
             w_2\le L_0\big(r+i+(\omega+\omega')/2\big)
                        \le (3+1/80)(1/8+1/160)<2/5 .
\]
In particular \(w_2<\delta\). Equation (9) would require \(3/10\le1/120+1/360+4/15\), impossible. This proves the paper theorem.

## Verification scope

The [angular checks](Dec30IXPadeShift.lean) prove the sparse coefficient tests and the final real contradiction. The other linked Padé modules prove the indicated normalized inequalities, distinct offset bound, and (8) from the singular determinants. The weighted substitutions and reductions, the deduction of (5), (6), the determinant expansion using orders, passage to limits and assembly are on paper. The remaining variable-width range and other configurations for the centered-row problem are open in this note. The result does not establish a representation by three cubes.
