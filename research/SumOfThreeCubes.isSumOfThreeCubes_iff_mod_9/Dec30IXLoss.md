# Cancellation with unrestricted internal cubic size

**Paper theorem.** In the hypotheses of [WideZero](Dec30IXWideZero.md), for all sufficiently large \(e\), the strict side tie there cannot cancel identically in leading reduction. This requires no assumption on the logarithmic size of the internal evaluation of the cubic. Consequently any such change requires a positive loss at that evaluation by [WideFull](Dec30IXWideFull.md).

We retain the hypotheses on the two distinct intervening laws \(S,T\), the outer laws \(P,R\) of degrees \(a=e+l,\ b=e+m+1\) with \(l+m=e,\ 1\le l\le m\), the respective zero and positive limiting prices and the pure power \(Q^e\) in the outer cross. The two outer half-widths and the intervening cubic heights are \(w\). The internal half-width is \(D>0\). We keep \(j=0,\ 1\le i\le\operatorname{ord}_X\bar D_R\) in [Window](Dec30IXWindow.md) and the scale choice of [Angular](Dec30IXAngular.md).

The key is to count roots through the two halves of the internal gap separately. The side tie specifies an exact weighted order at the midpoint. The first step already gives much of the required gain if the quotients have large midpoint orders. If the orders are small, changing the weight forces large gains on the second step.

## Parameters

Suppose there are examples with unbounded \(e\) and identical leading cancellation. Use the real limits of WideFull with the same order of operations, first realizing the comparisons at each finite degree as in Res. Here and below all statements using \(W=w/D\) are in those realizations or their limits. The degree and resultant bounds allowing a convergent subsequence still hold since the Sylvester argument of Res uses the absolute size of the whole cubic, independent of the evaluation. We divide polynomial orders and degrees by \(e\), using \(D\) as unit for the orders, except where finite degrees are explicitly indicated. In particular
\[
 \begin{gathered}
 W=w/D,\quad z=W-2,\quad x=m-l,\quad I=iW,\qquad
 L=lW,\quad B=mW,\quad h=\bar c,\\
 a=(3-x)/2,\quad b=(3+x)/2,\quad
 M=M_2,\quad N=M_1=M+x+h,\quad K=N-b.
 \end{gathered}
\]
Here \(z\) measures the excess above two. The width and price bounds in WideZero give
\[
 \begin{gathered}
 0\le z\le 1,\qquad (3W+1)x+14I+4h+2d\le3(1-z),\\
 0\le i\le h\le2i,\quad x\ge0,\quad c\ge2I,\quad 0\le d\le B,\\
 M\ge2B-d,\qquad N\ge2L-c,\qquad
 \beta\ge W-B/2+3I/2+d/2-b/2 .
 \end{gathered}                                                     \tag{1}
\]
In particular \(x\le3/7,\ i\le3(1-z)/32\). Keep \(q,q'\) for the multiplicities of \(J\) at the two external directions, as in [Res](Dec30IXRes.md). Write \(U_0=u+i,\ V_0=v\). The other parameters we use are
\[
 \begin{gathered}
 G=3-i,\qquad p_0=(U_0+V_0)/2,\quad
 p_1=p_0+i/2,\qquad j_0=(V_0-U_0)/2,\quad j_1=|j_0|,\\
             s_0=G/2+j_0,\qquad t_0=G/2-j_0 .
 \end{gathered}
\]
These are local labels. In particular \(p_0\) here denotes an average, not a slope. The strict side tie and identical leading cancellation give \(s-t=2j_0\) and \(s+t\ge G\). Thus \(s-s_0=t-t_0\ge0\).

Let \(\lambda\in[0,z]\) be the loss in the absolute logarithm of the primitive cubic at the internal vector, before division by \(e\). The upper bound follows from order at least two. Denote the price of the shared value there by \(\rho\). The four bounds at (1) of WideFull and its proof, with the loss retained, give
\[
\begin{aligned}
 U_0,\ V_0&\le B-d+i-\max(0,\rho-\lambda),\\
 U_0,\ V_0&\le L-c-\max(0,\min(\rho,\beta)-\lambda),\\
 3s,\ 3t&\le W+B-d+2\rho .
\end{aligned}                                                       \tag{2}
\]
Indeed division by the evaluated \(Q^e\) can cost an extra \(\lambda\) on each cross estimate, and we also have the direct height bounds. In the determinant estimates for the orders of the two denominators the order of the evaluated \(Q^e\) is at most \(W-\lambda\). This absorbs the extra \(\lambda\). The strict determinant slack in WideFull is unchanged.

Since \(\rho\ge9/4-3i/4-(W+B)/2+d/2\), we obtain
\[
 \begin{gathered}
 U_0,\ V_0\le 1/4+9z/4-x/4-13i/4-d/2,\\
 0\le j_1\le p_0,\qquad
 p_1+j_1\le 1/4+9z/4-d/2,\qquad p_1+j_1\le 3/2-4d/3,\\
 3/4\le s_0,t_0\le9/4,\qquad W-d-p_0\ge1 .                       \tag{3}
 \end{gathered}
\]
For the second upper bound on \(p_1+j_1\) use \(B\le3/2-(x+14I+4h+2d)/6\) in (2). This also gives \(\max(U_0,V_0)+i\le3/2\). The last comparison follows by combining the two upper bounds. If \(z\le4/5\), then \(s,t<G\) since \(3s,3t\le W+3B+2\lambda-3d\le3W+1/2\).

## When the weight can be moved

Say that \(r\) is available if \(r=0\) or if
\[
 \begin{gathered}
 z\le4/5,\quad 0<r<1,\qquad
 p_1<1/2+z,\qquad (1+r^2)p_1<(1-r)(1/2+z+3r/2).
 \end{gathered}                                                     \tag{4}
\]
For every such \(r\),
\[
                         S_2\ge(1+r)s_0,\qquad
                         T_2\ge(1+r)t_0 .                         \tag{5}
\]
It suffices to consider positive \(r\). The argument for (3) of WideFull needs \(s,t<G\), the strict side tie and \(u\le B-d,\ v\le L-c\), all available here. Use the same symbols \(X,Y,\Delta,D_0\) as there. Thus
\[
 \begin{aligned}
 D_0&=(s+t)/2-p_0+W-3,\qquad \Delta\ge D_0+X+Y,\\
 X&\ge\min(j(G-t),\Delta-P_j),\qquad
 Y\ge\min(j(G-s),\Delta-Q_j),\\
 P_j&=ij+u j/(1-j),\qquad Q_j=vj/(1-j)
 \end{aligned}
\]
for \(0<j<1\). For \(0\le j\le r\) both
\[
  (1-j)(D_0+j(G-s)-P_j),\qquad (1-j)(D_0+j(G-t)-Q_j)
\]
are at least
\[
                   (1-j)(1/2+z+3j/2)-(1+j^2)p_1 .
\]
In fact if one replaces the last negative term by \(-p_1-j_1j^2\), the excesses of the two expressions over that stronger bound are
\[
 \begin{aligned}
   &(1-j)^2(s+t-G)/2+j^2(3i/2+j_0+j_1),\\
   &(1-j)^2(s+t-G)/2+j^2(i/2-j_0+j_1),
 \end{aligned}
\]
respectively. Use \(s+t\ge G\) and \(j_1\le p_0\le p_1\). The lower bound is concave and strictly positive at both endpoints by (4). If \(j_*=\min(X/(G-t),Y/(G-s))<r\), we get \(P_{j_*}<D_0+Y\) and \(Q_{j_*}<D_0+X\). These strict bounds persist at some \(j\in(j_*,r)\). Thus \(\Delta-P_j>X,\ \Delta-Q_j>Y\), a contradiction at the smaller ratio. Hence \(X\ge r(G-t),\ Y\ge r(G-s)\). Use \(s-s_0=t-t_0\ge0\) to obtain (5).

A second sufficient condition for (5) at \(r=1/2\) is \(z\le4/5,\ p_1<1/2+z,\ p_1+j_1\le1/2\). Indeed the above lower bound can be replaced by
\[
                 (1-j)(1/2+z+3j/2)-p_1-j_1 j^2,
\]
again concave with strictly positive endpoints.

## Rational zeros at the external directions

Let \(n_1,n_2\) denote the multiplicities in the first and last quotients \(V,U\) from (25) of [Block](Dec30IXBlock.md). We need
\[
                             q<a\le n_1,\qquad q'<\min(b,n_2)                  \tag{6}
\]
at the original finite degrees. As in Res, let \(k,k'\) be the respective normalized degrees of \(S,T\) less three, and
\[
             \epsilon=k+3-W-S_2,\qquad \epsilon'=k'+3-W-T_2.
\]
Then \(q\le\epsilon,\ q'\le\epsilon'\) in the normalized limits by the rational factor costs of Res, with the heights of the full cubics included as \(W\) in the bounds on the two internal quotients. Both \(k,k'\) are positive. Indeed (3) and its first line give
\[
   s_0,t_0\ge(3-i-\max(U_0,V_0))/2\ge 11/8-9z/8>3-W,
\]
and \(S_2\ge s_0,\ T_2\ge t_0\).

First take the original degrees and orders in units of \(D\). If \(q'\ge n_2\), the alternating minor identity in frame 2 and nonvanishing of \(V_T\) at \(E_2\) force \(U_{S,2}\) to have that rational root with multiplicity at least \(n_2\). Dividing \(U_S\) in frame 1 by these factors costs logarithmic height \(n_2\) without affecting its order \(\alpha\) at \(E_1\). Hence
\[
  n_2+\alpha<B_1,\qquad N<A_1+(\omega+1)W+\alpha
\]
with \(A_1,B_1\) in their finite versions. As \(N\ge2mW-d+(m-l)+h\) and \(c\ge(2i+\omega)W\), we get
\[
              n_2<b-1/2+(2-2i)W-(m-l)(1+W)-h.
\]
But \(i\ge1,\ h\ge i+J\), where \(J\) here is the terminal slope from (5) of Window. This contradicts \(n_2\ge b-1-J\). Thus \(q'<n_2\). Repeating the height comparison with \(q'\) factors instead gives \(q'<b\).

If \(q\ge a\) along a subsequence, then \(V_T\) in frame 2 has at least \(a\) copies of the rational factor from \(E_1\), by the same identity in frame 1. Return to normalized limits. Apply (34) of Block in frame 2 to the numerator identity of \(T\) normalized as at (35) there. At \(E_2\) the term containing \(U\) has multiplicity at least \(b-i\), the normalized right numerator has no loss in size, and the other term has the \(a\) factors just found. After removal of the corresponding factors of norm one this last term has absolute logarithm at least \(-C\) at \(E_2\), where
\[
                   0\le C=L-c-h-\alpha'\le d-xW-c-h .
\]
This is the estimate for \(C_V\) at (36) of Block, since each integral factor of \(E_1\) costs one and has unit value at \(E_2\). Here \(\alpha'=\nu(V_T(E_2))\ge B-d\) as in WideFull. The two real directions have separation loss at most one. Thus (34) gives
\[
    \beta\le i+2C,\qquad
    d\ge (W-1)/2+(7W-1)x/6+(11I+2i)/3
                          \ge (W-1)/2+2x+8i .
\]
The second inequality uses (1). Consequently \(z\le1/2\), and (2), (3) give
\[
       \max(U_0,V_0)\le 1/2-7i,\qquad p_1\le 2z.
\]
The second sufficient condition for (5) holds. Hence \(S_2\ge 15/8\). On the other hand the Sylvester bound
\[
                   Wk\le 3W/2+9/4-ad
\]
and \(a\le q\le\epsilon\) imply
\[
           S_2\le 3-W+9/(4W)+x/2-ad/W<15/8,
\]
using \(a\ge9/7,\ d/W\ge1/4+2x/3\). This proves (6) at all sufficiently large finite degrees. Thus \(q\le a,\ q'\le b\) in the normalized limits.

## The two-step root count

Use the notation of (7) of WideFull, writing \(R_0=M-2B+d\), \(A=\max(a,M/W)\), with \(F,H\) as defined there. Let \(X_S,Y_S,X_T,Y_T\) be the weighted orders of \(U_S,V_T\) at internal weights \(2,2+W\). The corresponding midpoint orders of those forms are exactly
\[
              U_1=b+V_0-i,\qquad V_1=a-h+U_0
\]
by the strict side tie. In addition to the comparisons in WideFull we have
\[
 \begin{aligned}
 X_S&\ge\min(N+S_2,2b+V_0)-h,\\
 X_T&\ge\min(M+T_2,2a-h+u).
 \end{aligned}                                                     \tag{7}
\]
For example in the syzygy in frame 1, the left pair has order \(h\) at weight two, while the right pair has order \(2b\) and \(V\) has order at least \(v\). For the syzygy in frame 2 the two orders are \(2a-h,0\). All comparisons of rational factors used in the bounds for \(Y_S,Y_T\) in WideFull hold by (6).

Take an available \(r\le5/6\) and set
\[
           d_S=\min(r s_0,2b-s_0),\qquad d_T=\min(r t_0,2a-t_0).
\]
These two symbols refer to truncated slopes. Both are nonnegative by (3). Each slope is at most \(b,a\) respectively, since \(r\le1\). At internal distance \(\theta\), the order of the pair of \(S\) is at least
\[
             s_0\min(\theta,1)+d_S\min(\max(\theta-1,0),1)
\]
by (5), \(s\ge s_0\), and concavity. Use this lower bound in the internal estimate for roots of \(U_S\) in Res. For distances below \(2+W\), we can use as target the displayed bound plus \(N-b\theta\). At distance at least \(2+W\), truncate \(\theta\) at \(2+W\). The target is then nonpositive even after restoring \(Wb-N\) at the \(q'\) rational roots, since \(s_0+d_S\le2b\).

At the internal roots of \(V_T\) use the corresponding target with \(t_0,d_T,M,a\) instead of \(s_0,d_S,N,b\), using the larger slope \(A\) after weight two. This gives the gain \(WA-M\) at the \(q\) rational roots. In the angular comparison at (11) of Res the target is again at most \(M+t_\theta-p_\theta\) where used. We allow \(M+x/2\) as the cost per unit of unmatched width in that proof. Indeed at \(\theta\le1\), the target less the weighted order of \(U\) is at most \(M+(t_0-a-u)\theta\le M+x/2\) by concavity of the order of \(U\) and \(t_0-a-u=(x-u-v)/2\). This difference is nonincreasing thereafter since \(d_T\le a\). The proof of (11) uses the second bound only as an upper bound on the loss for the unmatched width. The external annuli cost at most \(M\) per unit as in WideFull. The total angular cost is therefore at most \(Mi+xi/2\).

Summing by (10) of Res and applying the Sylvester upper bound gives
\[
 \begin{aligned}
 W(k+k')\le{}&F+H+b(S_2+x)+a(T_2-x-h)-s_0 U_1-t_0 V_1\\
             &\quad-d_S(X_S-U_1)-d_T(X_T-V_1)+xi/2 .
 \end{aligned}                                                     \tag{8}
\]
Indeed the internal losses before slope gains for \(V_T\) sum, up to content terms, to \(aX_T+A(Y_T-X_T)\). This is at most \(aZ_T+A(Y_T-Z_T)\) for \(Z_T=T_2-x-h\), by \(X_T\ge Z_T,\ A\ge a\). For \(S\) the analogous upper bound is \(bY_S\). The coefficients of the unweighted contents in the lower bounds for the two resultant orders are \(k+a+b-1-s_0\) and \(k'+a+b-(1-2i)-t_0\). These are nonnegative by (5) and \(k\ge W+S_2-3,\ k'\ge W+T_2-3\). As in Res, one can first use the actual orders and degree ratios, reducing each target by a uniform \(o(1)\) if necessary on the truncated intervals. The total masses in this normalization are bounded.

In the bound on \(F+H\) of WideFull retain two nonnegative costs and the full coefficient of \(i\). The resulting bound is
\[
 \begin{aligned}
 F+H\le{}&W(\epsilon+\epsilon')+9/2+W/2+2d-2x-29i/2\\
         &\quad -(W-b)(\epsilon-q)-(W-A)(\epsilon'-q').
 \end{aligned}
\]
Indeed these are the two losses at the first step of estimating \(H\), and \(2bc+(1+b)h\ge12i+5i/2\). Define
\[
 \begin{aligned}
 P_*={}&(W-b)(S_2-s_0)+(W-a)(T_2-t_0)\\
       &+(W-b)(\epsilon-q)+(W-A)(\epsilon'-q')\\
       &+d_S(X_S-U_1)+d_T(X_T-V_1).
 \end{aligned}
\]
All terms are nonnegative. Substitution into (8) gives
\[
 \begin{aligned}
 W(G+2W-6)+G p_0+2j_0^2+P_*\le{}&
        9/2+W/2+2d-2x+x^2-29i/2\\
        &+s_0 i+(t_0-a)h+xi/2 .
 \end{aligned}
\]
We used \(s_0 V_0+t_0 U_0=G p_0+2j_0^2\). In particular
\[
       f+P_*+3x/2+5i\le0,\qquad
       f=53z/10-179/50+3p_1-2d .                                 \tag{9}
\]
For this use \(s_0 i+(t_0-a)h\le 27i/10\), by \(h\le2i,\ a\ge9/7,\ s_0+t_0\le3,\ s_0,t_0\le9/4\). Replacing \(G\) by three and \(p_0\) by \(p_1\) on the left costs at most \(6i\). The constant part uses \(2(z-1/5)^2\ge0\).

## Two lower bounds on the gain

First take \(r=0\). The \(q'\) copies of \(E_2\) in \(U_S\) each increase their order by \(W\) between the two weights defining \(X_S,Y_S\), and likewise for the \(q\) copies in \(V_T\). Therefore \(Y_S-X_S\ge Wq'\) and \(Y_T-X_T\ge Wq\). Use the upper bounds in WideFull and (7) to get
\[
 \begin{aligned}
 S_2-s_0+\epsilon-q
   &\ge\min(M,3/2+p_0+i/2-h)-B-I,\\
 T_2-t_0+\epsilon'-q'
   &\ge\min(N,3/2+p_0-i/2)-L+2I .
 \end{aligned}
\]
Their sum is at least \(K_0-i\), where \(K_0=\min(W-2d,3-W+2p_1)\), by \(N\ge M\ge W-d,\ I\ge h\). Since \(W-b\ge(1-x)/2,\ A\le b,\ K_0\le3\), we obtain \(P_*\ge K_0/2-3x/2-i/2\). Hence
\[
                         f\le0,\qquad f+K_0/2\le0 .                \tag{10}
\]

Now let \(0<r\le5/6\) be available, and write \(C_r=\min(3/2,1+3r/4)\). From (5), (7) and \(W-d-p_0\ge1\) we have
\[
             X_S-U_1\ge C_r-i,\qquad X_T-V_1\ge C_r-x/2-i.
\]
For example for \(S\) we take the smaller of \(K+S_2-V_0+i-h\) and \(b+i-h\), bounded below by \(W-d-p_0+r s_0+i/2\) and \(3/2-i\) respectively. The other pair gives the smaller of \(K+T_2-U_0\) and \(a-i\). The truncations of \(r s_0,r t_0\) in \(d_S,d_T\) cost a total of at most \(2j_1+x\). Only one can be truncated since \((1+r)G\le6\). Consequently
\[
 \begin{aligned}
 P_*&\ge r\big((W-3/2+C_r)G-iG-xs_0/2\big)-3j_1-3x/2\\
    &\ge 3r(1/2+z+C_r)-5i-5x/2-3j_1 .
 \end{aligned}
\]
Thus
\[
                  f+3r(1/2+z+C_r)-x-3j_1\le0 .                  \tag{11}
\]

## Final comparison

The remaining arithmetic is linear at each of four fixed weights. We have
\[
 \begin{gathered}
 z,d,x\ge0,\qquad 2d+7x\le3-3z,\quad 0\le j_1\le p_1,\\
 p_1+j_1\le1/4+9z/4-d/2,\qquad p_1+j_1\le3/2-4d/3.
 \end{gathered}
\]
From \(f\le0\) we get \(z<4/5\). The second bound in (10), splitting according to the smaller term in \(K_0\), forces
\[
               p_1<1/2+z,\qquad p_1<3(1+z)/5 .
\]
By (4) we may use \(r=1/3\). The successive consequences of (11) are
\[
 \begin{array}{c|l}
   r & \text{consequence}\\ \hline
   1/3 & p_1<1/2+2z/5\\
   1/2 & p_1<9/26+3z/13\\
   2/3 & p_1<21/122+6z/61\\
   5/6 & \text{contradiction}.
 \end{array}
\]
Each of the first three inequalities supplies exactly the missing comparison in (4) for the next row. This proves the paper theorem.


## Verification scope

The Lean modules check the indicated real inequalities from their stated inputs.

* [Budgets](Dec30IXLossRange.lean) checks (3), and [moving the weight](Dec30IXLossRise.lean) checks the gain (5) with a free coefficient of \(j^2\).
* [External factors](Dec30IXLossZeros.lean) checks the price and height comparisons in (6).
* [Internal roots](Dec30IXLossRoots.lean) checks the angular penalty and the two internal slope losses in (8). [Combined charge](Dec30IXLossCharge.lean) checks the step to (9).
* [Stationary bound](Dec30IXLossGain.lean) and [positive displacement](Dec30IXLossMove.lean) check the extra gains used in (10) and (11). [Four weights](Dec30IXLossFinal.lean) proves the final arithmetic contradiction.

The algebraic inputs, ordered groups, transfers, root formulas, limits and assembly are paper arguments. This leaves the noncancelling strict side tie with positive loss, as well as other configurations for the general centered-row threshold and the three-cube conjecture.
