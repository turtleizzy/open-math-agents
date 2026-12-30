# A block carrying a single intervening law

**Paper claim.** Work in the limiting setup of [Switch](Dec30IXSwitch.md). Consider a change from zero-price \(P\) to positive-price \(R\) with cross a scalar times \(Q^e\), for the common cubic axial factor \(Q\). Write \(a,b\) for the two degrees. Assume
\[
                e<a<2e,\qquad e<b-1<2e,\qquad e\ge15 .
\]
Assume that the two outer half-gap widths \(w,v\) satisfy
\[
                        3w\le5v,\qquad 3v\le5w .
\]
Then there cannot be a nonempty block of actual balanced powers between the last power of \(P\) and the first power of \(R\) on which a **single different physical law** is used throughout.

The statement has no bound on the number of intervening powers or on the intervening degree beyond the fixed degree bound of the setup. For just one intervening power [Cone Transfer](Dec30IXConeTransfer.md) already works without \(e\ge15\). The new step here compares two rational directions that need not lie in the same short frame. Their corresponding linear factors have a height cost on transport. A loss when the directions are very close over the reals is controlled by a second sparse polynomial argument.

## Notation

Use [Cone](Dec30IXCone.md) and Cone Transfer throughout, in particular the ordered group of logarithms and valuations modulo bounded errors. The leading reduction in this note uses those errors, unless the leading reduction of Switch is specified. All displacements below are \(o(N)\). Suppose a single physical law \(S\) occurs on the block. Denote its first and last frames by 1 and 2. The four exponents from \(P\) through \(S\) to \(R\) are
\[
             h,\quad h+2w,\quad h+2w+2D,\quad h+2w+2D+2v,
             \qquad D\ge0 .
\]
Letters 1 and 2 on a polynomial refer to the two frames of \(S\). The primitive cubic \(Q\) has height logarithm \(H_s\) in frame \(s\), and valuations \(t_s,y_s\) of its \(X^2Y,XY^2\) coefficients in local coordinates. We write
\[
       \delta_s=t_s-y_s,\qquad \eta=H_2-H_1,\qquad
       \Sigma=H_1+H_2-w-v.
\]
As in Cone, the pure coefficients have valuations \(\gg N\) and \(\min(t_s,y_s)=0\). Hence
\[
 \begin{gathered}
   \delta_2=\delta_1-2D,\quad
   \eta=D-(t_1-t_2)=-D+(y_2-y_1),\quad |\eta|\le D,\quad
                          D\le H_1+H_2.                         \tag{20}
 \end{gathered}
\]
Indeed the first formula follows by substitution. The height changes by \(3D\) minus the content removed, which is \(2D+t_1-t_2\). As in Switch, the physical basis change divided by the square root of its determinant has bounded logarithmic norm and inverse norm. No other prime enters the removed content. For the last inequality, the nonzero integral discriminant in coefficient variables has logarithmic size at most \(4H_s\). Its order is at least \(2|\delta_s|\) by the binary cubic formula in local variables. The coordinate change is a unit at \(p\). Thus \(|\delta_1|+|\delta_2|\le2(H_1+H_2)\). This does not require any short basis at the exponent where the two middle terms have equal orders.

Set \(l=a-e,\ m=b-1-e\), so \(l+m=e\) and \(l,m\ge1\). By (4) of Switch there is a common lower bound \(k=e-g\) for the multiplicities in both actual crosses at the ends of the block. Take \(g=0\) if both multiplicities are at least \(e\). Otherwise take \(k<e\) to be their common value. Indeed, at a common frame changes of normalization of an unchanged law multiply the transported crosses by scalars and do not affect these multiplicities. As in Cone Transfer we have
\[
             a\le 2k-2,\qquad e>2g .
\]
In the leading reduction of Switch the left pair \((\bar D_P,F_P)\) has \(Y\)-order at least \(g\), the right pair \((\bar D_R,F_R)\) has \(X\)-order at least \(g\), and the right denominator has \(X\)-order at least one.

For \(\Phi=(Y\bar D,F)\), take
\[
 \begin{aligned}
 \phi(u)&=\nu(\Phi_P(X,p^uY)),&\psi(u)&=\nu(\Phi_R(p^u X,Y)),\\
 c_0&=\phi(w),\quad c=\phi(2w),&
 d_0&=\psi(v),\quad d=\psi(2v),\\
 \bar c&=\phi(2w+2D)-c,&
 \bar d&=\psi(2v+2D)-d,\\
 c_s&=\phi(2w+2D+sv)-c-\bar c,&
 d_s&=\psi(2v+2D+sw)-d-\bar d \qquad(s=1,2).
 \end{aligned}
\]
Here \(c_s,d_s\) with \(s=1,2\) are increments beyond the far end of the block. Use the effective slopes in the revised (1) of Cone. Let \(i_0,i+\omega\) be the smallest and largest active slopes of \(\phi\) at \(w\), with \(i\) the largest active slope at \(2w-y_1\). Similarly \(j_0,j+\omega'\) are the extremes for \(\psi\) at \(v\), with \(j\) the largest active slope at \(2v-t_2\). Here \(y_1<w,\ t_2<v\) by (23) below, whose proof only uses the common lower bound \(g\) on the slopes. Let \(I,J\) be the largest active slopes of \(\phi,\psi\) at \(2w+2D,\ 2v+2D\), respectively. All active slopes here are at least \(g\), and \(I\le i,\ J\le j\). In addition to (1) of Cone we have
\[
      \bar c\ge2I D,\quad \bar d\ge2J D,\quad
      c_1\le I v,\quad d_1\le J w,\quad
      c_2-c_1\ge gv,\quad d_2-d_1\ge gw.                         \tag{21}
\]
The inequalities (1) of Cone use \(y_1,t_2\) here. As in Cone Transfer we have
\[
 c\ge c_0+iw-(i-g)y_1,\quad d\ge d_0+jv-(j-g)t_2,\qquad
             2i+\omega\le l+g,\quad 2j+\omega'\le m+g .
\]
In particular \(i_0\le i+\omega\le l\) and \(j_0\le j+\omega'\le m\).

At each frame \(s\) transport \(P\) forward and \(R\) back to it, removing the contents of their respective pairs \(\Phi\), giving \(\widehat P,\widehat R\). Define
\[
 U_s=C(S,\widehat R)/Q_s^k,\quad
 V_s=C(\widehat P,S)/Q_s^k,\quad
 T_s=C(\widehat P,\widehat R)/Q_s^e,\qquad M_s=\nu(T_s).
\]
As in Cone these are nonzero integral forms in coefficient variables, with \(T_s\) a constant. The identities are
\[
                 U_s\widehat\Phi_P+V_s\widehat\Phi_R
                        =T_s Q_s^g\Phi_S.                         \tag{22}
\]
Put
\[
 \begin{array}{ll}
 A_1=(a+1/2)w-c-kH_1, &
 A_2=A_1+(a+1/2)D-\bar c-k\eta,\\
 B_2=(b-1/2)v-d-kH_2, &
 B_1=B_2+(b-1/2)D-\bar d+k\eta .
 \end{array}
\]
The usual cross heights are \(\log\|V_s\|<A_s,\ \log\|U_s\|<B_s\). These bounds also hold for longer transports since the raw pairs use the same substitutions. Hence \(g\le l,m\), and evaluation at the first adapted directions \(E_1,E_2\) of Cone, now in frames 1 and 2 respectively, gives
\[
                  w+y_1\le H_1<2w,\qquad v+t_2\le H_2<2v .        \tag{23}
\]
The upper bounds use \(c\ge2gw,\ d\ge2gv\). We have \(\nu(Q_1(E_1))=w+y_1\) and \(\nu(Q_2(E_2))=v+t_2\).

## The two rational factors

Let \(\alpha=\nu(U_1(E_1)),\ \beta=\nu(V_2(E_2))\). These are finite by the shared values across actual gaps and (22). At \(E_1\) use the substitution with weight \(w\) from Cone, completing \(E_1\) by any bounded coefficient basis vector with unit \(X\)-coordinate. At \(E_2\) use the analogous substitution of weight \(v\), with a complementary vector of unit \(Y\)-coordinate. Let \(\xi_1,\xi_2\) be the orders of \(U_1,V_2\) under these substitutions. In particular \(\xi_1\le\alpha,\ \xi_2\le\beta\). With
\[
                         L=l-\omega,\qquad R_0=m-\omega'
\]
we claim
\[
 \begin{aligned}
 (L-3/2)w+k(H_1-w)-e y_1-(i-g)y_1&<\xi_1,\\
 (R_0-3/2)v+k(H_2-v)-e t_2-(j-g)t_2&<\xi_2 .                              \tag{24}
 \end{aligned}
\]
Also, if \(n_1\) is the multiplicity of the rational root \(E_1\) in \(V_1\), and \(n_2\) that of \(E_2\) in \(U_2\), then
\[
               n_1\ge a-g-1+i-J,\qquad n_2\ge b-g-1+j-I.         \tag{25}
\]

We check the sparse coefficient argument for the first of these directions. The lower extreme coefficient bound at frame 1 from (5) of Cone is
\[
 M_1\ge2lw+d_2-c-ey_1.
\]
We have \(M_1>A_1+d_1\). Indeed the difference is at least
\[
              (l-1/2)w+k(H_1-w)-e y_1\ge (l-1/2)w-g y_1.
\]
If \(l>g\) this is positive by (23). If \(l=g\), then \(k y_1\le k(H_1-w)<w/2\) by \(A_1>0\), so the same holds since \(k>g\) and \(l\ge1\).

The weighted pairs on the left and right at that direction have orders \(aw+c_0-c\) and \(d_1\). The leading left pair has maximum degree \(a-i_0\), with a common nonzero root of multiplicity at least \(a-i-\omega\). The coefficient comparison preceding (7) of Cone therefore gives
\[
             \nu_{\rm weighted}(V_1)\ge aw+c_0-c+\xi_1-d_1 .
\]
It uses only \(M_1>A_1+d_1\), as (22) has an integral right side of order at least \(M_1\). The forbidden interval in (7) applies as well.

Write \(p_1\) for the degree of the weighted leading reduction of \(U_1\). The proof of (17) of Cone Transfer gives
\[
 M_1<A_1+d_1+(\omega+p_1+1)w
 \quad\text{or}\quad M_1\le\xi_1+(i_0-i)w+(i-g)y_1 .
\]
In the first alternative we get the stronger bound
\[
 (L-3/2)w+k(H_1-w)-e y_1<p_1w\le\xi_1 .
\]
In the second, the lower bound on \(M_1\) gives
\[
 (L-1/2)w+k(H_1-w)-e y_1-(i-g)y_1<\xi_1.
\]
In particular the first inequality in (24) follows. When \(i-g\le1\) either alternative gives
\[
                      M_1<A_1+d_1+(\omega+1)w+\alpha .            \tag{26}
\]

The first nonzero coefficient of \(V_1\) in the chosen rational coordinate has index \(n_1\). Its order before weighting is less than \(A_1\). Thus
\[
 \begin{aligned}
 n_1 w
 &> aw+c_0-c+\xi_1-d_1-A_1\\
 &\ge kH_1-w/2+(\omega+i)w+\xi_1-Jw\\
 &> (a-g-2+i-J)w .
 \end{aligned}
\]
The last inequality uses (24) and \(2k(H_1-w)\ge(e+i-g)y_1\), since \(i+g\le e\) by \(2i+\omega\le l+g,\ l\le e-2g-2\). This proves the first part of (25). The argument at \(E_2\) is the same, using \(b\) in place of \(a\) and \(B_2\) in place of \(A_1\). In the last display the middle line now uses \(kH_2+v/2\) in place of \(kH_1-w/2\). Use \(2k(H_2-v)\ge(e+j-g)t_2\). Here \(2j\le m+g\) and \(g\le l\) imply \(j\le e/2\), while \(2g<e\). The integer conclusion is the second inequality of (25).

## Heights after removing the rational factors

Since \(S\) is unchanged physically, each of \(U,V\) is unchanged as a physical polynomial up to scalar. In frame 1 the primitive linear factor vanishing at the physical direction of \(E_2\) has logarithmic height \(D\). Indeed transport \(E_2\) back by the adjugate of the transition matrix from 1 to 2. The resulting integral vector has logarithmic size \(D\), by the balanced bases. It is primitive, as its \(X\)-coordinate is a unit at \(p\) and the matrix is invertible away from \(p\). At \(E_1\) its determinant with \(E_1\) is a unit at \(p\). The same argument transports \(E_1\) forward to frame 2, with the \(Y\)-coordinate now a unit.

Dividing \(U_1\) by the \(n_2\) copies of this linear factor leaves an integral polynomial with value at \(E_1\) of order \(\alpha\). Similarly divide \(V_2\) by \(n_1\) linear factors. By the two-sided height bound for products we have
\[
      \xi_1\le\alpha<B_1-n_2D,\qquad
      \xi_2\le\beta<A_2-n_1D .                                  \tag{27}
\]
For use below put
\[
                 Z=\bar c+\bar d+(n_1+n_2-a-b)D .
\]
Then the two upper bounds sum to \(A_1+B_2-Z\), and by (21), (25)
\[
                            Z\ge(i+j+I+J-2-2g)D.                 \tag{28}
\]

Write \(C_0=c-(2g+\omega)w,\ D_0=d-(2g+\omega')v\). They satisfy
\[
 C_0\ge(i-g)(2w-y_1),\qquad D_0\ge(j-g)(2v-t_2),
\]
\[
 A_1=(L-g+1/2)w-C_0-k(H_1-w),\qquad
 B_2=(R_0-g+1/2)v-D_0-k(H_2-v).
\]
Combining (24), (27), and \(y_1+t_2\le\Sigma\) gives
\[
              2(i-g)(w-y_1)+2(j-g)(v-t_2)+(g-2)(w+v)+(2k-e)\Sigma+Z<0 .              \tag{29}
\]
In particular \(g\le1\), since \(i,j,I,J\ge g\).

* For \(g=0\) the alternatives above give \(\xi_1\ge(L-1)w-iy_1,\ \xi_2\ge(R_0-1)v-jt_2\). Thus
\[
                 2i(w-y_1)+2j(v-t_2)+e\Sigma+Z<3(w+v)/2 .
\]
If \(i+j\ge2\) then \(Z\ge0\), and one can decrease the integers to make their sum two. Since \(e\ge4\), the left side is at least \(4\min(w,v)\), impossible by the ratio assumption. Hence \(i+j\le1\).
* For \(g=1\), (28) gives \(Z\ge0\). If either \(i\) or \(j\) exceeds one, (28) even gives \(Z\ge D\), so \(Z+\Sigma\ge|w-v|\) by (20). Thus (29) forces \(i=j=1\), by the calculation in Cone Transfer with this last inequality in place of the common height. We have \(I=J=1\) as well. Here \(H_2<2w,\ H_1<2v\). In fact \(n_1\ge a-2,\ n_2\ge b-2\), and the far increments \(\bar c,\bar d\) are \(2D\). Thus
\[
 \begin{aligned}
 0<A_2-n_1D &\le (2e-11/2)w-(e-1)H_2+D/2,\\
 0<B_1-n_2D &\le (b-5/2)v-(e-1)H_1-D/2 .
 \end{aligned}
\]
Use \(a\le2e-4,\ b-1<2e,\ D\le H_1+H_2,\ H_1<2w\). This even gives
\[
                     (e-3/2) H_2 < (2e-9/2)w.                   \tag{30}
\]
Now \(\Sigma<(w+v)/(e-2)<\min(w,v)/2\), by (29) and \(e\ge15\). In (24) the net losses from the \(H_s\) terms and the \(y_1,t_2\) terms are at most \(\Sigma\) at each end, so \(p_1>L-2\) in the first alternative after (24). In the second alternative the lower bound on \(\xi_1\) gives the same required estimate directly. This again gives the integer improvement at both ends.

We have proved in both cases
\[
 \begin{gathered}
 \alpha\ge(L-1)w-(i-g)y_1,\qquad\beta\ge(R_0-1)v-(j-g)t_2,\\
 C_0+D_0+k\Sigma+Z<(3/2-g)(w+v)+(i-g)y_1+(j-g)t_2.                           \tag{31}
 \end{gathered}
\]
In the \(g=1\) case this shows \((e-1)\Sigma<3w/2\).

## The middle frame and first rational value

Make the \(p\)-adic calculation of (9) and (10) of Cone by shifting forward \(\delta_1\) from frame 1, equivalently \(\delta_2\) from frame 2. The endpoint displacements are \(2w+\delta_1>w,\ 2v-\delta_2>v\). The determinant has the same leading reduction (9) and its order after normalizing both pairs is
\[
          M_\theta=M_1+c+d+\bar d+ey_1+l\delta_1
                         -\phi(2w+\delta_1)-\psi(2v-\delta_2).
\]
For \(g=0\) the argument at (9) of Cone forces \(i+j=1\), with the two products disjoint in leading \(X\)-indices. For \(g=1\) we use the calculation in Cone Transfer, again obtaining disjoint indices. In both cases only residuals are active in the leading pairs, and both first components have order \(M_\theta\).

For \(g=0\) this also proves a stronger form of (28). If \(i=1,\ j=0\), the left residual must have \(Y\)-index one active in this middle frame to supply the term of index \(a\) in (9). Indeed the other product only reaches index \(a-1\). Thus \(\phi\) has slope at least one up to the middle frame, and
\[
            \bar c\ge\min(2D,\max(0,\delta_1))=t_1-t_2=D-\eta .
\]
By (25), \(Z\ge\bar c-(1+I)D\), while \(I=1\) already gives \(Z\ge0\) by (28). Likewise when \(j=1,\ i=0\) the right residual needs \(X\)-index one to supply the term of index \(a\). In that case \(\bar d\ge D+\eta\). In summary
\[
 \begin{array}{lll}
 i=1,\ j=0:& Z\ge-\max(0,\eta),&\bar c\ge D-\eta,\\
 i=0,\ j=1:& Z\ge-\max(0,-\eta),&J=1\ \Rightarrow\ Z\ge0 .
 \end{array}                                                       \tag{32}
\]

The comparison on returning to \(E_1\) in (11) of Cone uses \(i,j\le1,\ i_0\le l\) and positive \(X\)-order for the right denominator. Hence with \(z,f\) the orders of the left denominator and residual on the left rational vector, we have
\[
 z=M_1+c+ey_1-(l+1)w-d_1,\qquad
 z\ge(l-1)w+gw,\qquad \mu=\min(f,w+z)\ge(\omega+i)w .
\]
For the second inequality use \(d_2-d_1\ge gw\). For the third use \(f\ge c_0\) and \(\omega+i\le l+g\), by (1) of Cone and \(A_1>0\).

Let \(\rho\) be the logarithm of the maximum of one and the absolute value of the shared rational value divided by \(p^{h/2}\) in the left frame. The midpoint scalar estimate (14) of Cone with (22) now reads
\[
      (a+1/2)w+\alpha-c-M_1-g(w+y_1)
                            <3\rho/2+z/2-3\mu/2.
\]
Substituting (26) and the preceding bounds, and using \(d_1\le Jw\), yields
\[
   3\rho>(2e-5/2+3i-5g-2J)w-\alpha
                      +3k(H_1-w)-(e+2g)y_1.                     \tag{33}
\]

## Archimedean comparison at both rational directions

In each of frames 1 and 2 take real coordinates in its short coefficient basis. The absolute determinant of real unit representatives of the two rational directions has logarithm \(-\lambda\), with the same \(\lambda\) in the two frames up to bounded errors by the bounded condition number of the scaled transition. We have
\[
                              0\le\lambda\le D
\]
since the two integer vectors are independent, one has bounded logarithmic height and the other has height logarithm \(D\).

We need a real version of the sparse polynomial calculation. Suppose two forms of the same degree have sum of logarithmic norm at most \(-b_0\), and the first vanishes to order at least \(n\) at a real direction, with \(n\ge1\). Suppose that after removing \(m\) linear factors of norm one at the other direction, the second is a polynomial \(W_0\) of logarithmic norm at most zero, whose value at the first unit direction has logarithm at least \(-C\). Here the two directions have separation parameter \(\lambda\) as above, and \(b_0,C\ge0\). Then
\[
                          b_0\le C\quad\text{or}\quad b_0\le(m-n+1)\lambda+2C.                \tag{34}
\]
Indeed if \(\lambda=0\), evaluation suffices for \(n\ge1\), which is the case we use. For \(\lambda>0\) use orthonormal coordinates putting the first direction at the origin of the affine chart. The linear factor has a constant coefficient of logarithmic size \(-\lambda\) and linear coefficient of logarithmic size zero. Substitute \(Z\mapsto p^{-\lambda}Z\). In this calculation use the order given by **negative** archimedean logarithm, again modulo bounded errors. Its leading reduction is over a characteristic zero field, taking real sequences bounded by \(p^{O(1)}\) modulo those at most \(p^{-u}\) in absolute value for \(u\) tending to infinity. Norms of products are comparable in bounded degrees. The order of the substituted \(W_0\) is at most \(C\) and its leading polynomial has degree \(r\) with \(r\lambda\le C\). The second form therefore has a leading polynomial of degree \(m+r\) with a nonzero root of multiplicity at least \(m\). At most \(r\) coefficients through that degree are missing, by the sparse lemma of Cone. If \(n\le r\), evaluation gives \(b_0\le m\lambda+C\), sufficient. Otherwise, provided \(n\le m+r+1\), a coefficient in the leading reduction occurs at some index between \(n-1-r\) and \(n-1\). Before substitution its order is at most
\[
                 m\lambda+C-(n-1-r)\lambda\le(m-n+1)\lambda+2C.
\]
It equals the corresponding coefficient of the sum. If \(n>m+r+1\), the highest active coefficient has index \(m+r<n\), giving \(b_0\le C-r\lambda\le C\) instead.

We apply (34) to the numerator component of the rational-pair version of (22). To be precise about the normalizations, in frame \(s\) of exponent \(h_s\) use the archimedean norm of the pair
\[
                (p^{-3h_s/4}\bar A,\ p^{-h_s/4}\bar D)
\]
on each of the three transported laws. As in Switch the cross is their determinant. The actual logarithmic pair sizes are
\[
       a_s=A_s+kH_s-\gamma_P,\qquad
       b_s=B_s+kH_s-\gamma_R,\qquad -\gamma_{S,s}
\]
for the left, right and intervening laws respectively. Write \(b_P\) for the original, unscaled price of \(P\). It is \(o(N)\), and the right price is \(\gg N\). Prices are unchanged under transport. The left denominator and right numerator dominate the cross of the two outer laws, even after allowing arbitrary bounded-degree product constants. Hence
\[
                       \log|T_s|+eH_s=a_s+b_s-b_P .              \tag{35}
\]
At the unit direction of \(E_1\), let \(\Delta_P\) be the loss in the left denominator relative to its own norm, measured by subtracting the logarithm of the absolute value from the logarithm of the norm. Similarly let \(\Delta_R\) be the loss in the right numerator at the unit direction of \(E_2\). We have
\[
            0\le\Delta_P\le e(H_1-w-y_1),\qquad
            0\le\Delta_R\le e(H_2-v-t_2).
\]
Indeed evaluate (35) using the corresponding lower bounds on the valuations and absolute sizes of the nonzero integral cubic values. The loss in either evaluation is at most \(o(N)\), so the other product of the cross remains negligible. In particular \(\rho\le b_P+\Delta_P\).

For \(s=1,2\), divide the numerator identity (22) in the indicated archimedean scaling by
\[
                        p^{a_s+b_s-kH_s-\gamma_{S,s}}.
\]
By (35) the sum of the two terms on the left now has logarithmic norm at most \(-b_P\). Equivalently in the products \(U_s\widehat P,\ V_s\widehat R\) use numerators scaled to pair sizes one, and \(U_s,V_s\) divided by
\[
             p^{b_s-kH_s-\gamma_{S,s}},\qquad
             p^{a_s-kH_s-\gamma_{S,s}},
\]
respectively. Each normalized factor has logarithmic norm at most zero by the cross bounds.

Put
\[
            C_U=B_1-n_2D-\alpha,\qquad C_V=A_2-n_1D-\beta .
\]
Both are nonnegative by (27). At \(E_1\), the normalized \(U_1\) after removing the \(n_2\) real linear factors of norm one has logarithmic value at least \(-C_U\). Indeed the integral quotient before normalization has a nonzero value of order \(\alpha\), and the integral factors removed each have height logarithm \(D\). The scaling just used on \(U_1\) costs at most \(B_1\). Similarly the corresponding bound at \(E_2\) for \(V_2\) after removing \(n_1\) factors is \(-C_V\).

We conclude
\[
      \rho\le\lambda+C_U+C_V+\Delta_P+\Delta_R
          \le D+A_1+B_2-Z-\alpha-\beta+e(\Sigma-y_1-t_2).         \tag{36}
\]
It suffices to prove the first inequality when \(\rho>0\). At \(E_1\), the normalized left numerator has logarithmic value \(-b_P-\Delta_P+\rho\) by the definition of \(\rho\). Thus we can use (34) with \(n=n_1,\ m=n_2\) and \(C=C_U+b_P+\Delta_P-\rho\). At \(E_2\) we can use (34) with \(n=n_2,\ m=n_1\) and \(C=C_V+\Delta_R\). If either gives \(b_P\le C\), the required bound follows directly, using \(\rho\le b_P+\Delta_P\) in the second case. Otherwise add the second alternatives. The two differences of multiplicities cancel, giving precisely the first inequality in (36).

## The final inequality

Use (33) and (36) with \(C_0\ge(i-g)(2w-y_1),\ D_0\ge(j-g)(2v-t_2)\) and the lower bounds on \(\alpha,\beta\) in (31). The terms \(2k y_1+3e t_2\) on the left absorb the losses \(5(i-g)y_1+6(j-g)t_2\), since \(i-g,j-g\le1\). We obtain
\[
 \begin{aligned}
  &(2e-L-6+9i-8g-2J)w+3k(H_1-w)\\
  &\hspace{30mm}< (9/2+3g-6j)v+3(D-Z)+3g\Sigma .                 \tag{37}
 \end{aligned}
\]

1. **\(g=1\).** We have \(i=j=I=J=1,\ L\le l\le e-4,\ Z\ge0\). Hence
\[
              (e-3)w<3w+(9/2)H_2+3\Sigma ,
\]
using \(D\le H_1+H_2,\ v\le H_2\) and absorbing \(3(H_1-w)\). For \(e=15\), (30) gives \(H_2<17w/9\), and \(\Sigma<3w/28\), a contradiction. For \(e\ge16\) even \(H_2<2w\) and the same bound on \(\Sigma\) suffice.

2. **\(g=0,\ i=1\).** We have \(j=J=0,\ L\le e-2\). By (32), \(D-Z\le2\max(H_1,H_2)\). Thus
\[
               (e+5)w+3e(H_1-w)<(21/2)\max(H_1,H_2).
\]
The maximum cannot be \(H_1\). But \(n_1\ge a\) and \(\bar c\ge D-\eta\). Therefore \(A_2-n_1D>0\) gives
\[
            eH_2<(2e-7/2)w+y_1+D/2-\bar c
                        \le (2e-7/2)w+y_1+\eta/2.
\]
Since \(H_1\ge w+y_1,\ y_1<w\), it follows that \((e-1/2)H_2<(2e-7/2)w\). At \(e=15\) this gives \(H_2<53w/29\), impossible. For \(e\ge16\) the bound \(H_2<2w\) suffices.

3. **\(g=0,\ j=1\).** Here \(i=I=0,\ L\le e-2\). Since \(n_1\ge a-2\), the positive upper bound on \(\beta\) gives
\[
 eH_2<(2e-3/2)w+(5/2)D .
\]
Using \(D\le H_1+H_2\) and \(H_1<2w\) gives \(H_2<3w\).

If \(J=0\), the left side of (37) is at least \(11w+3e(H_1-w)\). By (32) the right side is at most \(-3v/2+3(H_1+\max(H_1,H_2))\). If \(H_1\) is the maximum, this is insufficient. If \(H_2\) is the maximum, use \(v>H_2/2\) to bound the right side by \(3H_1+9H_2/4<3H_1+27w/4\), also insufficient.

If \(J=1\), then \(Z\ge0\) and (31) gives \((e-2)\Sigma<3w/2\). The left side of (37) is at least \(9w+3e(H_1-w)\), whereas the right side is at most \(3H_1+3H_2/2+3\Sigma/2\), again a contradiction.

This completes the paper proof.

## Verification scope

The [height and multiplicity calculations](Dec30IXBlockHeights.lean), the [sparse coefficient and cancellation steps for (34), (36)](Dec30IXBlockArch.lean), the [scalar elimination in (33), (37)](Dec30IXBlockPrice.lean) and the [three final comparisons](Dec30IXBlockFinish.lean) have finite Lean checks under the displayed inputs of those modules. See also the [slope-drop checks](Dec30IXDrop.lean). The scale passage, transport and normalization arguments, derivation of the inputs and assembly of the theorem remain on paper. The argument does not exclude several different intervening laws, all smaller multiplicities, or general cofactors in the cross. No full centered-row or three-cube theorem is claimed.
