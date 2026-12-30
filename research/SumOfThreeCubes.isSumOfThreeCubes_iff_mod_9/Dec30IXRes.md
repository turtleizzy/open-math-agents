# A resultant obstruction to two intervening laws

**Paper theorem.** Under the hypotheses of [Vanish](Dec30IXVanish.md), the change is impossible for all sufficiently large \(e\). There is no further bound on either intervening degree. As in [Switch](Dec30IXSwitch.md), each individual limiting setup has a fixed degree bound before taking a limit over \(e\).

In particular, the two outer laws \(P,R\) have cross a scalar times the full power \(Q^e\) of the common cubic, are of zero and positive limiting price respectively, and have degrees \(e+l,e+m+1\) with \(1\le l\le m,\ l+m=e\). There are exactly two intervening actual balanced powers, with different laws \(S,T\) each distinct from the outer laws. We assume the equalities of [Window](Dec30IXWindow.md) for the two outer half-widths and both middle cubic heights, all equal to \(w\). We assume the internal half-width is \(D=w/2\), the active slopes satisfy \(j=0,\ 1\le i\le\operatorname{ord}_X\bar D_R\) in the notation of Window, and the rational values of the two cross quotients specified in [Tie](Dec30IXTie.md) are nonzero. These last values are at the **internal** gap. We will allow rational zeros of the cross of \(S,T\) at either **external** direction.

The idea is to view the two quotients expressing \(S\) in terms of the outer laws as a pair of coprime forms. Their resultant already pays for the primitive outer relation at every prime. At \(p\), the near-axial roots can be counted more precisely. On one side the gain is substantial. On the other, most of the possible loss is covered by Vanish, and the remaining loss is controlled by a height estimate one frame farther on. We do the same calculation for \(T\).

## The resultant budget

For now keep the original degrees \(a=\deg P,\ b=\deg R\) and orders in units of \(D\). In frame 1 use the integral quotients
\[
 U_S=C(S,\widehat R)/Q_1^e,\qquad V=C(\widehat P,S)/Q_1^e,
 \qquad \tau_1=C(\widehat P,\widehat R)/Q_1^e .
\]
Here hats denote primitive transports. Thus
\[
 U_S\widehat\Phi_P+V\widehat\Phi_R=\tau_1\Phi_S,\qquad
                    \Phi=(Y\bar D,F).                            \tag{1}
\]
The same identity holds for rational numerators and denominators. In particular \(U_S,V\) are coprime, since otherwise both components of the reduced rational pair of \(S\) would have a common factor. Put \(k=\deg S-a-b\), so the degrees of \(U_S,V\) are \(k+b,k+a\) respectively. Write \(M_1=\nu(\tau_1)\) and use the budgets \(A_1,B_1\) of Window, so the upper bounds on the logarithms of the two norms are \(B_1,A_1\), respectively.

Suppose \(k\ge0\). Then the homogeneous resultant satisfies
\[
 kM_1\le \nu\operatorname{Res}(U_S,V)
               \le aB_1+bA_1+k(M_1-2e).                         \tag{2}
\]
Indeed consider the integral Sylvester matrix for the map
\[
           (G,H)\longmapsto U_S G+V H
\]
on forms of degrees \(k+a-1,k+b-1\). At a prime other than \(p\), use the numerator relation or the denominator relation multiplied by a coordinate to pad its degree by one. At least one choice gives a pair primitive at that prime by [Axis](Dec30IXAxis.md) and invertibility of the basis changes there. At \(p\) use a component of (1) that is primitive in the pair of outer columns. All changes to the local coordinates are unimodular at \(p\). In each case multiply by the \(k\) monomials of degree \(k-1\). These input columns are independent modulo the prime, by injectivity of multiplication by a nonzero polynomial. Complete them to a basis over the local integers. Their images are divisible by \(\tau_1\). Thus \(\tau_1^k\) divides the nonzero resultant at all primes. When \(k=0\) no columns are required.

At the real place take the scaled numerator components in (35) of [Block](Dec30IXBlock.md). Let the logarithmic sizes of the outer pairs be \(a_1,b_1\), and take \(A=a_1-2e\le A_1,\ B=b_1-2e\le B_1\). The bounds on \(V,U_S\) still hold with \(A,B\) by the same cross calculation. Write \(\beta\) for the price of \(P\) at this scale. Since \(R\) has positive price at the scale of Switch,
\[
                     \log|\tau_1|=A+B+2e-\beta .
\]
Divide \(U_S,V\) by the sizes of logarithms \(B,A\), respectively, and the two numerator components by the sizes of logarithms \(a_1,b_1\). The \(k\) columns from the normalized numerators have images of logarithmic size at most \(-\beta\) by (1). Their exterior product has logarithmic norm zero since the normalized right numerator has full size. For this last assertion, normalize that polynomial to norm one and apply compactness in fixed degree to the injective map of multiplication by it. Complete the columns with bounded columns retaining a determinant of logarithmic size zero. We obtain
\[
           \log|\operatorname{Res}(U_S,V)|
                 \le(k+a)B+(k+b)A-k\beta .
\]
Subtract the orders at the primes other than \(p\), weighted by their base-\(p\) logarithms, and use the formula for \(\log|\tau_1|\) to give (2). These arguments also give the counterpart of (2) in frame 2 for
\[
 U=C(T,\widehat R)/Q_2^e,\qquad V_T=C(\widehat P,T)/Q_2^e,\qquad
 k'=\deg T-a-b ,
\]
using \(M_2,A_2,B_2\). Signs of the resultants do not matter.

## Normalized inequalities

Suppose there are examples with \(e\) unbounded. Pass to real limits as in Tie. In applying its finite-comparison argument in the ordered group we include the orders of the finitely many roots and coefficients of the forms used below. This is done separately at each fixed degree. One may work in an algebraically closed valued extension by taking sequences over the algebraic closures of the local fields, with the same ultrafilter and the same quotient of the value group by bounded errors. Factorization and change of coordinates can also be carried out on each individual binary form before taking sequences. Leading polynomials and their active indices can be included using finitely many comparisons. A weight equal to a root order can be represented to bounded error by an integer power of \(p\). A zero coordinate has infinite order and is treated separately.

The formulas for truncated sums of distances, for products and for active terms involve only linear comparisons in the ordered group, with degrees and counts fixed. Realize those comparisons with \(D=1\) first. The resulting minimum functions of the weights are concave, with the specified values at the finitely many weights in use. Chord inequalities, including products of two varying real quantities, are applied **after** this realization. Width counts for multiple active terms are preserved by keeping the orders and all equalities of active indices at the relevant weights.

From now on divide degrees, counts of roots and polynomial orders by \(e\), and resultant orders by \(e^2\). We use the same letters for the limits, except that
\[
        x=m-l,\quad h=\bar c,\quad M=M_2,\quad N=M_1,\qquad
        a=(3-x)/2,\quad b=(3+x)/2 .
\]
Thus \(l=(1-x)/2,\ m=(1+x)/2\). Distances and weights themselves are still measured in units of \(D\). All displayed bounds below are limiting bounds. Boundedness of the quantities being passed to limits follows successively from the bounds below. For instance (2) bounds \(k,k'\) from above when they are nonnegative, and negative values are already bounded by the outer degrees. Orders of the weighted forms at bounded weights are bounded using their degrees and the heights or primitive contents. The individual root calculations can be summed before taking limits, with no assumption of uniform bounds on single root distances.

The budgets and the extreme determinant comparisons of Window give
\[
 \begin{aligned}
 A_1&=1-x-c,& A_2&=1-x-c+a-h,\\
 B_2&=1+x-d,& B_1&=1+x-d+b,\\
 M&=2+2x-d+r,\quad r\ge0,& N&=M+x+h,\\
 c&\ge4i+2\omega,& d&\ge2\omega',\qquad i\le h\le2i .
 \end{aligned}                                                     \tag{3}
\]
Write \(S_2,T_2\) for the orders after transporting the **pairs** of \(S,T\) through the whole internal gap, forward and backward respectively, before removing content. Use \(s,t,u,v\) at its midpoint as in Tie. By Vanish we have
\[
 \begin{gathered}
 0\le u\le 1/4-17i/4-d/2,\qquad 0\le v\le1/4-13i/4-d/2,\\
 s+t\ge 3-i,\qquad s+u=t+v-i,\\
 S_2\ge s+(6/7)(3-i-t),\qquad T_2\ge t+(6/7)(3-i-s).
 \end{gathered}
\]
The two individual bounds are from the last application of (9) there, which gives both first alternatives. In particular
\[
 \begin{gathered}
 0\le i\le1/17,\quad 0\le d\le1/2,\\
 S_2,T_2\ge143/56+13d/28,\qquad S_2+T_2\ge39/7-13i/7.             \tag{4}
 \end{gathered}
\]

In the two frames write
\[
   J_1=C(S,\widehat T)/Q_1^e,\qquad J_2=C(\widehat S,T)/Q_2^e .
\]
These nonzero integral forms of Tie are proportional in physical coordinates. Their logarithmic heights are bounded by
\[
      \log\|J_2\|\le \epsilon=k+1-S_2,\qquad
      \log\|J_1\|\le \epsilon'=k'+1-T_2.                         \tag{5}
\]
Consequently \(k,k'\) are positive and (2) applies. Both \(aB_1+bA_1\) and \(aB_2+bA_2\) are at most \(21/4\), by expansion with (3). Hence
\[
               k,k'\le21/8,\qquad \epsilon,\epsilon'\le15/14 .
\]

Use \(E_1,E_2\) for the two external directions, each in its own middle frame. For a form or pair of frame 1, call \(X\mapsto p^\theta X\) the external weight \(\theta\), and \(Y\mapsto p^\theta Y\) the internal weight \(\theta\). Interchange \(X,Y\) for frame 2. Exponents here are written in units of \(D\). Put
\[
 g=\nu_{\rm ext,2}(U_S),\quad g'=\nu_{\rm ext,2}(V_T),\qquad
 \alpha=\nu(U_S(E_1)),\quad \alpha'=\nu(V_T(E_2)).
\]
Both evaluations are nonzero by (1) and its counterpart since \(V\) vanishes at \(E_1\) and \(U\) at \(E_2\). In fact the multiplicities are at least \(a,b-i\), respectively, by (25) of Block and Window. The coefficient estimates there give
\[
 \begin{aligned}
 N-g&\le 1-x-4i,& M-g'&\le1+x+2i,& g'&\ge1+x-d,\\
 g&\le\alpha,&g'&\le\alpha',\\
 \nu_{\rm ext,2}(V)&\ge 2(a-i)+g,&
 \nu_{\rm ext,2}(U)&\ge2b+g'-c_1,\qquad 0\le c_1\le2i .
 \end{aligned}                                                     \tag{6}
\]
To check the first line, at the left endpoint the least active slope at displacement \(w\) is \(i\), since the slope equals \(i\) through \(2w+D\) by Window. At the right it is zero. In the alternatives following (25) of Block the order \(g\) dominates twice the degree of the external weighted leading polynomial of \(U_S\). Thus \(N-g\le A_1+2\omega\). At the right \(M-g'\le B_2+2\omega'+c_1\), where \(c_1\) is the further increase of the left pair order on going through the next half-gap. Use (24) of Block for \(g'\). The last line is the weighted product comparison in the same proof. In frame 1 the external weighted order of the transported left pair is \(2(a-i)\), that of the right pair is zero. In frame 2 they are \(c_1,2b\), respectively. Thus (1) gives
\[
 \nu_{\rm ext,2}(\Phi_S)\ge2(a-i)+g-N\ge 2,\qquad
 \nu_{\rm ext,2}(\Phi_T)\ge2b+g'-M\ge2-2i .                     \tag{7}
\]

The scalar payment in Window gives for the price \(\rho_1\) of the first shared value
\[
       \alpha+\rho_1\le B_1,\qquad
       \rho_1\ge3(1-x)/4+3i+d/2 .
\]
The latter follows before replacing \(\rho_1\) by \(\beta\) in (6) of Window. Together with (3), (6) this yields
\[
           0\le x\le3/7,\qquad N\le2b .
\]
The [range calculations](Dec30IXResRange.lean) check (4), the upper budgets and these slope consequences.

## Transport of the rational factors

Let \(q,q'\) be the multiplicities in the physical \(J\) at the directions of \(E_1,E_2\), respectively. The primitive linear factor of \(E_1\) costs height one in frame 2 and that of \(E_2\) costs one in frame 1. Indeed each primitive vector transports to the opposite frame with height one by the balanced transition estimates, without any content, as in (27) of Block. The directions are distinct by their \(p\)-adic coordinates. Hence
\[
                        q\le\epsilon<a,\qquad q'\le\epsilon'<b-i .     \tag{8}
\]
The strict comparisons follow from \(x\le3/7,\ i\le1/17\).

In frame 2 write \(U_{S,2},V_{S,2}\) for the quotients for the law \(\widehat S\) after its transport, and in frame 1 write \(U_{T,1},V_{T,1}\) for those for \(\widehat T\). They are integral forms since the physical divisibilities persist. By alternating minors,
\[
                  \tau_2 J_2=U_{S,2} V_T-V_{S,2}U
\]
up to an immaterial common sign. In the chart at \(E_2\), the second product has multiplicity strictly greater than \(q'\) by (8). Therefore the coefficient of index \(q'\) in \(U_{S,2}\) has order \(M-\alpha'\) plus the order of the corresponding coefficient of \(J_2\). This last order is at most \(\epsilon-q\). Indeed remove the \(q\) integral linear factors of the opposite direction, each costing height one, and use the integral coefficient of the quotient. The factors removed have unit value at \(E_2\), since their primitive vectors have complementary active coordinates. This proof works also for \(q'=0\). The same argument at the other direction gives
\[
 \begin{aligned}
 \nu_{\rm ext,2}(U_{S,2})&\le M-\alpha'+\epsilon-q+2q',\\
 \nu_{\rm ext,2}(V_{T,1})&\le N-\alpha+\epsilon'-q'+2q .
 \end{aligned}
\]
Here the external weighted chart at the rational vector is equivalent to the corresponding monomial weight by the invertible change used in Block.

Put \(X_S,Y_S\) equal to the orders of \(U_S\) at internal weights two and four, and \(X_T,Y_T\) those of \(V_T\). We obtain
\[
 \begin{array}{lll}
 Z_S=S_2+x,& X_S\ge Z_S,&Y_S\le Z_S+1+x+2i+\epsilon-q+2q',\\
 Z_T=T_2-x-h,& X_T\ge Z_T,&Y_T\le Z_T+1-x-4i+\epsilon'-q'+2q .
 \end{array}                                                       \tag{9}
\]
For instance under \(Y\mapsto p^2Y\) in frame 1 the pair of \(S\) gains \(S_2\), the opposite right pair gains \(2b\) and the cubic gains three in weight units before taking its power. Thus the quotient \(U_S\) gains \(S_2+2b-3=S_2+x\) apart from the content of \(U_{S,2}\). The factor \(Y\) in a determinant of pairs only costs a bounded order before division by \(e\). The further weight two now goes toward the direction \(E_2\). In the opposite transport the pair of \(P\) gains \(2a-h\), giving \(T_2+2a-h-3=T_2-x-h\). This proves (9) by (6).

## Root orders at \(p\)

We use the root formula for the resultant, with every projective root represented by coordinates of nonnegative orders, at least one a unit. For a pair of coprime forms \(A,B\), this is
\[
 \nu\operatorname{Res}(A,B)
            =(\deg A)\nu(B)+\sum_{B(z)=0}\nu A(z).               \tag{10}
\]
It follows by factoring \(B\) into primitive linear factors times its content. Sums count multiplicity. With our normalization, each root contributes mass \(1/e\), and values of polynomials in the sum are divided by \(e\). If the weight acts on one coordinate, let \(\theta\) be that coordinate's order at \(z\). Then
\[
           \nu_{\rm wt,L}(B)-\nu(B)
                     = \sum_{B(z)=0}\min(\theta,L)
\]
for \(L\ge0\), by the same factorization. The truncated orders in this identity are summed with the root masses and no further division.

### A possible angular tie

Consider \(A P_*+B R_*=\tau T_*\) for polynomial pairs \(P_*,R_*,T_*\), at roots of \(B\) with **fixed** coordinate order \(\theta\), including order zero when both coordinates are units. Suppose \(R_*\) has just one active index at this weight. Write \(M_*=\nu(\tau)\), using subscripts \(\theta\) on form names for their weighted orders. Suppose
\[
             Z\le M_*+(T_*)_\theta-(P_*)_\theta,\qquad
                         Z-A_\theta\le M_* .
\]
Then the sum of \(\nu A\) over these roots of \(B\) is at least
\[
                       Z n_B-M_* n_P ,                           \tag{11}
\]
where \(n_B\) is their mass and \(n_P\) is the width of the active indices of \(P_*\) divided by \(e\).

Indeed if \(Z\le A_\theta\) this is immediate. Otherwise the two left products have equal orders below the right and cancel identically in leading reduction. Their widths agree. Since a scalar form's width counts the roots at this order by factorization, we obtain \(n_B=n_A+n_P\), taking \(n_A\) for the corresponding mass for \(A\). On the annulus,
\[
 \sum_{B(z)=0}(\nu A(z)-A_\theta)
             =\sum_{A(z)=0}(\nu B(z)-B_\theta).
\]
Both sides sum the orders of the same differences of scaled roots. In fact divide the weighted coordinate by a scalar of order \(\theta\) in the affine chart and remove the contents. Linear factors from roots outside this annulus are units on it. At a root of \(A\) the single active index of \(R_*\) gives \(\nu B(z)\ge M_*+(T_*)_\theta-(R_*)_\theta\). Substituting into the equality proves (11). All comparisons hold at finite degree before passing to limits.


### Roots of \(U_S\)

Take \(B=U_S,\ A=V\). On the external side at distance \(\theta\) the right outer pair is a unit even at an individual root. Indeed the reverse displacement exceeds \(w\), so its unique active index is zero in \(X\). At an external root of \(U_S\), (1), (7) and concavity imply
\[
                     \nu V(z)\ge N+\min(\theta,2).
\]
At generic roots both coordinates are units and the bound is \(N\).

On the internal side the right outer pair has order \(b\theta\) at each root with \(0<\theta<4\). Its reverse displacement is still strictly greater than \(w\). By concavity the pair of \(S\) has order at least \(S_2\min(\theta,2)/2\). Put
\[
 \delta_S=\max(0,2b-S_2),\qquad
 D_S(\theta)=\tfrac12\delta_S\min(\theta,2)
                     +b\min(\max(\theta-2,0),2).
\]
We have \(\nu V(z)\ge N-D_S(\theta)\), which holds also for \(\theta\ge4\) by \(N\le2b\) and nonnegativity. At the \(q'\) rational roots of \(U_S\) from \(E_2\) we can add \(2b-N\) to this lower bound. Their distance is four, and their multiplicity was proved in the coefficient comparison at (8).

Apply (10). The external gain sums to \(g-\nu(U_S)\), the first internal loss to \(\delta_S(X_S-\nu(U_S))/2\), and the other loss to \(b(Y_S-X_S)\). The terms involving \(\nu(U_S)\) have nonnegative total coefficient since \(k+a\ge1\). Since \(0\le\delta_S\le2b\), use (9) to get
\[
 \begin{split}
 \nu\operatorname{Res}(V,U_S)\ \ge\
   &(k+b)N+g-\tfrac12\delta_S(S_2+x)\\
   &-b(1+x+2i+\epsilon-q+2q')+(2b-N)q'.                        \tag{12}
 \end{split}
\]

### Roots of \(V_T\)

Take \(B=V_T,\ A=U\) in frame 2. Write
\[
 y=\max(0,(M-2a)/2),\quad \widetilde a=a+y,\qquad
 \delta_T=\max(0,2a-T_2).
\]
On the external side the target is
\[
                    Z=M+(1-2i)\min(\theta,2).
\]
For \(\theta\ge2\) this follows directly from (6), since the weighted order of \(U\) at two is at least \(2b+g'-2i\ge M+2-4i\). For \(0<\theta<2\) the weighted order of the left outer pair is at most \(i\theta\), by its slope bound. The right pair has a unique active index there. Thus (7) and concavity give the first inequality preceding (11), and the same bound on \(U\) at two gives the second by concavity. At generic roots use (11) with \(Z=M\).

On the internal side the target is \(Z=M-D_T(\theta)\), using the same formula for \(D_T\) as for \(D_S\) with \(\delta_T,\widetilde a\) in place of \(\delta_S,b\). It holds at distances at least four by nonnegativity and \(M\le2\widetilde a\), again with the gain \(2\widetilde a-M\) at the \(q\) rational roots from \(E_1\). At distances below four the right pair has a unique active index, the left pair has weighted order at most \(a\theta\), and (11) applies by the chord estimate on \(T\).

The total of the width costs \(n_P\) in (11) over both sides, counting distance zero just once, is at most \(i\). Indeed we are looking at the transported left pair at its original forward displacements strictly between two and eight. On this interval all the active slopes lie between zero and \(i\), by the constant slope from two through five in Window and subsequent monotonicity. Widths count disjoint drops of slope.

These arguments give the counterpart
\[
 \begin{split}
 \nu\operatorname{Res}(U,V_T)\ \ge\
   &(k'+a)M+(1-2i)g'-\tfrac12\delta_T(T_2-x-h)\\
   &-\widetilde a(1-x-4i+\epsilon'-q'+2q)
           +(2\widetilde a-M)q-Mi .                              \tag{13}
 \end{split}
\]
The [root cost checks](Dec30IXResSlope.lean) include the numerical annulus comparison, truncated slopes and insertion of the weighted-order and height bounds.

To make explicit the order of limits in (12) and (13), one first applies (11) and the individual estimates in each real realization, with its actual normalized parameters. The right sides (6), (7) involving normalized degrees hold with errors \(O(1/e)\) from constant offsets. In the external targets one can use the actual chord slope limited above by the displayed slope. In the second external target also limit it by half the actual excess of the lower bound on the weighted order of \(U\) at two over \(M\). For the internal cap in (12) replace \(b\) by \(\max(b,N/2)\) if necessary. These choices tend to the displayed bounds. Equivalently one can lower each target by a uniform \(O(1/e)\), since all the weights in the targets are truncated. The total root masses and angular widths are bounded after normalization. Thus summing over the actual roots and then taking limits gives the stated inequalities, including when many distances approach the same real number.

## The contradiction

Combine (12), (13) with (2) in each frame, substituting \(g\ge N-(1-x-4i)\) and \(g'\ge1+x-d\). With \(C=a(2B_2+b)+b(2A_1+a-h)\) and \(b'= \widetilde a\) this gives
\[
                         2(k+k')\le F+L+H ,
\]
where
\[
\begin{aligned}
 F={}& C-bN-aM-(N-(1-x-4i))-(1-2i)(1+x-d)\\
    &\qquad +b(1+x+2i)+b'(1-x-4i)+Mi,\\
 L={}& \tfrac12\delta_S(S_2+x)+\tfrac12\delta_T(T_2-x-h),\\
 H={}& b(\epsilon-q+2q')+b'(\epsilon'-q'+2q)
                  -(2b-N)q'-(2b'-M)q .
\end{aligned}
\]
We use the following upper bounds.
\[
 \begin{aligned}
 F&\le11/2+2d-21x/2-11i-4h-17r/5,\\
 L&\le117/196+16x/7+18i/7+9(1/2-d)/196,\\
 H&\le2(\epsilon+\epsilon')+11x/2+11r/5+11h/10 .
 \end{aligned}
\]
For the first expand (3), using \(y\le(3x+r)/2,\ x,d\le1/2,\ c\ge4i\). For the second, (4) implies
\[
              \delta=\delta_S+\delta_T
                     \le3/7+x+2i+(1/2-d)/28\le1 .
\]
Use the sum in (4) if both deficits are positive and the respective individual bound otherwise. Then \(L\le(3/2+x)\delta-\delta^2/4\). Use \((\delta-3/7)^2\ge0\) and \(x\delta\le x\). For the last line rewrite
\[
 H=b(\epsilon-q)+b'(\epsilon'-q')+Mq+Nq' .
\]
Use \(b,b'\le2\), (8) and \(q,q'\le11/10\).

But \(2(k+k')=2(\epsilon+\epsilon')+2(S_2+T_2-2)\). After canceling \(2(\epsilon+\epsilon')\), (4) gives a lower bound \(50/7-26i/7\). The three upper bounds together are at most \(13/2+117/196-59i/7\) after the same cancellation, using \(d\le1/2\) and dropping nonpositive terms. There is a strict gap of at least \(9/196\). This contradiction proves the paper theorem.

## Verification scope

The [final Lean contradiction](Dec30IXResBudget.lean), with the two modules linked above, checks real inequalities conditional on their stated inputs. The theorem about successive interpolation laws is a paper result. In particular the scale realizations, the Sylvester and root formulas, the transport of forms and the passage to the normalized inequalities are paper arguments. The proof still uses all the stated hypotheses of Vanish and does not resolve the general one-prime centered-row problem or the three-cube conjecture.
