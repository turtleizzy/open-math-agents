# A full-size internal cubic at variable external width

**Paper theorem.** Take the hypotheses of [WideZero](Dec30IXWideZero.md). Suppose the logarithm of the absolute value of the primitive middle cubic on the adapted first vector of the internal gap is \(w\) up to bounded errors. Then for all sufficiently large \(e\) the change is impossible. The proof after (2) also works whenever the strict side tie cancels identically in leading reduction and those normalized bounds hold.

In particular there are exactly two intervening balanced powers with different laws \(S,T\), both distinct from the outer laws \(P,R\). Their outer neighbors have zero and positive limiting prices, respectively. The outer cross is a scalar times \(Q^e\), with \(Q\) an irreducible primitive cubic having simple leading zeros at both axes. The degrees of the outer laws are \(a=e+l,\ b=e+m+1\), with \(l+m=e,\ 1\le l\le m\). We retain the slope hypotheses of [Window](Dec30IXWindow.md), including \(j=0,\ 1\le i\le \operatorname{ord}_X\bar D_R\), and the scale choices of [Angular](Dec30IXAngular.md). Both outer half-widths and both middle cubic heights are \(w\). The middle half-width is \(D>0\), with \(W=w/D\) variable.

The proof uses [Vanish](Dec30IXVanish.md) and [Res](Dec30IXRes.md). At larger \(W\) less can be recovered by changing the internal weight. In return the cross quotients are more costly in the Sylvester inequalities. We vary the weight continuously and use an explicit function of \(W\) and one of the content losses to balance the bounds.

## Prices at the internal gap

Suppose such changes exist for unbounded \(e\). Use WideZero. In units of \(D\) we have \(2\le W<3-1/(3e)\) at finite degree. The two rational values at the internal gap are nonzero, and the strict side tie in [Tie](Dec30IXTie.md) holds eventually. Use the notation there, including \(K=N-b\) with \(N=M_1,\ M=M_2,\ h=\bar c\) as in WideZero. Write \(\rho\) for the price of the shared rational value at this gap, and \(\beta\) for the unscaled price of \(P\). For the two middle frames set
\[
 A_1=(l+1/2)W-c,\quad B_2=(m+1/2)W-d,\quad
 A_2=A_1+a+1/2-h,\quad B_1=B_2+b-1/2.
\]
Our hypothesis on the absolute value is the same in either frame, by homogeneity and the content change \(3D\). The \(p\)-adic order at this vector need only be at most \(W\), by integrality.

Before division by \(e\) the payment argument at (5) of Vanish gives
\[
\begin{gathered}
 u\le B_2-\rho,\qquad
 v\le A_1-\min(\rho,\beta),\qquad
 u+i\le A_1+1/2-\min(\rho,\beta),\\
 3s\le eW+B_2+1/2+2\rho,\qquad
 3t\le eW+B_2+2\rho-2.                                          \tag{1}
\end{gathered}
\]
For the additional estimate \(v-i\le B_2-\rho+O(1)\), use the relation for \(S\) in (1) of Res. At the midpoint the transported right pair has order \(b\), the left pair order \(i\), and \(b+v<N+s\) by the strict side tie. Thus the midpoint order of \(U_S\) is \(b+v-i\). Its evaluation at the internal rational vector has order at most \(B_1-\rho\). This is the same comparison as for \(V_T\) in Vanish.

To detail the last two estimates of (1), the order of the right first component at the midpoint is at least \(K+2e+1-i\), from the disjoint leading products in Window and the order two of the substituted cubic as a polynomial. The evaluated determinants with \(R\) have orders at most \(C-\rho\), with \(C=eW+B_2+1/2\) for \(S\) and \(C=eW+B_2\) for \(T\). The upper bound uses the order at most \(W\) of the evaluated cubic. Hence for the order \(z_*\) of the evaluated denominator and the pair order \(f=s,t\), either \(z_*\le C-\rho\) or \(f\le C-\rho-(K+2e+1-i)\). We have \(3f<z_*+3\rho-j_*\) by Vanish with \(j_*=0,2\) respectively. It suffices that \(2C+j_*\le 3(K+2e+1-i)\), which holds eventually. Indeed after normalization by \(e\) the strict inequality \(2(W+mW-d)<3(K+2-i)\) follows from the bounds of WideZero, including \(2d\le 3(3-W)\).

Let \(H=s+u-1=t+v-i\) at finite degree. If the two products do not cancel identically in leading reduction, their support in (5) of Tie gives
\[
      eW+1/2+H<n\le 2H+2i+2,\qquad n\le3e+1+u+v
\]
for the rational multiplicity \(n\) there. Here \(s,t<3e\) eventually by (1) and \(mW\le3/2\) after normalization. For \(\rho\le\beta\), (1) implies
\[
            3H\le (3e-(m-l)+2)W-d-\rho-2-3c-3i,
\]
impossible since \(c\ge2iW,\ i\ge1\). For \(\rho\ge\beta\), pass to normalized limits as in Res and WideZero, dividing degrees, counts, prices and polynomial orders by \(e\). Then
\[
   2W-3-2i\le u+v\le 2lW-2c-2\beta-i\le b-mW-2c-d-3iW-i,
\]
impossible by \(b=1+m,\ m\ge1/2,\ i\ge0,\ W\ge2\). Therefore we have identical leading cancellation. The [scalar comparisons](Dec30IXWideCash.lean) check the alternatives, this obstruction and the normalized price estimates.

## The two endpoint gains

From now on work in the normalized limits. As in Res, use the finite realizations of the comparisons at each degree, then ordinary real limits. The Sylvester estimate (2) there holds with \(W\) in place of two, since the logarithm of the determinant scalar used to prove it is \(A+B+eW-\beta\) before division by \(e\). Thus the two intervening degrees divided by \(e\) stay bounded. Write
\[
  x=m-l,\quad z=3-W,\quad I=iW,\quad L=lW,\quad B=mW,\quad
  G=3-i,\qquad Q_0=5W/4-9/4-x/4-13i/4-d/2.
\]
The estimates of WideZero give \(xW+10i\le z,\ 0\le x\le3z/7,\ 0\le i\le3z/32,\ 0\le2d\le3z,\ B\le3/2\). Complete cancellation requires overlapping supports, so \(s+t\ge G\). We have
\[
\begin{gathered}
 s+u=t+v-i,\qquad 0\le u,\ v,\ \rho,\qquad s+t\ge G,\\
 u\le B-d-\rho,\quad v-i\le B-d-\rho,\quad v\le L-c,\\
 3s,\ 3t\le W+B-d+2\rho,\qquad
 u+i,\ v\le Q_0.                                                 \tag{2}
\end{gathered}
\]
For the last comparison use \(\rho\ge9/4-3i/4-(W+B)/2+d/2\) and \(\beta\ge W-B/2+3I/2+d/2-b/2\) in (1), with \(B\ge W/2+x,\ c\ge2I\). In particular \(s,t<G\).

Write \(S_2,T_2\) for the endpoint orders of the pairs at internal weight two as in Res. Use \(\Delta\) for the gain in order on summing the three products of (3) of Tie at the internal midpoint, above the order of the minimal terms. Define
\[
 \begin{aligned}
 X&=\min(S_2,3-i+v)-s,\qquad
 Y=\min(T_2,3+u)-t,\\
 D_0&=(s+t-u-v-i)/2+W-3 .
 \end{aligned}
\]
The proof of (8), (9) of Vanish gives \(X,Y\ge0\) and for \(0<j<1\)
\[
 \begin{aligned}
 \Delta&\ge D_0+X+Y,\\
 X&\ge\min\{j(G-t),\ \Delta-ij-u j/(1-j)\},\\
 Y&\ge\min\{j(G-s),\ \Delta-v j/(1-j)\}.                           \tag{3}
 \end{aligned}
\]
Indeed the support bound at the endpoints is unchanged, and \(n\ge W+s+u+\Delta\), which accounts for \(W\) in \(D_0\). In the strict product comparisons at weights \(1\pm j\), the bounds at zero are those of the strict side tie before normalization. At one the relevant differences have lower bounds \(K+a-2i-u\) and \(K+b-v\) respectively. These are positive by \(K\ge2B-d-a+i,\ K\ge2L-c-b\) and (2). The capped first alternatives fit because \(s,t<G\) and \(s+u=t+v-i\).

One can apply (3) for every fixed rational \(j\) by taking the finite realizations to include successively longer initial lists of a countable enumeration, before extracting the convergent subsequence. The comparison for a fixed \(j\) then holds for all sufficiently large members and survives in the limit. The right sides are continuous functions of \(j\), so the inequalities hold on the full interval.

Put
\[
                   r=\min(6/7,31z/40+d/4).
\]
We claim
\[
                  S_2\ge s+r(G-t),\qquad T_2\ge t+r(G-s).          \tag{4}
\]
For \(0\le j<r\) we have
\[
    Q_0 j < (1-j)(D_0+j(G-s)),\qquad
    Q_0 j < (1-j)(D_0+j(G-t)).
\]
In fact each expression inside the right parentheses is at least \(W-3+(1+j)G/2-Q_0\), by \(s-t=v-u-i\) and (2). The strict gap follows from
\[
            z/4+zj+d/2-3j^2/2>0
\]
by \(j<31z/40+d/4,\ 0\le j<1\).

If \(j_0=\min(X/(G-t),Y/(G-s))<r\), let \(j\) approach \(j_0\) from above. If the first ratio is minimal, the first alternative for \(X\) in (3) is insufficient. Thus \(\Delta-X\le Q_0 j_0/(1-j_0)\), contrary to \(\Delta-X\ge D_0+Y\ge D_0+j_0(G-s)\). The second ratio gives the other contradiction. This proves (4). The [variable weight check](Dec30IXWideRise.lean) uses an explicit intermediate \(j\) instead of the limit.

## The far height bounds

For \(S_*\) equal to either \(S_2\) or \(T_2\), we have
\[
\begin{gathered}
  S_2+T_2\ge (1+r)(3-i),\qquad
  S_*\ge (1+r)(3-i-Q_0)/2\ge (1+r)(6/5+2r)/2,\\
  S_*\ge (1+r)(3/4+5z/8+x/8)+i,\qquad
  S_*\ge (1+r)(15/2+z)/7+i .                                    \tag{5}
\end{gathered}
\]
Indeed if \(\sigma=s+t\), (2) gives
\[
          s,t\ge(\sigma-Q_0)/2,\qquad
          7s,\ 7t\ge5\sigma-W-3B-2i.
\]
For example \(3t\le W+3B-2u\) and \(u\ge t-s-i\). Insert into (4), where \(s+r(G-t)=(1+r)s-r(\sigma-G)\), and use \(xW+10i\le z,\ \sigma\ge G\). Also \(Q_0+i\le9/5-2r\) by \(2r\le31z/20+d/2\).

We deduce the strict bound
\[
                         S_*> z+9/(4W)+x/2+i .                   \tag{6}
\]
For \(z\le2/3\), use \(x\le3z/8,\ 9/(4W)\le3/4+9z/28\), and the last bound in (5). For \(z\ge2/3\), use \(x\le3z/7,\ 9/(4W)\le3/4+3z/8\), and the preceding bound in (5). In both cases \(r\ge31z/40\).

Use \(k,k'\) for the normalized intervening degrees less three, and \(q,q'\) for the multiplicities of the internal quotient \(J\) at the two external rational directions in Res. With the same height argument there,
\[
 \epsilon=k+3-W-S_2\ge q,\qquad \epsilon'=k'+3-W-T_2\ge q'.
\]
Thus (6) gives \(k,k'>0\). Apply the initial Sylvester bound with \(W\) in place of two:
\[
  Wk\le a(B-d+b)+b(L-c),\qquad
  Wk'\le a(B-d)+b(L-c+a-h).
\]
Both right sides are at most \(3W/2+9/4\). In particular
\[
                 q\le\epsilon<a,\qquad q'\le\epsilon'<b-i .
\]
The [degree and multiplicity comparisons](Dec30IXWideRange.lean) verify the arithmetic.

## The two resultants

We record the changes to the resultant estimates of Res. Write \(M=2B-d+R_0\) with \(R_0\ge0,\ N=M+x+h\), and \(A=\max(a,M/W)\). Then \(M\le N\le B/2+3b/2\le Wb,\ a\le A\le b\le W\). In particular \(W(A-a)\le 3xW/2+R_0\).

Use \(g,g'\) as in (6) of Res with external weights \(W\) in place of two. The same endpoint estimates give
\[
      N-g\le L-2I,\qquad M-g'\le B+I,\qquad g'\ge B-d.
\]
The corresponding lower bounds on the external weighted orders of the pairs are \(W(a-i)+g-N\ge W\) and \(Wb+g'-M\ge W-I\). The weighted order of \(U\) at that second direction is at least \(Wb+g'-I\ge M+W-2I\). Thus the external slope gains in the root formulas are still one and \(1-2i\) respectively up to distance \(W\).

Keep \(X_S,X_T\) for the internal orders of \(U_S,V_T\) at weight two, and use \(Y_S,Y_T\) for their orders at weight \(2+W\). By the above strict bounds on \(q,q'\), the same coefficient argument at (8), (9) of Res gives
\[
 \begin{array}{lll}
 Z_S=S_2+x,& X_S\ge Z_S,&Y_S\le Z_S+B+I+\epsilon-q+Wq',\\
 Z_T=T_2-x-h,& X_T\ge Z_T,&Y_T\le Z_T+L-2I+\epsilon'-q'+Wq.
 \end{array}
\]
Here the first transfer is still through the internal gap of length two. The second transfer uses the new outer half-width. Put \(\delta_S=\max(0,2b-S_2)\), \(\delta_T=\max(0,2a-T_2)\).

In (10)–(13) of Res, the internal loss bound for \(S\) becomes
\[
        \tfrac12\delta_S\min(\theta,2)+b\min(\max(\theta-2,0),W),
\]
with \(Wb-N\) recovered at the \(q'\) rational roots. For \(T\) take \(\delta_T,A\) in place of \(\delta_S,b\), with \(WA-M\) recovered at the \(q\) rational roots. The required single active index persists in the right pair for internal distances below \(2+W\), since the reverse displacement then exceeds \(W\). The widths in the angular comparison (11) of Res still sum to at most \(i\). They count disjoint slope drops of the left pair after displacement \(W\). The same argument with the actual degrees before normalization and bounded total root masses applies at endpoints of the distance ranges. The [slope and cost checks](Dec30IXWideSlope.lean) include two distinct slopes for the initial and late internal intervals.

Combining with the Sylvester estimates as in Res gives
\[
                      W(k+k')\le F+H+J_0                         \tag{7}
\]
where
\[
\begin{aligned}
 F={}&a(2B-2d+b)+b(2L-2c+a-h)-bN-aM\\
    &\quad -(N-L+2I)-(1-2i)(B-d)+b(B+I)+A(L-2I)+Mi,\\
 H={}&b(\epsilon-q+Wq')+A(\epsilon'-q'+Wq)-(Wb-N)q'-(WA-M)q,\\
 J_0={}&\delta_S(S_2+x)/2+\delta_T(T_2-x-h)/2 .
\end{aligned}
\]
We have
\[
              F+H\le W(\epsilon+\epsilon')+9/2+W/2+2d-2x-14i .
\]
Indeed \(H=b(\epsilon-q)+A(\epsilon'-q')+Mq+Nq'\), so it is at most \(W(\epsilon+\epsilon')+a(xW+R_0)+b(xW+R_0+x+h)\). Add the last two terms to \(F\) and expand. The result is
\[
\begin{aligned}
 &9/2+W/2-x^2(W+1)/2-2xW-x-(1+b)h+(2+x)d-R_0-2bc\\
 &\qquad +(-3/2+7x/2)I-3di+R_0 i+(A-a)(L-2I).
\end{aligned}
\]
Use \(2bc\ge6I,\ (1+b)h\ge5i/2,\ x\le3/7,\ d\le3/2\), and \((A-a)(L-2I)\le3xW/4+R_0/2\). See the [combined charge checks](Dec30IXWideCharge.lean).

## The remaining loss

Write \(f(y)=y\max(0,3-y)/2\). Then
\[
        J_0\le f(S_2)+f(T_2)+2x
                    \le (9/4)(1-r^2)+3i+2x .
\]
For the first inequality the positive change in the first term is at most \((3x+x^2)/2\), and the second term can only decrease. For the second inequality, if both terms are active, use
\[
      f(S_2)+f(T_2)\le9/4-(S_2+T_2-3)^2/4
\]
and \(S_2+T_2-3\ge3r-2i\). If only one is active, for \(r\le7/10\) use the maximum \(9/8\). For \(7/10\le r\le3/4\) use \(S_*\ge11/5\) from (5), and for \(r\ge3/4\) use \(S_*\ge3(1+r^2)/2\) from the same bound with \(r\le6/7\).

Finally
\[
         9/2+W/2+2d+(9/4)(1-r^2)<W\big(3(1+r)+2W-6\big).
\]
For \(r=6/7\) substitute \(d\le5W/2-9/2\) by (2). For \(r=31z/40+d/4\) substitute \(W=3-z\). The gap is
\[
       3/4-61z/40+6569z^2/6400+d/4+39zd/320+9d^2/64>0.
\]
The left side of (7) is \(W(\epsilon+\epsilon'+S_2+T_2+2W-6)\). Substitute the lower bound in (5), use \(W(1+r)i\le6i\), and cancel \(W(\epsilon+\epsilon')\). The preceding strict inequality contradicts (7). This proves the paper theorem.

## Verification scope

The [final comparison module](Dec30IXWideFinal.lean) proves the last bounds and contradiction in Lean. The modules linked above check the indicated real inequalities, conditioned on their inputs. The transfers, leading reductions, scalar inputs, limits, resultant formulas, and assembly remain on paper. The hypothesis on the absolute value is automatic when \(W=2\), because the order of that cubic evaluation is at least two. A positive loss when \(W>2\), other local configurations, the general centered-row threshold and the three-cube conjecture remain open here.
