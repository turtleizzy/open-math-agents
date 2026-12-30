# Transfer at a cubic change with one intervening power

This removes the assumption about how many copies of \(Q\) occur in the two actual crosses in [Cone](Dec30IXCone.md). We continue to use the limiting setup of [Switch](Dec30IXSwitch.md) and all the conventions of Cone.

**Paper claim.** Suppose the left price is zero, the right price is positive, and the cross of the two runs is a scalar times \(Q^e\), for their common cubic axial factor \(Q\). If the degrees satisfy
\[
                           e<a<2e,\qquad e<b-1<2e,
\]
there cannot be exactly one actual balanced power strictly between the last power of the left law and the first of the right law.

Use the letters and equation numbers of Cone. Suppose that there is one such power carrying \(S\). The case with \(Q^e\) in both actual crosses is proved there. Otherwise by (4) of Switch both multiplicities are the same \(k<e\). Put \(g=e-k\). In the notation of Cone the degrees of the two outer laws are \(a=e+l,\ b=e+m+1\), where \(l+m=e\). By (8) of Switch applied to the first actual change, \(a\le 2k-2\). In particular \(e\ge5,\ k\ge4\).

## Lost powers and the endpoint slopes

Taking orders at each axis in (4) of Switch shows that \(g\) is at most the \(Y\)-order of the left pair \((\bar D_P,F_P)\), and at most the \(X\)-order of the right pair \((\bar D_R,F_R)\), in the leading reduction of Switch. To check the strict comparisons required there, the left \(X\)-order is at least \(a/2>e/2\) and the right \(Y\)-order is at least \((b-1)/2>e/2\). At either axis the two orders sum to at most \(e\).

Consequently all the active slopes used for \(\phi,\psi\) in Cone are at least \(g\). The terms with smaller indices have original valuations \(\gg N\), so do not contribute at these displacements. The left first component \(Y\bar D_P\) even has \(Y\)-order at least \(g+1\) in the reduction of Switch.

Keep \(T,M\) as in Cone. Define \(U,V\) by dividing the two actual crosses by \(Q^k\) and set
\[
       A=(a+1/2)w-c-kH,\qquad B=(b-1/2)v-d-kH .
\]
We have (3), and (2) becomes
\[
                   U\widehat\Phi_P+V\widehat\Phi_R=T Q^g\Phi_S.   \tag{16}
\]
Since \(c\ge 2gw,\ d\ge2gv\), the heights give \(H<2w,2v\) again. In particular (4) and (5) still hold.

Use the effective slopes and widths in (1) of Cone. The additional slope lower bound \(g\) gives
\[
 c\ge c_0+iw-(i-g)y,\qquad d\ge d_0+jv-(j-g)t .
\]
Thus \(2i+\omega\le l+g,\ 2j+\omega'\le m+g\). Indeed \(i\le l+g\le e\) by \(A>0,\ c\ge c_0,\ g\le m\), where \(g\le m\) follows from \(B>0,\ d\ge2gv\). Hence \(k\ge i-g\) and \(k(H-w)\ge(i-g)y\). The other side is the same.

Use \(\xi,\xi'\) for the weighted orders of \(U,V\) at the two directions, and \(n,n'\) for the respective degrees in leading reduction. The argument for (6) of Cone gives
\[
 M<A+d_1+(\omega+n+1)w
      \quad\text{or}\quad M\le \xi+(i_0-i)w+(i-g)y,                 \tag{17}
\]
and similarly on the other side. In fact the same argument requires only \(M>A+d_1\) for the comparison of coefficients. If this fails the first alternative already holds. The other endpoint condition in (7) uses
\[
          d_1\le jw<(e-1/2)w,\qquad c_0\ge(\omega+g)w .
\]
Here \(2j\le m+g\le e\). For the second direction use \(2i\le l+g\le e\).

Set
\[
  L_0=l-\omega,\quad R_0=m-\omega',\quad
  C=c-(2g+\omega)w,\quad D=d-(2g+\omega')v .
\]
Thus \(C\ge(i-g)(2w-y),\ D\ge(j-g)(2v-t)\), and
\[
 A=(L_0-g+1/2)w-C-k(H-w),\qquad
 B=(R_0-g+1/2)v-D-k(H-v).
\]
By (5) and \(d_2-d_1\ge gw\),
\[
            M-A-d_1\ge(l-1/2)w+k(H-w)-ey .
\]
In the first alternative of (17) this gives \(nw>(L_0-3/2)w+k(H-w)-ey\). In the second use \(i_0-i\le\omega\) to get \(\xi>(L_0-1/2)w+k(H-w)-ey-(i-g)y\). In particular
\[
 \begin{aligned}
 (L_0-3/2)w+k(H-w)-ey-(i-g)y &< \xi < B,\\
 (R_0-3/2)v+k(H-v)-et-(j-g)t &< \xi' < A .                         \tag{18}
 \end{aligned}
\]
Adding and using \(y+t\le2H-w-v\) yields
\[
      2(i-g)(w-y)+2(j-g)(v-t)+(g-2)(w+v)+(2k-e)(2H-w-v)<0.
\]
As \(2k>e\) we have \(g=1\). We also have \(i=j=1\). For example \(i\ge2\) would give \(2(w-y)+(e-2)(2H-w-v)<w+v\), impossible since \(e\ge5\), \(y\le2H-w-v\) and \(2H-w-v\ge|w-v|\). The [transfer inequalities](Dec30IXConeTransfer.lean) and [slope-drop tests](Dec30IXDrop.lean) include the comparisons in this section.

## One missing power

First
\[
                                  B<L_0 w .
\]
Indeed if \(t\le v/2\), we have \(\xi'\ge(R_0-1)v\). Indeed the sparse case gives \(n'>R_0-2\) and the other case gives \(\xi'>(R_0-1/2)v-t\). Thus
\[
               B<(L_0-1/2)w+v/2-k(2H-w-v)\le L_0w .
\]
If \(t>v/2\), use the same line of (18) directly to obtain
\[
               B<(L_0-1/2)w+v-k(2H-w-v)+t<L_0w ,
\]
since \(H-v\ge t>v/2\) and \(k\ge3\).

Consider the middle frame of (9), (10). The left pair has only \(Y\)-index one active, the right pair only \(X\)-index one active. The left first component has \(Y\)-order at least two before any terms of order \(\gg N\) can contribute. Thus the left residual alone is active. The determinant of the leading pairs vanishes by the width in (9), so the same is true on the right. On considering the two products separately, the left residual times the right first component has leading \(X\)-indices at least \(a\). The left first component times the right residual has leading \(X\)-indices at most \(a-1\). Both products attain order \(M_\theta\), since the ranges are disjoint and (9) has indices on both sides of this cut.

The comparison at \(E_1\) in Cone now applies unchanged. It uses \(i,j\le1\) and positive \(X\)-order of the right denominator. In particular (11), (12) hold and \(d_1=w\), since every active slope of \(\psi\) from \(2v-t\) onwards is one in these displacements. For the return from the middle to \(E_1\) use \(i_0\le i+\omega\le l\) in the bound on \(\phi\). We have \(\omega+1\le l\) by \(A>0\).

For the midpoint scalar comparison the only change in (14) is the additional factor \(Q\) in (16), of order \(w+y\) at \(E_1\). As \(V(E_1)=0\) by the shared direction, \(J=\nu(U(E_1))\) is finite. We obtain
\[
             (a+1/2)w+J-c-M-(w+y)<3r/2+z/2-3\mu/2 .
\]
In (15) the divisor of the actual cross is now \(Q^k\), so that
\[
                       \xi\le J,\qquad J+r<B+k(H-w-y).
\]
Both alternatives of (17) give \(M<A+d_1+(\omega+1)w+\xi\) since \(i=g=1\). Substituting this and (11), (12) as before gives
\[
                    (2e-13/2)w+2J+(2e-5)y<3B .                 \tag{19}
\]
From (18), \(J>(L_0-3/2)w-y\). Since \(e\ge5\), (19) and \(B<L_0w\) imply
\[
                     2e-19/2<L_0\le l\le e-4 ,
\]
using the order bound on the first actual change. This leaves only \(e=5,\ L_0=l=1\). But (19) then gives \(7w/2<3B<3w\). The [final height and scalar tests](Dec30IXConeTransferEnd.lean) check these inequalities.

This proves the claim. The note is a paper argument with finite Lean checks. The finite modules do not verify the passage to scales or assemble the theorem from the original row assumptions. More intervening powers, residual factors in the cross, and other endpoint configurations remain outside this claim.
