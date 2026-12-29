# Degree bound for rational parameters in the moving Davenport chart

Consider the chart of [Dec26MAMovingSum](Dec26MAMovingSum.md), including its [integral lifts](Dec29ICNHall.md). The parameters below may be arbitrary **nonzero rational functions** of one variable \(T\) over \(\mathbb Q\). Write
\[
 \begin{aligned}
 P(u)&=2u^4+12u^3+42u^2+70u+63,\\
 Q(u)&=u^3+4u^2+10u+6,\qquad f(u)=4u^2+13u+32,\\
 x+y&=eU,\quad x-y=e b^3P(U)/9,\quad z=-e b^2 Q(U)/3 .
 \end{aligned}
\]
The identity \(UP(U)^2-4Q(U)^3=-27f(U)\) gives
\[
              4F=4(x^3+y^3+z^3)=e^3(U^3-b^6 f(U)).
\]
If \(x,y,z\) are polynomials, let \(H\) be the largest coordinate degree and let \(k=\deg F\). Then \(F\ne0\) and
\[
                              3H\le151k.                         \tag{1}
\]
Consequently this chart cannot give polynomial triples of unbounded degree at a fixed degree of the sum, even with a moving denominator in each parameter. The bound allows the known ratios \(6/25\) and \(2/9\). It is a restriction on polynomial identities, with no exclusion of isolated integer points.

The main degree inequality, including the three Wronskian estimates, is [proved in Lean](Dec29ICNHallBarrier.lean). The reduction from rational functions to the degree data and the elementary cases in the next two sections are on paper, apart from the indicated arithmetic check.

## Nonvanishing and normalization

For nonzero **rational numbers** \(U,b\), equality \(U^3=b^6 f(U)\) is impossible. Indeed \(f\) has discriminant \(-343\), so \(U>0\). Take \(e=1\). The third coordinate does not vanish. Fermat's theorem for exponent three forces \(x=0\) or \(y=0\), hence \(b^2Q=3U\) and \(b^3P=\pm9U\). This implies \(U P^2-3Q^3=0\). But the polynomial is
\[
 U^9+12U^8+78U^7+322U^6+924U^5+1848U^4+
     2548U^3+2124U^2+729U-648,
\]
monic and strictly positive on the positive integers. This proves the assertion over the rationals and, by specialization, the nonvanishing of \(F\) over \(\mathbb Q(T)\).

Write \(U=A/C,\ b=CV/W\) in pairs with \((A,C)=(V,W)=1\). Use subscripts \(h\) for homogeneous forms evaluated at \(A,C\). Put
\[
 G=(A,V^2),\quad a=A/G,\quad R=V^2/G,\quad J=(W,P_h),\quad W_0=W/J .
\]
With \(e=CW^3/(GJ)\) the three polynomials are given by
\[
 x+y=aW^2W_0,\quad x-y=V^3P_h/(9GJ),\quad z=-RW_0Q_h/3 .
\]
They are primitive over \(\mathbb Q[T]\). To see this, start with \(e=CW^3\) and take the gcd of \(AW^3,V^3P_h,WV^2Q_h\). At a prime dividing \(W\), the form \(P_h\) is coprime to \(Q_h\), so the exact contribution is that of \(J\). Indeed a common root of \(P,Q\) would be a multiple root of \(f\) by the Davenport identity, and the leading coefficients are nonzero. Away from \(W\), a common prime has to divide \(A\), hence neither \(P_h\) nor \(Q_h\). The exact contribution is then that of \(G\). This proves the claim. Every other polynomial triple with the same \(U,b\) is a polynomial multiple of this one. Multiplication by a polynomial of degree \(d\) adds \(d\) to \(H\) and \(3d\) to \(k\), preserving (1). Henceforth take this primitive normalization. Its level is
\[
             4F=W_0^3 Z,\qquad
 Z=a^3W^6-C^7R^3 f_h,\qquad f_h=4A^2+13AC+32C^2.                \tag{2}
\]

## Leading terms

Denote the degrees of \(A,C,V,W,G,J,W_0\) by \(\alpha,c,v,w,g,j,w_0\), respectively. Define
\[
        q=\alpha-c,\quad m=c+v-w,\quad d_0=c+3w-g-j .
\]
For \(q\ge0\) the degrees of \(x+y,z,x-y\) are
\[
           d_0+q,\qquad d_0+2m+3q,\qquad d_0+3m+4q.
\]
Here \(P,Q\) have no rational root, as seen by reduction modulo 13. Unless the top terms cancel,
\(k=3d_0+\max(3q,6m+2q)\). The inequalities \(g\le\alpha,\ g\le2v,\ j\le w\) give \(d_0\ge-q,\ d_0\ge-2m\). They imply \(6H\le25k\), checked as [unbalanced](Dec29ICNHallBarrier.lean). When \(q=m=0\), leading cancellation is impossible by the nonvanishing argument applied to the nonzero rational leading values of \(U,b\).

For \(q<0\) the three degrees are \(d_0+q,d_0+2m,d_0+3m\). The equation for \(F\) gives \(k=3d_0+\max(3q,6m)\). At equality of the exponents a leading cancellation would make 32 a rational cube. If \(m<0\) one has \(k=3H\), and if \(m\ge0\) one has \(k\ge2H\) since \(d_0\ge-q\).

The only remaining case is
\[
      m>0,\qquad \alpha=c+6m,\qquad v+c=w+m.
\]
Here \(H=27m+c+2w-g+w_0\). We prove the stronger bound
\[
                         3H+327\le151k.                           \tag{3}
\]

## Three polynomial gaps

Put \(k_0=\deg Z\) and \(N=3(\alpha-g)+6w\). Thus \(k=k_0+3w_0\). With \(B=8A+13C\) define
\[
 \begin{aligned}
 Z_2 &=16a^3 W^6-C^7R^3 B^2=16Z+343C^9 R^3,\\
 E   &=(4A-13C)W^6-16C^7V^6,\\
 16G^3Z&= E f_h + C^2 W^6 (41A+416C).
 \end{aligned}                                                   \tag{4}
\]
These are the [square completion and next coefficient](Dec29ICNHallShape.lean).

First, \(Z_2\ne0\). Otherwise \(16 A^3W^6=C^7 V^6 B^2\). Coprimality gives \(C\mid W\), so write \(W=Cw_1\). Then \(16A^3 w_1^6=C V^6 B^2\). Since \((A,CB)=(V,w_1)=1\), one has \(A^3\mid V^6\) and \(V^6\mid A^3\), as well as \(CB^2\mid w_1^6\). Thus \(ACB\mid(Vw_1)^6\). Applying polynomial abc to \(8A+13C=B\) gives
\[
     \alpha<\deg\operatorname{rad}(ACB)
       \le v+\deg w_1=\alpha/2+(c+2\alpha)/6 <\alpha .
\]
This contradiction uses [Mathlib's Mason–Stothers theorem in Lean](Dec29ICNHallZero.lean).

Suppose \(k_0<N\), since otherwise (3) follows immediately from the degree relations. The first equality in (4) implies \(\deg Z_2<N\) because \(N=9c+3\deg R+12m\). For any two nonzero polynomials \(X,Y\) with \(\deg Y<\deg X\), the Wronskian \(X'Y-XY'\) is nonzero and has degree at most \(\deg X+\deg Y-1\). This follows by comparing leading coefficients. [Lean proof](Dec29ICNHallWronskian.lean)

Apply this estimate to \(X=a^3W^6\) and \(Z\). The Wronskian is divisible by \(a^2 W^5 C^6 R^2\). The analogous Wronskian for \(16X,Z_2\) has the extra factor \(B\). We get the [two bounds](Dec29ICNHallDerivative.lean)
\[
 \begin{aligned}
    k_0&\ge3w-g+c-2m+1,\\
    \deg Z_2&\ge3w-g+2c+4m+1.
 \end{aligned}                                                   \tag{5}
\]
If \(k_0\ge9c+3\deg R\), the second inequality also holds for \(k_0\). Since \(g\le2v\), this gives \(k_0\ge w+4c+2m+1\), enough for (3).

Otherwise \(k_0<9c+3\deg R\). Then (4) and (5) give \(2g+1\le3w+c+2m\). The last line of (4) forces \(E\ne0\) and \(\deg E+\alpha=2c+6w\), since the left side has degree smaller than \(2c+6w+\alpha\). For the pair \((4A-13C)W^6,E\) the Wronskian is divisible by \(W^5 C^6 V^5\). Consequently \(\deg E\ge4w-m+1\), giving \(c+2w\ge5m+1\).

In this last case (5) and the two bounds on \(g\) give
\[
     2k_0\ge3w+c-6m+3,\qquad k_0\ge w+3c-4m+1.
\]
Multiply the first by 67 and the second by 14. Then
\[
   148 k_0\ge215w+109c-458m+215
              \ge87m-3w+324 .
\]
Finally \(H-w_0-k_0\le29m-w-1\) by (5), proving (3). The [degree arithmetic](Dec29ICNHallBudget.lean) and [combined inequality](Dec29ICNHallBarrier.lean) are checked in Lean.
