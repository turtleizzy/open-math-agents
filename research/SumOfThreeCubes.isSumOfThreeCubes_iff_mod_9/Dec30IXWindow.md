# A coefficient window at the preceding gap

**Paper result.** In the setup of [Switch](Dec30IXSwitch.md) consider a change from \(P\) of zero price to \(R\) of positive price with cross a scalar times \(Q^e\), for the cubic axial factor \(Q\). Write
\[
               a=\deg P=e+l,\qquad b=\deg R=e+m+1,
               \qquad l+m=e,\qquad 1\le l\le m<e.
\]
Suppose there are exactly two intervening balanced powers, carrying laws \(S,T\) distinct from both outer laws. The two intervening laws may be different. The four exponents are \(h,h+2w,h+2w+2D,h+4w+2D\). Use the comparisons up to bounded errors of [Cone](Dec30IXCone.md), including in the equalities of gap sizes. Assume \(D>0\) in this convention. Suppose both middle heights of the primitive cubic have logarithm \(w\). Let \(i,i+\omega\) and \(j,j+\omega'\) be the extreme active slopes at \(w\) on the left and right respectively, as specified below. Assume
\[
         j=0,\qquad 1\le i\le \operatorname{ord}_X\bar D_R
\]
where this last order uses the leading reduction of Switch, with infinite order allowed. Then
\[
                   \boxed{8\deg T\ \ge\ 25e+4(\omega-\omega').}       \tag{1}
\]
For instance, with \(\omega=\omega'=0\) the bound is \(25e/8\). When \(i=1\), the condition on the right denominator follows from the kink comparison in Switch.

The proof uses the rational direction at the **internal** gap to constrain the last law \(T\). One starts with a high rational multiplicity at the **last** gap. Over the reals that multiplicity bounds a segment of coefficients of a different cross. Over the \(p\)-adic field the same coefficients would need to occupy most of an interval because a polynomial in a weighted reduction has a high multiplicity at a nonzero root. The two intervals overlap too much in low degree.

## Notation and endpoint estimates

Use the notation and the ordered group of logarithms and valuations in [Block](Dec30IXBlock.md). We repeat the details needed where a single unchanged intervening law was used in that note. The middle frames are 1 and 2. The two real widths of the outer gaps, divided by two, are \(w\). The cubic estimates in Switch and (20) of Block give
\[
 2D\le w,\quad \eta=0,\quad \delta_1=D,\quad \delta_2=-D,\quad
                 y_1=t_2=0 .
\]
In fact \(\eta=0\) implies \(t_1-t_2=y_2-y_1=D\), and \(D>0\) by assumption. When \(D=0\) and the laws \(S,T\) coincide the configuration is excluded directly by Block for \(e\ge15\). When they differ, \(D>0\) follows from the gap estimate of Switch.

For \(\Phi=(Y\bar D,F)\), where \(F\) is the residual, put
\[
 \phi(u)=\nu(\Phi_P(X,p^uY)),\qquad
 \psi(u)=\nu(\Phi_R(p^uX,Y)).
\]
Both start at order zero in their respective original frames. The extreme active slopes in the statement are for these two functions. Set
\[
 c_0=\phi(w),\quad c=\phi(2w),\quad
 \bar c=\phi(2w+2D)-c,\quad d=\psi(2w).
\]
Since \(j=0\), the right content is \(d\) at every displacement at least \(w\). Its unique active index on moving strictly farther is \(X^0\). In particular the \(X\)-order of the right pair in Switch is zero. The corresponding left order is positive. Thus every critical neighbor inherits the full multiplicity \(e\) in both crosses with \(P,R\), by (4) of Switch. Here and throughout \(S,T\) differ from both outer laws.

Transport \(P,R\) to the two frames, removing the \(p\)-contents of \(\Phi\) and using hats on the resulting laws. For the local law \(L=S\) in frame 1 and \(L=T\) in frame 2 put
\[
 U_s=C(L,\widehat R)/Q_s^e,\qquad V_s=C(\widehat P,L)/Q_s^e,
 \qquad \tau_s=C(\widehat P,\widehat R)/Q_s^e,\qquad M_s=\nu(\tau_s).
\]
These are nonzero integral forms in coefficient variables, with \(\tau_s\) constant, and
\[
              U_s\widehat\Phi_P+V_s\widehat\Phi_R=\tau_s\Phi_L.       \tag{2}
\]
The same linear identity holds on rational numerators and denominators. The height bounds in Block give
\[
\begin{array}{ll}
  \log\|V_1\|<A_1=(l+1/2)w-c, &
  \log\|V_2\|<A=(l+1/2)w-c+(a+1/2)D-\bar c,\\
  \log\|U_2\|<B_2=(m+1/2)w-d,&
  \log\|U_1\|<B_1=B_2+(b-1/2)D .
\end{array}                                                         \tag{3}
\]
We have \(c\ge c_0\ge(i+\omega)w,\ d\ge\omega'w\), hence \(i+\omega\le l,\ \omega'\le m\). Also \(e\ge4\) by the kink bound in Cone.

## The price and the active slope at the internal midpoint

Move the local \(p\)-adic frame to displacement \(D\) from frame 1, so the outer displacements are both \(2w+D\). After normalization the determinant of the two outer pairs has leading reduction
\[
                    X^e Y^{e+1}(uX+u'Y)^e,\qquad uu'\ne0.
\]
It has width \(e\) in \(X\)-indices. On the left the active \(Y\)-indices are at most \(i\). On the right the only active \(X\)-index is zero, and only the residual is active there. As \(i<e\), the left denominator component is inactive as well. The product of the left residual and right first component has leading \(X\)-indices at least \(a-i+i=a\) by the assumption on the right denominator. The other product has leading indices at most \(a-1\). Thus both products occur at the same order to give the indicated determinant. To supply the term at \(X\)-index \(a\), the left residual must have \(Y\)-index \(i\) active. This gives
\[
             \phi(2w+D)=c+iD,\qquad \bar c\ge(i+J)D .               \tag{5}
\]
Indeed the slope is \(i\) throughout the interval from \(w\) to \(2w+D\). In particular \(c=c_0+iw\) gives \(2i+\omega\le l\), and the effective slopes and widths of Cone and Block coincide with \(i,j,\omega,\omega'\) used here.

Let \(E_1,E_2\) be the adapted first directions of the outer gaps in frames 1 and 2 respectively. Write \(J\) for the largest active slope of \(\phi\) at \(2w+2D\). Thus \(0\le J\le i\). The separate endpoint calculations (24)–(26) of Block, with the integer improvement for \(g=0\), apply to the respective identities (2). Specifically, let \(\alpha=\nu(U_1(E_1))\) and \(n_2\) be the multiplicity of the rational root \(E_2\) in \(U_2\). We have
\[
\begin{gathered}
               M_1<A_1+(\omega+1)w+\alpha,\qquad
               M_2\ge 2mw-d,\qquad n_2\ge b-1-J,\\
       \nu(U_2(E_2+p^w Z E'))\ \ge\ (b+m-\omega'-1-J)w .             \tag{4}
\end{gathered}
\]
Here \(E'\) completes \(E_2\) with unit \(Y\)-coordinate and bounded logarithmic height. As always the integer exponent in a substitution is taken up to bounded errors. For the last inequality use the comparison of weighted orders in Block, obtaining the lower bound \(bw+\psi(w)-d+\xi_2-c_1\) with
\(\xi_2\ge(m-\omega'-1)w\) and \(c_1\le Jw\). Only the last actual gap is used in this comparison. The term \(M_2\) is bounded below by the coefficient of the outer determinant at \(X\)-index \(2e\).

Let \(\beta\) be the unscaled price of \(P\), and \(\rho\) the price of its first shared rational value as in (13) of Cone. In the archimedean scaling of Block the outer determinant is controlled by the left denominator times the right numerator because the right price is positive on the scale of Switch. At \(E_1\) and \(E_2\) the nonzero cubic values have order \(w\), their full logarithmic height. Therefore the left denominator has zero logarithmic loss at \(E_1\) relative to its own norm, and the right numerator has zero logarithmic loss at \(E_2\). In particular \(\rho\le\beta\). At \(E_1\) the \(U_1\) cross has the gain from the denominator of \(S\) in (15) of Cone, so that \(\alpha+\rho<B_1\).

The first scalar estimate (33) of Block gives
\[
                         3\rho>(2e-5/2+3i)w-\alpha .
\]
To check its use for \(i>1\), the two products at the internal midpoint are disjoint as shown above. When returning to \(E_1\), the extra order in the right first component in (11) of Cone is at least \(i(w+D)\), offsetting the loss \(\phi(2w+D)-c_0=i(w+D)\). The left residual times the right first component therefore still lies strictly above the order of the determinant, the remaining difference being at least \(l(w+D)>0\). This gives the same denominator formula
\[
 z=M_1+c-(l+1)w\ge(l-1)w,\qquad
         \min(f,w+z)\ge(i+\omega)w
\]
using \(M_1\ge2lw-c\) and \(2i+\omega\le l\). Thus (14) of Cone and (4) give the displayed scalar inequality. Combining it with \(\alpha+\rho<B_1\) yields
\[
           \beta>(e-m/2-3/2+3i/2)w+d/2-(b-1/2)D/2 .                \tag{6}
\]

## The new comparison

Write \(\deg T=a+b+k\), with \(k\) allowed to be negative. Then \(U=U_2\) has degree \(b+k\) and \(V=V_2\) degree \(a+k\). By (4),
\[
                  0\le\deg U-n_2\le k+1+J.
\]
In frame 2 let \(E\) be the rational first vector from the internal gap. Thus \(E,E_2\) have bounded logarithmic heights and local valuations \((D,0),(0,w)\) respectively. They form a \(p\)-adic basis. Take
\[
 u_*=\nu(U(E+p^D Z E_2)),\qquad I_*=(a+i)D-\bar c+u_*.
\]
We have
\[
                 (m-\omega'-1-J-k)w\le u_*< B_2 .                  \tag{7}
\]
Indeed undoing the weight in (4) costs at most \((b+k)w\) in the coefficient valuation and the ordinary basis change is unimodular at \(p\). This gives the lower bound. The upper bound follows from any nonzero unweighted coefficient.

Write \(V(E+Z E_2)=\sum V_j Z^j\). Any nonzero coefficient at
\[
                    j> l-m+k+J
\]
satisfies
\[
                           \log|V_j|<A-\beta.                       \tag{8}
\]
For this use the rational numerator equation of (2) in the archimedean scaling at frame 2. The right numerator has full size at \(E_2\). In the coordinate \(E_2+Z E\), the contribution from \(U\) vanishes modulo \(Z^{n_2}\). The right side divided by the norm of the right numerator has logarithmic size at most \(A-\beta-\gamma_P-\gamma_T\), by (35) of Block and the two positive margins. Divide the truncated power series by the normalized right numerator. Its constant term is a unit in this archimedean comparison, so the bounds persist through degree \(n_2-1\). A finite geometric estimate suffices, as in [the coefficient check](Dec30IXWindowArc.lean). Reversing the coefficients proves (8), since \(\deg V-n_2\le l-m+k+J\).

Now use the residual equation of (2) in local \(p\)-adic coordinates at the same frame, making the substitution \(E+p^D Z E_2\). The right residual \(\widehat F_R\) is a unit at \(E\) and its leading reduction under this substitution is a nonzero constant. This follows from the unique index zero on the right. Its actual valuation at \(E\) can be bounded rather than literally zero, so all statements about bounded-degree power series inverses are up to bounded errors.

The product
\[
                   U\,\widehat F_P/\widehat F_R
\]
has order \(I_*\) under this substitution. In fact \(X\) has order \(D\) with linear leading term of nonzero constant coefficient, and \(Y\) has order zero with constant leading term. After removing \(p^{aD}\) the forward displacement on the left is \(2w+D\), so (5) gives its residual order \(aD+iD-\bar c\). Its leading polynomial has a nonzero root of multiplicity at least \(a-i\) and degree at most \(a\). Since the rational factor of \(U\) at \(E_2\) is constant on the chosen affine chart, the leading polynomial of the product has degree \(N\) satisfying
\[
              N=a-i+r,\qquad 0\le r\le i+k+1+J ,
\]
and has that same root with multiplicity at least \(a-i\).

If \(j\) is an active index of this polynomial, it cannot satisfy all three conditions
\[
    j>l-m+k+J,\qquad I_*-M_2<jD,\qquad jD\le I_*-A+\beta .           \tag{9}
\]
Indeed in the residual equation divided by \(\widehat F_R\), the coefficient from \(\tau_2 F_T/\widehat F_R\) has order at least \(M_2+jD\). This follows by first dividing in the unweighted chart \(E+Z E_2\), then inserting the weight. Thus the middle condition in (9) would require \(V_j\ne0\) with \(\nu(V_j)=I_*-jD\), contradicting (8) and the last condition.

## The degree comparison

For clarity, the obstruction (9) does not require the equalities on degrees used to obtain (1) beyond the definitions of the indices. A sufficient condition for a contradiction from (9) is
\[
\begin{gathered}
 I_*-M_2< ND,\qquad l-m+k+J<N,\\
 rD\le I_*-A+\beta,\qquad
         (r+1+l-m+k+J)D\le I_*-A+\beta,\qquad
                 (r+1)D\le M_2-A+\beta .
\end{gathered}                                                      \tag{10}
\]
Take the left endpoint to be the larger of \(I_*-M_2\) and \((l-m+k+J)D\). The forbidden interval then includes the top coefficient or contains at least \(r+1\) indices in the degree interval. Either is impossible by the [sparse polynomial lemma](Dec30IXConeSparse.lean).

Suppose \(8(a+b+k)<25e+4(\omega-\omega')\). Under this assumption (3)–(7) give
\[
\begin{aligned}
 I_*-M_2 &< (a-2m+1)D,\\
 I_*-A+\beta &>
 (2m-l/2-27/4+8i+2\omega-\omega'-2J-2k)D,\\
 M_2-A+\beta &>
 (3m-5l/2-25/4+8i+2\omega-\omega'-k)D.
\end{aligned}
\]
For the second inequality use \(d\ge\omega'w\). For the third use \(d<(3/2+J+\omega'+k)w\) from (7). In each case collect the terms in \(w\), check their coefficient is nonnegative by the degree assumption, and use \(w\ge2D\). The [real inequalities](Dec30IXWindowScale.lean) and [integer budget](Dec30IXWindowCost.lean) check these comparisons and their sufficiency for (10). Thus (9) contradicts the root multiplicity, proving (1).

## Verification scope

The [combined degree test](Dec30IXWindowMain.lean) uses the finite inequalities and coefficient obstruction, and includes the characteristic-zero sparse polynomial comparison. The limiting setup, changes of frame, derivation of the height, valuation and scalar inputs, and passage to leading reductions are paper arguments. The proof assumes a positive internal gap \(D\) in the ordered group, the displayed equalities for the heights and widths and the indicated order and degree conditions. It gives a lower bound on the intervening degree, leaving the general cubic changes and the centered-row problem open.
