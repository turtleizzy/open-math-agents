# Two resultants at the preceding change

**Paper theorem.** Work in the limiting setup of [Switch](Dec30IXSwitch.md) and take four successive runs of laws
\[
                              Z,\quad A,\quad P,\quad R
\]
away from the ends of the string, so that the three changes have the common axial factors and order bounds of Switch. Suppose the change \(P\to R\) satisfies the hypotheses of [Window](Dec30IXWindow.md). Write its degrees and multiplicity as there, with \(a=e+l,\ b=e+m+1,\ 1\le l\le m,\ l+m=e\). Then this configuration is impossible if
\[
               e\ge1000,\qquad 100\big(9i+2(m-l)\big)\le39e.     \tag{1}
\]

**Consequence for the variable-width case.** With these two preceding runs, the hypotheses of [WideZero](Dec30IXWideZero.md) are impossible for all sufficiently large \(e\). Indeed a sequence with \(e\) unbounded must satisfy the bounds in [Upper](Dec30IXUpper.md). With \(i\) divided by \(e\) and \(x=(m-l)/e\), those bounds imply
\[
           9i+2x\le2z\le38/100
\]
in the limit. Use \(c\ge 2iW,\ y\ge c+xW/2\) in the penultimate bound of (1) there, with \(W\ge2\). This gives (1) here eventually. This consequence uses the same scale choice and remaining hypotheses as those notes. In particular the two middle laws are distinct and different from both outer laws. The statement concerns one type of cubic change. It leaves open more general changes, and does not settle the centered-row or three-cube question.

The proof uses the projected degree bound from the preceding change. At that change a single cubic has a root close to each axis. We use the same two roots to test **two different crosses**. One test forces the previous run to be short compared with the current one. The other prevents it from being this short.

## Input from the preceding run

Use the names of [Relay](Dec30IXRelay.md), including \(D=\bar D\) for the denominator, \(\Phi=(Y D,F)\) for a pair and
\(C(U,V)=F_U D_V-D_U F_V\) for the cross. We work throughout with logarithms, valuations and run lengths on the limiting scale of Switch. Degrees are ordinary integers, and we have not divided them by \(e\).

Write \(g,d,a,b\) for the degrees of \(Z,A,P,R\) respectively and \(E_A,E\) for the positive lengths of \(A,P\). Put
\[
                 L_A=d/2-1/4,\quad L_R=b/2-1/4,\qquad
                 \lambda=a/2-3/4.
\]
By (1) we have \(4l>b,\ 6i\le e,\ l\ge2\), so Relay applies. The change \(A\to P\) has a cubic axial factor \(Q\). Write \(p_0\) for its multiplicity and \(h\) for the greatest active \(Y\)-index of \(\Phi_A\) after projection through the run \(P\). The following bounds will be used.
\[
 \begin{gathered}
       0<p_0\le a-1,\qquad p_0\ge\lambda+h,\qquad
       p_0+2h\le d\le2p_0,\qquad g\le2d,\\
                        2h+3i\ge a+1.                           \tag{2}
 \end{gathered}
\]
Indeed the first two are from Relay, and the lower bound on \(d\) uses full inheritance there and the first actual-gap estimate in Switch, since the initial \(Y\)-order of the projected pair before transport is at least \(h\). The upper bounds on degrees use the \(X\)-orders and (5) of Switch at the two preceding changes. For the last inequality use (1) of [RelayCarry](Dec30IXRelayCarry.md) and \(2u+1\le a+i\) there.

Use the balanced frame of the change \(A\to P\). Write \(x\) for the forward coverage of \(Q\) in \(P\), and \(y\) for its backward coverage in \(A\), as in (6) of Switch. Thus \(0<x\le E,\ 0<y\le E_A\), and
\[
                   p_0 x\ge(\lambda+h)E,\qquad
                   p_0 y\ge L_A E_A .                            \tag{3}
\]
These are (4) of Relay and (7) of Switch. The small primitive \(Q\) has simple leading zeros at the two axes. Hence it has a root represented by a pair of nonnegative orders with \(X\) a unit and \(Y\) of order at least \(x\), and another with \(Y\) a unit and \(X\) of order at least \(y\). This follows, for example, by Hensel lifting the two pure coefficients separately before taking limits. Each derivative has order zero on the limiting scale, while the corresponding constant coefficient has strictly positive order. A unit here can be taken literally in the two charts by setting the corresponding coordinate to one.

For any integral homogeneous cross of logarithmic height \(H\) in this frame, coprime to \(Q\) over the rationals, its resultant with \(Q\) has order at most \(3H\). Indeed the resultant is a nonzero integer and the logarithmic height of \(Q\) is zero. Conversely the two evaluations at the indicated roots give a lower bound on this order by **adding** their orders. The local change of variables is unimodular at the prime, and one may choose an integral affine chart over the local valuation ring where both roots have unit denominator. For example one can use \(X+cY\) as denominator for a local unit \(c\) chosen to avoid any root at infinity for \(Q\). Removing the two monic factors there preserves integrality. The [resultant and transfer identities](Dec30IXChainRoots.lean) include the product of the two divisors.

## A short preceding run

Transport \(R\) back through \(P\) to the common frame of \(A,P\), calling the result \(\widehat R\). The residual has a term of \(X\)-index zero in the original scaled reduction of \(R\) by Window. Thus the reverse transport removes no content on this scale. The integral cross \(C(A,\widehat R)\) has logarithmic height at most \(L_R E\), by the last-gap height calculation of Switch. The same calculation works through a whole run. The scaled real transition and its inverse have bounded logarithmic norm after the determinant normalization, and the local variables use the reverse substitution \(X\mapsto p^E X\).

This cross is nonzero and coprime to \(Q\). Indeed if divisible by \(Q\), then so is \(C(P,R)\) in physical variables by the determinant identity and coprimality of the rational numerator and denominator of \(A\). But \(Q\) transported through \(P\) has logarithmic height at least \(E/2\), on removing the content. Its original height is zero, the real height increase is \(3E/2\) and the removed content is \(x\le E\) by the simple axial zero. Only powers of the prime are removed, by the primitive basis changes of Switch. Such a factor cannot divide the nonzero small cross \(C(P,R)\) at the end of \(P\).

At the forward root of \(Q\), the two entries of \(\Phi_A\) have order at least \(h x\). Indeed their minimum order as a function of the forward displacement starts at zero, is concave and is at least \(h E\) at the end, by the projected term defining \(h\). The residual and denominator of \(\widehat R\) have orders at least \(b x\) and \((b-1)x\) respectively, by homogeneity and \(x\le E\). Thus the order of the cross is at least \((b+h-1)x\), using order at least \((h-1)x\) for \(D_A\). Equivalently these bounds follow by the indicated substitutions on coefficients before evaluation and are valid even for a root at distance strictly greater than the cap.

At the backward root the two entries of \(A\) have order at least \(L_A y\). Indeed the reverse content of the pair through distance \(y\le E_A\) in its own run is \(L_A y+\gamma_A(E_A-y)\) with nonnegative margin, by Switch. The factor \(Y\) is a unit here. Consequently
\[
                      L_A y+(b+h-1)x\le3L_R E .                  \tag{4}
\]

## A lower bound on the same length

Transport \(Z\) forward through \(A\) to the same frame and write \(\phi\ge0\) for the removed content of the pair \(\Phi_Z\). The logarithmic height of \(C(\widehat Z,P)\) is at most
\[
                          (g/2+1/4)E_A-\phi .
\]
This is the first-gap calculation in Switch. The cross is again nonzero and coprime to \(Q\), since divisibility would force \(Q\) into the small cross \(C(Z,A)\) before \(A\), by coprimality of the rational pair of \(P\). Reverse transport of the cubic through \(A\) costs at least \(E_A/2\) in height.

At the forward root of \(Q\), the denominator and residual of \(P\) have orders at least \(\lambda x\) and \((\lambda+1)x\) respectively. This uses its own run as in (4), now in the forward direction with the \(Y\)-factor removed from the first component. Hence the order of the cross is at least \(\lambda x\).

At the backward root, use **both** the order \(y\) in the \(X\)-coordinate and the displacement \(E_A\) already applied to the \(Y\)-coordinate in the transport of \(Z\). Before removing content the two components of \(\Phi_Z\) each have order at least \(g y\) by homogeneity, since \(y\le E_A\). The factor \(Y\) at the root in the current frame is a unit. Thus the order of the cross is at least \(g y-\phi\). We get
\[
           \lambda x+g y\le 3(g/2+1/4)E_A-2\phi
                            \le3(g/2+1/4)E_A .                  \tag{5}
\]

## The incompatible lengths

By (1)–(3), the following [bounds](Dec30IXChainBounds.lean) hold.
\[
   x\ge0.95E,\quad y\ge0.95E_A,\quad h-1\ge0.68e,\quad
   L_A\ge1.36e,\quad \lambda\ge0.7e,\quad b\le1.6e,\quad g\le6e.
\]
For instance \(a\ge1.4025e\), and \(2h\ge a+1-3i\) gives \(h\ge0.685e\) using \(9i+2(m-l)\le0.39e\). Apply these and \(p_0<a\) to \(p_0\ge\lambda+h\) and (3), keeping \(a+1-3i\) in the forward comparison. The lower bound on \(L_A\) also uses \(d\ge p_0+2h\).

Set \(r=E_A/E\). Equation (4) implies
\[
       1.36\cdot 0.95 e r\le 0.55 b-0.95\cdot0.68 e\le0.234 e,
\]
so \(r<0.19\). But (5) implies
\[
      0.7\cdot0.95 e\le(0.55g+3/4)r\le(3.3e+3/4)r,
\]
a [contradiction](Dec30IXChainLength.lean). This proves the theorem.

## Verification scope

[ChainMain](Dec30IXChainMain.lean) combines the finite degree bounds, (3), (4) and (5) into a contradiction over the naturals and reals. The last four numerical inequalities of the theorem in that file are precisely these coverage and resultant inputs after normalizing the current length to one and multiplying by four. It also imports the separate polynomial checks. The transport, axial-factor and root arguments that produce the inputs, references to earlier paper results, and passage to limiting comparisons are on paper.
