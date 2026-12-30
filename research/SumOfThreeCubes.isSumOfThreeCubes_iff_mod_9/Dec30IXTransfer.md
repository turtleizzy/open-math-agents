# Reaching the threshold for degree three by comparing successive changes of law

**Paper theorem.** In the [one-prime setting](Dec30IXJetGap.md) with noncube level, the denominator prime is impossible whenever
\[
                   \eta_0<\eta_*=\frac{\sqrt {46}}{2}-3
                     =0.39116499156\ldots .
\]
The growth of the centered row is \(O(q^{1+\eta_0})\). The exceptional modulus \(E\) is assumed to be a power of the denominator prime. This proof does not handle \(7/5\) and does not construct a row.

The argument allows isolated changes between quadratic graphs. We show that an infinite succession of changes would exhaust a nonnegative quantity. The Lean files linked below check the indicated algebra and inequalities. The full argument is on paper.

## Preparation

Use the notation and preliminary lemmas of [the quadratic argument](Dec30IXJetGap.md) with \(\max(\eta_0,0.391)<\eta<\eta_*\) and \(a=1-\eta\). The relevant constants are
\[
 \begin{aligned}
 L&=1/(2\eta)-1,& \sigma&=1/2-L,& \tau&=1-L,& c&=\eta/a,\\
 U&=(\eta-L)/a,& W&=(\eta-L)/(a/\eta-\eta),&
 \kappa&=(a/\eta-\eta)/a,&\Delta&=L-U,\qquad \rho_*=2U-L .
 \end{aligned}
\]
Here \(3U<2L\) by \(2\eta^2+12\eta<5\). We shall use
\[
 \begin{gathered}
   L>.278,\quad \sigma<.222,\quad \tau<.722,\quad U<.186,\quad
   .64<c<.65,\quad W<.097,\quad \kappa>1.91,\\
   \Delta>.092,\qquad
   \rho_*<.093,\qquad (1+2W)\rho_* /(2c)<.088 .
 \end{gathered}                                                      \tag{1}
\]
[Lean checks these bounds](Dec30IXTransferScale.lean). As in the [midpoint proof](Dec30IXApex.md), use the nine columns with degrees up to four and three. Indeed \(5\sigma+4\tau<4\), \(1/2+L+2L/4<1\) and \(\sigma+\tau<1\). The same coefficient and resultant bounds imply that the primitive homogeneous graph at each sufficiently large balanced level has degree \(d=1\) or \(2\).

For clarity we recall the data needed at consecutive balanced levels \(B=p^h,\ B'=BPQ\). The adapted bases are \((u,v)\) and \((Pu,l u+Qv)\), with \(P,Q\) powers of \(p\), \(P\asymp Q,\ |l|\ll Q\). The marks in these bases are \((S,T)\) and \((PS,lS+QT)\). The graphs \(A/D,A'/D'\) are primitive pairs of coprime homogeneous forms of degrees \((d,d-1),(d',d'-1)\) expressed in these bases. They are chosen once per balanced level and then transformed to the desired short basis. We allow **both** degrees on the right.

As in the earlier proofs, take limits on a subsequence of edges and use the left scale at both ends. We write \(\nu=v_p/h\), \(w=\log_B Q\) in the limit, so \(0\le w\le W\), \(\log_B P=w+o(1)\). With \(z=z_0/h,\ z'=z'_0/h\) for the minimal losses of precision from the two primitive pairs we have
\[
 \begin{aligned}
 F&=A-(SX+TY)D\equiv0\bmod p^{h-z_0},\\
 \|A\|&\le B^{\tau-z+o(1)},\qquad
 \|D\|\le B^{\min(\sigma-z,U-cz)+o(1)}.
 \end{aligned}                                                      \tag{2}
\]
The right analog uses \(h'=\log_p B'\), marks \(PS,lS+QT\) and height exponents \(\tau(1+2w)-z'\), \(\min(\sigma(1+2w)-z',U(1+2w)-cz')\). For a quadratic graph the resultant \(R=A_0D_1^2-A_1D_0D_1+A_2D_0^2\) satisfies
\[
                  0\le\rho=\nu(R)-1+z\le\rho_*-2cz .
\]
On the right \(0\le\rho'=\nu(R')-1-2w+z'\le(1+2w)\rho_*-2cz'\). In particular \(z,z'\le.088\) when both graphs are quadratic.

## Shared value and first derivative

The midpoint construction gives \(M=A_0/D_0=K/G=A'_0/(P D'_0)\), \(K\equiv GS\bmod BQ\). Write this rational number as \(k_0/g_0\) in lowest terms, \(g_0>0\). Then \(p\nmid g_0\). As in the midpoint proof, for \(\gamma=\nu(G)\), \(m=\nu(M-S)-1\) we have
\[
 g=\log_B g_0\le U-\kappa w-c\gamma,\qquad
 |k_0|\le B^{\tau-2Lw-\gamma+o(1)},\qquad
 m\ge w-\gamma.                                                     \tag{3}
\]
The numerator estimate uses \(p^{v_p(G)}\mid K\). We use the same limiting convention as there, including for infinite error orders.

Let \(\mathcal E=A(PX+lY,QY)D'-D(PX+lY,QY)A'\). At most the following exponent is available to any nonzero coefficient
\[
           1-(L-\sigma)+(d+2\sigma)w-z-z' .
\]
This follows from the \(\sigma\) bounds alone, since \(2\tau=1+2\sigma\). Hence the valuation of such a coefficient must be **strictly below**
\[
                       1+d w-\max(z,z')                            \tag{4}
\]
by \(2\sigma W<L-\sigma\). The shared value makes the constant coefficient zero. The residual calculation in (13) and (14) of the quadratic argument gives at least (4) for the first coefficient, for either degree on either side. Thus it is also zero. If \(w=0\), the same bound already follows for every coefficient from (2) by using \(F,F'\) in place of \(A,A'\), so assume \(w>0\).

Write \(N,N'\) for the derivatives at \(X=1,Y=0\), with \(N=(A_1-MD_1)/D_0\) and \(D_1=0\) for a linear graph. We have \(N'=lM+QN\). Put \(s=\nu(D_0),\ s'=\nu(D'_0)\), \(n_1=\nu(N-T)-1,\ n'_1=\nu(N'-lS-QT)-1\). For a quadratic graph use the curvature \(C=R/D_0^3\), \(v_2=\nu(C)-1=-z+\rho-3s\) and right analog \(C',v'_2\). We shall use the [residual inequalities](Dec30IXApex.md)
\[
 \begin{aligned}
  &m+s\ge-z,\quad n_1+s\ge\min(-z,m),\quad
            v_2+s\ge\min(-z,n_1),\\
  &v_2+2s\ge\min(-z,m),\\
  &m<-z\quad\Longrightarrow\quad n_1+s=v_2+2s=m .
 \end{aligned}                                                      \tag{5}
\]
On the right replace \((-z,m,n_1,v_2,s)\) by \((2w-z',m+w,n'_1,v'_2,s')\). For a linear right graph, \(s'=0\) and \(m+w,n'_1\ge2w-z'\). In all cases \(n'_1\ge\min(m,w+n_1)\), with equality for distinct orders, since \(l\) is a unit at \(p\).

## No change into a linear graph or a quadratic graph with unit denominator

Suppose \(d=2,\ s'=0\). Then \(m\ge w-z'\) and \(n'_1\ge2w-z'\) by (5) or linearity. Thus \(n_1\ge-z'\), as otherwise \(w+n_1<m\) and \(n'_1=w+n_1<2w-z'\). Hence \(v_2+s\ge-\max(z,z')\). For \(d'=2\) we also have \(v'_2\ge 2w-z'\).

After the first two coefficients vanish, the second-order coefficient is
\[
        Q^2 (R/D_0^2) D'_0-P D_0(R'/(D'_0)^2),                    \tag{6}
\]
with the last term absent for \(d'=1\). Each term has valuation at least (4), so the coefficient vanishes. When \(d'=1\) this contradicts \(R\ne0\). When \(d'=2\) the curvature equality gives \(v'_2=w+v_2\). The last coefficient, by the [exact determinant identity](Dec30IXJetIdentity.lean), has valuation at least
\[
             1+w+v_2+\min(w+s,s+s',w+s').                          \tag{7}
\]
Since \(w+v_2=v'_2\ge2w-z'\), this also reaches (4), so \(\mathcal E=0\).

Consequently the degrees eventually do not change. Indeed there is eventually no transition from two to one. If the eventual degree is one, use the linear bridge. Suppose therefore that the eventual degree is two. At each sufficiently large edge on which the rational function changes in the original coordinates, \(p\mid D'_0\). Otherwise there would be an infinite subsequence as just excluded. If there are only finitely many changes the fixed graph contradicts the [height argument](Dec30IXJetGap.md).

## An unchanged interval between two changes

Consider two successive changes sufficiently far out. Both are long gaps, since any bounded gap has \(w=0\) along a subsequence. Call the modulus just after the first change \(B_a=p^{h_a}\), and the modulus just before the second \(B_b=p^{h_b}\), allowing equality. At \(B_a\) use the incoming adapted basis. Its first vector \(Pu\) is zero modulo \(p\) and the denominator polynomial has \(p\mid D_{a,0}\), so \(p\nmid D_{a,1}\). At \(B_b\) use the outgoing adapted basis. Its first vector is primitive over \(\mathbb Z\) by [the long-gap construction](Dec30IXBridge.md), with a unit first coordinate by the lattice congruence.

The later basis is obtained from the earlier by an integer change matrix \(M_b\) of determinant \(p^{h_b-h_a}\). Its lower left entry is a unit at \(p\), by the observation on first coordinates. Thus \(D_a(M_b(1,0))\) is a unit at \(p\). The composed graph pair is still primitive, since away from \(p\) the change is invertible. By constancy of the rational function on the interval, the composed pair equals the pair at \(B_b\) up to a common sign. In particular
\[
          p\nmid D_{b,0},\qquad
          |R_b|=p^{2(h_b-h_a)}|R_a| .                               \tag{8}
\]
[Lean verifies the unit implication and resultant transformation](Dec30IXTransferIdentity.lean). At any quadratic level \(B_i\) let
\[
          \mathcal T_i=h_i-v_p(R_i) .
\]
The resultant is independent up to sign of the chosen short basis at that level. Equation (8) says \(\mathcal T_b=\mathcal T_a-(h_b-h_a)\). Thus \(\mathcal T\) cannot increase on these intervals, and the **left** denominator valuation at each change after the first is zero.

## A second integer from the tangent

Take a sequence of changes with \(s=0\). Put
\[
 H_0=\max(1.444w-z-.64z'-.092,\ 1.444w-.64z-z'-.092).
\]
Using the two \(U\) bounds in (2), each coefficient has height exponent at most \(1+w+H_0\). From (1) one obtains
\[
 H_0<\min(w-z,\ w-z',\ (w-z-z')/2),\qquad
 w\le.03\ \Longrightarrow\ H_0<-\max(z,z') .                         \tag{9}
\]
By the residual expansion the second coefficient always has valuation at least \(1+w-\max(z,z')\), as only \(l^2 F_0 D'_0\) requires the substitution \(P F_0D'_0=D_0F'_0\). This handles \(w\le.03\).

For \(w\ge.03\) we use a separate nonzero integer. By the [bracket identity](Dec30IXTransferIdentity.lean),
\[
 \begin{aligned}
 J&=Q g_0 D'_0 A_2-g_0D_1A'_1+P k_0 D_1D'_1+l k_0 D_1 D'_0\\
  &= Q g_0 D'_0 R/D_0^2 .
 \end{aligned}                                                      \tag{10}
\]
Indeed \(A'_1=P M D'_1+(lM+QN)D'_0\) and \(R/D_0^2=A_2-N D_1\). Its valuation \(1+w-z+\rho+s'\) is at most its height exponent. Applying (2), (3) to the four terms and discarding \(\rho\ge0\) gives
\[
  s'\le\max\left\{
     \begin{array}{l}
       -\Delta+2Uw+g-cz',\\
       -\Delta+(2\tau-1)w+g+(1-c)z-z',\\
       \rho_*-2\Delta w-\gamma+(1-c)z-cz'
     \end{array}\right. .
\]
Substitute \(g\le U-\kappa w-c\gamma\) to get
\[
 s'\le .093+.36z-.64z'
             -\min(1.46w+.64\gamma,\ .184w+\gamma).                 \tag{11}
\]
As \(m\ge\max(-z,w-\gamma)\), for \(w\ge.03\) this implies
\[
                      H_0+s'<\min(2w-z',m+w).
\]
For example \(H_0+s'\le1.444w-.28z-1.28z'+.001-\min(1.46w+.64\gamma,.184w+\gamma)\). For the comparison with \(m+w\) use \(m\ge .64(w-\gamma)-.36z\) in the first branch and \(m\ge w-\gamma\) in the second. The bounds \(z,z'\le.088\) suffice.

The first term in (6) has valuation at least \(1+2w-z\), by \(s=0\). The second has valuation \(1+w+v'_2+s'\), also above \(1+w+H_0\) by (5) on the right and the last display. Thus the second coefficient vanishes at all sufficiently large changes.

## The last coefficient forces a decrease

Now \(v'_2=w+v_2\) and \(v_2=-z+\rho\). If the graph changes, (7) implies
\[
                  v_2+\min(w,s')\le H_0 .                            \tag{12}
\]
By (9) this forces \(s'<w\). If \(m\ge w-z'\), (5) would give \(v_2+2s'\ge w-z'\), implying \(v_2+s'\ge(w-z-z')/2\), again impossible. So \(m<w-z'\). The strict cases of (5) on the right give
\[
                v_2+2s'=m,\qquad n'_1=m+w-s'>m .
\]
The derivative relation therefore forces \(m=w+n_1\ge w-z\) since \(s=0\). Hence (12) implies
\[
                   (w-2z+\rho)/2\le H_0 .
\]
The first entry in \(H_0\) is too small, since \(.944w\le .944\cdot.097<.092\). The second entry gives
\[
           z'+.0004<(z-\rho)/2 .                                   \tag{13}
\]
Indeed \(.092-.944\cdot.097>.0004\) and \(.36z\le z/2\). [Lean checks the comparisons](Dec30IXTransferMargin.lean), [the order implications](Dec30IXTransferOrder.lean), and [the bounds (11) and the descent below](Dec30IXTransferDecay.lean).

At a changing edge let \(a_i=\mathcal T_{\rm left}/h\) and \(b_i=z'_{0}/h\), using the actual losses of precision and left exponent \(h\). Their limits along any convergent subsequence are \(z-\rho,z'\). By (13), eventually \(b_i+1/5000\le a_i/2\). Between consecutive changes, (8) and \(\mathcal T_{\rm right}\le z'_0\) give \(a_{i+1}\le b_i\), since the next left exponent is no smaller and \(b_i\ge0\). Such a sequence cannot continue indefinitely. This excludes infinitely many changes and proves the theorem.
