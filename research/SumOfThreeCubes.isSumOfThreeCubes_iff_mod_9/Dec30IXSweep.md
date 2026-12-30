# The tangent and two projections of the same denominator

**Paper theorem.** Under the [one-exceptional-prime hypotheses](Dec30IXJetGap.md) a denominator prime is impossible for
\[
                         \eta_0<\frac{1969}{5000}=.3938 .
\]
The row growth bound is \(O(q^{1+\eta_0})\). This falls short of the general threshold \(7/5\). Constructing the rows also remains open.

The proof compares the size of a rational value shared across a long gap with the coefficient heights on the next interval where the graph is unchanged. We use the rational tangent to control the directions on which the denominator is small.

## Estimates on the shifted bases

Set
\[
 \eta=1969/5000,\quad a=1-\eta,\quad L=1/(2\eta)-1,\quad
 \sigma=1/2-L,\quad \tau=1-L,\quad U=(\eta-L)/a,\quad c=\eta/a,
\]
\[
 \kappa=(a/\eta-\eta)/a,\quad W=U/\kappa,\quad \Delta=L-U,\quad
 \rho_*=2U-L,\quad \xi=.0189,\quad E_*=(1-2L)\xi,\quad
 \beta(w)=2\sigma w-(L-\sigma).
\]
All decimals are exact rationals. At every sufficiently large balanced \(B=p^h\) the [two-direction degree bound](Dec30IXPolar.md) gives a graph \(A/D\) of degree at most two. Use the same shifted argument now at \(\eta=.3938\) with \(8192\) in place of \(4096\), up to exponent \(.01965\) in the up frame and \(\xi\) in the down frame. The two choices of graph at \(B\) agree by the cross difference of their numerator and denominator forms at the same mark. The strict margins make this difference zero even with the different exponent bounds.

At consecutive balanced powers \(B,B'=BPQ\) take the adapted bases \((u_0,v_0),(P u_0,l u_0+Qv_0)\) of the [linear bridge](Dec30IXBridge.md). All orders and logarithms are normalized with the left scale, and all comparisons of exponents on infinite sequences are in the limit after subsequence extraction. In particular \(\nu=v_p/h,\ w=\log_B Q=\log_B P\) in the limit. The estimates at the gap in the one-prime proof give \(0\le w\le W\).

A **change** means different rational functions in physical coordinates. On a sequence of changes,
\[
                  w\ge \xi(1+2w).
\]
Otherwise the shifted families from both ends reach the same modulus \(BQ=B'/P\), because \(\xi/(1-2\xi)<.01965\). At that modulus use a common basis for comparing the functions. To justify this even for unbalanced lattices, the first of the two bases has width \(O(\sqrt B Q)\), the other \(O(\sqrt {B'})\), but the transition need not be bounded. In a long gap the common vector \(u_0\) provides a direct choice. In the up frames use \((u_0,S v_0)\), and in the down frames use \((P u_0/S,l u_0+Qv_0)\). At the meeting the second vectors differ by \(l u_0\), with \(|l|\ll Q\). In the up frames we can instead take \((u_0,S v_0+l_S u_0)\), choosing \(l_S\) by rounding \(l S/Q\) with \(l_Q=l\). Then \(l_{pS}-p l_S\) is bounded, the widths are unchanged in order, and the two meeting bases agree. In the case \(w=0\) the original cross difference already rules out a change by the strict height margin. On long gaps \(l\) is a unit at \(p\).

We will use
\[
             2\sigma W<\Delta,\qquad
             \beta(w)<\min(w,\xi,E_*(1+2w)).
                                                               \tag{1}
\]
[Lean checks the parameters and margins](Dec30IXSweepScale.lean).

Write \(H=1+2w\), the normalized logarithm of \(B'\), and let \(z,t\) be the losses of precision of the primitive pairs on the left and right. Let \(e,e'\) be their extra savings as in the two-direction proof. Denote the actual logarithmic heights of the denominator forms by \(u,u'\) and put
\[
 V=\sigma-z-e,\qquad V'=\max(u',\log_B\|A'\|-H/2).
\]
Thus \(\log_B\|A\|\le1/2+V\) and
\[
 u\le\min(V,U-cz-e/a),\quad
 u'\le\min(\sigma H-t-e', UH-ct-e'/a),\qquad
 V'\le \sigma H-t-e'.
                                                               \tag{2}
\]
At each side the denominator has a unit coefficient at \(p\). Write \(\mathcal L=SX+TY\) for the left mark and \(\mathcal L'=PSX+(lS+QT)Y\) for the right mark. The primitive pairs have residuals
\[
       F=A-\mathcal L D,\qquad F'=A'-\mathcal L'D',
       \qquad \nu(F)\ge1-z,\quad \nu(F')\ge H-t.
\]
Here the residuals have **not** been divided by the precision powers. We use \(A_j,D_j,F_j\) for coefficients of \(Y^j\) in the adapted bases, and similarly on the right.

By the [midpoint construction](Dec30IXWide.md) the rational value
\[
 M=A_0/D_0=A'_0/(P D'_0)=k_0/g_0,\qquad p\nmid g_0,\qquad (k_0,g_0)=1,\quad g_0>0
\]
is common to both laws. Put
\[
   m=\nu(M-S)-1,\quad y=\max(0,w-m),\quad g=\log_B g_0,\quad
   \lambda=\log_B\max(1,|M|/\sqrt B).
\]
The price estimates from that construction read
\[
 \lambda\ge a-1/2+aw-\eta g-ay,\quad
 g+\kappa w+cy\le U,\qquad g+y+\lambda+2Lw\le\sigma.              \tag{3}
\]
In particular \(\beta(w)\ge0\) implies \(\lambda>.117\) and \(y<w\).

## A quadratic cannot change into a linear graph

Suppose the left graph is quadratic and the right linear. Let \(G=D'_0\), made positive by a sign change. In left coordinates the right numerator is \(k_1 X+k_2Y\), with
\[
                 k_1=A'_0/P=GM,\qquad k_2=(A'_1-l k_1)/Q.
\]
These are integers by the right congruence. Indeed \(k_1-GS\) has valuation at least \(1+w-t\) and \(A'_1-G(lS+QT)\) has valuation at least \(1+2w-t\). Hence \(k_2-GT\) has valuation at least \(1-t\), and \(y\le t\). Let \(h_1=\log_B G\). Then
\[
 \begin{aligned}
 g\le h_1,\qquad h_1+\lambda&\le\sigma H-t,\\
 \log_B\max(|k_1|,|k_2|)&\le1/2+\sigma H-t,\qquad
 \log_B |D_0|\le\sigma-z-\lambda .
 \end{aligned}
\]
Form the nonzero polynomial
\[
 (k_1X+k_2Y)D-GA=Y(J_1X+J_2Y).
\]
The two integer coefficients after removal of \(Y\) are divisible by the power \(b_*\) of \(p\) with normalized exponent \(1-\max(z,t)\). They are of exponent at most \(1+\beta-z-t\). Thus \(\beta\ge0\) and \(\lambda>.117\).

In \(J_1=D_1 k_1+D_0 k_2-G A_1\) only the first term can reach the exponent of \(b_*\), since the other two have the additional saving \(\lambda\). Similarly in \(J_2=D_1 k_2-G A_2\) only the first term can. If \(J_1=0\), use \(J_2\ne0\) to get \(\log_B|D_1|\ge\sigma-\beta-z\). The equation \(D_1 k_1=G A_1-D_0 k_2\) gives either \(\lambda\le\beta\) or \(2\lambda+h_1+t\le\sigma H+\beta\), both excluded by (1), (3), \(y\le t,\ g\le h_1\).

Thus \(J_1\ne0\), giving \(h_1+\lambda+t\ge L\). Use the nonzero integral vector of coefficients \((-J_2,J_1)/b_*\) in the left basis. The physical vector has exponent at most \(1/2+\beta\), so has nonzero first coordinate. Use multiplier \(G\), which is a unit at \(p\), and lift
\[
        \frac{-k_1J_2+k_2J_1}{b_*}
        =\frac{G(k_1 A_2-k_2 A_1)+k_2^2 D_0}{b_*}
\]
at the modulus of exponent \(1-t\). Both the lift and the product of \(G\) with the width are of exponent at most
\[
       \tau+2\sigma w+\beta-\lambda-t
                < a(1-t+h_1)
\]
by \(h_1+\lambda+t\ge L,\ h_1+\lambda+t\le\sigma H\), (1) and (3). The horizontal cost also has a fixed power saving against \(1-t\). This contradicts the scalar test. [Lean checks the factorization, cancellation and the price inequalities](Dec30IXSweepLinear.lean).

Consequently the degree is eventually constant. Degree one is impossible by the linear bridge. If quadratic laws eventually agree in physical coordinates, the fixed-law contradiction of the one-prime argument applies. We now suppose there are infinitely many quadratic changes.

## The common tangent

At a quadratic change write
\[
 s=\nu(D_0),\quad s'=\nu(D'_0),\quad
 R=A_0D_1^2-A_1D_0D_1+A_2D_0^2,\qquad
 r=\nu(R)-1+z,\qquad r'=\nu(R')-H+t.
\]
In this section \(r\) denotes the extra resultant order, independently of the fixed lattice slope. All four orders \(s,s',r,r'\) are nonnegative. The [shifted estimates](Dec30IXPolar.md) give
\[
 \begin{split}
      m+s+z&\ge \xi-e,\\
      m+s'-w+t&\ge E_* H-e',\qquad
           s'+t\ge E_* H-e',\\
      r&\ge\min(s,\xi-e),\qquad
      r'\ge\min(s',E_*H-e').
 \end{split}                                                       \tag{4}
\]
Indeed the first direction lies in the up sublattice on the left, and the corresponding first direction on the right lies in the down sublattice before division by the scale, since \(w\ge\xi H\). Use \(F_0=(M-S)D_0\) and \(F'_0=P(M-S)D'_0\). The last two bounds follow by substituting the residual in the quadratic resultant.

Set
\[
 C=\tfrac12-\max(V+u',u+V'),\qquad Z=z+e .
\]
Thus
\[
       C\ge Z+t+e'-\beta,\qquad C\ge\Delta-2\sigma w>0.            \tag{5}
\]
For the cross polynomial
\[
  \mathcal E=A(PX+lY,QY)D'-D(PX+lY,QY)A'
\]
any nonzero coefficient has valuation at most \(1+2w-C\). Its constant coefficient vanishes by the shared value. After removing a factor \(P\) and a sign, the first coefficient is
\[
 D_0 F'_1-P F_0D'_1-lF_0D'_0-QF_1D'_0+Q(M-S)D_1D'_0 .
\]
The five terms, after subtracting \(1+w\) from their orders, have lower bounds
\[
 w-t+s,\quad \xi-Z,\quad E_*H-e'-t+s,\quad -z+s',
        \quad m+s'.
\]
Every bound is strictly above \(-C\) by (1), (4) and (5). Thus the first derivative is also shared. Write
\[
 N=(A_1-MD_1)/D_0,\qquad N'=(A'_1-PM D'_1)/D'_0,\qquad N'=lM+QN.
\]

We use the [quadratic residual comparisons](Dec30IXApex.md) for
\[
 n=\nu(N-T)-1,\quad n'=\nu(N'-lS-QT)-1,\quad
 v=-z+r-3s,\quad v'=2w-t+r'-3s'.
\]
Here \(v,v'\) are orders of curvature with \(1\) subtracted. They do not denote heights. In the triple \(m,w+n,n'\) the minimum occurs at least twice. On the left
\[
 n+s\ge\min(-z,m),\quad v+s\ge\min(-z,n),\quad
 v+2s\ge\min(-z,m).
\]
The first inequality is equality to \(m\) if \(m<-z\), and the second is equality to \(n\) if \(n<-z\). For \(m<-z\) also \(v+2s=m\). On the right replace \((-z,m,n,v,s)\) by \((2w-t,m+w,n',v',s')\). The two terms of the second cross coefficient have valuations
\[
             1+2w+v+s+s',\qquad 1+w+v'+s+s'.                     \tag{6}
\]
If this coefficient vanishes then \(v'=w+v\), and the nonzero last coefficient has valuation at least
\[
             1+w+v+\min(w+s,s+s',w+s').                          \tag{7}
\]
These are the determinant identities used in the [transfer proof](Dec30IXTransfer.md).

## A change with \(s'=0\)

In this case \(m\ge w-t+E_*H-e'\), \(n',v'\ge2w-t\). Thus \(n\ge\min(w-t,E_*H-e'-t)>-C\). Also \(C>z\) by (4), (5), so \(v+s>-C\). Both terms of (6) are too divisible, and we have \(v'=w+v\). Inserting this in (7) gives
\[
 C+r'+\min(w,s)\le t,\qquad
       Z+e'+r'+\min(w,s)\le\beta .
\]
Hence \(s<w\) and
\[
           C+r'+s\le t,\qquad t-r'=w+z-r+3s .                   \tag{8}
\]
In particular \(\beta\ge0\). Furthermore, since \(u+V'\le U+\sigma H-t<1/2-t\), it must be \(V+u'\) that reaches \(1/2-t+r'+s\). This proves
\[
                              u'\ge L-t+r'.                       \tag{9}
\]

## The interval before the next change

Call the modulus immediately after this change \(B_a=B'\), and the modulus just before the next one \(B_b\), allowing equality. Write
\[
      J=\log_B B_b=H+2I,\qquad I\ge0.
\]
The basis just before the next change is obtained from the basis at \(B_a\) by an integer matrix \(M_b\) with determinant \(B_b/B_a\) and entries of exponent at most \(I\). The lower left entry is a unit at \(p\), since the incoming first vector vanishes modulo \(p\) and the outgoing first coordinate is a unit. The graph pair at \(B_b\) is the composition with \(M_b\) followed by division by the common power of \(p\) of normalized exponent \(q\), up to sign. Thus \(0\le q\le2I\). Indeed \(q\) is the content of the composed linear denominator, whose original coefficients include a unit.

Use \(z_b,e_b,r_b,s_b\) for the later exponents, still to base \(B\). By the transformation of the quadratic resultant,
\[
 \begin{aligned}
 r_b-z_b&=r'-t+2I-3q,\qquad 2cz_b+r_b\le \rho_* J,\\
 u_b&=u'+I-q\le UJ-cz_b-e_b/a,\\
 V_b&=V'+I-q\le \sigma J-z_b-e_b .
 \end{aligned}                                                    \tag{10}
\]
Here \(V_b\) is defined like \(V'\), and the equalities of norm exponents follow from the bounds for the change matrix and its inverse.

If the incoming denominator value \(D'_0\) is divisible by \(p\), the lower left entry being a unit implies that the later first denominator value before normalization is a unit. Hence \(q=s_b=0\). In general \(s_b>0\) forces \(q=2I\). Indeed the incoming primitive linear denominator evaluated on the first column and on a complement of determinant one still has a unit coefficient. If the first value is divisible by \(p\), the coefficient at that complement is a unit. The second column differs from a multiple of the first by that complement times the determinant of \(M_b\). This proves the claim, including the case \(I=0\).

In the remaining case \(D'_0\) is a unit, so (8) and (9) apply. Then
\[
                    q\le r'\quad\text{or}\quad
                       z_b=t+q+2I-r'.                             \tag{11}
\]
In fact if \(q>r'\), the denominator at the first column is divisible to order higher than \(r'\). Evaluating the normalized residual \(F'/p^{h'-t_0}\) there, where \(t_0/h\to t\) and \(h'=\log_p B'\), gives order exactly \(r'\) by the resultant formula, since \(D'_0\) and the lower left entry are units. The whole composed normalized residual has this same order. To see the lower bound, reduce the second column modulo \(p^{h_b-h'}\) to a multiple of the first using the unit lower left entry, where \(h_b=\log_p B_b\). In that precision all its coefficients have order at least \(r'\), since \(2I\ge q>r'\). Removing the common factor \(p^{hq}\) and comparing to \(B_b\) proves (11), with exponents interpreted in the limit.

The ratio \(J\) is bounded before passing to limits. If \(q\le r'\), use (10) and the bounds \(t,r'=O(1)\) to get \(2I\le\rho_*J+O(1)\). In the other case (11) gives \(2I\le z_b+O(1)\) and \(2cz_b\le\rho_*J\). The same comparisons with bounded errors justify subsequence extraction if the ratio was initially unknown, using \(o(J)\) errors at the later modulus.

We conclude that at every sufficiently late change the left order satisfies \(s\le\xi\) in the limit. Otherwise, applied to the preceding interval this gives \(s_b\ge\xi J\). Then \(q=2I\), the preceding \(D'_0\) is a unit and \(r_b\ge\xi J-e_b\) by (4). But (9), (10) give the incompatible inequalities
\[
 \begin{gathered}
 z_b-r_b=t-r'+4I,\qquad 2cz_b+r_b\le\rho_*J,\qquad
 r_b+e_b\ge\xi J,\\
      L-t+r'-I\le UJ-cz_b-e_b/a.
 \end{gathered}                                                    \tag{12}
\]
Here \(J=1+2w+2I,\ 0\le w\le W\). [Lean verifies the initial order comparisons and the contradiction from (12)](Dec30IXSweepBoundary.lean).

## The remaining orders at a change

From now on \(s\le\xi\). We have \(m\ge-Z\) by (4), so \(n+s\ge-Z,\ v+2s\ge-Z\). Also \(m>-C\). For \(\beta<0\) this follows from \(C>Z\), and for \(\beta\ge0\) we have \(y<w\) by (3). Thus \(n'+s'\ge\min(2w-t,m+w)>w-C\), and \(m+s'>w-C\) by (4). Hence \(n+s'>-C\). This proves \(v+s+s'>-C\), since \(C-z+s'>0\) by (4), (5). The first term in (6) always exceeds the available order.

The following alternatives will be used. The labels agree with the [Lean hypotheses](Dec30IXSweepScale.lean).
\[
\begin{aligned}
 \mathrm{Second}:&\quad s'=w,\quad r'=w-y+t,\quad C+s\le y.\\[2mm]
 \mathrm{Third}:&\quad s'\le w,\quad 3(s'-s)=w+z-t+r'-r,\quad
                        C\le w+z-r+2s-s',\\
 &\qquad\text{and either }\quad y\le t,\quad 2w-t\le w+v+2s',\\
 &\qquad\text{or }\quad t\le y,\quad v+2s'=w-y,\quad y\le Z+s.\\[2mm]
 \mathrm{General}:&\quad y\le\max(t,Z+s),\quad
            C\le\max\left(Z+s,\frac{w+Z+y}{2},\frac{w+Z+t}{2}\right).
\end{aligned}                                                      \tag{13}
\]
Every change has either Second or General. A change with \(\beta<0\) also has either Second or Third.

If the second coefficient is nonzero, (6) gives \(v'+s+s'\le w-C\), hence \(n'=v'+s'\) and \(n'+s\le w-C\). If \(\beta<0\), then \(C>\max(Z,t)\), so \(w+n+s>w-C\) and \(m=n'<w-t\). Thus \(s'=w\) by the strict right residual relation. Whenever \(m<w-t,\ s'=w\), the same right relation gives \(n'=m,\ r'=m+t\). This proves Second. In all other cases \(y\le\max(t,Z+s)\). Indeed if \(m<w-t\) and \(s'\ne w\), then \(n'=m+w-s'\ne m\). Thus \(w+n=\min(m,n')\le m\), so \(y\le -n\le Z+s\). In addition \(n'+s\ge\min(m+s,w-Z)\), giving \(C\le\max(y-s,Z)\). This implies General since \(y\le w+Z\).

If the second coefficient vanishes, \(v'=w+v\) and
\[
           C\le w-v-s-\min(w,s')
\]
by (7) and \(s\le w\). If \(s'\ge w\) this implies \(C\le Z+s\). Otherwise use \(v+2s\ge-Z\) and \(v+2s'\ge\min(w-t,m)\) to get the other upper bound in General. For the bound on \(y\) the only new case is \(m<w-t,\ s'=w\), when \(v+2w=m\) implies \(y\le Z+2s-w\le Z+s\).

If also \(\beta<0\), then \(s'\le w\). Otherwise \(v+s\le-C<-z\), so \(n=v+s\le-C\). If \(w+n<m\), we get \(n'=w+n<2w-t\), forcing \(v'+s'=n'\) and \(s'=s\), impossible. If \(w+n\ge m\), then \(m\le w-C<w-t\), so \(n'=m+w-s'<m\), again impossible. The right residual bounds now give the two alternatives in Third according as \(m\ge w-t\) or \(m<w-t\).

The order arguments are checked in Lean for the [second coefficient](Dec30IXSweepOrder.lean) and the [last coefficient](Dec30IXSweepLast.lean), conditional on the residual and shear bounds, the initial estimates, and the nonzero coefficient alternative from (6), (7).

## Heights and the next shared direction

The denominator at each shared direction is a multiple of \(g_0\), and the first numerator there equals that denominator times \(M\) or \(PM\), respectively. Let \(d,d'\) denote the logarithms of the absolute values of those denominators. Then
\[
       g+s\le d\le u,\qquad d+\lambda\le V,\qquad
       g+s'\le d'\le u',\qquad d'+\lambda\le V'.
\]
In addition to the ordinary resultant bound we have
\[
     H/2-t+r'-g-s'-u'\le\max(V',\lambda+u').                       \tag{14}
\]
Indeed the exponent of \(|R'|\) is at most
\(H/2+d'+u'+\max(V',\lambda+u')\). Its prime-to-\(p\) part contains the prime-to-\(p\) part of \(D'_0/g_0\), since this divides \(A'_0,D'_0\). This contributes \(d'-g-s'\) in addition to the order at \(p\).

Suppose \(\lambda_{\rm next}\ge b\) at the next change, in that change's own normalization. At \(B_b\) the distinguished denominator has exponent \(d_b\le V_b-bJ\). The lower left entry of \(M_b\) has absolute value at least one. As the denominator is a linear form, recovering its second coefficient gives
\[
        u'\le\max(d'+I,d_b+q)\le\max(d'+I,V'+I-bJ).
\]
If the first term dominates then \(u'+\lambda\le V'+I\). In this case the tangent also gives
\[
        \lambda+u\le\max(V+I,V-\lambda+V'-u'+I).
\]
For \(\lambda=0\) this holds by \(u\le V\). For \(\lambda>0\) use \(M D_1=A_1-D_0 N\), \(QN=N'-lM,\ D'_0N'=A'_1-PM D'_1\). This gives
\[
 \lambda+u\le\max(V,d+V'-d',d+\lambda+u'-d',d+\lambda)
\]
and we substitute \(d+\lambda\le V,\ d'\ge u'-I\). Thus we have the disjunction
\[
 \begin{cases}
 u'+\lambda\le V'+I,\quad \lambda+u\le V+I,\quad\text{or}\\
 u'+\lambda\le V'+I,\quad 2\lambda+u+u'\le V+V'+I,\quad\text{or}\\
 bJ+u'\le V'+I .
 \end{cases}                                                       \tag{15}
\]

## Finishing the comparison

All remaining comparisons are linear over the rationals, with the maxima and minima expanded into finite alternatives. The [core hypotheses](Dec30IXSweepScale.lean) use (2)–(5), (14), the ordinary resultant bounds \(L+r+e\le2u,\ H/2-t+r'\le V'+2u'\), and the shared denominator bounds. The inequalities \(y\le w+Z+s-\xi,\ y+E_* H\le e'+t+s'\) follow from (4), using \(w\ge\xi\) and the denominator bound in (4) when \(y=0\). The interval hypotheses use (10), (11) and (15).

* If \(\beta\ge0\), then \(\lambda>.117\) already. Otherwise Second or Third gives \(\lambda>.083\).
* Apply the interval estimates with \(b=.083\). When the incoming denominator is divisible by \(p\), so \(q=0\), Second is impossible, and Third forces \(\lambda>.117\). A unit incoming denominator already forces \(\beta\ge0\). Thus \(\lambda>.117\) in all cases.
* Apply the estimates again with \(b=.117\). A unit incoming denominator is impossible by (8), (10), (11), (15). For a nonunit, \(q=0\), and General is impossible when \(\lambda\ge.117\). Second has already been excluded on that branch.

Lean verifies the [first lower bound](Dec30IXSweepBase.lean), the [improved bound](Dec30IXSweepStep.lean), and the [final contradictions](Dec30IXSweepEnd.lean). Each comparison uses exact rational inequalities. [The combination](Dec30IXSweepFinish.lean) proves that three successive changes satisfying the limiting hypotheses are impossible. The use of (15) there is also checked given the norm and derivative estimates.

The assertions about successive changes apply in the limit along arbitrary subsequences. Each strict uniform conclusion transfers to all sufficiently late changes by taking a contradictory subsequence if necessary. This rules out infinitely many changes and finishes the paper argument.

The Lean statements concern identities and inequalities with their indicated inputs. Constructing the graphs, the passage from the original row to those inputs, and taking the limits remain paper steps.
