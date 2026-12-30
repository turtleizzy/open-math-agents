# Allowing a shared outer value at the internal gap

**Paper theorem.** Take the hypotheses of [Res](Dec30IXRes.md) except the two nonvanishing assumptions at the internal rational direction. Choose the scales in [Switch](Dec30IXSwitch.md) as in [Angular](Dec30IXAngular.md). Then the same conclusion holds. For all sufficiently large \(e\) there is no such change.

In particular \(P\) has zero price and \(R\) has positive price on the scale of Switch. The cross is a scalar times \(Q^e\) for the common cubic, and the degrees are \(e+l,e+m+1\), with \(1\le l\le m,\ l+m=e\). There are two actual intervening powers carrying distinct laws \(S,T\), each different from both outer laws. The two middle cubic heights and the two outer half-widths are \(w\), with internal half-width \(D=w/2\). We assume \(j=0,\ 1\le i\le\operatorname{ord}_X\bar D_R\) in the notation of [Window](Dec30IXWindow.md).

## The exceptional rational directions

Suppose examples exist for unbounded \(e\). We use the real limits of Res with \(W=2\), dividing degrees and polynomial orders by \(e\) and taking \(D\) as the order unit. Write \(E,E'\) for the internal rational direction in frames 1,2 respectively. In particular
\[
    V=C(\widehat P,S)/Q_1^e,\qquad U=C(T,\widehat R)/Q_2^e
\]
and we also use \(U_S,V_T\) and the determinant scalars \(\tau_1,\tau_2\) from Res. The two intervening degrees divided by \(e\) are bounded by the first resultant estimate (2) there, which uses no nonvanishing of evaluations.

The estimates at the external gaps in Window and (3), (6) of Res use no internal nonvanishing either. For reference the ones needed here are
\[
\begin{gathered}
 l+m=1,\quad l\le m,\quad a=1+l,\quad b=1+m,\qquad
 i\ge0,\quad h=\bar c\ge i,\quad c\ge4i,\quad d\ge0,\\
 A_1=2l-c,\qquad B_2=2m-d,\qquad A_2=A_1+a-h,\quad B_1=B_2+b,\\
 M=\nu(\tau_2)\ge4m-d,\quad N=\nu(\tau_1)\ge4l-c,\quad
 N=M+m-l+h,\quad K=N-b=M-a+h,\\
 \beta\ge\rho_1\ge3l/2+3i+d/2,\quad
 N\le 2+b-4i-d-\rho_1 .
\end{gathered}                                                     \tag{1}
\]
The last inequality uses \(N-\alpha\le2l-4i\) and \(\alpha+\rho_1\le B_1\) at the first direction, as in Res. In particular \(l\ge2/7\) and \(i\le3/32\). The angular lemma therefore applies for all sufficiently large members of the sequence, by the prime number theorem. In normalized orders it gives \(\mu_P=i\) at the internal midpoint.

At this direction the cubic is nonzero and has absolute logarithm and order two before division by \(e\), as in [Vanish](Dec30IXVanish.md). Thus the two outer laws have independent evaluated pairs. The laws \(S,T\) share a rational value by the actual midpoint comparison in [Axis](Dec30IXAxis.md). Consequently at most one of \(V(E),U(E')\) can vanish.

If \(U(E')=0\), the shared value is that of \(R\). Its evaluated denominator is nonzero by proportionality and primitivity of the rational pairs. Its numerator has full size at this direction by the dominant outer determinant in (35) of [Block](Dec30IXBlock.md), since the cubic value has full height there. Thus the shared price is positive on the scale of Switch. The absolute size estimate of Vanish on \(V(E)\ne0\) gives \(\nu(V(E))\le A_1-\beta\). In (1) of Res at this direction the \(U_S\) term vanishes. The transported right pair has order \(b\) since its midpoint residual is a unit. Nonnegativity of the evaluated \(S\) order implies \(K\le\nu(V(E))\). But adding the two lower bounds
\[
           K\ge4l-c-b,\qquad K\ge4m-d-a+h
\]
and comparing with \(2(A_1-\beta)\) would give \(0\le l-1-c-h-6i\), impossible.

The case in which both values are nonzero was excluded by Res. We may therefore assume \(V(E)=0\). At this direction \(S,T\) both agree with \(P\), so \(V_T(E')=0\), and \(U(E'),U_S(E)\) are nonzero. Let \(\rho\) be the price of the internal shared value. As in Vanish the size estimates in the crosses with \(R\) give
\[
        \nu(U(E'))\le B_2-\rho,\qquad \nu(U_S(E))\le B_1-\rho .
\]
In particular the shared price is bounded on the present scale. With \(s,t,u,v\) the weighted orders in [Tie](Dec30IXTie.md), the relations expressing \(S,T\) in terms of the outer laws now imply
\[
 \begin{aligned}
 s&\le \nu(U_S(E))+\mu_P-N\le B_2+i-\rho-K,\\
 t&\le \nu(U(E'))+a-h+\mu_P-M\le B_2+i-\rho-K,\\
 u&\le \nu(U(E'))\le B_2-\rho .
 \end{aligned}                                                     \tag{2}
\]
Here \(a-h\) is the further order of the left pair when using the midpoint substitution on its transport in frame 2. In particular
\[
             s,t\le3l-1-\rho,\quad l\ge1/3,\qquad s+t\le1 .
\]

## A triple tie is necessary

We use the three products in (3) of Tie, with orders and possible supports as follows, after the shift there.
\[
\begin{array}{c|c|c}
 &\text{order}&\text{support interval}\\ \hline
 P_* & A=s+u & [a-i-s,a+u]\\
 Q_* & B=t+v-i & [-b-v,-b+t]\\
 F_* & Z=K+s+t-i & [-s,t]
\end{array}
\]
The notation \(P_*,Q_*,F_*\) refers only to these products. In particular \(Q_*\) includes \(V\) as a factor after midpoint substitution. The intervals are disjoint since \(s+t+i<a,\ s+t<b\). Let \(n\) be the rational multiplicity in the internal quotient \(J\) of Tie. We have \(n\ge2+\min(A,B,Z)\) by the height and order comparisons there. In leading reduction the sum of the minimal products has a nonzero root of multiplicity at least \(n\), with degree counts here and below divided by \(e\).

No single product can be minimal alone. For the two outside terms their width exceeds their order by at most \(i\), and for the middle term \(i-K<2\) by (1), (2). If just \(P_*,F_*\) are minimal, the span is \(a+s+u<2+A\). If just \(Q_*,F_*\) are minimal it is \(b+t+v<2+B\) since \(b+i<2\). If just the two outside terms are minimal, the number of monomials gives \(n\le2A+2i\) by the sparse polynomial argument in [Cone](Dec30IXCone.md). This would give \(2-2i\le s+u\), whereas (2) gives \(s+u\le1+l\le3/2\).

Thus there is a triple tie. As with the earlier support arguments, this means equality in the original ordered group for the sequence under consideration. Indeed one takes a subsequence fixing the set of minimal terms before realizing the comparisons in the reals. The strict contradictions to the other cases persist even when there are extra equalities after passing to the real limit.

Put
\[
     w_0=s+t,\qquad r=K+w_0,\qquad
     u=t+K-i,\qquad v=s+K .
\]
The lower and sparse upper bounds on \(n\) are
\[
                        2+r-i\le n\le 2r+w_0 .                    \tag{3}
\]

## The rational factor

Let \(q\) be the normalized multiplicity of \(V\) at \(E\). It is at most \(v\), since the midpoint weight gives each copy of this primitive linear factor order one. By (3), \(v<n\). Thus \(V_T\) has the same rational multiplicity at \(E'\), using the alternating minor identity for \(\tau J\) in Res and nonvanishing of both \(U\) quotients there. This comparison of multiplicities holds already in the original degrees for all sufficiently large members of the sequence.

The first nonzero coefficient in each adapted rational chart now gives
\[
               v\le A_1+q,\qquad u+i\le A_1+q .                  \tag{4}
\]
For the second comparison the midpoint order of \(V_T\) is at least \(u+a-h+i\), from its relation with \(U\) and \(T\) and the triple tie. It is at most \(A_2+q\) by the coefficient bound. This proves (4).

If \(q=0\) in the limit, (4) restores the bounds in (6) of Tie. All the other inputs (6), (7) there hold by (1)–(3), with \(W=2,\ p_0=i,\ q_0=0\). The triple-tie contradiction in Tie applies. Hence assume \(q>0\).

Define
\[
                         \Delta=K-w_0+i .
\]
We claim
\[
                         q\ge\Delta,\qquad r+i<2 .                \tag{5}
\]
Indeed (4) gives \(q\ge K+w_0/2-2l+c\). By (2) we have \(K+w_0/2\le2m-d+i\). Also (3) gives \(2-i\le K+2w_0\). Therefore \(3w_0/2\ge2l+d-2i\), so \(q-\Delta\ge c+d-3i\ge0\). Finally \(r+i\le2m-d+2i+w_0/2\le1+l+2i<2\).

## Overlapping residues

Use the three nonzero Laurent polynomials in leading reduction at the triple tie. Their signed sum can be written \(P_*+Q_*-F_*\) by absorbing nonzero scalar factors. If \(z\ne0\) denotes the leading rational direction of the internal gap, then \(Q_*\) and \(P_*Q_*/F_*\) each have multiplicity at least \(qe\) at \(z\), up to \(o(e)\). Indeed the first contains the substituted \(V\), in which every rational linear factor at \(E\) produces a copy of \(X-z\) in leading reduction. For the second, the factors \(G_S,G_T\) in Tie cancel exactly in the quotient, leaving \(V\) as a factor as well.

Take \(y=(2+r-i)/2\) and consider the three support intervals with the first shifted by \(-y\), the second by \(y\), and the third unchanged. Each union with the third has width strictly below \(y\). For the individual widths use \(r<y\) by (5), and \(w_0<y\) by (2), (3). For the cross differences use \(a<2,\ b+i<2,\ w_0+i<a,\ w_0<b\). The full span is strictly below \(y+q\). Indeed the shifted first interval lies to the right of the second in the sense that its two endpoints are each larger by \(1-w_0\ge0\). Its right endpoint minus the second interval's left endpoint is
\[
                  a+b+u+v-2y=y+\Delta/2<y+q
\]
by (5) and \(q>0\). The reverse difference is at most \(r<y\).

Use primes \(p_*\) with \(p_*/e\to y\) and \(2p_*\) at most the actual multiplicity of the sum. These exist by (3) and the prime number theorem, taking a sufficiently slowly shrinking interval just below \(y\). The strict width bounds apply to the actual intervals for large \(e\), allowing integer rounding. In particular if the total width exceeds \(p_*-2\), the actual rightmost term must come from the first interval and the leftmost from the second, since every other exponent difference is strictly smaller on the normalized scale. The [three-block bound with overlap](Dec30IXWrap.md) gives a contradiction. This proves the paper theorem.

## Verification scope

The [finite comparison module](Dec30IXZeroCost.lean) checks the normalized inequalities through the support shifts. The [overlap theorem](Dec30IXWrapMain.lean) is proved in Lean over arbitrary characteristic-zero fields. The angular lemma uses the \(p\)-adic Subspace Theorem on paper. The scale choices, transfer of values, comparisons of multiplicities and application of the asymptotic estimates to the limiting configurations are also paper arguments. This leaves other height geometries, other changes of law and the original three-cube problem open.
