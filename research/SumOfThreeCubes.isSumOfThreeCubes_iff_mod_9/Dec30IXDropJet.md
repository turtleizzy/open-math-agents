# Combining the two selected midpoint tests

**Paper theorem.** In the setting of [DropPhase](Dec30IXDropPhase.md), every sufficiently long pure cubic string forces an actual intervening degree at least \(41\). We keep the possible imbalance of the shifted components as a signed quantity. Both midpoint tests can apply, in which case this imbalance cancels on addition.

Use the marked step chosen at the end of DropPhase with \(e\ge11,\ p\ge2,\ 5\le m\le3p-1\). Keep the notation there, including \(p\) as an index. Assume for contradiction that the first and last actual intervening degrees at this incoming change are both at most \(40\). Write
\[
 \theta=t_1-y_1,\quad \zeta=y_2-t_2,\quad
 W=2w+\theta,\quad V=2v+\zeta,\quad \theta+\zeta=2D,\quad r=F(0)=-G(0).
\]
The two test distances are \(A=w+\theta>0,\ B=v+\zeta>0\).

## The signed tests

We claim that the following tests can be used separately.
\[
 \begin{array}{ll}
 r<sA &\Longrightarrow
    2(s+1)\le l,\qquad
 (l-1/2+2p)w+p\theta-r\le M_1-A_1-d_1
       <(40-3e+s+1)w ,\\[2mm]
 r>-sB &\Longrightarrow
    2s\le m,\qquad
 (m+1/2+s)v+s\zeta+r\le M_2-B_2-c_1
       <(40-3e+s+1)v .
 \end{array}                                                       \tag{1}
\]
Here \(A_1,B_2\) may use the actual smaller height budgets of [Jet](Dec30IXJet.md) retaining the unscaled savings of the outer laws.

Indeed the first strict inequality implies \(F(-A)\le r-sA<0\) by the supporting line in DropPhase. Thus \([-A,0]\) lies in the central interval by (4) there. The unique slope at \(w\) is \(s+1\). Likewise the second test uses \(G(B)<0\), with \([0,B]\) central and unique slope \(s\) at \(v\). The proofs of (6)–(8) there still apply, since they need exactly those intervals and midpoint slopes. This gives both upper bounds by the final weighted test there, using the height budgets just indicated. These smaller budgets also work in the sparse test by (5)–(6) of Jet.

For the lower bounds in (1), the order \(q(-W)\) in the proof of (9) there is at least \(C+\omega-r+pW\). We have \(\psi(W+V)\le C\). This proves the first bound. In the second, \(h(V)\ge Z+V-\omega+r+s(V-v)\), and \(\phi(W+V)=Z+V-\omega\) since \(r+sB>0\). This gives the second by (10) there.

The tests give a version for arbitrary degree bound \(D_*\) as well. Replace \(40\) by \(D_*\) in (1). Set
\[
      L_*=(D_*-3e-l-2p+s+3/2)w,\qquad
      R_*=(D_*-3e-m+1/2)v .
\]
At least one test applies. The possible lengths \(2D\) obey
\[
 \begin{array}{ll}
     2pD+(s-p)\zeta<L_*+R_* &\text{if both apply},\\
     2pD+pv+(s-p)B<L_* &\text{if only the left applies},\\
     s(w+2D)<R_* &\text{if only the right applies}.
 \end{array}
\]
Indeed the tests bound \(p\theta-r,\ s\zeta+r\) strictly by \(L_*,R_*\) respectively. Add them or use the failure of one test in the other.

## Reduction to one case

By (2) of DropPhase the possibilities are
\[
 \begin{gathered}
  e=12,\quad m=5,\quad p=s=2,\\
  e=11,\quad m\ge6,\quad s\ge3,\\
  e=11,\quad m=5,\quad p=s=2.
 \end{gathered}
\]
In the first case the left alternative of that result already exceeds \(40\). The right would give \(2t_2>v/2\) by (11) there, whereas \(10t_2<3v/2\) by (8).

In the second case the left test of (1) cannot apply by its index bound, so \(r\ge s(w+\theta)\). On the right we get \(r+s\zeta<(15/2-m)v\), hence \(3(w+2D)<3v/2\). But \(11(v-D)\le11H_1<16w\) by the height budget on the left and \(|H_1-H_2|\le D\), impossible.

We now have \(a=b=17,\ l=6,\ m=5,\ e=11,\ p=s=2\). The right test of (1) must apply. Otherwise the left gives \(2\theta-r<w/2\), yet \(r\le-2(v+\zeta)\) and \(11(w-D)\le11H_2<33v/2\). Thus
\[
                   r+2\zeta<5v/2,\qquad t_2<v/6 .                \tag{2}
\]
The second bound follows by (8) of DropPhase, in the right test of (1).

## Two upper bounds for the common loss

Let \(\chi\) be the common quantity in (2) of Jet. Write \(M\) for the raw outer cross order at the central displacement \(t=0\) of DropPhase. Thus neither outer content has been removed. Put
\[
       H=H_1-|\theta|/2=H_2-|\zeta|/2 .
\]
This equality follows from (20) of [Block](Dec30IXBlock.md). In particular \(H\ge w-\theta/2,\ H\ge v-\zeta/2\). Then
\[
          \chi+M+11H\le 35W/4+33V/4,\qquad
          M\ge8W+2V,\qquad M\ge3W+8V-2v.                        \tag{3}
\]
For the first inequality start with the expression for \(\chi\) in frame 1 in Jet. After restoring both raw contents, the bound there is
\[
        \chi+M_{\rm raw,1}+11H_1\le 35(2w)/4+33(2v+2D)/4.
\]
The coefficient of \(X\)-index \(e\) gives \(M=M_{\rm raw,1}+11y_1+6\theta\) by the substitution law in DropPhase. This proves the assertion since \(11y_1+6\theta-11|\theta|/2=\theta/2\).

For the second bound of (3) take that same coefficient at the central displacement. It uses the left \(Y\)-index \(l+p=8\) and right \(X\)-index \(p=2\), and the original components are integral. For the third use the coefficient at \(X\)-index \(2e\), returning from \(t=V\). In the latter frame its order is at least \(h(V)+q(V)\), with \(q(V)\ge0\). The active \(Y\)-index of the shifted left residual at zero is three. This index receives no contribution from the shift, so \(h(0)\ge3W\). The slope is three up to \(B\), and at least one thereafter. Thus \(h(V)\ge3W+3V-2v\). Return to zero with a further gain of \(mV=5V\).

Substitution into (3) yields
\[
                2\chi\le-19w+25v+25D,\qquad
                2\chi\le23w+23D-17v .                            \tag{4}
\]

## The two rational multiplicities

Use (4)–(6) of Jet. In either active test write \(u_0\) for the corresponding half-gap, \(n\) for the rational multiplicity, \(\xi\) for the weighted order there, and use the data
\[
 \begin{array}{c|ccccc}
     &u_0& H_*&A_*&O&x_*\\\hline
    1&w&H_1&A_1&d_1&x\\
    2&v&H_2&B_2&c_1&y .
 \end{array}
\]
Use the actual budgets in this table. Both tests have zero width at the midpoint and \(x_*+O\le3u_0\). In the right test \(y\ge2v-2t_2\) by the central slope and \(B_2\le3v/2\) by the height bound. Hence \(c_1\le v+2t_2\). In the left test \(x\ge3w-2y_1\) and \(A_1\le w/2\), giving \(d_1\le2y_1\) and \(9y_1<w/2\) by (8) of DropPhase. Thus in both cases the first argument of the maximum in (6) of Jet is at most \(u_0\). We may use \(X=A_*+O+u_0\) in (4) of Jet and obtain
\[
 \begin{aligned}
  n u_0&>17u_0-x_*+\xi-O-A_*,\\
      \xi&\ge M_i-A_*-O-u_0,\\
  17\chi&\ge n(11H_*-O-u_0).
 \end{aligned}                                                      \tag{5}
\]

If \(r\ge2(w+\theta)\), only the right test is needed. As \(r\ge0\), (1)–(2) give \(M_2-B_2-c_1\ge7v\). Thus \(n>18\), and (5) gives \(17\chi>144v\) using \(11H_2-c_1\ge10v\). But (2) gives \(2w+4D<5v/2\), contradicting the second bound in (4).

Therefore \(r<2(w+\theta)\) and the left test also applies. Now \(M_1-A_1-d_1>15w/2\) by (1). From (5) one gets \(n>20\), hence \(n\ge21\), and
\[
                              17\chi\ge210w.
\]
Here \(11H_1-d_1\ge11w\). But (1) gives \(2\theta-r<w/2\), which added to (2) gives \(8D<w+5v\). Substituting in (4) yields
\[
              16\chi<-127w+325v,\qquad 16\chi<207w-21v.
\]
These two inequalities contradict \(17\chi\ge210w\). This proves the degree bound.

## Scope

The [finite elimination](Dec30IXDropJet.lean) checks the two upper bounds, the numerical cases and the multiplicity comparisons. The order calculations, verification of the hypotheses and assembly of the theorem are on paper. Higher degrees remain possible. No centered row or integral solution is obtained.
