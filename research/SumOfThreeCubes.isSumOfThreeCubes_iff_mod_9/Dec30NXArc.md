# A polynomial progression with displacement exponent \(70/201\)

Fix \(n\in\mathbb Z\setminus\{0\}\), a positive integer \(M\), and a sign
\(\sigma\in\{1,-1\}\). Require
\[
 3\mid M\quad\Longrightarrow\quad n\bmod9\notin\{0,4,5\}.
\]
There are rows with \(c,H,\sigma j>0\) simultaneously arbitrarily large,
\(M\mid j\), and
\[
 \begin{gathered}
  3c(H^2-4j)=4(n-x^3)-c^3,\qquad H^2-4j\equiv c^2\bmod4,\\
              c\asymp H^{63/201},\qquad |j|\asymp H^{70/201}.
 \end{gathered}
\]
The constants may depend on \(n,M,\sigma\).
[Theorem fixed_precision](Dec30NXProfile.lean) gives the two-sided
inequalities after taking integer powers. It includes
\(4|j|<H,\ y+z=c,\ y-z=H,\ x^3+y^3+z^3=n+3cj\).
Consequently the error of the cubic sum has order \(H^{133/201}\).
The strict size and sign of the displacement place the test value
between consecutive squares. These progressions supply approximations.
Exact rows for every admissible level are still sought.

## Lifting through a sixth-degree denominator

Use [the fractional coefficient](Dec30NXFraction.md) with
\(B,g>0,\ n=t^3+gv,\ P=B^3t^2+3ga\). Recall
\[
 \begin{array}{ll}
   c=B^2v,&x=t-3a^2v,\\
   BH=-3a(2a^2v-t),&12B^2j=B^6v^2-9a^2t^2-4g.
 \end{array}
\]
For integer variables \(P,B,u,t\) impose
\[
 \begin{split}
   C B&=n^2 P^6+g^9,\\
   C u&=n^3g^{12}P^5+D,\\
   g^{12}t&=u B^2+nP^2(CB+2g^9).
 \end{split}                                                     \tag{1}
\]
For fixed \(n,g,C,D\) the last two equations have been chosen so that
\(L=B^3 n-Pt\) has degree 13 instead of 18 in \(P\).
\[
  Cg^{12} L=(ng^{21}-D P)B^2-nCP^3(CB+2g^9).                      \tag{2}
\]

Suppose \((B,6g)=1\). Then \(g^3t\equiv2nP^2\bmod B\). Cubing and
using the first equation gives \(t^3\equiv-8n\bmod B\), with
\((B,n)=1\). Modulo \(B^2\) one has
\[
  g^{13}(3at)\equiv nP^3(CB+2g^9).
\]
The identity
\[
 (CB-g^9)(CB+2g^9)^2+4g^{27}=C^2B^2(CB+3g^9)
\]
implies \(B^2\mid9a^2t^2+4g\). Thus both divisibilities for \(H,12j\)
in the fractional construction hold. See
[Parameter](Dec30NXParameter.lean) and [Lifted](Dec30NXLifted.lean).

## Fixing the initial value

By [the quartic seed theorem](Dec27MarkedTower.lean) take \(g>0\) and
integers \(b,l,d\) with
\[
             n=b^3+gl,\qquad l^2\equiv4g+9d^2b^2\bmod 12M .
\]
Put \(K=36g M,\ p=b^2+3gd,\ C=n^2 p^6+g^9\). Choose
\(b'\equiv b\bmod K\) so that
\[
       D=C\big(g^{12}b'-np^2(C+2g^9)\big)-n^3g^{12}p^5
                \qquad\text{satisfies}\quad \sigma nD>0 .
\]
The coefficient of \(b'\) is positive. At \(P=p\) the equations (1)
give \(B=1,t=b'\). Take
\[
              P=p+\alpha i,\quad \alpha=-n Cg^{12}K,\quad i\ge0.
\]
Now \(B,u\) are integers congruent to their initial values modulo
\(g^{12}K\). Thus \(t\) is integral with \(t\equiv b\bmod K\).
[Seed transport](Dec30NXSupport.lean) gives integers \(a,v\) and
\(12M\mid12j\). See [Progression](Dec30NXProgression.lean)
and [Sequence](Dec30NXSequence.lean).

## Growth

All listed degrees are in \(i\). Write \(\beta,\tau\) for the leading
coefficients of \(B,t\).
\[
   \beta=n^2\alpha^6/C>0,\qquad
   \tau=n^3\alpha^5\beta^2/C<0.
\]
Their degrees are 6 and 17. By (2), \(L\) has degree 13 with leading
coefficient \(-D\alpha\beta^2/(Cg^{12})\) of sign \(\sigma\).
Then \(v\) has degree 51 and positive leading coefficient, \(a\) has
degree 52 and negative leading coefficient, \(c\) has degree 63 and
\(H\) degree 201. Finally
\[
       12g^2 B^2 j=L(2B^3gv-L)-4g^3 .
\]
The degree is \(13+69-12=70\) for \(j\), with leading coefficient
of sign \(\sigma\).

The formal proof uses limits divided by the indicated powers of \(i\).
See [Leading](Dec30NXLeading.lean), [Arc](Dec30NXArc.lean),
[ArcSign](Dec30NXArcSign.lean), [ArcWeights](Dec30NXArcWeights.lean),
[ArcGrowth](Dec30NXArcGrowth.lean), [Compare](Dec30NXCompare.lean)
and [Profile](Dec30NXProfile.lean). Lean 4.33.1 reports only
propext, Classical.choice and Quot.sound for the final theorems.
