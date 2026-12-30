# A fixed pair sum with displacement of order at most the cube root

For every integer \(n\) satisfying \(3\nmid n\) or \(9\mid n\),
there exists \(c\in\{2,-2,6\}\) with the following property. For either
sign \(\sigma\in\{-1,1\}\) and any lower bound \(Z\), there are integers
\(x,H,j\) with \(H>Z,\ \sigma j>\max(0,Z)\) and
\[
 \begin{split}
   3c(H^2-4j)&=4(n-x^3)-c^3,\qquad H^2-4j\equiv c^2\bmod4,\\
   |j|^3&\le 210000^3 H,\qquad 4|j|<H .
 \end{split}
\]
In particular \(y=(c+H)/2,\ z=(c-H)/2\) are integral and
\(x^3+y^3+z^3=n+3cj\).
[Theorem fixed](Dec30NXFixed.lean) includes the identities and bounds.
These test values lie between consecutive squares. There is no solution
of the original equation from this estimate alone.

## The Pell parameter

Use the [polynomial identity behind Danilov's Hall construction](https://people.math.harvard.edu/~elkies/M263.12/index.html)
in the variable \(2s-11\), dividing by 64.
\[
 F=s^2-6s+4,\qquad G=s^2-9s+19,\qquad
 F^3-(s^2+1)G^2=27(2s-11).
\]
Take \(s^2+1=2w^2,\ w>0\) with \(|s|\) arbitrarily large.
Starting with \((1,1)\), iterate
\((s,w)\mapsto(3s+4w,2s+3w)\), then choose the sign of \(s\).

If \(n\equiv2\bmod3\), take \(d=1\). If \(9\mid n\), take \(d=3\).
For \(n\equiv1\bmod3\) first apply the construction to \(-n\), then
negate the triple and exchange its last two coordinates.
For either initial choice of \(d\), take \(l=1\) when \(n\) is odd
and \(l=2\) otherwise. Put
\[
 c=2d,\quad x=-3dl^2 F,\quad H=6dl^3 wG,\qquad
 6d j=2d^3-n-729 d^3 l^6(2s-11).
\]
The expression for \(j\) is integral by the choices of \(d,l\).
The row identity follows from the cubic difference.
If \(|s|>\max(1000,|n|)\), then \(j\) has opposite sign to \(s\),
\(|s|\le |j|\le210000|s|\) and \(H\ge |s|^3\).
The bounds follow at once. The modules [Pell](Dec30NXPell.lean),
[Choices](Dec30NXChoices.lean) and [Fixed](Dec30NXFixed.lean) use
namespace ThreeCubesResearch.NX.FixedPair, Lean 4.33.1. The printed
dependencies are among propext, Classical.choice and Quot.sound.

The missing classes \(n\equiv\pm3\bmod9\) cannot use this particular
normalization. Indeed \(3\mid x\), and the row congruence at three
would force \(3\mid c\), whence \(9\mid n\). This last observation is
on paper.
