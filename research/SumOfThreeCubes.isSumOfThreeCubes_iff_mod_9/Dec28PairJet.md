# A rational obstruction to the affine two-coordinate construction

Fix $n=3k$ with $k$ an integer prime to three. Suppose we start with
any rational triple $A^3+B^3+Z^3=n$. For rational $X,Y,D$ suppose
\[
 X^3+Y^3=3(X^2A+Y^2B)=3(XA^2+YB^2)=n(1-D).
\]
Then
\[
 n=(X+DA)^3+(Y+DB)^3+(DZ)^3.
\]
If all three new entries are integers, then **$D=1$ and $X=Y=0$**.
Thus the starting triple was already integral. This applies to arbitrary
rational coefficients in the displayed equations. It covers the
[quartic construction](Dec27IDGridThird.md) and even excludes using
a rational denominator in its starting pair to try to escape the
obstruction at three. A construction with a third independent offset
has different equations.

The identities and the full statement are checked in
[Lean](Dec28PairJet.lean), namespace `ThreeCubesResearch.PairLift`,
theorem `no_lift`. The shorter theorem `rigid` requires only an
integral solution and the affine equations for its first two entries.

## Clearing the three rational numbers

Write $x=X+DA,\ y=Y+DB,\ z=DZ$. Cubes modulo nine show that
$x\equiv y\equiv z\not\equiv0\bmod 3$. Choose a positive common
denominator $h$ and write $X=r/h,\ Y=s/h,\ D=t/h$. The three
[mixed moment equations](Dec28PairDenominator.lean) give
\[
\begin{aligned}
 r^3+s^3&=3k(h-t)h^2,\\
 xr^2+ys^2&=k(t+3h)(h-t),\\
 (x^2r+y^2s)h^2&=k(t^2+2th+3h^2)(h-t).
\end{aligned}
\]
In all cases [three divides $h-t$](Dec28PairResidue.lean). If
$3\mid h$, use the last equation modulo three. Otherwise the first
equation gives $3\mid r+s$, hence $9\mid r^3+s^3$, giving the claim.
The middle equation now forces $3\mid r,s$, since a sum of two
squares vanishes modulo three only when both entries vanish there.
When $3\mid h$ divide $r,s,t,h$ by three and repeat. Hence it
suffices to consider $3\nmid ht$.

## Descent on the two numerators

Write $r=3aR,\ s=3aS$ with initial $a=1$. Eliminating $k(h-t)$
yields
\[
\begin{aligned}
 a(R^3+S^3)(t+3h)&=h^2(xR^2+yS^2),\\
 (x^2R+y^2S)h^2(t+3h)&=3a(t^2+2th+3h^2)(xR^2+yS^2).
\end{aligned}
\]
The second equation gives $R+S\equiv0\bmod 3$. The first again
forces $3\mid R,S$. Replacing $(a,R,S)$ by $(3a,R/3,S/3)$
preserves both equations. [Descent](Dec28PairPrimitive.lean) gives
$r=s=0$. Consequently $X=Y=0$ and the original constant
equation gives $D=1$.
