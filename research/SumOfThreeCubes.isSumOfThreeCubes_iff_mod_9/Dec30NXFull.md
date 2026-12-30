# Individual cubes at every power of a level divisible by nine

Let \(9\mid n,\ n\ne0\). There is a Zariski dense family of primitive
integral points
\[
 a+b+c=n,\qquad abc=d^3,\qquad d\ne0
\]
for which \(a,b,c\) are each cubes modulo \(n^k\) for every \(k\ge1\)
simultaneously. We use the [same two ratios](Dec30NXToric.md) and
obtain infinitely many negative first ratios each admitting infinitely
many negative second ratios. The remaining issue is again to make one
coordinate ratio a rational cube.

[Lean 4.33.1 checks](Dec30NXFullGrid.lean)
`ThreeCubesResearch.NX.Toric.full_grid` and `full_dense`
with the three standard axioms.

## An integral point

After choosing the sign write \(n=3w\) with \(3\mid w\), \(w\ge3\).
Put
\[
 \begin{aligned}
 f &= w^6-4w^5+2w^4+5w^3-w^2-w+1,\\
 g &= w^4-w^3-3w^2-w+1.
 \end{aligned}
\]
Take
\[
 (a,b,c,d)=
 ((w+1)^2 f^2,\ -g^2 f,\ (w(2-w))^3(w+1)g,\ w(w-2)(w+1)fg).
\]
All entries are nonzero and \(cd<0\), since \(f,g\) have positive
coefficients on shifting the argument by three.
Both \((w+1)f\) and \((w+1)g\) are one modulo \(w^2\).
As \(n\mid w^2\), we get \(a\equiv1\bmod n\), and then
\(b\equiv-1\bmod n\) from the sum. In particular the point is
primitive. [Degree fourteen calculations](Dec30NXFourteen.lean).

Any \(x\equiv1\bmod 3w\) is a cube at all powers of \(3w\).
Start with \(y=1\) and suppose \(x-y^3=3w^{k+1}t,\ y\equiv1\bmod w\).
Replacing \(y\) by \(y+w^{k+1}t\) gains one power of \(w\) since
\(3\mid w\). Now \((3w)^k\mid w^{2k}\) gives the assertion.
This applies to \(a,-b,(w+1)g\). Changing \(a\) by a multiple of
\(na\) preserves this property, by multiplication by an element
congruent to one modulo \(n\). Likewise for \(b,c\). Thus we can
apply the conics with all local conditions intact.
[Lifting and openness](Dec30NXTriLift.lean).

## A second point at level \(3w\)

The same [polynomial search](Dec30NXDuo.md) gave a second identity.
Write
\[
 U=w^3-w^2+2w+1,\quad V=w^4-w^3+2w^2+2w+1,\quad
 W=w^5-w^4+2w^3+w^2+w-1.
\]
Then
\((w^3 U V^2,-V W^2,-U^2 W,wUVW)\)
has level \(3w\) and its first three coordinates multiply to the cube
of the last. Both polynomial identities are checked in
[the same file](Dec30NXFourteen.lean).
