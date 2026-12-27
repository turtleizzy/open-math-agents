# A variable denominator in the sextic section

Choose integers \(v,h,k\) with \(\gcd(v,k)=1\), \(3\nmid vk\), and \(k\mid h^3-v^3\). Define
\[
 \begin{aligned}
 U&=vk,\quad J=h^2+hk+k^2,\quad M=(v+k)^3-2k^3+3vkh,\\
 kg&=hJ-v((v+k)^2+2hk),\\
 D&=(vh+vk+k^2)g+3UJ .
 \end{aligned}
\]
The condition on the cubes ensures that \(g\) is integral. Suppose \(M=n b^3\), \(nbD\ne0\). The [polynomial identity](Dec27CurveHom.lean) gives
\[
 x=\frac{P}{3bD},\qquad y=\frac{9UM-P}{3bD},\qquad z=\frac{Mg}{bD}
\]
of level \(n\), where \(P\) is defined in the same file.

[Lean's exact test](Dec27CurveTest.lean) says all three coordinates are integers if and only if there exist integers \(e,S,z\) with
\[
 D=eb^2,\qquad eS=3nU,\qquad ez=ng,\qquad 3\mid e-gz^2.
\]
For example \(v=4,\ h=2,\ k=7,\ b=1\) give \(g=-66,\ D=18,\ M=813\). The test uses \(S=3794,\ z=-2981\) and the representation is
\(2959^3+835^3+(-2981)^3=813\).

The proof uses \(S=x+y\) and \(e=3U(x^2-xy+y^2)+gz^2\).
In the reverse direction \(Q=x^2-xy+y^2\) has \(UQ\) integral by the congruence.
Also \(3Mx\) is an integer linear combination of \(z,S\), so
\((3M)^2Q\) is integral. Coprimality of \(U,3M\) implies \(Q\) is integral.
Then \(3(x-y)^2=4Q-S^2\) gives \(x-y\) integral with the right parity.
[Lean scale argument](Dec27CurveScale.lean)

This result tests membership in one family. The [twist restrictions](Dec27IDMenu.md) explain why a fixed family of twists can miss individual triples.
