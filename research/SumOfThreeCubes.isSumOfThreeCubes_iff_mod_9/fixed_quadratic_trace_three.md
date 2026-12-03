# When the rational third point of a quadratic integral pair is integral at three

Let \(K\) be quadratic and let \(P,\bar P\) be two distinct conjugate integral triples of the same hard level \(3k\), \(3\nmid k\). Choose the primitive integer direction \(V\) of their rational line. At three write them as \(A\pm\sqrt{d}\,3^h V\), absorbing a rational 3-adic unit into \(\sqrt d\). The midpoint \(A\) is integral, \(h\ge0\), and \(v_3(d)\in\{0,1\}\). This follows using the local integer basis \(1,\sqrt d\) at this odd prime, including the split quadratic algebra. Put \(G=\sum V_i^3,\ B=\sum A_iV_i^2\). The rational third point, when affine, is integral at three **if and only if** \(\bar V\) is not a permutation of \((0,1,-1)\) over \(\mathbf F_3\).

In the ramified and split cases, the entries of \(A\) all reduce to \(\sigma\), where \(\sigma=\pm1\) is the residue of \(k\). Indeed the reduction of an integral hard triple in residue degree one has sum zero and product \(\sigma\), which forces precisely \((\sigma,\sigma,\sigma)\). See [the integral reduction lemma](fixed_quadratic_tangent.md).

In the inert case the entries of the midpoint all have the same unit reduction as well, either \(\sigma\) or \(-\sigma\). Write \(\mathbf F_9=\mathbf F_3[i]\), \(i^2=-1\). There are exactly two possible unordered residue triples:
\[
 (\sigma,\sigma,\sigma),\qquad (-\sigma,-\sigma+i,-\sigma-i).
\]
Enumeration uses their sum zero and their product \(\sigma\); scaling by \(\sigma\) reduces it to 729 cases. In the second type \(V\) reduces to the excluded permutation, since the imaginary part of the triple is primitive at three. A finite word of defined reflections in any Fermat directions merely permutes this type and therefore cannot repair its rational trace.

For the general criterion, expand
\[
 F(A+tV)-3k=(t^2-3^{2h}d)(Gt+3B).
\]
If \(G\ne0\) the third parameter is \(-3B/G\), and primitivity of \(V\) makes its 3-adic denominator exactly the denominator of the affine point. If \(\sum V_i\ne0\bmod3\), then \(G\) is a unit. If the sum is zero and all entries are units, all three agree modulo three, so \(G\equiv\pm3\bmod9\). These two cases give integral third points. The only remaining primitive triples reduce to a permutation of \((0,1,-1)\). Then \(9\mid G\), whereas \(B\) is a unit, since the entries of \(A\) all have the same unit residue and \(\sum V_i^2=-1\bmod3\). The affine denominator exponent is exactly \(v_3(G)-1\); if \(G=0\), the third point is at infinity. On \(n=-12\), the Gaussian integral point \((1+i,1+2i,1)\) and its conjugate give the rational third point \((-2/3,-7/3,1)\), attaining the lower exponent one.

## Two directions with global denominator control

For any primitive integer \(V\) satisfying \(F(V)=\pm3\), **any** quadratic integral conjugate pair on a line parallel to \(V\) has a globally integral rational third point. Choose \(U\in\mathbf Z^3\) with \(U\cdot V=1\); then \(\delta=U\cdot P\) is an algebraic integer, and \(R_0=P-\delta V\) is fixed by conjugation and integral. The sum of all three parameters on \(R_0+tV\) is \(-3\sum R_{0,i}V_i^2/F(V)\in\mathbf Z\). Subtracting the integer trace of \(\delta\) proves the assertion, including quadratic rings with half-integral bases.

For \(V=(1,1,-2)\), the conclusion holds when the conjugate pair has integer midpoint \(A=(a,b,c)\) and offsets \(\pm L\sqrt d\,V\), \(L,d\in\mathbf Z\). The common-level condition gives \(a^2+b^2-2c^2=2dL^2\). Hence \(a+b\) is even and the third point \(A+\frac{a+b+4c}{2}V\) is integral. Dropping the midpoint condition can introduce a denominator two.

This second direction also detects which quadratic field could work. For any rational integral terminal \(R=(x,y,z)\) at \(3k\), the other two line parameters satisfy
\[
 -2t^2+(x+y+4z)t+x^2+y^2-2z^2=0 .
\]
Its discriminant is \(D=(x+y+4z)^2+8(x^2+y^2-2z^2)\). Write \(R_i=\sigma+3a_i\), so \(k\equiv\sigma+3\sum a_i\bmod9\). Expansion gives \(3\mid D\) and
\[
 D/3\equiv\sigma(k-\sigma)/3\pmod3 .
\]
Thus \(k\equiv\pm4\bmod9\) forces the quadratic field locally to be \(\mathbf Q_3(\sqrt3)\), and \(k\equiv\pm2\bmod9\) forces \(\mathbf Q_3(\sqrt{-3})\). This forbids a single fixed quadratic field on this one direction. At three the two indicated fields together suffice: for these four classes take \(x=y=\sigma\) and \(z=\sqrt[3]{3k-2\sigma}\in\mathbf Z_3\); when \(k\equiv\pm1\bmod9\), take \(x=y=z=\sqrt[3]k\) and the residual quadratic splits. Its coefficients are integral after dividing by the leading unit \(-2\) in all cases.

Alternatively the **one** fixed quadratic field \(\mathbf Q(\sqrt{-3})\) works locally at three for every hard \(k\) by switching between \(V=(1,1,1)\) and \(V=(1,1,-2)\). Explicit nonproportional integral midpoint seeds \((A,L,V,3k_0)\) are
\[
 ((-5,1,7),5,(1,1,1),-456),\quad
 ((-5,1,1),3,(1,1,1),120),\quad
 ((-5,1,-5),2,(1,1,-2),615).
\]
Here \(k_0\equiv1,4,7\bmod9\), respectively. For any 3-adic unit \(k\), one ratio \(k/k_0\) lies in \(\pm1\bmod9\), hence is a 3-adic unit cube. Scale the corresponding conjugate pair and its integral rational third by its cube root. This is an exact-level local construction. It does not give the same inputs over \(\mathbf Z\) for arbitrary \(k\). For example \(V=(1,1,1)\) on a primitive integral even level has companion discriminant \((x+y+z)^2-4(x^2+y^2+z^2)\). There are two odd entries and one even; after division by four the discriminant is \(2\) or \(3\bmod4\), forcing ramification at two, whereas \(\mathbf Q(\sqrt{-3})\) is unramified there.

[FixedQuadraticTraceAtThree.lean](FixedQuadraticTraceAtThree.lean) checks the finite-field classification, the direction congruences, the exact chord identity, the sharp example, and the global parity cancellation for the second direction. The first direction's integral-lattice argument and the local-field deductions are written proofs. For conjugate pairs at a fixed level in varying fields with bounded ramification, see [the fixed-level pair construction](quadratic_integral_pair_fibers.md). For three rational companions on the second direction see [the earlier residue restriction](cyclic_midpoint_six.md).
