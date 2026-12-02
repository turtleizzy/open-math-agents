# Infinitely many exceptional partners of a fixed rational input

Fix a rational ordinary center on the surface \(x^3+y^3+z^3=n\). Its canonical nodal tangent chart has denominator cubic \(F\), node parameter \(k\), directional derivative \(H_V(U)\), and linear form \(S(s,t)=(3ak-c)s+(bk-3d)t\), where \(a,b,c,d\) are the coefficients of \(F\). For a fixed source parameter \(A=(X,Y)\), put \(V=(s,t)\) and \(U=\lambda A-V\). Whenever \(\lambda\ne0\), the first parameter \(U+V\) represents \(A\), and the second parameter is \(\lambda A-2V\). Substitution gives the plane cubic
\[
 k\lambda^2H_V(A)-2k\lambda H_A(V)+(s^2-kt^2)S(s,t)=0.
\]
It contains \(P=[1:0:0]\) and \(O=[0:3d-bk:3ak-c]\) whenever \(O\) is defined. [Fixed-source identity and marked points](FixedSourceExceptionalFiber.lean)

For each nonzero admissible \(n\), a nonempty Zariski-open set of center and source-parameter pairs has smooth cubic and \(P\) of infinite order over \(\mathbb Q\), with \(O\) as group identity. Rational pairs are dense in this open set. One can fix a suitable center and take any rational source parameter outside a finite set on its chart. For each such fixed input the rational multiples of \(P\) give infinitely many distinct exceptional-compatible partners. Each fiber of the companion map \([\lambda:s:t]\mapsto[\lambda X-2s:\lambda Y-2t]\) is cut out by a line, so the smooth cubic has only finitely many points above any one companion. Remove the finitely many undefined parameters and intersections with \(\lambda=0\).

## An order-thirteen certificate

Take center \((1,2,3)\) of target \(36\), with source parameter \((2,1)\). Its coefficients \((a,b,c,d,k)\) reduce to \((14,1,0,6,14)\) modulo \(17\). On the affine chart \(t=1\), the discriminant in \(\lambda\) is
\[
 D(u)=2u^4-6u^3+2u^2-2u-4\pmod {17}.
\]
The leading coefficient is nonzero and
\[
 (4u^2+2u+6)D+(-u^3-4u^2-u-4)D'=1\pmod {17}.
\]
The homogeneous quartic therefore has four simple geometric roots. Write the cubic as \(L\lambda^2+M\lambda+N\). Where \(L\ne0\), the change \(v=2L\lambda+M\) gives \(v^2=D\). At \(L=0,\ M\ne0\) the derivative with respect to \(\lambda\) is nonzero. If \(L=M=0\), a finite point would require \(N=0\), giving a multiple root of \(D\). The remaining point \([1:0:0]\) is smooth since the linear form \(L=kH_V(A)\) is nonzero. This supplies good reduction.

The reduced origin is \([0:1:11]\). With this origin, \(R+S\) is the third point on the line from \(O\) to the third point on the line from \(R\) to \(S\), with the tangent used for coincident inputs. The certificate starts at \(O\), adds \(P\) thirteen times and returns to \(O\) through thirteen distinct normalized points. It checks both secants at each step, the tangent when required, and that every residual vector is nonzero and represents its claimed point. The directional derivative formula used is half the difference of the cubic at \(R+S\) and \(R-S\), minus the value at \(S\). Thus the order is exactly \(13\). [Finite-field certificate](FixedSourceExceptionalOrder.lean)

Over \(\mathbb Q\), all rational torsion orders divide \(12!\) by Mazur's theorem. The sample satisfies \([12!]P\ne O\), since its good reduction has order \(13\). Over the open parameter space of smooth marked plane cubics the sections \([12!]P\) and \(O\) have closed coincidence locus. Scaling the original center by \(r\ne0\) changes its target to \(r^3n\) and multiplies the five coefficients by \(r^6,r^{11},r^{16},r^{21},r^{10}\), respectively. Replacing \(t\) by \(r^5t\) and \(Y\) by \(r^5Y\) identifies the equations up to the common factor \(r^{16}\) and identifies both marked points projectively. Over the algebraic closure every nonzero target is a scaled copy of \(36\), so each geometric target fiber contains a nonempty open subset with the required section inequality. This open subset is defined over \(\mathbb Q\). Each admissible target has a rational point, and its smooth cubic surface is unirational over \(\mathbb Q\), giving rational density on its product with the parameter line. The elliptic group law, specialization, torsion classification, and unirationality in this argument are external mathematical inputs. [Mazur, Theorem 8](https://www.numdam.org/articles/10.1007/BF02684339/) · [Kollár on cubic unirationality](https://arxiv.org/abs/math/0005146) · [Scaling identities](FixedSourceExceptionalFiber.lean)

## Removing old primes with the first input fixed

Restrict centers further by requiring \(N(V_S)\ne0\), where \(V_S=[3d-bk:3ak-c]\) and \(N(s,t)=s^2-kt^2\). The same example modulo \(17\) satisfies this condition. The companion parameter at \(O\) is \(V_S\). The residual parameter at \(O\) is the value of the chord involution \(I_{V_S}\) at \(A\). This projectivity on the normalization is represented by
\[
 \begin{pmatrix}-(bk+d)&-k(ak+c)\\ak+c&bk+d\end{pmatrix}
 \begin{pmatrix}s_S&kt_S\\t_S&s_S\end{pmatrix}.
\]
Its trace is zero. The second determinant is \(N(V_S)\). Vanishing of the first would give a root of the irreducible cubic of degree at most two since \(F(\pm\sqrt{k},1)=(bk+d)\pm(ak+c)\sqrt{k}\). Thus the matrix induces a nonidentity involution. [Nodal chord parameter](CubicGapExceptionalNodalChord.lean)

The forms \(F\) and \(F\circ I_{V_S}\) have no common geometric projective root. Otherwise irreducibility over \(\mathbb Q\) makes their root triples identical. An involution permuting three elements fixes at least one. Any fixed point of a nonidentity rational projectivity has degree at most two, contrary to irreducibility of \(F\). Exclude primes of the two forms' nonzero resultant, of \(F(V_S)\), and of fixed chart and projectivity coefficients or denominators where needed. At each other prime of the old denominator, a primitive source parameter reduces to \(F(A)=0\). The limiting companion and residual therefore have denominator units. This property holds throughout a \(p\)-adic neighborhood of \(O\).

Let \(p\) run through these finitely many old primes. The product of the groups \(E(\mathbb Q_p)\) is compact. Take a convergent subsequence of multiples of \(P\) with increasing index gaps, then take successive differences. The resulting infinitely many distinct multiples approach the identity simultaneously at all the specified primes. Their companion and ordinary residual are integral at each of those primes. If the old denominator avoids the fixed finite exceptional set, this removes all its prime powers from both points with the first input held fixed. The argument gives no bound on the product of the new prime factors. Whether a prescribed globally least-denominator input belongs to the constructed family remains open.

## Four independent rational motions with the first input held fixed

The level cubic splits into the three directions \(V=[1:0],[x^2y^2z:1],[-y^2z^4:x]\) over the rational center \((x,y,z)\). For \(V=(s,t)\) put \(T(V)=(kt,s)\), \(B=H_{TV}(V)\), and define \(W_1=TV,\ W_2=2BV-3F(V)TV\). Both lie on the null conic \(H_V(W)=0\). For either \(W\), put \(e=\det(W,V),\ q=\det(W,A)\). Then \([e:qs:qt]\) lies on the fixed-source elliptic cubic whenever the triple is nonzero. Indeed \(eA-qV=\det(A,V)W\), so the cubic evaluated there equals \(kq\det(A,V)^2H_V(W)-q^3\,\mathrm{level}(V)\). These formulas give six rational sections. [Split level](CubicGapExceptionalSplitLevel.lean) · [Section identities](FixedSourceExceptionalSections.lean)

Use the four sections \(P,\ W_1[1:0],\ W_2[1:0],\ W_1[x^2y^2z:1]\), writing \(W_j[V]\) for the associated point \([e:qs:qt]\). At the above sample center and source, the following rows give the discrete logarithms of their reductions after applying the indicated multiplier. The generator of each cyclic group of order thirteen is the multiple of \(P\) in the first column.

| Prime | Multiplier | First | Second | Third | Fourth |
|---|---:|---:|---:|---:|---:|
| 13 | 1 | 1 | 8 | 0 | 12 |
| 17 | 2 | 1 | 12 | 4 | 7 |
| 31 | 3 | 1 | 12 | 5 | 5 |
| 53 | 4 | 1 | 6 | 0 | 1 |

The determinant of the logarithm matrix is \(-38\equiv1\bmod 13\). Lean checks the entire thirteen-point addition cycle and the four multiples at each prime, the equality of the coefficients with the source chart, and the nonzero determinant. Separate certificates check that the branch quartic has four simple geometric roots at each of these primes and at \(11\), by explicit Bézout identities and nonzero leading coefficients. There are exactly \(18\) normalized projective points modulo \(11\). The standard injection of rational prime-to-\(11\) torsion into this good reduction excludes rational \(13\)-torsion on the sample. Any nonzero integral relation can therefore be divided by the largest common power of \(13\) in its coefficients. The four characters would send its resulting nonzero coefficient vector modulo \(13\) to zero, contradicting the determinant. This proves independence over the integers. The chord description of the group law and its behavior under good reduction are the classical elliptic-curve inputs to this deduction. [Reduction characters](FixedSourceExceptionalRank.lean) · [Smoothness and torsion certificate](FixedSourceExceptionalGoodReduction.lean)

For this fixed input, integer combinations of the four marked points realize all \(13^4\) combinations of the four indicated local values. Every combination has infinitely many rational points, by adding arbitrary multiples of thirteen times the first section. This is exact simultaneous control at four particular places. The denominator of the resulting chord may acquire other prime factors.

The four sections are independent over the geometric function field of the target-\(36\) center and parameter space. A global integral relation would specialize at the smooth sample to an integral relation between the four displayed points. Scaling a center by \(r\) identifies the six sections individually under the coordinate change above. In particular \(W_1[V]\) is carried to the corresponding point with identical coordinates after the change and \(W_2[V]\) gains the common scalar \(r^6\) when the direction representatives are held fixed under that change. The rescaling of the representatives for the three directions is itself projective. Consequently every nonzero target has these same four independent sections over the geometric function field, and over the rational function field of its center and parameter space. [Section scaling](FixedSourceExceptionalSectionScaling.lean)

For every nonzero admissible target, a dominating rational parametrization of the center surface times the source line pulls these sections back to a rational parameter space. Field extension preserves their independence. Néron's specialization theorem supplies a Hilbert subset of the rational parameter space on which the sections remain independent. Its image gives a Zariski-dense set of rational center and first-input pairs on the original target. This conclusion does not assert that every rational pair in a Zariski open has rank four. A prescribed globally least-denominator point may lie outside these families, and the new denominators have no known upper bound. [Néron, Chapter IV, Theorem 6](https://www.numdam.org/article/BSMF_1952__80__101_0.pdf#page=56) · [Unirational parametrization](https://arxiv.org/abs/math/0005146)
