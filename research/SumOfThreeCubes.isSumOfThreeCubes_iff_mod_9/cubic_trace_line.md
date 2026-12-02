# Two necessary variations in a cubic parametrization

Put \(z=At^3+t+c\), \(q=1/A\), \(s=q(z-c)\), and \(d=n-z^3\). Let \(k=\mathbf Q(z)\). Then \(t\) satisfies \(t^3+qt=s\). Consider a family \(x^3+y^3=d\) in \(k(t)\) for which at least one companion lies outside \(k\). At \(n=114\) the generic Fermat curve over \(k\) has rank zero, so this last condition holds automatically. [Degree-two and generic rank argument](quadratic_third_coordinate.md)

Write each companion in the basis \(1,t,t^2\). For every rational noncube \(n\), the companions cannot both belong to \(k+kU\) for any fixed linear or quadratic polynomial \(U\in\mathbf Q[t]\). At 114 the ratio of their two nonconstant basis coefficients is shared, and must be a nonconstant rational function of \(z\). The direction of the line containing the conjugate pairs of companions must also vary with \(z\).

## The conjugate pairs lie on a line at 114

The sum on \(E_d:x^3+y^3=d\) of the three conjugates belongs to \(E_d(k)\). This group is trivial at 114. Its rank vanishes as above. Its torsion, after passage to the cover \(w^3=d\), maps into a finite set of constant points on the Fermat cubic. The associated constant must be fixed by multiplication of both affine coordinates by a primitive cube root of unity. The three fixed points are the boundary flexes, only the origin \([1:-1:0]\) being rational. Consequently the trace of the conjugates is the origin. They are distinct because \([k(t):k]=3\) and at least one companion generates this extension. The chord law through the three points gives a line defined over \(k\). In particular the two coefficient vectors on \(t,t^2\) are proportional over \(k\).

At \(z=\infty\) the extension is totally ramified, and in coordinates \(X=x/z,Y=y/z\) the special fiber is the smooth cubic \(X^3+Y^3=-1\). The limiting intersection of the line with the cubic is three times one rational point: the cubic and the limiting line cannot share a component, and all three conjugates specialize to the same point. The point must be a flex. Its tangent is horizontal, vertical or has slope \(-1\), as seen at the three rational flexes \((0,-1),(-1,0),[1:-1:0]\). The limiting line at infinity itself intersects three different flexes and is excluded.

If the line had constant direction, the same direction would hold after the simultaneous scaling by \(z\). Slope \(-1\) makes \(x+y\in k\); using the sum of cubes shows both companions satisfy a quadratic over \(k\), so they descend. A horizontal or vertical line makes the cube of the other companion lie in \(k\). This would make \(k(t)/k\) a pure cubic extension whose quadratic resolvent is \(k(\sqrt{-3})\). The actual resolvent has discriminant \(-4q^3-27s^2\) with two distinct simple roots, so it is nonconstant.

If the three preimages of \(\theta=\sqrt[3]n\) lie in the real field \(\mathbf Q(\theta)\), the limiting line at \(z=\theta\) is \(x+y=0\). The special fiber consists of the three lines \(x^3+y^3=0\). None of the three unramified sections can meet their common intersection, since cubes of two quantities of positive valuation cannot equal a quantity of valuation one. All three specializations are therefore on the unique real component. If the limiting line were different, its intersections with the other two components would also occur in its specialization cycle. Thus the direction takes the value \(-1\) at the three conjugates of \(\theta\). The degree of the rational direction map is at least three, and at least four if its value at infinity is also \(-1\).

## Fixed directions in the cubic basis

Let \(U\) be a trace-zero generator with minimal polynomial \(U^3+PU=V\), where \(P,V\in k\). Suppose both companions are affine functions of \(U\). Horizontal or vertical directions and the direction of slope \(-1\) are excluded by the pure-cubic and quadratic arguments above, independently of the generic rank. Thus the coefficients \(M,N\) of \(U\) and their cube sum are nonzero. Comparing the quadratic coefficient gives

\[
 x=MU+k_0N^2,\qquad y=NU-k_0M^2,\qquad 3k_0^2MN=P.
\]

Here \(P\ne0\) for the generators below. Put \(g=k_0M\), \(h=k_0N\), and \(R=(P/3)^3=g^3h^3\). Comparing the constant term and eliminating \(h\) gives

\[
 d(k_0g^2)^3=(g^6+R)(Vg^3+R-g^6).
\]

When \(g^6=-R\ne0\), the second factor vanishes only if \(V^2+4R=0\). This identity controls the multiplicities in the argument that follows. The cleared polynomial identities, including the two generator formulas and the discriminant, have separate Lean proofs. The degree and field arguments are written proofs. [Ring identities](CubicTraceLine.lean)

For a rational map of degree \(D>0\), suppose all preimages of six distinct values have multiplicity divisible by three outside a set of at most \(m\) points. The six fibers then have at most \(2D+2m/3\) distinct points. Their ramification contributes at least \(4D-2m/3\), and the full contribution is \(2D-2\) by Riemann–Hurwitz. Thus \(D\le m/3-1\). Equality forces all \(m\) exceptions to lie in these fibers with multiplicity one, and all other preimages in the six fibers to have multiplicity three.

For \(U=t\), one has \(P=q,V=s\). For \(U=t^2+2q/3\), one has \(P=-q^2/3,V=s^2+2q^3/27\). In both cases \(P\) is a nonzero constant. The six values \(g^6=-R\) lie in the extension \(\mathbf Q(\zeta_3,\sqrt{-P/3})\) of degree a power of two. The possible exceptional places are the three zeros of \(d\), the zeros of \(V^2+4R\), and infinity. The latter polynomial has two distinct roots in the first case and three in the second, because in the second case it equals \(s^2(s^2+4q^3/27)\). Thus \(m\le7\) and \(\deg g\le1\). A rational map of degree one would need six exceptional points. None could be a zero of \(d\), since a rational linear fractional transformation preserves residue fields and such a zero has degree three. At most four exceptional points remain. A constant \(g\) is also impossible: the left side of the identity has valuation one modulo three at \(z=\theta\), whereas the nonzero right side is a polynomial of degree at most two and has valuation zero there.

Up to rational rescaling and translation the remaining generators are

\[
 U=t+v(t^2+2q/3),\qquad v\in\mathbf Q^\times.
\]

Writing \(U^3+PU=V\), direct expansion gives

\[
 P=q-q^2v^2/3-3sv,\qquad
 V^2+4(P/3)^3=(s^2+4q^3/27)(1+qv^2-sv^3)^2.
\]

Pass to the rational parameter \(w\) with \(w^2=P/3\), and set \(G=g/w\). Then \(G\) is an odd rational function of \(w\), so it is nonconstant and takes only the values zero or infinity at \(w=0,\infty\). At the six values \(G^6=-1\), all multiplicities away from the exceptional points are divisible by three by the displayed identity. Possible exceptions are the points over the three zeros of \(d\) and the three possible zeros of \(V^2+4R\). Hence \(m\le12\) and \(D=\deg G\le3\).

In degree three, equality forces all twelve exceptional points to be simple preimages. The remaining six units of multiplicity form two triple points, over distinct values. Those two values form a Galois-stable subset of the roots of \(X^6+1\). The only such pair is \(i,-i\), since the other four form a single orbit of degree four. But a point over a zero of \(d\) has degree three or six, so its image among the six values can only be \(i\) or \(-i\). Both are already fully accounted for by the triple points.

In degree at most two, no point over a zero of \(d\) can be a preimage of the six values. If such a point has degree three, its field contains none of the values. If it has degree six, its six conjugates would all map to \(i,-i\), which have at most four preimages in total. Consequently \(m\le6\) and \(D=1\). Oddness requires \(G=bw\) or \(G=b/w\) for a nonzero rational constant \(b\). All six points over the three zeros of \(V^2+4R\) must now map to the six special values. Their three \(w^2=P/3\) values would therefore be proportional to \(1,\zeta_3,\zeta_3^2\), possibly after inversion, so their sum would vanish. The three \(s\)-values are the two roots of \(s^2+4q^3/27\) and \((1+qv^2)/v^3\). The sum of their \(P\)-values is

\[
 3q-q^2v^2-3(1+qv^2)/v^2=-(q^2v^4+3)/v^2\ne0.
\]

This excludes the final case. Since a cubic basis vector with a constant ratio of its linear and quadratic coefficients is spanned by one of the three generators just treated, the common ratio in a section at 114 must vary.

## An exact construction for varying directions

Choose relatively prime \(a,b\in\mathbf Q[z]\), and put \(e=\max(\deg a,\deg b)\). Use the trace-zero generator \(U=a t+b(t^2+2q/3)\). Its depressed coefficients are

\[
 P=q a^2-3sab-q^2b^2/3,\qquad
 V=a^3s+2q^2a^2b/3-qsab^2+(s^2+2q^3/27)b^3.
\]

Here \(P\ne0\), since its binary quadratic in \(a,b\) has nonsquare discriminant \(9s^2+4q^3/3\) in \(k\). Put \(R=(P/3)^3\). To construct a section it is necessary and sufficient, at 114, to find \(a,b,g\), with \(g\in k^\times\), for which

\[
  \frac{(g^6+R)(Vg^3+R-g^6)}{(n-z^3)g^6}
\]

is the cube of a nonzero \(k_0\in k\). Given a cube, set \(M=g/k_0,\ N=P/(3gk_0)\), and take \(x=MU+k_0N^2,\ y=NU-k_0M^2\). The displayed identities give the sum of cubes. Conversely the trace line supplies \(a,b\) by clearing a common denominator in the shared coefficient ratio, and comparing the three coefficients gives the stated condition.

There is a finite degree bound on the search in \(g\) for each \(e\). The direction \(m=M/N=3g^2/P\) is nonconstant at 114. Write \(D=\deg m\). Over the two values \(m=0,\infty\), preimage multiplicities are even away from at most \(2e+2\) points because \(P\) is a polynomial of degree at most \(2e+1\). Over the three values \(m^3=-1\), the preimage multiplicities are divisible by three away from the zeros of \(d\), those of \(V^2+4R\), and infinity. Indeed use

\[
 d k_0^3=h^3(m^3+1)\bigl(V+h^3(1-m^3)\bigr),\qquad h=P/(3g).
\]

At a finite point with \(m^3=-1\), the valuation of \(h\) is half that of \(P\) and hence is nonnegative. Vanishing of the last parenthesis implies \(V^2+4R=0\) there, including the case \(P=0\). The discriminant identity homogenizes to

\[
 V^2+4R=(s^2+4q^3/27)(a^3+qab^2-sb^3)^2.
\]

There are thus at most \(3e+7\) exceptional locations for these three fibers. The five fibers contribute at least \(D-(2e+2)/2+2D-2(3e+7)/3\) to the ramification, out of the total \(2D-2\). It follows that

\[
 \deg m\le 3e+3,\qquad \deg g\le\left\lfloor(5e+4)/2\right\rfloor,
\]

where the second inequality uses \(g^2=mP/3\). In particular the first possible case \(e=1\) needs a rational function \(g\) with numerator and denominator of degree at most four. Its cube criterion is over \(\mathbf Q(z)\); an integral specialization would impose the additional arithmetic conditions on \(A,c\) described in the coefficient sieve. [Coefficient bounds at 114](split_cubic_charts.md)
