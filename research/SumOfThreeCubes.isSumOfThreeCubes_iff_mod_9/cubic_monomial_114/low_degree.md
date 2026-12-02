# Minimum-degree maps for a noncube target

Let \(n\in\mathbf Q^*\) be a noncube and \(H=at^3+c\), \(a\ne0\). Both Picard quotients in the [family obstruction](README.md) have a quartic model with a rational simple root \(s\), three roots conjugate over an irreducible cubic field, and a unique double branch exponent at infinity. Consider a nonconstant \(\mathbf Q\)-morphism to the Fermat cubic \(E_1\) which intertwines the order-three rotations, possibly with the sign reversed. Its degree is a multiple of nine. The degree-nine case requires \(n=2c^3\), with \(a/(6c)\) a nonzero rational cube. In that case the second quotient gives an explicit degree-nine map and the classical integral family after scaling.

## Dividing out an isogeny

Use the rotation on \(E_1\) that scales the two affine coordinates together. Its branch values on the quotient line are the zeros of \(z^3+1\), with \(z=X/Y\). Exactly one branch value is rational. On the source quotient line each branch value of the cyclic Picard cover has field of definition either \(\mathbf Q\) or cubic over \(\mathbf Q\). All consequently map to the rational branch value \(-1\). Above the other two target branch values, every ramification index of the induced rational function \(R(u)\) is divisible by three. This follows by comparing ramification indices in the commutative square of cyclic covers, since the source cyclic map is unramified there.

It follows over \(\mathbf Q(\zeta)\) that
\[
 \frac{R+\zeta}{-\zeta(R+\zeta^2)}
\]
is a constant times a cube of a rational function. At the rational branch point \(s\) it equals 1, so the constant is a cube. This is the Kummer function for the 3-isogeny from the split cubic \(E':W^3=R(1-R)\) to \(E_1\). In Weierstrass form the curves are \(Y^2=X^3+16\) and \(Y^2=X^3-432\), with the usual rational isogeny from the first to the second. Thus the original map lifts through \(E'\). Choose the lift sending the rational ramification point over \(s\) to the origin of \(E'\) over the rational flex of \(E_1\). Such a lift is unique because the kernel acts freely on the fibres, and it descends to \(\mathbf Q\) and intertwines the rotations since both actions preserve that chosen point.

The three branch values of \(E'\) are \(0,1,\infty\), all rational, each with cube-root exponent 1. For the lifted rational function of degree \(m\), all three conjugate source branch points go to the same target value with the same multiplicity modulo 3. Together they contribute 0 modulo 3 to every target branch fibre. In each fibre the nonbranch source points also contribute 0 modulo 3. Only the two rational source branch points are left. One of the three fibres receives neither, hence \(m\equiv0\bmod3\). Degree upstairs equals the degree on the quotient lines, since the vertical covers both have degree three. Restoring the isogeny gives the asserted divisibility by nine.

## The degree-nine case

Take \(m=3\). For reversed exponent the conjugate orbit would require multiplicity at least two at each of its three points, exceeding the fibre degree. For direct exponent the orbit fills one fibre, and the remaining simple point \(s\) and double point at infinity fill another. The last fibre consists of a single rational triple point \(b\), which must be finite. Permuting \(0,1,\infty\) introduces only an overall cube in \(R(1-R)\) up to rational coordinate change. Arrange the orbit above zero, \(s,\infty\) above one, and \(b\) above infinity. With \(P\) the monic cubic of the orbit, the rational function must be
\[
 R=P(u)/(u-b)^3 .
\]
Its value 1 at infinity fixes the leading coefficient. The zero of \(R-1\) of order exactly two at infinity forces \(P(u)-(u-b)^3\) to be linear, with its zero at \(s\).

On \(D_1\), \(P=u^3-n\). Comparison of the quadratic coefficients gives \(b=0\), leaving the constant \(-n\), which fails the specified fibre. On the reciprocal \(D_2\), take \(s=0\) and
\[
 P(x)=\frac{n x^3-(1+cx)^3}{n-c^3}.
\]
The quadratic term and evaluation at zero give \(b(n-c^3)=c^2\) and \(b^3(n-c^3)=1\). These imply \((n-c^3)^2=c^6\), or \(n=2c^3\).

Conversely if \(n=2c^3\), put \(V=(cx-1)^3\) and \(R=(V-6cx)/V\). On the reciprocal quartic \(a^2y^3=x(2c^3x^3-(1+cx)^3)\) one has
\[
 R(1-R)=6ca^2\,y^3/(cx-1)^6 .
\]
A lift to \(E'\) exists exactly when \(6ca^2\) is a rational cube. For necessity the ratio of the two functions whose cubes appear here has constant cube and hence is a rational constant, since the smooth geometrically connected source has a rational point. The twist condition is \(a/(6c)\in\mathbf Q^{*3}\). The symbolic coefficient implication and explicit map are checked in [CubicThirdMonomial.lean](../CubicThirdMonomial.lean). Writing \(a=6cs^3\), the actual companion coordinates are
\[
  x(t)=c-6c(st)^3,\qquad y(t)=-6c(st)^2,\qquad H(t)=c+6c(st)^3 .
\]
All three are integral if \(c\) and \(st\) are integers.

## Reversed exponent at the next possible degree

For \(m=6\) with reversed exponent the cubic orbit already consumes an entire fibre, with profile \((2,2,2)\). The two remaining ramification exponents are 2 and 1. They must lie above one common other branch value, since each fibre has degree 0 modulo 3. Its least-ramified profile is \((3,2,1)\), and the third fibre's least-ramified profile is \((3,3)\). These three profiles account for \(3+3+4=10=2m-2\) units of ramification. Any further coincidence is excluded by Riemann–Hurwitz.

There are no transitive permutations with these three profiles and product one. Label the two three-cycles of the order-three permutation as two triangles. The matching supplied by the fixed-point-free involution of profile \((2,2,2)\) has either one or three edges between the triangles. With a single cross edge its product with the triangle rotations has profile \((4,1,1)\). With three cross edges the matching identifies the triangles by a bijection that either preserves rotation order or reverses it, giving respectively \((6)\) or \((2,2,2)\). Thus \((3,2,1)\) is impossible. For other target classes the first open equivariant case has degree at least 18 to \(E_1\) and direct exponent at that degree. This degree bound concerns maps from a single Picard quotient.
