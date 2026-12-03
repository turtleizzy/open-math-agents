# A forward decrease when a supplied coordinate passes a quartic test

Let \(n\) be a fixed nonzero cubefree noncube. Suppose the **given** rational point \(P=(a,b,c)/d\) has \(d>1\), \(a^3+b^3+c^3=nd^3\) and \(\gcd(c,d)=1\). Test for rational roots of
\[
                   d t^4+2c t^3-2nd t-nc=0.
\]
For every fixed \(m\ge1\), if \(d=mq\) with \(q\) a sufficiently large prime and a root exists, the given point has a distinct rational tangent center \(Q\) on its level satisfying
\[
            D(Q)\le\frac{d+3|n|m^4}{2}<d .
\]
For a prime input take \(m=1\). The statement starts from \(P\) and requires its quartic to pass. One can test each coordinate whose reduced denominator equals \(d\). Only \(O_n(X^{1/3})\) distinct prime denominators at most \(X\) can pass on any of these three choices. Reduction to a cubefree target is sufficient for the original existence conjecture, since scaling an integral triple by an integer scales its target by the cube of that integer. [Forward ratio map and earlier denominator formula](fiber_ratio_tangent_contraction.md)

At level 114 the triple $(55956937,-14232281,-55648340)/2$ fails the rational-root test in all three coordinate positions, including the position whose affine coordinate is an integer. The homogenized quartics have no projective roots modulo 5, 5 and 7, respectively. A primitive numerator-denominator pair of a rational root would give such a projective root. This rules out this inverse-tangent construction at the supplied point. [Lean certificate for the three coordinates](HalfPointInverseRatio.lean)

## Constructing the center and controlling its denominator

Write \(t=r/e\) in lowest terms with \(e>0\). Put
\[
 f=ne^3-2r^3,\quad B=ne^3+r^3,\quad j=2ne^3-r^3,\quad
 \delta=\gcd(f,rj)>0 .
\]
Here \(B\ne0\) as \(n\) is a noncube. The quartic condition rules out \(f=0\), as \(n\ne0\). It gives \(c/d=-rj/(ef)\), and \(\gcd(rj,e)=1\). Consequently \(d=e|f|/\delta\). In particular \(e\mid d\). A rational point of the same level is
\[
                   Q=\left(\frac{af}{dB},\frac{bf}{dB},\frac re\right).
\]
The line \(QP\) is tangent at \(Q\). Indeed the ratio tangent map at \(Q\) scales the first two coordinates by \(B/f\) and gives third coordinate \(-rj/(ef)\). Its surface and tangent identities also follow from the two elementary polynomial identities
\[
 (ne^3) f^3+(rj)^3=B^3(ne^3-r^3),\qquad
 B(ne^3-r^3)-r^3j=ne^3 f .
\]
The points are distinct since a fixed distinguished coordinate of this rational map is zero or a cube root of \(n\), and \(c/d\) has denominator greater than one.

The cubefree assumption gives \(\delta\mid B\). At \(p\mid r\), one has \(p\nmid e\) and \(v_p(n)<3v_p(r)\), so \(v_p(f)=v_p(B)=v_p(n)\). At \(p\nmid r\), the \(p\)-part of \(\delta\) divides \(j-f=B\). Also \(\delta\mid 3n^2\): the identity
\[
 3(ne^3)^2=(3ne^3-2r^3)f+4r^2(rj)
\]
gives the divisibility after using \(\gcd(\delta,e)=1\). Thus \(e|B|/\delta\) clears all three coordinates of \(Q\), and
\[
 \frac{D(Q)}d\le \frac{|B|}{|f|},\qquad
 D(Q)\le\frac d2+\frac{3|n|e^4}{2\delta}.
\]
The second estimate uses \(2B=3ne^3-f\). The first gives a strict decrease at any denominator if \(t^3(t^3-2n)>0\). The center, tangent identity, bounded content and real inequality have kernel certificates. [PrescribedInverseRatio.lean](PrescribedInverseRatio.lean)

## Large prime factors

If \(d=mq\) with \(m\) fixed, a root for which \(q\mid e\) would give \(|f|\le3n^2m\), since \(d/e\le m\). The bounded nonzero values of \(ne^3-2r^3\) are attained at only finitely many primitive pairs by Thue's theorem if \(n/2\) is a noncube. If \(n/2\) is a rational cube, factor the difference of cubes after a fixed denominator clearing. Its nonzero integral linear factor is bounded below in absolute value by one, and the other quadratic factor bounds a positive constant times \(e^2\). Thus again only finitely many \(e\) occur. For all remaining prime factors \(q\), the root denominator divides \(m\) and the asserted estimate follows.

In particular all sufficiently large prime \(d=q\) force \(e=1\). To test a given input, for each positive divisor \(\delta\) of \(3n^2\) check whether \((n\pm q\delta)/2\) is an integer cube \(r^3\), then check the quartic against the supplied numerator \(c\). The finite exceptional prime list can be found by solving the bounded Thue equations. At fixed \(n\), the resulting \(|r|\ll_n X^{1/3}\) for \(q\le X\), and each \(r\) and divisor allow at most two \(q\).

There is also a criterion with a varying cofactor. For any fixed \(\eta>0\) and all sufficiently large \(d\), if \(q\mid d\) is prime and \(q>d^{3/4+\eta}\), then every passing root gives
\[
                     D(Q)\le d/2+O_n(d^{1-4\eta}) .
\]
Indeed for each \(\epsilon>0\), Roth's theorem at the real cube root of \(n/2\) yields \(|f|\gg_{n,\epsilon}e^{1-\epsilon}\) when this root is irrational. Away from a fixed neighborhood of the root one even has \(|f|\gg_n e^3\). The rational-root case has the elementary \(e^2\) bound above. Thus \(d\gg_{n,\epsilon} e^{2-\epsilon}\), precluding \(q\mid e\) for large \(d\). It follows that \(e\mid d/q\) and \(e^4<d^{1-4\eta}\). This version uses an ineffective threshold. [Roth, Rational approximations to algebraic numbers](https://doi.org/10.1112/S0025579300000644)

## An unconditional supply of inputs with a smaller prime center

For every admissible cubefree noncube \(n\), there are infinitely many actual passing inputs with \(D(Q)\asymp_n D(P)^{1/4}\), where \(D(Q)\) is prime and can be placed in any chosen reduced progression. The comparison constants may also depend on the progression and the chosen sector. Take the usual prime-denominator tangent centers \(Q=(A,B_0,r)/e\) with exact prime \(e\) and all three numerators prime to \(e\). On the fixed prime-producing tangent chart choose a compact real sector away from the poles and from \(n-2(r/e)^3=0\). Such a sector exists since the varying third coordinate is nonconstant (a geometrically irreducible tangent cubic spanning its plane cannot lie in another constant-coordinate plane). The translated binary cubic prime theorem still supplies the prime values there. Consequently \(|f|\asymp e^3\) and \(\delta\mid3n^2\). Apply the tangent map to \(Q\) to construct \(P\). Its homogeneous coordinates are \((AB,B_0B,-rj,ef)\). Since \(\delta\mid B\) and \(\gcd(rj,e)=1\), the exact denominator of the third coordinate and the exact common denominator both equal \(e|f|/\delta\asymp e^4\). The inverse quartic at \(P\) recovers this smaller \(Q\). This supply concerns composite input denominators and does not establish that a prescribed least-denominator point passes the quartic. [Prime progression and center](prime_progressions_uniform.md) · [Prime theorem on fixed real sectors](prescribed_tangent_chord_descent.md)

## Exactly when a fixed rational chart supplies infinitely many passing coordinates

Let \(n\) be any nonzero noncube, with no cubefree assumption in this section. Suppose \((x(s),y(s),z(s))\) parametrizes a rational curve on \(X_n\) over \(\mathbb Q\), with \(z\) nonconstant. There are infinitely many rational \(s\) admitting a rational solution of \(g(t)=z(s)\) if and only if there is an identity \(g(t(s))=z(s)\) for some \(t(s)\in\mathbb Q(s)\). Such a rational function is unique, and accounts for all but finitely many rational passing pairs. In particular its degree forces \(4\mid\deg z\). Equivalently, the entire moving triple is obtained generically from the preceding ratio-tangent map applied to a rational moving center. This explains why testing infinitely many points on another fixed tangent chart cannot replace constructing a section. The finite exceptional points can still yield individual descent steps.

To see this, let \(K\) be the normalization of the projective curve \(w^3=n-z(s)^3\). It is geometrically integral, since a cube in \(\overline{\mathbb Q}(s)\) would give a nonconstant map \(\mathbb P^1\to E_n:w^3+z^3=n\). The curve \(K\) maps nonconstantly over \(\mathbb Q\) to both \(E_n\) and \(E_1:u^3+v^3=1\), the second map being \((u,v)=(x(s)/w,y(s)/w)\). It cannot be constant, since the deck transformation multiplies both affine coordinates by a primitive cube root and an affine point on \(E_1\) has a nonzero coordinate.

The elliptic curves \(E_n\) and \(E_1\), with boundary origin \((1:-1:0)\), are not \(\mathbb Q\)-isogenous. Over \(L=\mathbb Q(\zeta_3,\sqrt[3]{n})\), scaling both affine coordinates identifies the curves. The cubic extension over \(\mathbb Q(\zeta_3)\) is nontrivial, and its generator acts on this identification by a nonidentity automorphism of order three. Every geometric endomorphism of \(E_1\) is defined over \(\mathbb Q(\zeta_3)\), since the visible order-three automorphism generates the maximal order \(\mathbb Z[\zeta_3]\) in the endomorphism algebra. A nonzero rational isogeny composed with the identification would therefore yield a nonzero endomorphism fixed under postcomposition by that order-three automorphism, which is impossible. If \(K\) had genus one, the induced morphisms of its Jacobian would give isogenies to both curves. Thus its genus is at least two.

Let \(b\) count the geometric sites over the three values \(z^3=n\) where the multiplicity of \(z(s)-\sqrt[3]{n}\), using the relevant root, is prime to three. Poles of \(z(s)\) contribute no ramification to \(K\). The three conjugate target values contribute equally, so \(3\mid b\). Riemann–Hurwitz for \(K\to\mathbb P^1_s\) gives \(g(K)=b-2\). In particular \(b\ge6\). The degree-four map \(g:\mathbb P^1_t\to\mathbb P^1_z\) has exactly the three branch values \(z^3=n\), each with one triple and one simple preimage. Indeed its derivative numerator is \(-2(n+t^3)^2\), and the identity
\[
 (t^4-2nt)^3-n(n-2t^3)^3=(t^3-n)(n+t^3)^3
\]
also locates both preimages. A base change of local multiplicity \(e\) over one of these values preserves this order-three inertia precisely when \(3\nmid e\). If the degree-four pullback \(g(t)=z(s)\) is geometrically integral, its normalization therefore has genus \(b-3\ge3\) and only finitely many rational points by Faltings. [Faltings, Satz 7](https://math.uchicago.edu/~drinfeld/Deligne%27s_conjecture_Manin_conf/Faltings_argument/Faltings.pdf#page=17)

The geometric monodromy of \(g\) is \(A_4\). It is transitive, generated by three-cycles, and no proper subgroup of \(A_4\) with order divisible by three is transitive on four letters. For the pulled-back quartic \(t^4+2zt^3-2nt-nz\), the usual cubic resolvent on the three pair partitions is
\[
                            Y^3-4n(n-z^3).
\]
Its coefficients follow by taking \(r_1r_2+r_3r_4,\ r_1r_3+r_2r_4,\ r_1r_4+r_2r_3\) for the quartic roots \(r_i\). It remains irreducible over \(\overline{\mathbb Q}(s)\), by geometric integrality of \(K\). The pulled-back monodromy thus acts transitively on three pair partitions, so has order divisible by three. If the quartic is geometrically reducible, its subgroup in \(A_4\) must be cyclic of order three. It fixes exactly one quartic root, which descends to \(\mathbb Q(s)\) by uniqueness. The other three roots define a geometrically integral component with function field equal over \(\overline{\mathbb Q}\) to the splitting field of the cubic resolvent. That field is the function field of \(K\), of genus at least four. Faltings again makes its rational points finite. The derivative, branch identity and resolvent coefficient calculation are checked in the accompanying Lean module; the curve and isogeny deductions are on paper.
