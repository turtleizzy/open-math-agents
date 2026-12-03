# An effective search across every index and every marked radial plane

Fix a nonzero integer \(n\). There are effectively finitely many pairs \((P,Q)\) on all smooth rational radial flex planes of \(x^3+y^3+z^3=n\) for which \(P\) is rational and nontorsion and \(Q=[m]P\) is integral for some integer \(|m|\ge2\). This includes rational sources of arbitrarily unrestricted denominator in the search. In particular a fixed target has only finitely many integral points obtainable by a nontrivial integer multiplication from another rational point on the same marked radial plane. Negation and the three possible marked flexes give finite symmetries.

The proof combines an archimedean separation of torsion points with David's theorem on elliptic logarithms. The separation bounds the height of an initially unknown point in terms of the index, before using logarithms to bound the index itself. The result is a paper theorem. The divisor criterion for doubles and part of the coordinate arithmetic have separate Lean proofs. [Fixed-index computation](radial_integral_multiple_parameters.md) · [Lean denominator certificate](RadialIntegralHalfParameters.lean)

## A rational quotient of the fixed elliptic curve

Write \(S=x+y,\ W=x-y\), and \(r=1-SW^2/n\). On choosing a sixth root to identify the radial Mordell curve with \(E:y^2=x^3+1\), its rational mark becomes \(U\in E(\overline{\mathbb Q})\) with
\[
 u=\pi(U)=r(P)\in\mathbb Q,\qquad
 \pi(X,Y)=-\frac{1+4/X^3}{3}.
\]
The rational map \(\pi\) has degree six and is the quotient by the six origin-preserving automorphisms of \(E\). Thus \([\mathbb Q(U):\mathbb Q]\le6\). Let \(v=\pi([m]U)=r(Q)\). Integrality gives \(nv=n-S_QW_Q^2\in\mathbb Z\); in particular
\[
 h(v)\le \log |n|+\log^+ |v|.
\]
Both \(u\) and \(v\) are finite. Their preimages at infinity are the two torsion points \(T=(0,1)\) and \(-T\), each of order three. Here \(h\) is absolute logarithmic Weil height, and \(\log^+|v|=\log\max(1,|v|)\). [Radial coordinate identities](radial_third_cofactors.md)

For an absolute effective \(C\), uniformly on the fixed curve,
\[
 |h(\pi(V))-6\widehat h(V)|\le C .
\]
Indeed the transformation from \(X(V)^3\) to \(\pi(V)\) is fixed fractional linear and \(h(X(V))=2\widehat h(V)+O(1)\). This includes torsion points, using projective heights. An explicit bound also follows by telescoping the fixed rational duplication map. In particular \(h(\pi(Z))\le C\) for all torsion \(Z\). There is a positive effective absolute lower bound for \(\widehat h(U)\) at nontorsion points with \(\pi(U)\in\mathbb Q\). For effectivity, enumerate the finitely many rational \(u\) with \(h(u)\le C+6\). Iterate the induced duplication map. A torsion parameter is preperiodic; every nontorsion parameter eventually exceeds this height cutoff, yielding an explicit positive lower bound by the displayed inequality. Above the cutoff the lower bound is immediate.

## Saving one degree at an archimedean pole

Take \(m\ge2\) prime to three. The \(2m^2\) geometric points in \([m]^{-1}(\{T,-T\})\) include \(T,-T\) since \(m\) is a unit modulo three. The remaining points have trivial stabilizer under the six automorphisms. Indeed negation fixes only two-torsion and the origin, while the order-three automorphism \((X,Y)\mapsto(\zeta X,Y)\) fixes precisely the origin and \(\pm T\); a nontrivial stabilizer contains an element of order two or three. Thus the images of the remaining points comprise exactly \((m^2-1)/3\) distinct finite values. This set is Galois stable. Each of its members has algebraic degree at most \((m^2-1)/3\), and the remaining value \(\infty\) of degree one satisfies the same bound for \(m\ge2\).

Use the Euclidean distance on \(E(\mathbb C)=\mathbb C/\Lambda\), and chordal distance \(\delta\) on the Riemann sphere. For sufficiently large \(|v|\), the point \([m]U\) lies within distance \(C_1|v|^{-1/3}\) of \(T\) or \(-T\), since these are the only poles of \(\pi\) and their order is three. Lifting the displacement on the torus gives some point \(Z\) above that torsion point with
\[
 \operatorname{dist}(U,Z)\le C_1 |v|^{-1/3}/m .
\]
The fixed holomorphic map \(\pi\) to the sphere is Lipschitz between these metrics by compactness and bounded derivative. With \(\alpha=\pi(Z)\) we obtain \(\delta(u,\alpha)\le C_2 |v|^{-1/3}/m\). These fixed analytic constants are effective. For example one can bound the elliptic map and its derivative in the fixed finite coordinate charts of the smooth complex projective cubic with the norm of its invariant differential as the flat metric. The pole estimate follows in the local coordinate \(X\) at \(T,-T\), where the invariant differential has a nonzero coefficient.

For rational \(u\ne\alpha\) and \(d=[\mathbb Q(\alpha):\mathbb Q]\), Liouville's inequality in projective coordinates gives
\[
 -\log\delta(u,\alpha)\le d\big(h(u)+h(\alpha)+\log 2\big).
\]
For finite \(\alpha\), this follows by evaluating its primitive homogeneous minimal polynomial on a coprime integer pair for \(u\) and using the product over all conjugates. Each chordal distance is at most one. The assertion at infinity also follows from the integer denominator of \(u\). Equality \(u=\alpha\) would force \(U\) to be torsion because the fibers are automorphism orbits.

With \(3d\le m^2-1\) and bounded \(h(\alpha)\), these inequalities give
\[
 h(v)\le \log |n|+(m^2-1)(h(u)+C_3)+C_4 .
\]
Increase \(C_4\) to include bounded \(|v|\). On the other hand \(h(v)\ge m^2(h(u)-C)-C\) by the fixed height comparison. Subtracting gives the preliminary effective estimate
\[
 h(u)\ll m^2+\log(2|n|).
\]
The coefficient \(m^2-1\) suffices here. Bounding the pole degree by \(m^2/3\) would lose this conclusion.

## Bounding the index by an elliptic logarithm

When \(|v|\) is large take the nearer \(T'\in\{T,-T\}\). The elliptic logarithm of \([m]U-T'\), taken in the fixed centered fundamental domain, has absolute value \(\ll |v|^{-1/3}\). It is nonzero. Apply David's lower bound to the algebraic points \(U,T'\) with coefficients \(m,-1\) and the two period coefficients. The coefficients of the periods are \(O(m)\) because the two chosen logarithms start in a fixed fundamental parallelogram. All points lie in a field of degree at most six and \(T'\) is rational of canonical height zero. With \(H=\max(1,\widehat h(U))\), the resulting bound is
\[
 \log^+|v|\ll H\,(\log(2+H))^6\log(2m)\log\log(3m).
\]
The constants are effective and independent of the plane, target, source and index. This is the case of two algebraic logarithms in Theorem 4.2, with the bounded-degree specialization and period-coefficient estimate explicitly written after it. [David's original theorem](https://smf.emath.fr/system/files/filepdf/MSMF_1995_2_62__1_0.pdf) · [Bosser–Surroca, Theorem 4.2 and (9)](https://arxiv.org/pdf/1208.2693#page=6)

Since \(H\ll\widehat h(U)\) by the positive height floor, compare this with \(6m^2\widehat h(U)\le h(v)+C\) and use the preliminary bound for \(h(u)\). For \(L=\log(2|n|)\) we obtain
\[
 m^2 \ll L+\big(\log(2+m^2+L)\big)^6\log(2m)\log\log(3m).
\]
This is an effective bound on \(m\) depending only on \(n\). More precisely \(m\ll\sqrt{L}+1\) with an effective absolute constant: if \(m^2\) is larger than a sufficiently large constant times \(L\), the second term is bounded by a fixed power of \(\log(2m)\), forcing \(m\) below an absolute bound. The constants from elliptic logarithms are too large for this inequality alone to serve as a practical small-index cutoff.

Finally, if \(3\mid m\), first enumerate \(Q\) by the fixed-index-three method, using that \(Q=[3]([m/3]P)\). For each such \(Q\), the positive height floor bounds \(m^2\le \widehat h(Q)/c\) after identification with the constant curve. For cubefree \(n\) that branch is empty. For every remaining bounded index the explicit rational quotient or division-polynomial calculation enumerates the marks and their preimages. This completes the effective finite procedure. It leaves open integral points that are primitive on every marked radial plane. [All fixed indices](radial_integral_multiple_parameters.md) · [Cubefree tripling exclusion](radial_integral_triple_exclusion.md)
