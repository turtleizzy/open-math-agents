# Minimum field degree for integral tangent lines on the hard levels

Let \(n=3k\) with \(3\nmid k\), and let \(F(X)=X_1^3+X_2^3+X_3^3\). If a number field \(K\) admits any integral point on \(F=n\) on a tangent plane at infinity, then **every** prime of \(K\) above three has ramification index divisible by three. In particular \(3\mid[K:\mathbf Q]\). This applies to all integral output points, even when the coefficients and parameter in their tangent formula have arbitrary denominators.

The restriction is sharp. In the one cubic field \(\mathbf Q(\theta)\), \(\theta^3=2\), the following tangent-line outputs are integral. For even \(k\) use \((k/2+1,k/2-1,-k\theta/2)\); for odd \(k\) use \(((k+1)\theta^2/2,(k-1)\theta^2/2,-k)\). Both yield \(F=3k\) by expansion. The prime three is totally ramified, since \((T-1)^3-2\) is Eisenstein at three.

## Reduction at three

Work over a finite extension of \(\mathbf Q_3\) with uniformizer \(\pi\) and \(e=v_\pi(3)\) not divisible by three. For an integral triple \(A=(a,b,c)\), set \(S=a+b+c,\ Q=ab+bc+ca\). If \(F(A)=3k\) with \(k\) integral, then
\[
 S^3=3(k+SQ-abc).
\]
Thus \(3v_\pi(S)\ge e\), and the inequality is strict whenever \(S\ne0\). Over the residue field the entries add to zero and their product equals \(\bar k\). An integral point at a hard level has three unit coordinates. A primitive Fermat boundary point has exactly one coordinate vanishing modulo \(\pi\). After permutation it reduces to \((a_0,-a_0,0)\) with \(a_0\ne0\).

The tangent plane at this boundary point has equation \(\sum P_i^2 A_i=0\). Reduction would force \(\bar A_1+\bar A_2=0\), contradicting \(\bar A_3\ne0\). This includes flexes. A nonconstant affine-linear chart with linear level has coefficient vector \(P\) satisfying \(F(P)=0\), and the degree-two coefficient puts every output in this tangent plane. The field-degree assertion follows from \(\sum_{\mathfrak p\mid3}e_\mathfrak p f_\mathfrak p=[K:\mathbf Q]\).

The following orbit invariant also holds. For any Fermat direction \(P\), normalized locally primitive, ordinary reflection sends \(A\) to
\[
 A-\frac{\sum P_i A_i^2}{\sum P_i^2 A_i}P .
\]
At an integral hard point its denominator reduces to \(a_0^2(\bar A_1+\bar A_2)\ne0\). The quotient reduces to \((\bar A_1-\bar A_2)/a_0\), so the reflection transposes the first two residues. It preserves the denominator of the displayed quotient and negates its numerator on a second application. Thus a finite word of defined affine reflections in any boundary directions preserves integrality in both directions and preserves the unordered reduction. In particular such a word cannot repair an initial pole at three.

## Polynomial charts through one integral output

Over the same local field, let \(A_i(T)\) be three polynomials of arbitrary degree whose cube sum is a nonconstant affine polynomial. If some specialization yields an integral triple at \(3k\), an affine change of the parameter over the field makes that specialization \(T=0\) and the cube sum \(3k(1+T)\).

At least one coefficient is nonintegral. Otherwise the same reduction argument in the polynomial ring, using the minimum coefficient valuation (Gauss valuation), gives
\[
 \bar A_1+\bar A_2+\bar A_3=0,\qquad
 \bar A_1\bar A_2\bar A_3=\bar k(1+T).
\]
Exactly one of the factors would have degree one, which is incompatible with their sum.

Write \(A_i(T)=\sum_j a_{ij}T^j\), with \(v_\pi(\pi)=1\), and put
\[
 h=\max_{i,j>0,\ a_{ij}\ne0}\frac{-v_\pi(a_{ij})}{j}>0.
\]
If \(h=a/b\) in lowest terms, then \(3\mid b\). To see this, adjoin a \(b\)-th root of \(\pi\), a totally ramified degree-\(b\) extension by Eisenstein, and rescale \(T\) by \(\pi^{a/b}\). All new coefficients are integral, with at least one nonconstant unit coefficient. The reduced level divided by three is now the nonzero constant \(\bar k\). If \(3\nmid b\), the new ramification index \(be\) is still prime to three, so the reduced product is \(\bar k\), making each reduced polynomial constant. This contradicts the nonconstant unit coefficient. For every maximizing index \(j\), integrality of \(v_\pi(a_{ij})\) gives \(b\mid j\).

Consequently **no polynomial chart of degree at most two over any quadratic field** admits even one integral specialization at a hard level. The result allows denominator-bearing polynomials, arbitrary target progressions, and a different chart for each level. Higher degree requires a first maximizing index divisible by three. This argument makes no assertion about arbitrary integral solutions in a fixed quadratic field or all higher-degree charts.

There is also a geometric description of the conic restriction. At a nonflex boundary point \(P=(1,b,c)\) with \(v_\pi(c)>0\), let \(L=X+b^2Y+c^2Z,\ V=Z-cX,\ H=1+c^3=-b^3\). The order-five osculating conic is
\[
 9c^3HXL+9c^4V^2-3c^2(1-4c^3)VL-(1+7c^3+c^6)L^2=0.
\]
Indeed, at \(X=1\), put \(U=Y-b=(L-c^2V)/b^2\) and expand \(3L+3bU^2+3cV^2+U^3+V^3=0\). The coefficients of \(V^2,V^3,V^4\) in \(L\) are \(-c/H,(4c^3-1)/(3H^2),-5c^2(c^3-1)/(3H^3)\). Substitution gives contact through order four. The first coefficient is nonzero. The conic coefficients of \(XL,V^2,VL,L^2\) are therefore uniquely determined up to scale by canceling orders two, three and four once the constant and linear terms vanish. Reduction is \(-L^2\), excluding integral hard outputs by the same tangent-plane congruence.

[FixedQuadraticTangent.lean](FixedQuadraticTangent.lean) proves the cube-quotient lemma from prime multiplicities over an arbitrary integral domain, the residue product, the impossibility of tangency, the unit-denominator and permutation statements for reflection, and the two polynomial degree contradictions. The local-field Gauss valuation, base change, field-degree deduction, and geometric conic calculation are given as ordinary mathematical proofs above. For earlier contact fields of points already integral over \(\mathbf Q_3\), see [the ramified boundary-tangent calculation](ramified_boundary_tangents.md).
