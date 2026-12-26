# A uniform count of integral triples by the degree of polynomial families

Let \(F(x,y,z)=x^3+y^3+z^3\), and \(n\ne0\) be any integer. Count ordered signed integral triples with \(F=n\) and \(\max(|x|,|y|,|z|)\le B\), where \(B\ge2\).

**Uniform theorem.** For each \(\epsilon>0\) there is a finite list of triples of rational polynomials
\[
 (P_i,Q_i,R_i),\qquad F(P_i,Q_i,R_i)=c_i,
\]
with each \(c_i\) a positive cubefree integer. Apart from \(O_\epsilon(B^\epsilon)\) triples, every triple counted above has the form
\[
       u(P_i(t),Q_i(t),R_i(t)),\qquad
       u\in\mathbb Z,\quad n=c_i u^3,\quad t\in\mathbb Q.
       \tag{1}
\]
Each parametrization is birational onto its image, with maximum coordinate degree \(d_i\ge1\). Its contribution is \(O_\epsilon(B^{1/d_i})\), including when \(u\) varies. In particular there are just \(O_\epsilon(B^\epsilon)\) triples uniformly outside finitely many cube classes depending on \(\epsilon\). An exceptional class need not give a point at the target under consideration.

The proof gives a uniform estimate on **each** level. An estimate of the sixth moment alone, as in [Li and Zhai, Theorem 3](https://hexagonmath.org/pdf/2612.02121v2#page=3), controls a sum of squares of the counts. The [consequences here](Dec26Global63Mahler.md) include the sharp maximal order for positive triples, a bound on a single coordinate with its companions unrestricted, and an application to prescribed denominators. None of the upper bounds forces a positive count on every admissible level.

## External inputs and scope

This is a paper proof using the following results as external inputs. The links pin the December release to commit 25d68c07. The local Lean certificates use the project's separate toolchain.

* Apply [the effective truncated Vojta inequality, Theorem A](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L238-L251) with the empty boundary, base field \(\mathbb Q\), point degree one and a big line bundle \(A\). For any fixed smooth projective geometrically integral \(Y/\mathbb Q\) we use only
\[
             h_{K_Y}(P)\le h_A(P)+O(1)
\]
outside some proper closed subset. The discriminant and counting terms vanish. The theorem supplies neither a repulsion assertion tailored to the cubes nor a uniform constant for infinitely many resolutions here. One fixed resolution will work for all \(n\). The same theorem implies weak Bombieri–Lang by taking \(A=K_Y\) and tolerance \(1/2\) on smooth varieties of general type. It also gives ordinary integer \(abc\) by [the three-marked line corollary](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L281-L310). [Scope of family 383](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/383.md).
* For elliptic curves over \(\mathbb Q\), take the rank equality and the Riemann hypothesis for the completed elliptic \(L\)-function from [family 386](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/386.md). No higher symmetric powers or leading coefficient formula enter.

## One fixed variety for clusters on all levels

Fix \(0<\delta<1\), then choose \(k\ge3\) with \((2k-3)\delta>4\). Write \(v_i\) for rows of three coordinates in a common projective coordinate system. Consider
\[
     V_k=\{F(v_1)=\cdots=F(v_k)\}\subset\mathbb P^{3k-1}.
\]
This is a geometrically integral normal complete intersection of dimension \(2k\) with canonical singularities and \(K_{V_k}=-3H\) for the hyperplane class \(H\).

Here are details of the singularity claim. Denote the affine cone by \(A_k\), equivalently the product of \(k\) copies of the map \(F\colon\mathbb A^3\to\mathbb A^1\) over their common base. The map is flat by torsion-freeness over the polynomial ring in one variable. Its geometric fibres are integral surfaces. At a nonzero value their projective completions are smooth cubic surfaces, and the zero fibre is the cone over a smooth plane cubic. The product remains flat with integral geometric generic fibre, giving geometric integrality and dimension \(2k+1\). The displayed equations have the expected codimension, so adjunction gives the formula for \(K\). The Jacobian has full rank when at most one row is zero. The remaining locus has codimension at least five in the cone, since any two zero rows force the common value to vanish. This gives normality by the complete-intersection criterion.

Induct on the number of rows, starting with \(A_1=\mathbb A^3\). Near a nonvertex point with \(m>0\) zero rows, projection onto these \(m<k\) rows is smooth to \(A_m\) after restricting all the other rows to be nonzero. This follows by base change from the smoothness of \(F\) off zero. Thus the punctured cone has canonical singularities by induction, and so does \(V_k\), since the punctured cone is locally a product with \(\mathbb G_m\). The blowup of the vertex of \(A_k\) is the total space of \(\mathcal O_{V_k}(-1)\), hence canonical. Its exceptional divisor has discrepancy
\[
                3k-1-3(k-1)=2
\]
by blowing up the ambient origin and applying adjunction to the strict transforms of the \(k-1\) cubics. Resolving this blowup adds nonnegative discrepancies and pulls back an effective Cartier divisor. This proves the induction on \(A_k\). These uses of smooth base change can equally be checked by taking the product of a resolution with an affine space in étale coordinates.

The full diagonal \(\Delta\) given by \(v_1=\cdots=v_k\) is a projective plane entirely in the smooth locus. Blow it up, and resolve the remaining singularities away from the smooth locus of this blowup. Write \(\pi:Y\to V_k\) for the composite map and \(E\) for the inverse image of the diagonal as a divisor. Its codimension before blowing up was \(2k-2\). Therefore
\[
        K_Y\sim -3\pi^*H+(2k-3)E+J,\qquad J\ge0.
\]
The effective discrepancy \(J\) comes from resolving canonical singularities. The bundle \(A=\pi^*H\) is big by birationality. The displayed special case of Vojta and the lower bound for an effective divisor height off its support give
\[
         (2k-3)h_E(P)\le4 h_H(\pi P)+O_k(1).
         \tag{2}
\]
Discard the image of the proper exceptional set, the diagonal and the singular locus. The discarded locus is contained in a fixed proper closed subset \(Z\subset V_k\), since the map is proper birational.

The row differences generate the diagonal ideal after trivializing \(\mathcal O(1)\). On the blowup these linear forms thus define a morphism with pullback of the hyperplane bundle equal to \(A-E\). At integral rows outside \(Z\), functoriality of logarithmic heights gives
\[
  h_E(P) = h([v_1:\cdots:v_k])
       - h([v_2-v_1:\cdots:v_k-v_1])+O_k(1).
\]
The first gcd of all coordinates divides the gcd of the differences. Hence if every row has maximum norm in \((T/2,T]\) and the rows belong to a common cube of side \(T^{1-\delta}\), then \(h_E(P)\ge\delta\log T-O_k(1)\) and \(h_H(\pi P)\le\log T\). This contradicts (2) for \(T\) sufficiently large independently of \(n\). In particular, no estimate at a moving collection of places is required.

## From exceptional tuples to curves

Partition the height shell into \(O(T^{3\delta})\) small cubes as above. Let \(S\) be the integral points of one small cube on the affine smooth surface \(U_n=\{F=n\}\). Every tuple from \(S^k\) maps into \(Z\). The morphism \(U_n^k\to V_k\) is dominant for every \(n\ne0\). Over an algebraic closure any tuple of nonzero common value is scaled to level \(n\) by a single scalar. Thus a fixed homogeneous equation of \(Z\) nonzero on \(V_k\) restricts to a nonzero regular function on \(U_n^k\). It vanishes on \(S^k\).

It follows that \(S\) lies on the intersection of \(U_n\) with a single polynomial of degree bounded in terms of \(k,Z\), nonzero on \(U_n\). Indeed if evaluation on \(S\) were injective for the space of degree-at-most-\(D\) functions on \(U_n\), with \(D\) the degree of that homogeneous equation, its \(k\)-fold tensor power would be injective as well. The equation belongs to the tensor product by expanding its monomials. Bézout bounds the number and degrees of the resulting curve components by \(3D\). A geometric component not defined over \(\mathbb Q\) contributes only \(O_D(1)\) rational points, by intersecting it with a distinct conjugate. Singular points on the reduced curves also cost \(O_D(1)\), for example by generic plane projection and the plane arithmetic genus bound.

## Uniform bound for curves apart from polynomial parametrizations

We give details since the curves can vary with the small cube and the target. For any geometrically integral curve \(C\subset\mathbb P^3\) defined over \(\mathbb Q\) of degree \(d\) and not contained in the plane at infinity, count integral affine points of maximum norm \(\le B\). Unless the normalization has genus zero and a **single geometric point** above infinity, their number is \(O_{d,\eta}(B^\eta)\) for every \(\eta>0\).

For genus at least two, apply [Caporaso–Harris–Mazur, *Uniformity of rational points*](https://doi.org/10.1090/S0894-0347-97-00195-1) to weak Bombieri–Lang. The genus is bounded by \((d-1)(d-2)/2\) via birational plane projection, so there are uniformly boundedly many smooth rational points. No uniform Mordell theorem is presumed for genus one.

For the two remaining genera we detail how to control the auxiliary equations. If there are at most \(d^2\) smooth points being counted there is nothing to prove. Otherwise mark \(d^2+1\) distinct such points on \(C\). By Bézout this ordered tuple determines the geometrically integral degree \(d\) curve uniquely, even over an algebraic closure. One may use the finite-type Chow parameter space of geometrically integral degree \(d\) curves, with these distinct smooth marked points, and stratify by genus of the normalization. On finitely many locally closed strata all the following data are given by rational formulas in the marked coordinates.

* In genus zero there is a normalization map from \(\mathbb P^1\), given by four homogeneous binary forms of degree \(d\) with no common zero, and a birational inverse on an open subset.
* In genus one there is a short Weierstrass equation over \(\mathbb Q\) at each rational tuple and a birational map to it on an open subset.

For clarity, work on the image of the marked incidence space in the space of tuples. Constructibility and uniqueness give a rational inverse on a dense open of each irreducible piece, since finite generic extensions in characteristic zero are separable. Over its function field normalize the generic curve. The first mark gives a rational point, so genus zero gives a projective line and genus one an elliptic curve with that origin. Choose the maps over the function field. All coefficients are rational functions of the marks. The maps, identities of the compositions, basepoint freeness of the binary forms and smoothness of the elliptic model persist on shrinking to a dense open. For example failure of these polynomial conditions or of the inverse identities on the indicated open is constructible by projection. The maps are defined and inverse on nonempty opens of the fibres after shrinking. Repeat on the excluded base by Noetherian induction. Thus only finitely many formulas are needed. The excluded points on each curve are bounded in number by Bézout with the denominators of these formulas. This construction also justifies using the genus stratification, by spreading out a smooth projective normalization with its birational maps on each piece.

Each rational coefficient therefore has numerator and denominator \(O_d(B^{C_d})\) by evaluation at the marked points. All points under consideration outside the bounded exceptional set have images under the inverse parametrization or the Weierstrass map of logarithmic height \(O_d(\log B)\).

### Genus zero with at least two poles

Clear the four binary forms to integral forms \(G_1,G_2,G_3,G_4\) of coefficient size \(B^{O_d(1)}\), the last form giving the denominator. Take a primitive parameter \((a,b)\) of size \(B^{O_d(1)}\) obtained as above. Integrality implies \(G_4(a,b)\ne0\) divides all the other values. It divides some fixed nonzero integer \(L\) of absolute value \(B^{O_d(1)}\), independent of this parameter. Indeed choose a linear combination of the first three forms coprime to \(G_4\) with coefficients from \(0,\ldots,d\). Each distinct root excludes one proper hyperplane and their product cannot vanish on that grid. The nonzero binary resultant works as \(L\), by the homogeneous Bézout identities and primitivity.

In a splitting field \(K\) of \(G_4\) of degree bounded in terms of \(d\), write
\[
              cG_4=\prod_{j=1}^d \ell_j
\]
with \(0\ne c\in\mathbb Z\), integral linear forms and all coefficients, including their conjugates, of size \(B^{O_d(1)}\). This follows by factoring after dehomogenization and multiplying each root by the leading coefficient to make it integral, accounting for roots at infinity separately. Choose two nonproportional factors. Each principal ideal of a chosen value \(\ell_j(a,b)\) divides \((cL)\), so there are \(B^{o_d(1)}\) possibilities by the ordinary divisor bound and bounded field degree. All archimedean moduli of these values are at most \(B^{O_d(1)}\) and at least \(B^{-O_d(1)}\) by the nonzero integral norm. Within any one ideal the ratios are units of logarithmic height \(O_d(\log B)\). Their number is \((1+\log B)^{O_d(1)}\) uniformly. Indeed logarithmic embedding vectors modulo roots of unity have uniform positive separation by Northcott's theorem in bounded degree, and the number of roots of unity is also bounded. The two values together determine \((a,b)\). This proves the claimed bound.

### Genus one

Clear denominators by Weierstrass scaling, obtaining \(Y^2=X^3+aX+b\) with \(a,b\in\mathbb Z\) of size \(B^{O_d(1)}\) and all marked images and other counted images still of height \(O_d(\log B)\) on the logarithmic scale where defined. Their canonical heights are \(\ll_d\log B\). Indeed the rational duplication map on the \(X\)-line is given by quartics with coefficients of size \(B^{O_d(1)}\), so the bound follows by iteration of \(h(X(2P))\le4h(X(P))+O_d(\log B)\).

Write \(R=1+\log|\Delta_{\min}|\), with \(\Delta_{\min}\) the minimal discriminant. Then \(1\le R\ll_d\log B\). By integer \(abc\) and [Hindry–Silverman, as stated in Silverman VIII.9.10](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf#page=268), a nontorsion rational point has canonical height \(\gg R\) with an absolute constant. The elliptic rank equality and elliptic RH imply
\[
                   r=\operatorname{rank}E(\mathbb Q)
                         \ll R/\log(2+R).
\]
In fact the analytic rank estimate follows from [Heath-Brown, equations (2.1) and (2.4)](https://arxiv.org/pdf/math/0305114#page=4) with \(X=\max(2,R)\). The conductor divides the minimal discriminant in absolute value and the prime sum \(U_1\) is \(O(\sqrt X\log X)\) by Hasse, which is sufficient. The use of rank equality is over \(\mathbb Q\).

Modulo torsion, lattice packing now bounds the count by
\[
         16\left(1+C_d\sqrt{\log B/R}\right)^r
                          \ll_{d,\eta} B^\eta
\]
using Mazur's torsion bound. For \(R\le\sqrt{\log B}\) the log of this expression is \(O_d(\sqrt{\log B}\log\log(3B))\). For larger \(R\) it is \(O_d(\log B/\log\log(3B))\), using boundedness of \(u\log(1+C_d/\sqrt u)\) on \(0<u\ll_d1\). This completes the uniform bound for curves.

## Accounting for every polynomial family

On the remaining curves the single point at infinity is rational. The normalization is a projective line, giving a birational polynomial parametrization over \(\mathbb Q\) with maximum degree the degree of the curve. For the bound \(3D\) above there are only finitely many such images after scaling the level to one over \(\overline{\mathbb Q}\). The [fixed-target polynomial argument](fixed_target_polynomials/README.md#finiteness-of-target-cube-classes-at-every-fixed-degree) proves this by coefficient differentiation. Scalar multiplication by a primitive cube root of unity cannot stabilize an image, since an order-three automorphism of its normalized affine line has a fixed point whereas the scalar action has none on \(F=1\). Thus only finitely many rational cube classes occur. For each class scale to its positive cubefree representative and take the finite list of rational image curves there. Scaling back gives (1) because \(n=c_i u^3\in\mathbb Z\) and cubefreeness imply \(u\in\mathbb Z\). Singular points without rational preimages can still be charged to the uniformly bounded singular-point count in the previous steps.

For each fixed parametrization clear its coefficients by \(L\in\mathbb Z_{>0}\) and take a coordinate of maximal degree \(d\) with cleared leading coefficient \(a_d\ne0\). At \(t=a/b\) in lowest terms with \(b>0\), integrality of the scaled coordinate forces \(b^d\mid C|u|\) for a fixed \(C\ne0\). To see this, homogenize the cleared coordinate to \(G(a,b)\) of degree \(d\). Then \(b^d\mid uG(a,b)\) and \(\gcd(b,G(a,b))\mid a_d\) by primitivity. It follows that \(\gcd(b^d,G(a,b))\mid a_d^d\), giving the assertion with \(C=|a_d|^d\). Consequently **all** parameter denominators divide the single integer \(\prod_p p^{\lfloor v_p(C|u|)/d\rfloor}\le(C|u|)^{1/d}\). The coordinate bound on the real line gives \(|t|\ll1+(B/|u|)^{1/d}\) while \(|u|\ll B\) by the equation. Counting points of this one lattice gives \(O(B^{1/d})\) without a divisor loss.

Finally take \(3\delta+\eta<\epsilon\), sum the curve estimates over small cubes and dyadic shells, and absorb the bounded initial shells. The polynomial images in (1) form a single finite list across all shells and levels. This proves the uniform theorem.
