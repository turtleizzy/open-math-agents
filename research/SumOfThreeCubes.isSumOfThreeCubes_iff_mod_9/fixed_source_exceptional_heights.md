# Denominator descent on a fixed exceptional elliptic curve

Fix a rational ordinary tangent chart at a nonzero target. Write \(A=(X,Y)\) for its fixed first parameter, \(k\) for its node coefficient, \(F\) for its irreducible binary denominator cubic, \(N(X,Y)=X^2-kY^2\), and \(S(X,Y)=(3ak-c)X+(bk-3d)Y\). Let \(E\) be the smooth fixed-source plane cubic from the preceding construction, and take its indicated rational point \(O\) as origin. Assume \(N(A)S(A)\ne0\). The rank-four construction yields such curves on a dense set of rational center and first-parameter pairs on every nonzero admissible target. [Fixed-source construction](fixed_source_exceptional_fibers.md)

The companion parameter is the projection \([\lambda:s:t]\mapsto[\lambda X-2s:\lambda Y-2t]\). Its center is \([2:X:Y]\), and the defining cubic evaluated there is \(N(A)S(A)\). Consequently the projection has no basepoint on \(E\), pulls back \(\mathcal O_{\mathbb P^1}(1)\) to the plane hyperplane bundle, and has degree three. At fixed \(A\) the ordinary residual parameter is an invertible Möbius function of the companion. The determinant is nonzero since \(N(A)\ne0\) and the cubic \(F\) has no root over the node's quadratic field. The tangent-chart normalization is given by cubics with no common geometric zero. A basepoint would require \(F=N=0\), since the center and its two tangent directions are linearly independent. The resulting map \(\phi:E\to X_n\) thus has pullback hyperplane bundle \(L=\mathcal O_E(3)\) of degree nine. [Projection evaluation](FixedSourceExceptionalSelfImage.lean) · [Residual formula](CubicGapExceptionalNodalChord.lean) · [Tangent chart](CubicGapExceptionalTangentChart.lean)

For \(Q\in E(\mathbb Q)\) off the poles, denote the ordinary residual's primitive positive common denominator by \(D(Q)\). Let \(\widehat h\) be the Néron–Tate height for the divisor \([O]\), normalized by \(h(x)/2+O(1)\) on a short Weierstrass model. There is a fixed real linear functional \(\ell\) on the free Mordell–Weil lattice such that
\[
 \log D(Q)=9\widehat h(Q)+\ell(Q)
    +O_{E,\phi}\!\left(\log^2(2+\widehat h(Q))\right).
\]
Indeed \(L-9[O]\) has degree zero. Its height differs by a bounded amount from a canonical height pairing with a fixed point, after identifying \(\mathrm{Pic}^0(E)\) with \(E\). This gives the linear term. For the image in primitive integer projective coordinates, the difference of the projective logarithmic height and \(\log D\) equals \(\log\max(1,|x|,|y|,|z|)\). The affine coordinates can grow only near one of the at most nine fixed poles. Enlarge a number field to contain the poles. At a pole \(T\), a local parameter is comparable to \(|x_{\mathrm{Weierstrass}}(Q-T)|^{-1/2}\), and each coordinate has fixed finite pole order. Proposition 4.1 of Bosser–Surroca bounds the logarithm of that Weierstrass coordinate by \(O_{E,T}(\log^2(2+\widehat h(Q)))\), since the Mordell–Weil coefficients of \(Q-T\) have size \(O_{E,T}(1+\sqrt{\widehat h(Q)})\). The finitely many torsion cases are harmless. Away from the poles compactness bounds the archimedean difference. These analytic height inputs are outside Lean. [Bosser–Surroca, Proposition 4.1](https://arxiv.org/pdf/1208.2693) · [Earlier application on a flex plane](half_point_flex_pencils/README.md)

Let \(G_1,\ldots,G_4\) be four independent points from the fixed-source construction. Finite congruences which hold throughout a coset persist after adding elements of a sufficiently small finite-index subgroup of \(\sum\mathbb ZG_i\). In particular one can choose a common positive \(m\) such that each translation \(Q\mapsto Q\pm mG_i\) preserves the congruences, including the unit conditions that remove specified old prime powers. On any fixed coset \(Q_0+\sum\mathbb Z(mG_i)\) one of these eight translations strictly decreases \(D(Q)\) outside a finite set. The positive definite canonical-height Gram matrix ensures that the largest absolute pairing of \(Q\) with one of the four translations is bounded below by a positive constant times the Euclidean norm of the coefficient vector, up to a bounded constant depending on \(Q_0\). Taking the decreasing sign wins this linear amount in \(9\widehat h\), with bounded change in \(\ell\). The archimedean errors are \(O(\log^2(2+\|v\|))\). The denominator is a positive integer, so iterating reaches one of finitely many terminal residuals in the same local coset.

More precisely the number of lattice points with \(D(Q)\le T\) on such a coset is asymptotic to
\[
 \frac{\operatorname{vol}(B_4)}{9^2\sqrt{\det H}}
 (\log T)^2 ,
\]
where \(H\) is the canonical-height Gram matrix for the basis \(mG_i\), in the normalization \(\widehat h(\sum v_i mG_i)=v^{\mathsf T}Hv\). The linear and logarithmic error terms are uniformly \(o(\|v\|^2)\), so ordinary lattice-point counting between two dilated ellipsoids gives the formula. The normalized residual parameter has at most three preimages, so the number of distinct residuals is within this same order of magnitude. A finite-index subgroup with an infinite-order point in the connected component is dense in \(E(\mathbb R)^0\). Weyl's criterion for the resulting rotations on expanding lattice ellipsoids gives positive limiting proportion in any real arc of positive length in the component of a fixed coset. This permits a real approximation together with the finite local conditions. The height formula shows why returns near a real pole cannot offset the quadratic height cost at large coefficient norm. The original first denominator is fixed as \(T\) varies. The terminal denominators and the height thresholds depend on the fiber and do not give a bound below this first denominator.

## When the first input occurs as a residual

Set \(f=ak+c,\ h=bk+d,\ \delta=h^2-kf^2\), and put
\[
 G=fX^3+3hX^2Y+3kfXY^2+khY^3,\qquad
 B=(-h(X^2+kY^2)-2kfXY,\ f(X^2+kY^2)+2hXY).
\]
Here \(B\) is the forced companion when the residual is again \(A\), by the involution for a fixed first input. For midpoint and shift proportional to \(rA+jB,\ rA-jB\), the fixed-source compatibility polynomial equals exactly
\[
 N(A)\big[r^3 S(A)+3\delta G\,rj^2-\delta N(A)S(B)j^3\big].
\]
The nondegenerate solutions require \(rj\ne0\). Setting \(Z=r/j\) exhibits the self-image condition as a plane quartic in \([X:Y:Z]\). This conversion is invariant under rescaling \(A\), since \(B\) is quadratic in \(A\). [Kernel-checked identity](FixedSourceExceptionalSelfImage.lean)

At the sample center \((1,2,3)\) the discriminant in \(Z\) is the degree-ten binary form
\[
 -27\delta^2 S(A)\big[4\delta G^3+S(A)N(A)^2S(B)^2\big].
\]
Modulo \(11\) it has ten simple roots, with no root at infinity, as verified by an explicit polynomial Bézout identity. The quartic is smooth there. Over directions with \(S\ne0\), a singular point on the monic cubic in \(Z\) would give a multiple root of the discriminant in the base parameter. This follows by shifting \(Z\) to the repeated root: at a singular point the constant and linear terms vanish and the constant term vanishes to order at least two in the base parameter. At \(S=0\) the linear coefficient \(3\delta G\) is nonzero because the discriminant has a simple root. The remaining point \([0:0:1]\) is smooth since its linear term is \(S\). Hence the sample quartic is smooth in characteristic zero, is geometrically irreducible by Bézout, and has genus three. By openness and scaling this is also true for a nonempty open set of centers on each target. Faltings gives only finitely many rational self-image source parameters on each such center. This concerns the displayed residual construction on one fixed chart. [Discriminant certificate](FixedSourceExceptionalSelfGood.lean) · [Faltings](https://doi.org/10.1007/BF01388432)

There is one distinguished rational parameter at every ordinary center, namely \(S(A)=0\). Taking \(r=N(A)S(B)\) and \(j=3G(A)\) solves the self-image identity. It is a genuine lift when these scalars and the chart vectors are nonzero. At this parameter the projection center now lies *on* the cubic. When this cubic is smooth the projection has degree two, and the pullback surface hyperplane bundle has degree six. One can repeat the fixed-fiber height calculation with that degree if there are suitable independent points. The rank-four result for generic \(A\) does not establish rank four on this distinguished locus. [Distinguished lift](FixedSourceExceptionalSelfImage.lean)

For an original primitive center \((x,y,z,e)\) with \(x^3+y^3+z^3=ne^3\), its distinguished tangent vector is proportional to
\[
 V=(x(z^3-y^3),\, y(x^3-z^3),\, z(y^3-x^3),0).
\]
The third point has last coordinate \(ne^4(x^3-y^3)(x^3-z^3)(y^3-z^3)\). At a prime \(p\ne3\) dividing \(e\) where \(x,y,z\) are all units, \(\sum x_iV_i^2\equiv-9x^3y^3z^3\ne0\), and at least one coordinate of \(V\) is a unit. The corresponding third-point numerator is a unit, so primitive normalization retains at least \(4v_p(e)\) in this new first denominator. The formula concerns the nondegenerate ordinary direction and a finite resulting point. [Integral direction and numerator identities](FixedSourceDistinguishedDirection.lean)
