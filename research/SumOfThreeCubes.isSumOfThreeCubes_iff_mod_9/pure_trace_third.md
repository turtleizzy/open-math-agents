# Rational thirds of the cubic trace and integral square levels

Let \(u,v\) be nonzero coprime integers, let \(m=2u^3-v^3\), and assume \(3\nmid m\). The conjugate-pair trace constructed from \(\theta^3=2\) yields an ordinary rational point on
\[
 y^3+z^3=b,\qquad b=-3(u^3+v^3)(4u^3+v^3).
\]
On this elliptic curve, with the rational flex as origin, **the trace has no rational third**. This holds for every such specialization, including both signs and both parities. A common integer factor in \(u,v\) scales both Fermat coordinates by its square and gives an isomorphism of the two curves over \(\mathbb Q\), so the same conclusion holds for nonprimitive hard pairs with \(uv\ne0\). Furthermore \(v_3(b)=1\), so the curve has no affine point integral at three. Indeed, two cubes whose sum vanishes modulo three sum to zero modulo nine. This applies equally to rationals with unit denominators at three. [Mixed trace](PureCubicMixedTrace.lean) · [Kernel-checked division obstruction](PureTraceThird.lean)

## Exact division test

Write \(s=(v/u)^3\), \(w=2s+5\), and divide the affine Fermat coordinates by \(u^2\). The normalized right side is \(b_0=-3(w^2-9)/4\). The change of variables
\[
 X=12b_0/(y+z),\qquad Y=36b_0(y-z)/(y+z)
\]
places the trace at \(P=(w^2+27,w^3-81w)\) on \(E:Y^2=X^3-432b_0^2\), allowing negation for the opposite ordering. Put \(a=108b_0\). On \(E':Y'^2=X'^3+a^2\), the dual-isogeny preimages have the following coordinates. Their abscissas follow from the factorization of \(X'^3-9(w^2+27)X'^2+4a^2\).

| \(X'\) | \(Y'\) for the sign of \(P\) above | Descent value |
| --- | --- | --- |
| \(54(w+3)\) | \(-81(w+3)(w+9)\) | \(Y'-a=-972(w+3)\) |
| \(54(3-w)\) | \(81(w-9)(w-3)\) | \(Y'+a=-972(w-3)\) |
| \(9(w^2-9)\) | \(27w(w^2-9)\) | \(Y'-a=27(w-3)(w+3)^2\) |

When \(w\ne\pm3\), these are smooth fibers. The kernel of the rational isogeny \(E'\to E\) has three rational points. The rational descent map for its dual \(E\to E'\) tests whether \(Y'-a\) is a cube, and \(Y'+a\) gives the equivalent condition because their product is \(X'^3\). Thus a rational third exists precisely when at least one of the following is a rational cube:
\[
 9(s+4),\qquad 9(s+1),\qquad (s+1)/(s+4).
\]
This argument applies to every rational \(s\ne-1,-4\), even without \(s\) a cube. Over \(\mathbb Q(t)\) with \(s=t^3\), all three tests fail by the multiplicity-one irreducible factors of \(t^3+1\) or \(t^3+4\). [Cohen and Pazuki, *Elementary 3-descent with a 3-isogeny*, Definition 1.3 and Proposition 1.4](https://arxiv.org/pdf/0903.4963)

For \(s=(v/u)^3\), the first two tests reduce to \(9(4u^3+v^3)\) or \(9(u^3+v^3)\) being a rational cube. Both integer expressions have 3-adic valuation two. The third test asks whether the ratio of the coprime integers \(A=u^3+v^3\) and \(B=4u^3+v^3\) is a rational cube. Indeed \(B-A=3u^3\), \(A\) is coprime to \(u\), and \(3\nmid A\). The ratio condition forces \(A\) itself to be an integer cube. Fermat's theorem for exponent three contradicts \(uvA\ne0\). [Lean arithmetic proof](PureTraceThirdArithmetic.lean)

The Lean theorem `ThreeCubesResearch.PureTraceThird.no_rational_third` excludes rational solutions of the explicit, denominator-cleared tripling equation on the smooth rescaled curve. With \(U=u^3\), \(W=2v^3+5U\), \(H=-9U(W^2-9U^2)\), the target abscissa is \(W^2+27U^2\) on \(y^2=x^3-3H^2\). The usual tripling formula follows by composing the explicit dual isogenies. In the necessary direction the Lean proof derives the cube tests by expansion, including \(Y'\pm9H=((y\pm3H)/x)^3\). It excludes the cleared equation itself and requires no external elliptic-curve assumption. The identification with the group operation and the sufficiency assertion for general \(s\) above use the published isogeny descent. Both Lean modules depend only on `propext`, `Classical.choice` and `Quot.sound`.

## Polynomial sections

There is no pair of rational polynomials of any degrees with \(y(t)^3+z(t)^3=-3(t^3+1)(t^3+4)\). The two real roots \(-1,-\sqrt[3]4\) are simple. At each, the real quadratic form \(y^2-yz+z^2\) is positive, since simultaneous vanishing of \(y,z\) would give a multiple root. Consequently \(y+z\) vanishes at both roots, and its degree over \(\mathbb Q\) is at least four. On the other hand the degree of the positive definite factor is exactly \(2\max(\deg y,\deg z)\), so \(6\ge3\deg(y+z)\). This excludes even polynomial pairs with unequal degrees on the original fixed-coordinate plane.

Allow all three coordinates to vary. For **any** nonzero rational constant \(c\) there are no rational polynomials \(A,B,C\) of degree at most two satisfying
\[
 A(t)^3+B(t)^3+C(t)^3=c(t^3-2)^2 .
\]
Equivalently, three binary quadratic forms over \(\mathbb Q\) cannot provide such a representation of \(c(v^3-2u^3)^2\). This conclusion from the following argument and the rank bounds is separate from the kernel-checked 3-division result.

Let \(K=\mathbb Q(\theta)\), \(\theta^3=2\), \(F=\mathbb Q(\zeta_3)\), \(L=KF\). On the Fermat cubic \(E_1:x^3+y^3=z^3\) the automorphism \(J(x,y,z)=(\zeta_3 x,\zeta_3 y,z)\) fixes the flex origin and acts as complex multiplication. Thus \(V=E_1(L)\otimes_{\mathbb Z}\mathbb Q\) is a vector space over \(F\), with the action of \(\zeta_3\) given by \(J\). A generator \(\sigma\) of \(\operatorname{Gal}(L/F)\) commutes with \(J\), has cube one and is diagonalizable on \(V\). Its three eigenspaces are the rationalized Mordell–Weil groups over \(F\) of \(E_j:x^3+y^3=jz^3\) for \(j=1,2,4\). Explicitly the isomorphism from \(E_{2^i}\) to \(E_1\) divides its affine coordinates by \(\theta^i\) and has Galois character \(J^{-i}\). Conversely one can represent an eigenvector by a point after clearing a rational multiple and then multiply by the finite torsion order to turn its eigenrelation into an equality of points. Untwisting then gives a point over \(F\).

Each \(E_j(F)\) has rank zero. The \((+1)\) and \((-1)\) eigenspaces of complex conjugation come from \(E_j(\mathbb Q)\) and its quadratic twist by \(-3\). On the model \(Y^2=X^3-432j^2\), the \(-3\) twist is 3-isogenous to the original curve. PARI's exact rational 2-descent gives upper rank zero in all three cases; the GP replay records both bounds. Thus \(E_1(K)\) consists of torsion points. At degree-one primes over 5 and 11 the good reductions have 6 and 12 points, respectively. The part of torsion of order prime to the residue characteristic injects at good reduction. Reduction at 5 therefore bounds the prime-to-five part by 6 and reduction at 11 excludes 5-torsion. The six points exhibited on \(x^3+y^3+z^3=0\) are the three rational flexes and the three permutations of \([1:1:-\theta]\). This list exhausts \(E_1(K)\). [Exact GP replay](pure_trace_third.gp) · [PARI rank bounds](https://pari.math.u-bordeaux.fr/dochtml/html-stable/Elliptic_curves.html#ellrank) · [Isogeny formulas](https://arxiv.org/pdf/0903.4963)

Evaluate \((A,B,C)\) at \(t=\theta\). The triple is projective there because an individual polynomial of degree at most two that vanishes at \(\theta\) is identically zero. If the projective triple is a flex, one polynomial vanishes identically and the other two cancel, contradicting \(c\ne0\). Otherwise permute coordinates to obtain \(A(\theta)=B(\theta)\) and \(C(\theta)=-\theta A(\theta)\). Consequently \(A=B=a+bt+dt^2\) and \(C=-2d-at-bt^2\), by uniqueness of quadratic representatives in \(K\). The derivative of the cube sum also vanishes at \(\theta\). Dividing by \(3A(\theta)^2\ne0\) gives
\[
 0=2A'(\theta)+\theta^2C'(\theta)=-2b+4d\theta-a\theta^2.
\]
Independence of \(1,\theta,\theta^2\) forces \(a=b=d=0\), the final contradiction.
