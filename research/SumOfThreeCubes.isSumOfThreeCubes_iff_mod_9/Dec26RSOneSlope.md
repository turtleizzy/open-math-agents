# A three-adic test for polynomial and reciprocal totals

Let \(n\) denote an **indeterminate** and \(v=v_3\) with \(v(3)=1\), \(v(0)=+\infty\).
Suppose \(S\) is a nonzero Laurent polynomial in \(n\). Consider
\[
 x+y+z=S(n),\qquad x^3+y^3+z^3=n,\qquad x,y,z\in\mathbb Q(n).        \tag{1}
\]
The following families cannot give (1).

* For \(S(n)=\sum_{i=0}^m c_i n^i,\ m\ge1,\ c_m\ne0\), it suffices that
\[
 v(c_i)-v(c_m)+(m-i)\frac{3v(c_m)+1/2}{3m-1}\ \ge 0
                   \qquad(0\le i<m).                                 \tag{2}
\]
* For \(S(n)=\sum_{i=0}^m c_i n^{-i},\ m\ge0,\ c_m\ne0\), it suffices that
\[
 v(c_i)-v(c_m)+(m-i)\frac{3v(c_m)+1/2}{3m+1}\ \ge 0
                   \qquad(0\le i<m).                                 \tag{3}
\]

In particular this excludes **all** polynomials over the three-adic integers with rational coefficients and unit leading coefficient, in \(n\) or in \(1/n\). Neither the degree nor the degrees of the three rational summands are bounded. This extends the [monomial calculation](Dec26RSMonomialTotal.md). The test leaves open other coefficients, including some integer-valued polynomials. It places no obstruction on an individual three-cube representation.

The reciprocal case concerns a possible way to give integer totals on the entire family. Indeed if (1) held with a polynomial in \(1/n\), then for any fixed nonzero integer \(n_0\) we could substitute \(n=n_0/u^3\) and multiply the three entries by the same integer \(u\). For sufficiently divisible \(u\), omitting the finitely many poles, the new triple at level \(n_0\) would have integer total \(u S(n_0/u^3)\).

## A smooth model of the two-division curve

Set \(r=n/S^3\) and \(f(a)=1-6a(a-1)^2\). We study the smooth projective curve \(C\) of \(f(a)=r\). The values \(0\) and \(\infty\) of \(n\) will be handled using the two corresponding charts below.

Over a finite extension of \(\mathbb Q_3\), label the three roots of \(f\) by \(a_0,a_1,a_2\) and put
\[
 \Delta=a_1-a_0,\qquad b=(a_2-a_0)/\Delta,\qquad D=-6\Delta^3.
\]
Each \(a_i\) has valuation \(-1/3\), so wild inertia contains an element \(\sigma\) cycling them in this order. Their differences have equal valuation, which is \(-1/6\) by \(\operatorname{disc} f=-108\). Hence \(v(D)=1/2\). For each nonzero algebraic local number \(u\), \(\sigma(u)/u\) has residue one, by the pro-three property. Applied to \(\Delta\), this gives \(\bar b=2\).

In (2) take \(n=\lambda/Y,\ k=3m-1,\ \lambda^k=1/(D c_m^3)\) and set
\[
 G(Y)=\sum_{i=0}^m(c_i/c_m)(Y/\lambda)^{m-i}.
\]
In (3) take \(n=\lambda Y,\ k=3m+1,\ \lambda^k=D c_m^3\) and set
\[
 G(Y)=\sum_{i=0}^m(c_i/c_m)(\lambda Y)^{m-i}.
\]
In both cases \(G\) has integral local coefficients and constant term one, and \(r=D Y^k/G^3\). With \(X=G(a-a_0)/\Delta\), the equation becomes
\[
             X(X-G)(X-bG)=Y^k.                                      \tag{4}
\]
The affine chart is smooth on reduction. The derivative with respect to \(X\) is \(-\bar G^2\), and where \(\bar G=0\) the derivative of the equation with respect to \(Y\) is \(-kY^{k-1}\ne0\).

For the other chart take \(h=\lceil k/3\rceil,\ V=1/Y,\ X'=V^hX,\ G'=V^h G(1/V)\). The equation there is
\[
             X'(X'-G')(X'-bG')=V^{3h-k}.                             \tag{5}
\]
The two monic charts glue to a finite flat triple cover of the projective line. In (2) the exponent in (5) equals one. At \(V=0\) either \(\bar G'\ne0\) and the derivative with respect to \(X'\) is a unit, or \(\bar G'=0\) and the derivative with respect to \(V\) is a unit. In (3) the exponent equals two and \(G'=V H(V)\). Blow up \((X',V)\). On the chart \(V=X'w\) the strict transform satisfies
\[
             X'(1-wH)(1-bwH)=w^2 .
\]
It is smooth at the unique point \(X'=w=0\) above the origin of each fiber. On the chart \(X'=Vw\) the equation is \(Vw(w-H)(w-bH)=1\), so there is no other point over that origin. These charts give a smooth proper model after the indicated extension. Indeed they are flat over the valuation ring by the monic equations or the displayed strict transforms with nonzero reductions, and any remaining nonsmooth locus would be closed with nonempty image meeting the special fiber by properness.

The special fiber is geometrically integral. In the coordinate \(Z=X/\bar G\) it has equation
\[
                     Z^3-Z=Y^k/\bar G^3.                              \tag{6}
\]
If \(\bar G\) is constant, the pole order at infinity is prime to three. Otherwise at a root \(\alpha\) of multiplicity \(e\), necessarily nonzero, the right side has pole order \(3e\) and nonzero term at order \(3e-1\), since \(3\nmid k\). A difference \(R^3-R\) in the rational function field cannot have such a term, as \(R\) would have pole order \(e\). Thus (6) is irreducible over \(\overline{\mathbb F}_3(Y)\), and neither the monic charts nor the resolution add vertical curve components. It follows also that \(C\) is geometrically integral, by constancy of geometric connected components for smooth proper curves. Its projection to \(n\) has degree three.

On reduction the inertia action is \(Y\mapsto Y,\ X\mapsto X+\bar G\), up to reversing the generator. Indeed \(Y\) is rescaled by a unit of residue one and the change of \(X\) is affine, coming from \(a_0\mapsto a_1,\ \Delta\mapsto a_2-a_1\). These changes extend to (5) and preserve the center of its blowup when that blowup is needed. By (6) the quotient has rational function field \(\overline{\mathbb F}_3(Y)\), so \(1+\sigma+\sigma^2\) kills the reduced Jacobian by norm and pullback. Its fixed two-torsion is zero. Good reduction and injectivity on prime-to-three torsion now give
\[
                         J(C)(\mathbb Q)[2]=0.                        \tag{7}
\]

## Passage back to the total plane

Divide the three summands in (1) by \(S\). For total one and level \(r\), the [Weierstrass model](ramified_total_sum.md) is
\[
 v_0^2=U^3+U^2+K U+K^2/4,\qquad K=(1-r)/3 .
\]
A root of this two-division cubic is \(\theta=-(1-a)^2\), which recovers \(a\) since \(K=-2a\theta\). For every finite rational point, \(U-\theta\) is a nonzero element of \(\mathbb Q(C)\) of square norm. We check that its divisor is even everywhere.

* At a place where \(r\) is regular, a pole of \(U\) has even order. Otherwise the reduction of \(\theta\) is a simple root unless \(r=1\) or \(1/9\). At those values the parameter change is unramified. Indeed they occur away from \(n=0,\infty\), where \(G\ne0\), and ramification would give a singular point of (4) above the double root of \(f(a)-r\). At \(r=1\) the roots \(a\) are \(0,1,1\), and at \(r=1/9\) they are \(1/3,1/3,4/3\). Thus the two places in each case have distinct \(\theta\)-residues. In all cases a positive valuation is possible at only one place over the base place, of residue degree one, so the square norm makes it even.
* At a pole of \(r\) of order \(3e\), use a local parameter \(q\) and replace \(U,\theta,v_0\) by \(q^{2e}U,q^{2e}\theta,q^{3e}v_0\). This changes the descent class by a square. The reduced cubic is now \(U_0^3+\operatorname{res}(q^{3e}K)^2/4\), with simple roots, so the same argument works.
* At a pole of order prime to three, the equation \(f(a)=r\) forces total ramification of degree three. The unique place has residue degree one, so evenness follows directly from the norm.

This covers both ends \(n=0,\infty\) because the orders of \(r\) there are nonzero and prime to three. By (7) the half-divisor is principal over \(\mathbb Q\), using Hilbert 90 to descend a defining function. Its remaining constant is a square by the odd-degree norm. Thus [two-descent](https://doi.org/10.1006/jnth.1995.1044) makes the rational group equal to its doubles. Mordell–Weil over \(\mathbb Q(n)\) makes it finite. At the endpoint \(Y=0\) the good fiber \(r=0\) has only the three boundary points over \(\mathbb Q\) by the exponent-three Fermat theorem. Torsion injects on that specialization in residue characteristic zero, proving that there are no affine points as in (1).
