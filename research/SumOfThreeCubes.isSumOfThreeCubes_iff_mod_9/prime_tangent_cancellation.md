# An exact integer tangent test for arbitrary targets

Let \(F(X)=X_1^3+X_2^3+X_3^3\), and take a primitive numerator \(P=(A,B,C)\) with \(F(P)=np^3\) for a prime \(p>3\). The first public reduction uses \(n=27m\) and \(p\equiv1\pmod3\). The identities here work for general \(n\).

## A single scalar decides integer cancellation

For a primitive integer tangent direction \(V\), put \(H=\sum_iP_iV_i^2\); tangency means \(\sum_i P_i^2V_i=0\). When \(F(V)\ne0\) the third intersection from \(P/p\) is
\[
Q=\frac{P-jV}{p},\qquad j=3H/F(V).
\]
An integer endpoint forces \(j\in\mathbf Z\), since \(V\) is primitive, and forces \(jV\equiv P\pmod p\). These two conditions also suffice. The cube identity follows by expansion.

Choose \(V=rP+pK\) where \(p\nmid r\). Write \(K=(a,b,c)\), \(U=\sum_iP_iK_i^2\), \(W=F(K)\). The tangent equation becomes \(\sum_iP_i^2K_i=-rnp^2\). The exact formulas are
\[
F(V)=p^2L,\quad H=p^2H',\quad
L=3rU+p(W-2r^3n),\quad H'=U-r^2np.
\]
In particular \(3rH'-L=-p(W+r^3n)\). Whenever \(p\nmid L\), all three output coordinates will be integral if and only if \(L\mid 3H'\): the quotient \(j=3H'/L\) automatically satisfies \(rj\equiv1\pmod p\). Thus \(L=\pm1,\pm3\) suffices. In the public reduction, \(L=\pm9\) also suffices: since \(9\mid F(P)\), either all \(P_i\) vanish mod 3 or their residues are \((0,1,-1)\) in some order. If \(3\mid F(V)\), tangency gives \(3\mid H\), and hence \(3\mid H'\). The Lean theorem gives actual integer outputs from the scalar test; the formal hypotheses of its sufficient direction do not require \(V\) to be primitive.

For a source with \(p\nmid ABC\), directions with \(p\nmid L\) do exist without a bound on \(|L|\). Normalize the reduction of the projective source to \((a,b,1,0)\), and choose a rational plane through it reducing to \(Y=bZ+\delta W\) with \(\delta\ne0\). Such a plane is obtained by lifting the coefficient of \(W\) arbitrarily and solving the one rational linear equation for the coefficient of \(Z\), a unit at \(p\). In \(Z=1\), the tangent at the source reduces to \((X,Y,W)=(a+lt,b+\delta t,t)\), where \(a^2l=-b^2\delta\). The quadratic coefficient of the equation along this line is \(-3b\delta^2/a^3\), a unit. The rational third intersection therefore has \(W\ne0\) modulo \(p\). Equivalently, choose \(K\) in the tangent plane mod \(p\), off the line \(P\), satisfying the exact linear equation above: \(U\) is nonzero by that same nonsingularity calculation. The latter choice lifts over the integers because \(\gcd(A^2,B^2,C^2)=1\).

## Finite test of every tangent direction

Use coordinates \(V=(B^2u+C^2v,-A^2u,-A^2v)\), with coprime \(u,v\); clear the vector's content before applying the primitive test above. As binary forms before clearing content,
\[
\operatorname{Res}(H,F)=A^{12}S^2(A^3+B^3)(A^3+C^3)(B^3+C^3),\qquad S=F(P).
\]
The exact cubic discriminant is
\[
27A^{12}S(-A^3+B^3+C^3)(A^3-B^3+C^3)(A^3+B^3-C^3).
\]
At an integer endpoint, \(F(V)\mid 3H\gcd(V_1,V_2,V_3)\), and the content of this coordinate chart divides \(A^2\). The two homogeneous Bézout identities for the resultant now imply \(F(V)\mid 3A^2\operatorname{Res}(H,F)\).

In a basis of the saturated lattice perpendicular to \((A^2,B^2,C^2)\), the chart change has determinant of absolute value \(A^2\), by the cross product and primitivity of \(P\). The resultant scaling exponent is six, so for a primitive tangent vector in the saturated lattice the bound is the symmetric integer
\[
F(V)\mid 3S^2(A^3+B^3)(A^3+C^3)(B^3+C^3).
\]
The sublattice of directions reducing to a multiple of \(P\) has index \(p\). Restricting \(F\) to it and dividing the values by \(p^2\) gives an integral binary cubic: the preceding expansion gives integer coefficients after writing \(V=rP+pK\) linearly in the two parameters of a lattice basis. Its discriminant is the saturated discriminant divided by \(p^2\), since restriction multiplies it by \(p^6\) and scaling the form divides it by \(p^8\).

If \(n\) is a noncube and all coordinates are nonzero, then the resultant is nonzero: opposite inputs would give a cube target. The discriminant is nonzero by Fermat's theorem of exponent three. If the three absolute coordinates are distinct the binary cubic is irreducible, since a rational zero of \(F(V)\) would give a rational point of the Fermat boundary, necessarily a permutation of \((1,-1,0)\), which the orthogonal lattice then excludes. Each candidate divisor gives a classical binary cubic Thue equation. If the cubic factors, it is still squarefree; separate a rational linear factor, bound its nonzero value by divisibility, and solve the resulting quadratic on each of the finitely many lines. Every resulting direction can be tested by the exact formula for \(Q\).

This is a finite criterion for a specified source and its tangent plane. It does not establish that every such plane has an integer point, or that new primes on successive rational intersections eventually disappear. [Kernel-checked resultant and tangent identities](CubicTangentDivisor.lean) · [Kernel-checked scalar criterion](PrimeTangentCancellation.lean)
