# One vanished coordinate at all noncube primes on a rational curve

Write \(F=x^3+y^3+z^3\), and \(E:F=0\) for the projective Fermat curve with origin \(O=(1:-1:0)\). Fix \(n\in\mathbb Q^\times\). Consider a nonconstant triple of rational functions of one parameter defined over \(\mathbb Q\), with \(F=n\). At a pole of the triple take the projective direction of its leading coordinate vector, using the largest of the three pole orders. Call these the pole directions. They lie on \(E\).

**Theorem 1.** Suppose every geometric pole direction is a flex and at least one pole parameter is rational. After a single permutation, for **every** prime \(p\ne3\) with \(3\nmid v_p(n)\), every parameter in \(\mathbb P^1(\mathbb Q_p)\) gives primitive coordinate direction
\[
                              (1:-1:0)\pmod p .                      \tag{1}
\]
At poles this means reduction of the pole direction. The same holds over any finite extension of \(\mathbb Q_p\) with ramification index prime to three. In particular the theorem applies whenever any one coordinate or the sum \(x+y+z\) is a **nonconstant polynomial**. The other functions can have arbitrary denominators.

Indeed a nonconstant polynomial forces a pole at infinity, whose rational direction is a permutation of \(O\) by Fermat for exponent three. At every finite pole a polynomial coordinate forces one leading coordinate to vanish. A polynomial total forces the three leading coordinates to sum to zero, hence to have zero product by the cubic identity. In both cases the direction is a geometric flex. The index of the vanished coordinate is supplied by the rational pole at infinity and is independent of \(p\).

**Theorem 2.** For \(H\ge2\), the number of ordered integer triples of height \(\max(|x|,|y|,|z|)\le H\) on **noncube** levels that occur at rational parameters of any of the curves of Theorem 1 is
\[
                           O_\epsilon(H^{44/23+\epsilon}).
\]
There is no degree bound or fixed list of curves. Including nonzero cube levels, the number is \(12\lfloor H\rfloor^2+O_\epsilon(H^{44/23+\epsilon})\), with the same asymptotic if one requires a nonconstant polynomial coordinate. Among levels \(0<|n|\le X\) the number with any such triple of height at most \(H\) is \(O(X^{1/3}H^{2/3})\).

These statements concern constructions by curves. They do not rule out individual integral representations at any admissible level. The proof extends the [two-pole analysis](Dec29AGIEndpoint.md) by allowing denominator roots on the critical faces. Compare the earlier [polynomial case](polynomial_boundary_reduction.md) and [specialization to a pole direction](ramified_ruling_lines.md).

## Local directions and a path of discs

Let \(K\) be a finite extension of \(\mathbb Q_p\), \(p\ne3\), with integer-normalized valuation \(v\), and suppose \(e=v(n)\) is prime to three. All reductions of directions are in \(E(\overline{\mathbb F}_p)\). Let \(\mathcal P\) be the finite set of reductions of the geometric pole directions, without a flex assumption for now.

For a common polynomial presentation \(P_i/W\), \(i=1,2,3\), write
\[
          P_1^3+P_2^3+P_3^3=n W^3.
\]
Cancel any common factor. On a closed disc of center \(c\) and rational weight \(a\), substitute \(t=c+\lambda T\) with \(v(\lambda)=a\) in a finite extension. The disc valuation of a polynomial is the minimum valuation of its resulting coefficients. It is multiplicative by reduction, and extends to rational functions. Let \(g\) be the minimum of the three coordinate valuations. Always \(g\le e/3\).

If \(g<e/3\), dividing the three \(P_i\) by a common scalar of their minimum valuation gives initial polynomials of cube sum zero. They are all proportional to one constant vector. A nonconstant map from the projective line to the smooth genus-one curve \(E\) is impossible, even in positive characteristic by Lüroth's theorem. Call the corresponding point of \(E\) the direction on the disc. Along a path of discs obtained by varying the weight with fixed center, this direction stays constant while the inequality is strict. At any breakpoint the adjacent leading vectors are proportional by the same initial-polynomial argument. Changing the center within the same disc just translates the initial variable, up to a unit scaling. The two ends of the path for \(c=0\) give the directions at \(0,\infty\), with the leading-vector convention at poles, provided the end regions are strict.

We use the following elementary specialization observation, including on discs where denominator and numerator reductions can have a common factor.

**Observation.** Any strict direction belongs to \(\mathcal P\). Moreover, at equality \(g=e/3\), divide the three affine functions by a cube root of \(n\) and take their reductions as rational functions. At a finite residue pole of this reduced triple its leading direction comes from a genuine geometric pole in that residue class.

For the first assertion choose one coordinate of minimum valuation. Along a path on which its valuation never exceeds its starting value, the inequality for \(g\) remains strict. If this coordinate is constant, take any path to a pole of the triple. Otherwise a path of this kind leads to a pole of that coordinate. Here are details. Factor the function into linear factors over a finite extension. On shrinking into a residue class the initial slope of its valuation with respect to increasing weight is the number of zeros there minus the number of poles, counted with multiplicity. This follows by applying \(\min(a,v(c-\alpha))\) to each finite root or pole \(\alpha\). The same rule applies to the outside class by inversion. The counts sum to zero on the projective line. Choose a direction with more poles than zeros, if one exists. If all counts are equal choose a class containing a pole. After entering that class, shrink until the next separation of the contained zeros and poles, choosing a child class with more poles or, if all counts are equal, one containing a pole. The total excess of poles in the chosen disc stays nonnegative. There are only finitely many separations before a pole is reached. In the outside class this construction uses the reciprocal chart of the original disc variable. It starts with the same projective direction since inversion preserves proportionality of the reductions. This proves the first assertion.

For the second assertion choose a coordinate attaining the highest pole order of the reduced triple in the specified class. The zeros-minus-poles count of this original function there is strictly negative. Shrinking by a sufficiently small positive amount makes the minimum strictly less than \(e/3\). The direction then agrees with the leading direction at the residue pole by taking the first nonzero terms of the initial polynomials in that class, including their common factors. Continue shrinking as above to find a genuine pole in the same class.

## The critical faces

Join any two distinct parameters in \(\mathbb P^1(K)\) by taking them to zero and infinity by a fractional linear change over \(K\). Use discs centered at zero. The function \(g(a)\) is piecewise affine with finitely many pieces, integral slopes and integral intercepts. Thus equality \(g=e/3\) occurs only at isolated rational weights and both end regions are strict.

At such a weight \(r/s\) in lowest terms, \(s>0\), write the initial numerator vector as \(T^i B(T^s)\), and the initial denominator as \(T^j D(T^s)\). Here \(i,j\) are the least active exponents of the vector and the denominator, and \(B(0)\ne0,\ D(0)\ne0\). Active exponents of either entry are congruent modulo \(s\) by integer-normalized valuations. The one-sided slopes of \(g\) are \(i-j<0\) on the right and \(i-j+s(\deg B-\deg D)>0\) on the left. Put
\[
                    m=3(j-i)/s.
\]
Equality of the initial cube sum to the initial right hand side forces \(m\) integral, and gives
\[
               F(B(U))=\kappa U^m D(U)^3,\qquad \kappa\ne0 .
\]
Comparing valuations gives \(e=3v_0-mr\) for an integer \(v_0\). Thus \(3\nmid m,\ 3\mid s\). Cancel common polynomial factors of \(B,D\), retaining the notation. No common factor of the vector alone remains by the displayed identity and \(B(0)\ne0\).

The basepoint-free plane map \(U\mapsto B(U)\) has degree \(h=\deg B\) in homogeneous coordinates. The points \(P,Q\) it gives at zero and infinity are the directions in the two adjacent strict regions. Its intersection orders with \(E\) at these points are
\[
             m,\quad l=3h-m-3\deg D>0,
             \qquad 3\nmid ml .
\]
Every other intersection order is a multiple of three. At each root \(\alpha\) of \(D\), the image \(R_\alpha\) is a pole direction in \(\mathcal P\), by the observation applied to any root of \(T^s=\alpha\). It comes from a pole parameter of valuation \(r/s\) in the present coordinate. This remains true when \(p\mid s\).

Pushing the intersection divisor to \(E\) gives in its additive group
\[
                 mP+lQ+3\sum_\alpha \operatorname{ord}_\alpha(D)
                                             R_\alpha=0.          \tag{2}
\]
Indeed the plane image with its mapping multiplicity cuts a divisor linearly equivalent to \(3h[O]\), by the projection formula, including inseparable degree. If every pole direction is a flex, the observation puts \(P,Q,R_\alpha\) in \(E[3]\). Equation (2) then gives \(P=Q\) since \(m+l\) is a multiple of three. Crossing the finitely many equality weights proves Theorem 1.

There is a useful further consequence for pole directions that need not be flexes.

**Ramification test.** If two \(K\)-rational parameters reduce to **different flexes**, there is a geometric pole whose parameter field has ramification index divisible by three and whose reduced direction has order divisible by nine.

In fact the \(R_\alpha\) in (2) come from pole parameters with that ramification property since \(3\mid s\). If none of their orders is divisible by nine, then \(3R_\alpha\) has order prime to three. Start at a flex \(P_0\). Whenever \(P-P_0\) has order prime to three, (2) forces the same for \(Q-P_0\), using \(3\mid m+l,\ 3\nmid l\). This property therefore holds along the whole path. A different flex violates it. In particular distinct rational flexes are impossible when all pole parameters have degree at most two over \(K\).

## Counting triples in a box

For a noncube level write \(n=ab^2 k^3\) where \(a,b>0\) are coprime squarefree integers, \(k\) is a nonzero signed integer, and put \(d=ab,\ c=ab^2\). By (1) a single permutation gives
\[
                         d\mid 3z,\qquad d\mid 3(x+y).              \tag{3}
\]
This holds even for imprimitive triples. Since \(x+y\ne0\), \(d\le6H\). For levels of size at most \(X\), we thus obtain the bound
\[
 \ll X^{1/3}\sum_{ab\le6H} a^{-1/3}b^{-2/3}
 \ll X^{1/3}H^{2/3}\sum_{b\ge1} b^{-4/3}.
\]
The cubes add \(O(X^{1/3})\).

For fixed \(a,b\), (3) gives \(O(H/d)\) choices of \(z\), and \(|k|\ll H/c^{1/3}\). For each such pair \(x+y\) divides the nonzero integer \(n-z^3=O(H^3)\). Each signed divisor gives at most two pairs \(x,y\) by the resulting quadratic equation. The divisor bound gives a first estimate
\[
                         \ll_\epsilon H^{2+\epsilon}/(d c^{1/3}).   \tag{4}
\]

For a second bound put
\[
                S=3(x+y)/d,\qquad Z=3z/d,\qquad U=x-y.
\]
In these integral coordinates the projective surface is
\[
                   d^2(S^3+4Z^3)+27 S U^2=108 b k^3.
\]
It is linearly equivalent over \(\mathbb Q\) to \(x^3+y^3+z^3=c k^3\), hence smooth. No rational point with \(k\ne0\) lies on any of its geometric lines. Indeed the lines of the diagonal cubic cancel the four terms in pairs, and the term paired with \(ck^3\) would make \(c\) a cube. To see the pairing description, restrict to two homogeneous line parameters. The cubes of up to four pairwise nonproportional binary linear forms are independent by the Vandermonde determinant. Each nonzero form must therefore have a proportional companion, and there must be at least two distinct directions.

We have
\[
        |U|\le2H,\qquad
        V=\max(|S|,|Z|,|k|)\ll H/c^{1/3}.
\]
Group by \(M\le V<2M\) for dyadic \(M\ge1\). Choose a coordinate \(L\) of absolute value \(V\) and replace \(U\) by \(U-jL\) with remainder of absolute value at most \(V\). There are \(O(H/M)\) possible integers \(j\), since \(M\ll H\). For each choice the new smooth cubic surface has all four coordinates bounded by \(2M\). By [Salberger's uniform bound for cubic surfaces](https://research.chalmers.se/en/publication/236437) there are \(O_\epsilon(M^{12/7+\epsilon})\) such projective points off the lines. The same bound holds for nonprimitive integer vectors by summing over their common factors, since \(12/7>1\). The shear is invertible, and the three coordinates and \(k\) recover the original triple. Summing over dyadic \(M\) gives the second estimate
\[
                         \ll_\epsilon H^{12/7+\epsilon} c^{-5/21}. \tag{5}
\]

On \(a\asymp A,\ b\asymp B\), the smaller of (4) and (5) after summation is bounded, up to \(O_\epsilon(H^\epsilon)\), by
\[
 \min\{H^2 A^{-1/3}B^{-2/3},\ H^{12/7}A^{16/21}B^{11/21}\}
                 \le H^{44/23}B^{-7/23}.
\]
Take exponents \(16/23,7/23\) in the weighted geometric mean. Summing the remaining dyadic boxes and adjusting \(\epsilon\) proves the noncube bound.

For \(c=1\), the same uniform surface bound applies away from the lines. The rational points on the lines at nonzero cube sum are exactly the triples with one pair of coordinates opposite and the remaining coordinate nonzero. Every such triple is on a polynomial curve, for example \((t,-t,z)\). Inclusion-exclusion gives \(3(2\lfloor H\rfloor+1)(2\lfloor H\rfloor)-3(2\lfloor H\rfloor)=12\lfloor H\rfloor^2\) such triples. This proves Theorem 2.

[Dec29AGIFlex.lean](Dec29AGIFlex.lean) checks the integer congruences at a critical weight, the cubic identity for the total, propagation through any chain satisfying (2) with \(3R_\alpha\) of order prime to three, and the implication from the local divisibilities to (3). It checks the transformed cubic, the integer shear and the exponent balance. The local geometry and counting estimates are on paper.
