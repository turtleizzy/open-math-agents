# Three simultaneous real contacts at a degree drop

Work in the interior of a pure cubic string as in [Delay](Dec30IXDelay.md). Keep its notation \(Z,A,P,R\) for a step with a strict drop \(b<d\) starting at label \(1\). The positive run \(A\) has length \(E_A\), and the three neighboring change multiplicities are \(g,f,e\), so \(f>e\). Put
\[
 \alpha=k_A-d/2-1/4,\qquad \beta=u_A-d/2+1/4,\qquad
 \mu=\frac{\alpha\beta}{\alpha+\beta},\qquad
 V=\frac72-\frac{d+1/2}{g}-\frac{d-1/2}{f}.
\]

**Paper theorem.** The incoming and outgoing cubics at \(A\) have the same three distinct roots in the normalized archimedean reduction of a common frame. Label these roots so the multiplicities of the normalized numerator of \(A\) at them are \(k_1,k_2,k_3\), summing to \(d\). Then
\[
 \begin{gathered}
     f-e\le k_j\le\min(g,f),\\
     V\ \ge\ \frac{2\mu}{3}
             \sum_{j=1}^3 \frac1{\min(\max(g,f),g+f-2k_j+1)},\\
     2\mu\le\max(g,f)V,\qquad
     6\mu\le\big(3(g+f+1)-2d\big)V.                              \tag{1}
 \end{gathered}
\]
In particular if \(g=f\), then \(k_A=u_A=g\) and \(5g>3d\). The real contacts use the price of the positive run even though that price varies from one step to another. The common-root lemma below also applies without any scaling.

## Two powers with an approximate common divisor

Let \(B\) be a commutative rational algebra, possibly with zero divisors. Let \(H\in B[X]\) be monic of degree \(k>0\), and \(k\le g,f\). Then
\[
         H\mid X^g,\quad H\mid (X+c)^f
           \quad\Longrightarrow\quad c^{g+f-2k+1}=0.             \tag{2}
\]
This statement is [proved in Lean](Dec30IXCommonRoot.lean) as
\(\mathtt{ThreeCubesResearch.IX.CommonRoot.nilpotent}\).

Indeed put \(m=g-k,\ n=f-k\). The binomial expansion of \(((X+c)-X)^{m+n+1}\) writes \(c^{m+n+1}\) as a difference of multiples of \(X^{m+1}\) and \((X+c)^{n+1}\). Integrate each polynomial \(k-1\) times, always choosing the first primitive to vanish at \(0\), the second at \(-c\). These primitives exist by expansion in the respective shifted variables over a rational algebra. With each integration the corresponding divisibility exponent increases by one. Multiply the two final primitives by \((k-1)!\). Their difference has degree at most \(k-1\), with coefficient of index \(k-1\) equal to \(c^{m+n+1}\). Since it is divisible by \(H\) it must be zero. This avoids any separability assumption on the approximate common divisor.

## Transporting the real multiplicities

Use archimedean leading reduction as in [Switch](Dec30IXSwitch.md), allowing complex coefficients as well. More explicitly, take the ultraproduct of the complex fields and use the ring of elements with upper bound \(p^{o(N)}\) in absolute value. The *order* of such an element is the limiting negative logarithm divided by the scale \(N\), possibly infinite. It is additive for products, and order of a sum is at least the smaller order. Reduction is modulo the ideal of elements of strictly positive order. We will also quotient by the smaller ideal of elements of order at least a specified \(B_0>0\), giving a rational algebra as in (2).

Use one balanced coefficient frame for any finite list of comparisons, changing a matrix between two such frames by a real scalar so that both it and its inverse have entries of size at most \(p^{o(N)}\). Thus these changes give invertible substitutions in reduction. The local numerator and denominator of an unchanged law are carried to one another in the respective degrees up to scalars. For any of the forms that will be compared in reduction, normalize by its individual maximum norm. Products are then preserved up to nonzero scalars in reduction. A small primitive cubic has three distinct roots in this reduction. Its discriminant is a nonzero integer of logarithmic size \(o(N)\) in its original short basis. These assertions about projective roots can be read in an affine chart avoiding infinity for all the finitely many forms under consideration. The affine leading coefficients are then units in the ring, so one can equally well make each polynomial monic. All complex roots are bounded by \(p^{o(N)}\) by the monic root bound.

For each law \(I\) write \(S_I\) for its normalized local numerator if of positive price, and its normalized local denominator if of zero price. By the alternating prices of Width, at every change in our string we have
\[
           S_I S_{I+1} = c_I Q_I^{e_I} + \text{error},           \tag{3}
\]
where \(Q_I\) is the normalized cubic, \(e_I\) its exponent, \(c_I\) has order zero, and every coefficient of the error has order at least the price of the positive law. In fact in the determinant of the original numerator-denominator pairs, the product containing the positive law's denominator loses at least this price against the other product. The latter has full size in each factor.

A useful rule throughout the string is to list the three multiplicities of \(S_I\) in reduction at the roots of \(Q_I\), including zeros, and subtract \(\deg S_I/3\) from each. The resulting multiset is negated at each step. Indeed corresponding multiplicities sum to \(e_I\) by (3), and the degrees sum to \(3e_I\). At the next change the same polynomial \(S_{I+1}\) has the same list of multiplicities up to a permutation. Only the positions of the zeros might involve different roots.

At \(A\to P\) all three multiplicities of \(S_P\) are at most \(e\), by \(P\to R\). Consequently all three multiplicities of \(S_A\) at the outgoing cubic are at least \(f-e>0\). The incoming cubic also has \(S_A\) as a divisor of its \(g\)-th power, so the root sets must agree as claimed. This is the [finite carry calculation](Dec30IXContact.lean).

## Order of a real contact

For each of the three common roots choose the corresponding actual roots \(\xi,\eta\) of the incoming and outgoing cubics in the affine chart. Write \(w\) for the order of \(\xi-\eta\), and \(k\) for the multiplicity of \(S_A\) at their common reduction. Write \(B_0>0\) for the price of \(A\). Take \(H\) to be the monic product of the \(k\) linear factors of \(S_A\) reducing to this root. Then in the quotient modulo order at least \(B_0\),
\[
                           H\mid (X-\xi)^g,\qquad H\mid (X-\eta)^f .
\]
Indeed it divides the corresponding cubic powers by (3). Every other root differs from these \(k\) roots by units, giving coprimality with its linear factor already over the bounded ring. The same Bézout identities apply after taking the quotient.

Translate \(X\) by \(\xi\) and apply (2). It follows that \((g+f-2k+1)w\ge B_0\). Also evaluation at any one of the \(k\) roots of \(S_A\) gives order at least \(B_0/g\) for its difference from \(\xi\), and at least \(B_0/f\) for its difference from \(\eta\). Hence
\[
                       w\ge \frac{B_0}{\min(\max(g,f),g+f-2k+1)}. \tag{4}
\]

The sum of the three orders of contact is the order of the normalized real resultant since the six unmatched differences are units. The two cubics are physically different by [Nine](Dec30IXNine.md), so the actual resultant is nonzero. Take it in the initial frame of \(A\), using the raw adjugate transport of the second cubic. Its logarithmic absolute value is \(9E_A/2-\sum_j w_j\). Indeed the raw transformation adds \(3E_A/2\) to the second height, and the first height is zero. At \(p\) its order is at least \(2x_A+2y_A+E_A\) by Nine and the coverages (6) of Delay. Here \(x_A+y_A>E_A\) since \(g,f<d\) and their covering numerators sum to \(d\) in (6) of Delay. Thus
\[
                              \sum_j w_j\le E_A V.               \tag{5}
\]

## The price on the middle run

The denominator of \(A\) attains the pair minimum throughout the interior. To see this, use the alternating minor identity of Tent on \(Z,A,P\). At any open interior displacement except the split, one of the two determinant terms times the opposite projected pair strictly controls the sum. In detail, the two linear arguments in (6) there are distinct and the two cap terms are strictly above the smaller one by the strict degree inequalities of Delay. Both outside pairs, after removal of their own contents, have a nonzero first component in leading reduction. This follows from (4) of Delay for \(Z\), since \(Y D_Z\) retains precisely its first \(Y\)-index throughout, and from the pure initial denominator of \(P\) in reverse. Thus the first component attains the minimum for \(A\) as well. The same follows at the split by continuity of the order functions.

Consequently \(3B_0\ge2\gamma\) throughout by (1) of [Axis](Dec30IXAxis.md), with the denominator loss zero. The margin is linear on the two sides of the split with slopes \(\alpha,-\beta\) as in Delay, so its maximum is \(\mu E_A\). This proves the lower bound for \(B_0\) used in (1). Combine with (4)–(5), using \(\sum k_j=d\) and the harmonic mean inequality for the last assertion of (1). See the [finite price, sum and contact inequalities](Dec30IXContact.lean).

## Equal multiplicities

Suppose \(g=f\). Let \(n=2g-d\), positive by (6) of Delay. The split formula (7) there gives
\[
                    (g-k_A)+(g-u_A)=2n(k_A-u_A).
\]
Both terms on the left are nonnegative by the endpoint support comparisons with the outside orders \(1,0\) at \(A\). Their sum is strictly less than \(n\). This proves \(k_A=u_A=g\), and hence \(16n\mu=4n^2-1\).

By \(2\mu\le gV=7g/2-2d\), we obtain \(5g\ge3d\) since \(g,d\) are integers. If equality holds, then \(g=3n,\ d=5n\). Substitution in \(6\mu\le (6g-2d+3)V\) gives \(n<4\). But \(3g=a+d-1,\ 2u\ge a,\ 3u+1\le e+a,\ e<g\) exclude these possibilities. This proves \(5g>3d\) by the [finite equal-multiplicity checks](Dec30IXContactEqual.lean).

## Scope

The common-root lemma is formal over rational algebras. The use of leading reductions, transport, multiplicities of the dominant products and price on the middle run are paper arguments. These necessary conditions still allow degree drops. They neither establish the centered-row criterion nor give a solution of the three-cube problem.
