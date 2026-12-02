# The fixed-level cover and its points at infinity

Keep the original admissible noncube $n$ and let $V=(a,b,c)$ be one of the pairwise coprime prime directions, $F(V)=D_0q$, $D_0=dg>0$. In affine coordinates write the two points as $R$ and $R+hV$, absorbing the prior factor $d$ in the parameter. With $F(R)=\sum R_i^3$ and $A(R,V)=\sum R_i^2V_i$, the projective cover $Y$ in $[R_1:R_2:R_3:h:t]$ has equations
$$
 3A(R,V)+3hA(V,R)+h^2F(V)=0,\qquad F(R)=n t^3 .
$$
The first equation is the midpoint quadric $Q$. The chart $t=1$ parametrizes ordered pairs on parallel lines. The third parameter, measured from $R$, is $-3A(V,R)/F(V)-h$. Keep all three points distinct when using this parametrization for an ordinary line. [Construction of the directions and simultaneous local points](pairwise_prime_midpoints.md)

There are choices of the prime directions for every $n$ that have all the local conclusions of that construction and also the following properties.

* The projective surface $Y$ is a smooth K3 surface. In every nonempty open subset there are closed points of degree two and closed points of degree three. Its index is one, including after passage to such an open.
* Its curve at infinity $C$ has no rational point and no point over any real quadratic field. Points on any fixed algebraic curve in the affine surface with coordinates in a **fixed bounded-denominator lattice** form a finite set. In particular no rational curve, including a Pell conic, can supply infinitely many integral pairs of the required kind on one such fixed direction.
* On the exact level $n$ there are simultaneously integral local starting points at every finite prime, as before. The degree-two and degree-three global points do not establish an integer solution over $\mathbb Q$.

The projective geometry and arithmetic arguments below are paper proofs. Lean checks the rational boundary obstruction, discriminant signs at the three rational flexes, and the characteristic-eleven elimination that excludes mixed quadratic traces. [Rational boundary](MidpointRationalBoundary.lean) · [Real signs](MidpointRealChamber.lean) · [Residue certificate](MidpointQuadraticBoundaryEleven.lean)

## Two maps of coprime degrees

Let $E$ be the Fermat cubic $F=0$ in the projective plane. Projection from $[V]$ to the pencil of lines through it has degree three. A flex tangent of $E$ has the form $a+\zeta^i b=0$ up to permutation, where $\zeta$ is a cube root of unity. Rational $V$ with all coordinates nonzero can lie on one of these tangents only if two coordinates add to zero. That would make $F(V)$ a cube, impossible when $q\nmid D_0$. Projection is therefore simply branched in characteristic zero. A line cannot be tangent at two distinct points by Bézout. The connected degree-three cover has monodromy $S_3$, since any simple branch gives a transposition.

The curve $C$ at $t=0$ parametrizes ordered intersections of the lines of this pencil with $E$. In the chart $h\ne0$ its first two points are $[R],[R+hV]$; their scales are unique up to simultaneous scaling. If $h=0$ its tangent condition is $A(R,V)=0$. At such a point $A(V,R)\ne0$ since the tangent does not have triple contact. The derivative of the quadric equation with respect to $h$ is $3A(V,R)$ there. For $h\ne0$ the two distinct points have independent gradients, as a common tangent line would have total intersection multiplicity at least four. These checks show that the ordered curve is smooth everywhere, with genus four by adjunction on $Q$. The cyclic triple cover of the smooth quadric branched along $C$ is smooth. As a complete intersection of degrees two and three in $\mathbb P^4$ it has trivial canonical bundle and $H^1(\mathcal O)=0$, hence is K3. [Cyclic triple covers of quadrics](https://pub.math.leidenuniv.nl/~luijkrmvan/K3Banff/papers/Sarti_auto3_25gen.pdf)

Forgetting $t$ gives a degree-three map to the rational quadric. It is generically the extension obtained by taking the cube root of $F(R)/n$ in an affine trivialization. A generic point specialized from the rational parametrization thus yields a pure cubic field, by Hilbert irreducibility. Forgetting $h$ gives a degree-two map to the original cubic surface $S_n$. The latter is unirational since its smooth projective model contains a rational point. Pull the double cover back along a dominant rational parametrization. It stays geometrically irreducible: a rational root over the function field of the parameter surface after extending constants would give a dominant rational map from a rational surface to the K3. In characteristic zero its nonzero regular two-form rules this out, by resolving the rational map and pulling back the form. Hilbert irreducibility now gives true quadratic fields. On both parameter spaces one can avoid any fixed finite union of proper closed sets and preserve irreducibility over any fixed number field. This proves the assertions about every open and the index. The normal closures of rational pure cubic fields all contain $\mathbb Q(\zeta_3)$. [Unirationality of smooth cubic hypersurfaces](https://www.cambridge.org/core/journals/journal-of-the-institute-of-mathematics-of-jussieu/article/abs/unirationality-of-cubic-hypersurfaces/057467F70BBCC44C91A42896700A1353)

For the quadratic specializations one can also retain specified local splitting at the old Richmond point. Choose a rational parameter at which the parametrization meets a general rational point $T$ of $S_n$, and compose with the third-intersection involution centered at the third point of the line from $T$ to $P/d$. Choose $T$ away from the tangent and indeterminacy loci. The composite is defined at the parameter and sends it to $P/d$. A small neighborhood at each prescribed place retains the old line's distinct local roots. Hilbert irreducibility with weak approximation gives points in these neighborhoods while retaining the required field degree. No bound on the new denominators away from these places follows.

## Rational boundary points

Fermat's last theorem for exponent three gives exactly the three rational points of $E$, the coordinate permutations of $(1:-1:0)$. If $h\ne0$ at a rational boundary point, $[V]$ would lie on the line through two distinct rational flexes, namely $a+b+c=0$. If $h=0$, it would lie on the tangent at a rational flex, so some pair of coordinates sums to zero. The former gives $F(V)=3abc$. When $q>\max(3,2D_0)$ and $q\nmid D_0$, some entry, say $a$, is a nonzero multiple of $q$. Both $b,c$ divide $D_0$ by the product formula, contradicting $|a|=|b+c|\le2D_0$. The latter case makes $F(V)$ a cube. Clearing denominators makes this proof an integer calculation. [Full kernel-checked implication](MidpointRationalBoundary.lean)

## A real neighborhood and one residue modulo eleven

Use one flex as the identity on $E$. Collinear triples $P_1,P_2,P_3$, counted with multiplicity, have group sum zero. Its three rational points form the group $E(\mathbb Q)$ of order three. The involutions $P\mapsto T-P$ for these three rational $T$ are precisely the coordinate transpositions. For example swapping the first two fixes $(1:-1:0)$ and is inversion with this flex as identity. A three-cycle of coordinates has no geometric fixed point on $E$, hence is a translation by nonzero rational three-torsion. This gives the other two transpositions by conjugation.

Suppose an ordered boundary triple is defined over a quadratic field $K$ with conjugation $\sigma$. Each $T_i=P_i+\sigma P_i$ is rational and the $T_i$ sum to zero. They are either all the same or all different.

If they are equal, all three conjugations use the same coordinate swap $\rho$. The line of the original triple contains $V$ and $\rho(V)$, since its conjugate contains $V$. Avoid the proper locus on which these are the same projective point. The unique line through them contains the rational flex obtained by subtracting the two directions. It is rational. At the flex $(1:-1:0)$ the remaining quadratic has discriminant
$$
 -3(a+b)\{(a+b)^3+4c^3\}.
$$
The other two flexes give its permutations. For $V=(-1,1+\epsilon,1+2\epsilon)$ all three expressions are strictly negative for every $\epsilon>0$. This is compatible with real splitting at the Richmond point: writing $t_0=3n$, its discriminant at $V=(-1,1,1)$ is
$$9t_0(5t_0^3-12t_0^2+12t_0+8)>0\qquad (|t_0|\ge3).$$
Choose a small positive $\epsilon$ and then an open real cone about this direction. No triple with equal traces can be defined over a real quadratic field there. [Real signs in Lean](MidpointRealChamber.lean)

For different traces, order the triple so that its three conjugations swap $XY$, $XZ$, $YZ$, respectively. Require the projective direction to be $(0:1:3)\bmod11$. This has at least two nonzero coordinates and cube sum $28\not\equiv0$; at eleven it gives a nonzero square discriminant at the Richmond source for **every** residue $n\bmod11$. Its denominator $d$ is a unit there, so this direction may be used in the previous simultaneous prime construction even when eleven is prescribed. Hensel lifting retains the square. [All eleven source residues](MidpointQuadraticBoundaryEleven.lean)

Reduce the two lines and the triples at any prime of $K$ above eleven. Its residue field has at most $121$ elements. The Fermat curve has good reduction. Collinearity with multiplicities is preserved: the restriction of a projective line to the smooth cubic is a degree-three divisor, and the two finite triples are its specializations. The same assertion holds for the conjugate triple with coordinates permuted before reduction. A line through $V$ other than $X=0$ has equation $3Y-Z=kX$. If the first reduced line were $X=0$, its three points would be $(0:1:-\zeta^j)$. The image under $YZ$ still has $X=0$ and differs from $V$, forcing the conjugate line to be $X=0$ as well. The image under $XY$ has $X\ne0$, a contradiction. Interchanging the lines excludes the other special case too.

Write the three points of the first line as $(1:y_i:3y_i-k)$. The numbers $y_i$ are precisely the roots, counted with multiplicities, of $1+y^3+(3y-k)^3$. If the second line has parameter $l$, its three coordinate swaps give
$$
 (l+3)y_1=k+3,\qquad 3(l-1)y_2=lk-1,\qquad 8y_3=l+3k.
$$
Vieta supplies $28\sum y_i=27k$ and $28\sum_{i<j}y_i y_j=9k^2$. Eliminating the three $y_i$ forces
$$
 l^6-l^5-3l^4+4l^3+3l^2+3l-5=0 .
$$
This polynomial is coprime to $l^{121}-l$ in characteristic eleven. The Lean proof checks the elimination identities, modular powers and final Bézout identity in any field of characteristic eleven with $l^{121}=l$. Thus different traces are impossible over **any** quadratic field. Together with the real choice, all remaining quadratic boundary points are nonreal. [Elimination and field-size contradiction](MidpointQuadraticBoundaryEleven.lean)

## Consequence for integral descent along curves

On a fixed affine curve defined over $\mathbb Q$, infinitely many rational points in a bounded-denominator lattice would give infinitely many integral points after a fixed coordinate scaling. Siegel's theorem then forces the normalization to have genus zero and at most two geometric points omitted from its smooth projective completion. At least one is omitted because a complete curve cannot map nonconstantly to an affine variety. The omitted points above the hyperplane at infinity have degree at most two. Their images on $C$ have no rational or real quadratic point. If the two omitted points are conjugate imaginary points, the entire real normalization is compact in the affine coordinates, and its intersection with the fixed lattice is finite as well. Singular points contribute only finitely many exceptions. This proves the curve-by-curve assertion. Infinitely many integral ordered pairs on a single such fixed direction, if they exist, must be Zariski dense in the surface. Existence of an integral solution on the prescribed level remains open. [Siegel's theorem as used for affine curves](https://annals.math.princeton.edu/2004/160-2/p09)
