# A tangent-pencil squareclass cannot remove the prime three at a hard level

Suppose $n\equiv3$ or $6\pmod9$. On any rational tangent pencil of $x^3+y^3+z^3=n$, no single cubic-field squareclass conic can contain both a rational parameter giving a pole at three and a rational parameter giving a three-integral point. This holds regardless of whether the pole order is odd or even. In particular it rules out deforming the new universal square-denominator anchor into a three-integral point within its own conic, on *every* tangent pencil on which it is a parameter value. The same separation holds over $\mathbb Q_3$, and persists along finite chains where each step stays on a single conic of a possibly different tangent pencil. Different global conic classes, or families beyond tangent pencils, may give points with square denominator prime to three. [Square-denominator anchor](UniversalExactSquareDenominator.lean) · [Fixed-pencil conics](fixed_pencil_squareclass_conics.md)

## The two types of center

Every three-integral point has all coordinates congruent to the same unit $e$ modulo three: the only way to sum to $\pm3$ modulo nine using three cube residues is to use the same nonzero residue three times. Conversely, a three-pole, written in primitive $\mathbb Z_3$ projective coordinates, reduces to a permutation and scalar multiple of $(1,-1,0,0)$. The three numerator cubes sum to zero modulo nine, and the only primitive pattern uses $1,-1,0$. At a pole center $(q_1,q_2,q_3,d)$ the affine tangent plane has equation $\sum q_i^2x_i=nd^2$. Modulo three this gives $x_1+x_2=0$ after permuting coordinates. Since $2e\ne0$, the entire tangent plane has no three-integral point at the specified level.

For a three-integral center $q=(q_1,q_2,q_3)$ take a saturated local basis of the tangent direction lattice $\sum q_i^2 V_i=0$. Its reduction is the two-dimensional plane $V_1+V_2+V_3=0$ since all $q_i\equiv e$. The normalized cubic denominator and the three numerators for the third point are
$$
 F=\tfrac13\sum V_i^3,\qquad P_i=q_i F-L V_i,\qquad L=\sum q_iV_i^2.
$$
The identity $\sum V_i^3=3V_1V_2V_3+(\sum V_i)(\sum V_i^2-\sum_{i<j}V_iV_j)$ implies $F\equiv V_1V_2V_3\pmod3$ as a coefficient identity: the first linear factor in the second term is divisible by three on the lattice, and the quadratic factor reduces to $(\sum V_i)^2$. Thus $F$ has three distinct rational roots on $\mathbb P^1(\mathbb F_3)$. At each root exactly two $V_i$ are units and $L\equiv2e\ne0$. At the remaining direction $V_1=V_2=V_3\ne0$ and $F$ is a unit. There are no projective base points modulo three on the rational directions. In particular a parameter giving a pole has to reduce to a root and a parameter giving a three-integral point to the fourth direction. This says nothing about a global squareclass restriction yet. [Checked residue assertions](SquareAnchorEscapeThree.lean)

## The local squareclass invariant

By Hensel the binary denominator factors over $\mathbb Z_3$ into three primitive linear forms with the three distinct roots above, up to an overall unit. On any one of the conics from square descent, the projective triple of their values has fixed classes modulo componentwise squares and a common $\mathbb Q_3^\times$ scalar. Indeed over the split local cubic algebra its defining equation is $\alpha_i=\delta_i\beta_i^2$ at the three embeddings, up to projective scaling. An invertible local change of the two parameter variables changes the three factors by fixed nonzero constants and a permutation, so comparison within a conic is independent of the original chart basis. The same argument applies to the split local algebra if the global binary cubic factors.

Suppose two parameters on that conic reduced to a boundary root and to the fourth direction. Select the two linear forms whose roots are different from the chosen boundary root. Evaluated at both parameters in primitive coordinates, all four values are units. The ratio of these two forms defines an invertible fractional-linear map modulo three, since their reduced roots are distinct. It therefore takes distinct nonzero values at the two directions, namely the two elements of $\mathbb F_3^\times$. The quotient of these values is not a square. On the conic that quotient must be a square, since the two parameters have identical projective squareclasses. This proves the separation. The argument also applies if an input lies in a limiting root direction but the characteristic-zero line evaluations themselves are nonzero, as for every affine output.

## A test that explains the obstruction on the duplication cover

For an arbitrary cubic $F(u,v)=au^3+bu^2v+cuv^2+dv^3$ with $a=9A$, $3\nmid Ab$, take the duplication cover $F(U,aV)=aG^2$. At $(x,y)=(3z,y)$ with $3\nmid zy$ both quartic parameters have factor $3^4$. After division the second is a unit and the new affine slope reduces to
$$
 w=\frac{(1-Ac)^2-A^2bd}{Ab}\pmod3.
$$
The new value of $F$ is a unit precisely if $bw^2+cw+d\ne0$, equivalently $c^2-4bd\ne1\pmod3$. Both the scaling and the entire finite equivalence were kernel checked. On a transverse hard-level pencil the other two roots split distinctly, giving $c^2-4bd=1\pmod3$ and ruling out the apparently favorable case. [Quartic identity](CubicSquareDenominatorCover.lean) · [Local normalized formulas](SquareAnchorEscapeThree.lean)

## A separate obstruction for an unbranched target parameter

Over the Gauss 3-adic valuation on $\mathbb Q_3(k)$, there is no integral triple with sum of cubes $3k$. If there were, its reductions $X,Y,Z\in\mathbb F_3(k)$ would have sum zero and product $k$. For the second assertion apply the sum-of-cubes identity above and divide by three: the quadratic factor in that identity also vanishes modulo three. With $h=X+Y$ and $u=X-Y$ this gives $k=hu^2-h^3$. The case $u=0$ would make $k$ a cube up to sign. Otherwise $b=h/u$, $a=1/u$ satisfy $b-b^3=ka^3$.

At a finite place other than $k=0$, a pole of $b$ of order $j>0$ forces $a$ to have the same pole order. The identity $k=b/a^3-(b/a)^3$ would approximate $k$ by a cube up to order $2j$. This is impossible: over the algebraic closure of the constant field the local coordinate is $k-k_0$, and a Laurent series cube has no term of degree one. At $k=0$ the orders of $b^3$ and $ka^3$ are distinct modulo three, so a pole of $b$ is impossible there as well. The equation now excludes every finite pole of $a$, also at zero. Hence both $a,b$ are polynomials. The degrees $3\deg b$ and $1+3\deg a$ differ modulo three if $b\ne0$. Their maximum exceeds $\deg b$ since $a\ne0$, contradicting $b=b^3+ka^3$. This obstruction allows constructions split into residue classes such as $k=e+3h$, whose reduction has constant target.

The separation argument and the Gauss-valuation proof above are written proofs. The linked Lean module checks the finite residue arguments and normalized duplication formulas with only the standard mathematical axioms.
