# One non-axis monic direction for all admissible congruence targets

Set
$$
 B=8\prod_{3\le p\le200\atop p\ \mathrm{prime}}p,\qquad V=(B,-B,1).
$$
Let $n$ be **any** integer, including zero. The following are equivalent.

* $n\not\equiv4,5\pmod9$.
* Some $C\in\{1,5,11,55\}$ has the following property. For every modulus $M\ge1$ there are infinitely many positive pairwise-coprime integer triples $(C,y,z)$ on distinct levels $n'=C^3+y^3+z^3\equiv n\pmod M$. For each triple the monic line restriction $F((C,y,z)+sV)-n'$ has the integer root $s=0$ and splits over exactly $\mathbb Q(\sqrt{-3})$.

The same explicit direction, quadratic field and four-coordinate list work for all $n$. The choice within the list depends only on $n\bmod63$. For each $M$ the two moving coordinates can be taken on one simultaneous arithmetic progression. The converse follows already at $M=9$ from the cube residues. The positive facts here concern represented levels in every neighborhood of a given integer in the finite integral topology. They supply no bound forcing $n'=n$ in the ordinary integers. For the alternative direction $(1,-1,1)$, the [thirteen-adic obstruction](MonicDirectionLocalClosure.md) excludes this same quadratic field when $v_{13}(n)=1$.

## The local equations

Write
$$
 b_R=B^2(x+y)+z,\quad A_R=B(x^2-y^2)+z^2,\quad H(R)=4A_R-3b_R^2.
$$
The monic line polynomial is $s(s^2+3b_Rs+3A_R)$ and its residual discriminant is $-3H(R)$. The double midpoint $U=2R-3b_RV$ satisfies $B(U_1^2-U_2^2)+U_3^2=H(R)$. [Checked identities and residue choices](MonicDirectionUniversal.lean)

At primes $p\le200$, the difference $H(R)-z^2$ is divisible by $B$ on all integral coordinates. In particular if $z$ is a unit, $H(R)$ is locally a nonzero square, using the modulus eight at two. We choose the fixed $C$ so that $y^3+z^3=n-C^3$ has an integral local solution with $z$ a unit and at most one nonunit among $C,y,z$.

At three choose the sign of the unit $C\pmod3$ so that $n-C^3\bmod9$ is a sum of one residue in $\{0,1,-1\}$ and a second one in $\{1,-1\}$. This is possible for each of the seven admissible residues. After fixing an integer $y=0,1$ or $-1$, the number $n-C^3-y^3$ is a unit congruent to $1$ or $-1$ modulo nine and has a cube root in $\mathbb Z_3$. At seven the same two finite sets of residues suffice in $\mathbb F_7$ after choosing the sign of $C^3$. Any such $z$ lifts at its unit cube derivative. The four listed values of $C$ realize the two sign choices independently: modulo three, $5,11$ both give $-1$, and modulo seven their cubes are respectively $-1,+1$. The simultaneous finite assertion for all $63$ residue classes is checked in Lean.

All the candidate first coordinates are odd. At two take the parity of $y$ so that $n-C^3-y^3$ is odd; this has a cube root in $\mathbb Z_2$. At $p\equiv2\pmod3$, $p\ge5$, choose $y$ such that $y^3\ne n-C^3$, and also $y\ne0\pmod p$ if $p\mid C$. The cube map is bijective in the residue field, giving a nonzero $z$ which lifts. At the remaining small primes $p\ge13$, $C$ is a unit. When $n-C^3=0\pmod p$ take $z=-y$ with $y$ a unit and lift $z$. Otherwise the smooth plane cubic $Y^3+Z^3=(n-C^3)W^3$ has at least $p+1-2\sqrt p>6$ rational points. Infinity and $Z=0$ account for at most six, giving the required unit $z$. These arguments work for the one selected $C$, without prescribing extra prime divisors of that integer.

## All large primes

For $p>200$ both $C$ and $B$ are units. Write $k=n-C^3\bmod p$. When $k\ne0$, use the elliptic plane cubic $E:Y^3+Z^3=kW^3$ and the cover with square root of
$$
 H(CW,Y,Z)=4B(C^2W^2-Y^2)+4Z^2-3\big[B^2(CW+Y)+Z\big]^2 .
$$
The ternary quadratic has determinant $-16B^2C^2$, using the matrix determinant lemma and $F(V)=1$. Its restriction to $E$ cannot be a square of a rational section: such a square root would extend as a global section of $\mathcal O_E(1)$ and hence come from a plane linear form, forcing equality of quadrics on the ambient plane. The double cover is geometrically integral and its smooth projective normalization has genus at most four by Riemann–Hurwitz. Exclude $H=0$ and the five lines
$$
 W=0,\quad Y=0,\quad Z=0,\quad CW+Y=0,\quad
 (3B^3-1)CW+(3B^3+1)Y+3BZ=0.
$$
They remove at most $42$ geometric points from the normalization, whereas $p+1-8\sqrt p>42$. We get unit affine $y,z$, a nonzero square root, and unit ruling coordinates where required below. Both the cube and square equations lift at unit derivatives. [Details of the same genus calculation](MonicDirectionLocalClosure.md) [Weil's curve bound](https://excerpts.numilog.com/books/9782402625296.pdf)

Suppose $k=0$. First restrict to the line $z=-y$. The discriminant of $H(C,y,-y)$ as a quadratic in $y$ is
$$
 16BC^2(B-1)(3B^2-3B+1).
$$
When this is nonzero, $s^2=H(C,y,-y)$ is a nonsingular projective conic and has $p+1$ points. Remove infinity, $y=0$, $C+y=0$, $s=0$, and the last ruling line above, at most ten points. That last line does not contain the entire chosen $z=-y$ line: this would require $3B^3=1$ and $3B=2$, which are incompatible over every such prime. If $B=1\pmod p$, the restriction is the nonzero constant $C^2$, and choosing $y$ outside a finite list works directly.

In the remaining case $3B^2-3B+1=0\pmod p$; then $[3(2B-1)]^2=-3$, so $p\equiv1\pmod3$. There are three distinct rational lines $Y^3+Z^3=0$ through $[1:0:0]$ in coordinates $[W:Y:Z]$. At most two lines through a point can be tangent to the nonsingular conic $H=0$, by the dual conic. A third line has nondegenerate binary restriction of $H$ and gives a nonsingular conic as above. None of the additional excluded lines contains it: in particular the last ruling line has nonzero constant coefficient $(3B^3-1)C=2(B-1)C$ in this case. The same count gives a good point and lifts.

At the small primes any initially vanishing chart denominator can be avoided by a small perturbation maintaining the fixed $C$ and exact $F=n$. When $n\ne C^3$ in $\mathbb Q_p$, $y^3+z^3=n-C^3$ is smooth geometrically integral, so has an open arc through the lifted point and a finite intersection with each excluded line. For the literal equality $n=C^3$, choose locally on $z=-y$ with $y$ a unit when $p\mid B$; this keeps $H$ a nonzero square. Along that line $C+y$ and $(3B^3-1)C+(3B^3+1-3B)y$ each exclude at most one value in $\mathbb Q_p$. Pairwise local coprimality is automatic there when $y,z$ are units. The integral neighborhoods, unit conditions and nonzero-square conditions are open.

## The integral progression

The split quadric for the doubled midpoint has a ruling
$$
 U=(u,\ u+2lt,\ lu+(l^2+B)t),\qquad c=lu+(l^2-B)t.
$$
This is the factorization $(U_3+c)(U_3-c)=B(U_2-U_1)(U_2+U_1)$. Recover $l=(U_3+c)/(U_1+U_2)$ and $t=(U_2-U_1)/(2l)$ in the open chart. The excluded linear factors above correspond to $U_1+U_2=2(C+y)$ and $U_2-U_1=2[(3B^3-1)C+(3B^3+1)y+3Bz]$. Given $U$, the third point is $R=(U-3b_U V)/2$. The line polynomial at $R$ has the claimed splitting field whenever $c\ne0$.

In the parameters $(t,u)$, write each coordinate of $R$ as a linear row. The first row is
$$
 X_t=-3B(2B^2l+B+l^2)/2,\qquad X_u=-(6B^3+3Bl-1)/2 .
$$
The three determinants of the rows in pair order $xy,xz,yz$ are
$$
 -(3B^2+l)/2,\qquad (3B^4+3B^2l+B+l^2)/2,\qquad
 -(3B^4+3B^2l-B+l^2)/2 .
$$
The integral polynomial identity $-3B(2X_t)+(3Bl+1)(2X_u)=3B^3+1$ gives a uniform finite set of possible content primes. [Ruling and determinant certificates](MonicDirectionUniversal.lean)

Let $S$ consist of all primes $\le200$ and the prime divisors of $3B^3+1$, and write $A=\mathbb Z[1/\prod_{p\in S}p]$. For the finitely many places in $S$ or dividing the given modulus $M$, choose local triples and slopes in the open chart as above. By CRT after clearing supported denominators choose a single $l\in A$ as close to these slopes as required and satisfying $l<-3B^2$ over the reals. Slopes at large places outside $S$ are integral by the unit exclusions. The first row gives the unit ideal over $A$, so $x=C$ has an $A$-point and the full $A$-line has direction $(-X_u,X_t)$. Choosing $l$ sufficiently close, the parameters on the local $x=C$ line can be maintained as close as desired to the original local parameters by solving for one coordinate at a nonzero row coefficient. Require integrality, local pairwise coprimality and $F\equiv n$ to the required finite precision at all prescribed places.

Outside $S$, the chosen $C$ is already a unit, so the only possible common divisor comes from $y,z$. Its prime must divide the nonzero $yz$ minor. The other two minors cannot simultaneously vanish there, since $l=-3B^2$ would make twice the $xz$ minor equal to $B(3B^3+1)$. Thus at each additional candidate prime at most one parameter class on the affine line $x=C$ can give $y=z=0$. Another application of CRT over $A$ imposes all these conditions and the previously required finite neighborhoods. Moving the resulting parameter by a sufficiently divisible positive integer period preserves every restriction. All three coordinates are then ordinary integers because they belong to $A$ and are integral at every prime of $S$.

Both $xy,xz$ minors are positive for $l<-3B^2$, so $y,z$ increase along the period and are eventually positive. At most one parameter has $c=0$ since $c$ is a nonzero linear form and cannot vanish identically on $x=C\ne0$. This proves the claim. In particular the infinite claims are mathematical deductions using the Weil bound and approximation; the separate Lean module certifies the line, ruling, resultant, determinants, discriminant calculation and the simultaneous finite $9,7$ choice.

## How often this fixed-coordinate family can hit the exact target

Even allowing signed coordinates and removing the splitting-field restriction, at most $O(X^{2/3})$ distinct exact levels of absolute value at most $X$ have a coordinate in this four-element list. For fixed $C$, put $d=y+z$, $e=y-z$. The case $d=0$ gives only $n=C^3$. Otherwise
$$
 4|y^3+z^3|=|d|(d^2+3e^2)\ll X.
$$
Therefore $0<|d|\ll X^{1/3}$ and $|e|\ll (X/|d|)^{1/2}$. Summing over $d$ gives $O(X^{2/3})$ pairs and hence at most that many levels. Thus a density-one proportion of admissible integers has every congruence witnessed by the restricted family yet has no exact representation with any of its four first coordinates. This counts only the constrained family. Exact representations with other first coordinates remain possible.
