# An obstruction to a two-pole construction for 114

A rational curve with two real quadratic conjugate points at infinity is a potential source of integral points through a Pell equation. For 114, a curve of this kind cannot be invariant under a transposition that exchanges its poles.

Write $X_n$ for the projective surface $x^3+y^3+z^3=nD^3$. Suppose a geometrically rational curve on $X_{114}$ has normalization with exactly two points over $D=0$, and that interchanging $x,y$ preserves the curve and exchanges those points. On the geometric normalization the induced involution of the projective line has exactly two fixed points in characteristic zero. The unordered fixed-point pair is defined over the rationals, so each fixed point is defined over an extension of degree at most two. Its image has $D\ne0$, since the poles are exchanged. The projective equality $[x:y:z:D]=[y:x:z:D]$ now forces $x=y$. This would give a point with nonzero denominator on $2x^3+z^3=114D^3$ over a field of degree at most two.

Over the rationals the last equation has only its zero triple. The nonzero cubes modulo 19 form a subgroup and 2 is outside it, since $2^6\equiv7\pmod{19}$. After clearing rational denominators, both $x,z$ must be divisible by 19. Then $19^3\mid114D^3$ forces $19\mid D$. Dividing all coordinates by 19 and using descent proves the claim.

Here is the extension argument. Put $F(x,z,D)=2x^3+z^3-114D^3$. A point over a quadratic extension has coordinates $A+B\sqrt\Delta$ with rational triples $A,B$. If $A,B$ are dependent, the point is proportional to a rational triple. Otherwise the line $A+tB$ yields a rational cubic in $t$ divisible by $t^2-\Delta$. If its degree drops, $F(B)=0$ gives a rational point. If its degree is three, its rational linear factor supplies a rational point. Both possibilities contradict rational anisotropy. Lean verifies the descent and the two coefficient equations over quadratic algebras. [Checked quadratic obstruction](SymmetricPellObstruction.lean)

For a degree-six candidate intersect the surface with a quadric and let $S=x+y$. On the boundary the line $z=tS$ passes through the rational flex $[1:-1:0]$. Its other two points have quadratic discriminant $-3(1+4t^3)$, up to a rational square. When this is positive and nonsquare, they form a pair of distinct real quadratic conjugates. The quadratic polynomial
$$
 Q_0=\frac{(z-tS)^3-(x^3+y^3+z^3)}{S}
$$
cuts out precisely three copies of each of these two points on the boundary elliptic curve. Indeed, the divisor of the numerator before division on that curve is three times the divisor of the line $z-tS$, and the line $S=0$ cuts out three copies of the flex. The quadrics with this restriction are proportional to $Q_0+D L$, with $L$ a linear form. Thus a degree-six construction for 114 using an irreducible rational intersection with those two poles requires $L$ to have a nonzero $x-y$ coefficient. If the intersection is reducible, the involution can exchange components and the obstruction applies only to invariant components.

The obstruction concerns this symmetry. An asymmetric curve with those poles could still exist. Even if one is found over the rationals, producing integral points on it requires control of the denominators in its map to the cubic surface.
