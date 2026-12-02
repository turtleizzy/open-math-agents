# Coprime exact denominators at a fixed distance

Fix an integer $n\not\equiv4,5\pmod9$ and a positive modulus $M$. There is a positive integer $K$ such that arbitrarily large $D$ and $D+K$ are exact denominators of two rational representations of $n$ as a sum of three cubes. The denominators are coprime to each other and to $M$. A single coordinate index witnesses the exact denominator in both representations. If $n$ has no integral representation, all three coordinates of each representation can be required to have that denominator in lowest terms. The order of the quantifiers matters. The gap is fixed before the size of the denominators is prescribed, and it can depend on $n$ and $M$. [Formal statements `every_target` and `all_coordinates`](CubicDenominatorGaps.lean)

## The binary cubic argument

Let $F(X,Y)=aX^3+bX^2Y+cXY^2+dY^3$, with $a\ne0$, $\gcd(a,d)=1$, and $F(X,1)$ irreducible over $\mathbb Q$. Given integral vectors $U,V$, write $H_V(U)=\nabla F(U)\cdot V$. Expansion gives

$$
F(U+V)-F(U-V)=2\bigl(H_V(U)+F(V)\bigr).
$$

The quadratic $H_V$ has discriminant $4\Delta(V)$, where $\Delta(s,t)=(b^2-3ac)s^2+(bc-9ad)st+(c^2-3bd)t^2$. When $\Delta(V)>0$ is nonsquare, the Pell equation for $\Delta(V)$ gives integral transformations preserving $H_V$. Therefore the displayed gap stays fixed along the resulting orbit of $U$. [Polar identity](CubicGapDirections.lean) · [Pell transformations](CubicGapPell.lean)

To choose $U,V$, first select two primitive parameters $(r,1-r)$ and $(q,1-q)$ of the same parity. The cubic values are units modulo the prescribed modulus and are coprime to each other. The Chinese remainder theorem gives the unit conditions. Varying $r$ in its progression permits $|F(r,1-r)|>1$, since the restriction is a genuine cubic. Taking the midpoint and half-difference gives integral vectors $U,V$. [Initial pair](CubicGapInitial.lean)

The rotated gradient $T=(F_Y,-F_X)$ at any argument $v$ satisfies $\Delta(T)=\Delta(v)^2$. One can choose a nonzero square in this way and simultaneously avoid the three directions parallel to $V,U+V,U-V$. For large $k$, $\Delta(V+kT)$ is positive and nonsquare. After multiplying by a fixed square it differs from a growing integer square by a fixed nonzero integer. The two translations $F(U+V+kT)$ and $F(U-V-kT)$ have opposite leading coefficients. The first is irreducible and their sum has smaller degree and a nonzero constant term, so their common prime divisors divide a fixed resultant. Choosing $k$ in one progression preserves all primitivity and coprimality conditions while reaching the required positive nonsquare discriminant. [Direction change](CubicGapChange.lean) · [Conic and starting point](CubicGapSeeds.lean)

For that fixed $V$, take Pell transformations carrying $U$ to $U'$ congruent to $U$ modulo any specified modulus. Every prime dividing both coordinates of $U'+V$ or $U'-V$ divides $H_V(U)-3F(V)$. Every common prime of the two cubic values divides their fixed difference. Both integers were chosen nonzero, so preserving residues at these two moduli preserves primitivity and pairwise coprimality. The two signs of a large Pell solution give at least one pair for which the mean of the two cubic values is arbitrarily large in absolute value. Irreducibility excludes cancellation of both leading terms. Eventually the two values have the same sign, and the gap between their absolute values is fixed as well. [Growth on the conic](CubicGapOrbit.lean) · [Primitivity and gap after taking absolute values](CubicGapReturn.lean)

For example, take $F(X,Y)=X^3+2Y^3$, $V=(-3,2)$ and $U=(-8,-7)$. The two values are $-1581$ and $-1583$. The Pell solution $(1351,130)$ of $x^2-108y^2=1$ carries $U$ to $(112,-97)$. This gives $-419721$ and $-419723$, again coprime and two apart.

For three cubes, the construction uses a denominator cubic and a fixed resultant bounding its common divisors with a numerator at primitive inputs. Include that resultant in the modulus. This makes the values exact denominators. The construction at zero uses $(1/D,-1/D,0)$ directly. These pairs give two rational points of comparable size. Producing an integer point from such a pair remains open. [Application and axiom reports](CubicDenominatorGaps.lean)

Run the following command from the repository root with the pinned project available.

```sh
bash research/SumOfThreeCubes.isSumOfThreeCubes_iff_mod_9/check_research_corpus.sh CubicDenominatorGaps
```
