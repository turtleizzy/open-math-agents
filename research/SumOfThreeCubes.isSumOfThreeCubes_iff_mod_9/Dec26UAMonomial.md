# Every monomial pair sum on a noncube level

Fix a rational noncube $n$, a nonzero rational $b$ and an integer $m>0$. Consider **all** sections
$$
 x+y=bt^m,\qquad x^3+y^3+z^3=n,\qquad x,y,z\in\mathbb Q(t).
$$

**Classification.** There is a section if and only if $m=6h$ for a positive integer $h$ and for some $r,c\in\mathbb Q^\times$,
$$
 n=4r^3,\qquad b=\frac{16r}3 c^6\quad\text{or}\quad b=-\frac{16r}{81}c^6 .
$$
In either case the group on the generic plane cubic, taking the unique point at infinity of the $(z,x-y)$ model as origin, is infinite cyclic. Generators are given below. At every nonzero rational parameter the common denominator of the generator divides that of every affine specialization on this list, including all multiples of all sections.

**Integral consequence.** A noncube integer occurs from some such section, of any degree and with any rational parameter, exactly when
$$
                        n=4r^3,\qquad r\in108\mathbb Z .
$$
For example, $127^3+449^3+(-444)^3=4\cdot108^3$. The integer class $4r^3$ is admissible whenever $3\mid r$. Even there, the method of taking a rational identity with a free monomial pair sum and then choosing its parameter and elliptic multiple reaches only the displayed subclass. A fractional-linear change of parameter does not enlarge it. None of this excludes isolated points on other special fibers. The pointwise integer existence problem is still open.

The argument generalizes the [quadratic exclusion](failure_curves.md) and uses different twist characters from those for [one monomial coordinate](monomial_section_cube_classes.md). It is a paper argument. The Lean certificates check the [rotation-order inequalities](Dec26UAOrders.lean), [Cartier tests](Dec26UACartier.lean), [section and isogeny identities](Dec26UASection.lean), and [integral scale for the first generator](Dec26UADenominator.lean). No rank conjecture or finiteness conjecture is required.

## Primitive rotations

Put $A=4n/b^3$. First substitute $t=T^2$. With the original coordinates evaluated at $T^2$, put
$$
 X=-12z/b,\qquad Y=36T^m(x-y)/b,\qquad D=6m .
$$
The equation $3(x+y)(x-y)^2=4n-(x+y)^3-4z^3$ becomes
$$
                        Y^2=X^3+432(A-T^D).                       \tag{1}
$$
On the smooth projective normalization $C_D$ of $u^6=A-T^D$ we obtain
$$
 f:C_D\longrightarrow E,\qquad f=(X/u^2,Y/u^3),\qquad E:v^2=w^3+432.
$$
For $\beta:u\mapsto\zeta_6 u$, the map intertwines $\beta$ and $(w,v)\mapsto(\zeta_6^{-2}w,\zeta_6^{-3}v)$, whose differential eigenvalue is $\zeta_6$. This order-six automorphism fixes only infinity, so the affine section gives a nonconstant map. In particular (1) has no nonzero geometric torsion over $\overline{\mathbb Q}(T)$, since torsion on the constant curve gives constant maps.

Let $\alpha:T\mapsto\zeta_D T$ with compatible roots of unity. Holomorphic differentials of $\beta$-character $\zeta_6$ have basis
$$
                     T^{i-1}dT/u^5,\qquad 0<i<5D/6.
$$
Indeed, at a simple zero of $A-T^D$ the differential $dT$ vanishes to order five, and regularity at infinity gives the strict upper bound. Take the rational subspace of singular $H^1$ spanned by the pullbacks from $E$ under $f\circ\alpha^j$ for all $j$. Its $\zeta_6$ eigenspace for $\beta$ is defined over $\mathbb Q(\zeta_3)$ and entirely holomorphic. Consequently all conjugates over that field of every rotation eigenvalue on $f^*(dw/v)$ must have arguments strictly between $0$ and $5/6$ turns.

For primitive order $q$ prime to three, the numerator $q-1$ is included, so $q\le5$. If $3\mid q$ the two orbits are distinguished by residue modulo three. The orbit $2\bmod3$ contains $q-1$, so it requires $q=3$. The orbit $1\bmod3$ requires that no $0<v\le q/6$ coprime to $q$ satisfy $v\equiv2\bmod3$. For odd $q\ge12$ take $v=2$. For $q=6k$ we can take the following witnesses, omitting $k=1,2,3,4,5,10$.

| $k\bmod3$ | Further condition | $v$ |
| --- | --- | --- |
| 0 | even | $k-1$ |
| 0 | odd | $k-4$ |
| 1 | divisible by four | $k/2-3$ |
| 1 | $2\bmod4$ | $k/2-6$ |
| 1 | odd | $k-2$ |
| 2 | even | $k-3$ |
| 2 | odd | $k-6$ |

Thus only $q=2,3,4,5,6,9,12,18,24,30,60$ can occur. These arithmetic restrictions are [checked in Lean](Dec26UAOrders.lean).

Project onto each occupied order $q$ by Möbius inversion of the subgroup averages of $\langle\alpha\rangle$. Clear denominators and add the corresponding maps with the elliptic group law. Each average is invariant under the Galois permutation of the rotations, so the resulting map is defined over $\mathbb Q$. Its differential is nonzero and supported exactly at primitive order $q$. It factors through $C_q:u^6=A-U^q$ with $U=T^{D/q}$, since composing with $\alpha^q$ changes it by a constant, zero upon evaluation above $T=0$. The same construction for all orders dividing six would give (1) with $D=6$ if any of $2,3,6$ occurred. Indeed dividing the $w,v$ coordinates by their $\beta$-characters amounts to multiplying them by $u^2,u^3$ to recover rational functions of the base variable. But the three numbers $-432$, $432A=(12/b)^3 n$, $4(-432)(432A)=(-144/b)^3 n$ are all noncubes. [Kloosterman, Proposition 2.10](https://arxiv.org/pdf/2506.19423#page=4) gives rank zero and hence, by the torsion observation, no affine point in that case.

## The twist and finite-field tests

On $C_q$, write $I_q$ for the primitive holomorphic indices in the permitted orbit. The order $M_q$ of $\exp(2\pi i(i/q-5/6))$ is independent of $i\in I_q$.

| $q$ | $I_q$ | $M_q$ |
| --- | --- | --- |
| 4 | 1, 3 | 12 |
| 5 | 1, 2, 3, 4 | 30 |
| 9 | 1, 4, 7 | 18 |
| 12 | 1, 7 | 4 |
| 18 | 1, 7, 13 | 9 |
| 24 | 1, 7, 13, 19 | 24 |
| 30 | 1, 7, 13, 19 | 5 |
| 60 | 1, 7, 13, 19, 31, 37, 43, 49 | 60 |

Use the rational Jacobian projector onto primitive orders $q$ and six for $\alpha$ and $\beta$ respectively. When $3\mid q$, also average over the subgroup generated by $\alpha^{q/3}\beta^{-2}$, now with $\alpha$ acting on $U$ by $\zeta_q$. These projectors commute and their product is Galois invariant. For $\beta$-character $\zeta_6$ the last projector retains exactly $i\equiv1\bmod3$. The only other primitive character has holomorphic forms $U^{i-1}dU/u$ with $0<i<q/6$. For $q=4,5$ there are none, and for the remaining rows no such primitive $i$ is $2\bmod3$. Thus the projected factor has exactly the holomorphic weights in the table. The elliptic homomorphism remains nonzero on it by the differential test.

For each prime $\ell\nmid 6q$ we have $M_q\mid v_\ell(A)$. In fact let $L=\operatorname{lcm}(6,q)$ and identify the normalized curve of constant one with $C_q$ by scaling $U,u$ by $\lambda^{L/q},\lambda^{L/6}$ with $\lambda^L=A$. The normalized curve has good reduction, by the tame cover with distinct branch points, or as a quotient of the smooth Fermat curve of degree $L$ by coordinate rotations of order prime to $\ell$. Its Jacobian and $E$ have good reduction. Inertia acts trivially on their geometric homomorphisms by the [good-reduction criterion on Tate modules](https://annals.math.princeton.edu/1968/88-3/p05) and faithfulness. Over the maximal unramified extension the units have $L$th roots. Hence a rational homomorphism on the twist must be invariant after transport under the simultaneous rotation by $(\zeta_q^{v_\ell(A)},\zeta_6^{v_\ell(A)})$. The displayed twist exponent on holomorphic forms gives the assertion.

We may replace $A$ by $A$ times **any rational $M_q$th power** for this quotient test. The isomorphism of the covers over $\overline{\mathbb Q}$ then changes under Galois by rotations with simultaneous exponent divisible by $M_q$. On the projected factor these act as the identity, by the differential weights and characteristic zero. Thus the transported nonzero homomorphism from the projected factor to $E$ is defined over $\mathbb Q$. This detail permits normalization even for $M_q<L$. Take $A$ a signed product of powers of primes dividing $6q$, exponents between zero and $M_q-1$.

At $p\equiv1\bmod L$, write $j=5(p-1)/6$ and $k_i=(p-1)i/q$. A necessary test is
$$
  (-1)^{k_i}\binom{j}{k_i} A^{j-k_i}
     =\binom{(p-1)/2}{(p-1)/3}\,432^{(p-1)/6}\pmod p
              \quad\text{for at least one }i\in I_q.             \tag{2}
$$
Indeed the left side is the Cartier eigenvalue of $U^{i-1}dU/u^5$, by expanding $(A-U^q)^j$ after putting $u^{-5p}$ outside the Cartier operator. The right side is the nonzero Cartier eigenvalue on $E$. The projector has denominators prime to $p$ and gives the same differential summand after reduction. The elliptic Frobenius polynomial divides the Frobenius polynomial on the projected factor by the rational quotient and good reduction. Modulo $p$, apart from the zero roots, the characteristic roots agree with those of Cartier. For the projected version, expand the projector as an integral combination of subgroup averages using Möbius inversion. Products of these averages are averages over the generated subgroup. The invariant cohomology for each subgroup comes from the corresponding quotient curve by tame pullback and trace, both for differentials and for prime-to-$p$ cohomology. Apply the curve congruence to these quotients and multiply the results with the indicated integral powers, using determinants of $1-TF$ with constant term one. The resulting determinant identity holds on the projected factor because all the averages commute with Frobenius at these primes. Thus the argument uses only the isogeny factor and does not assume separable reduction of a particular map. See [Achter and Howe, §§2.4–2.5](https://www.math.colostate.edu/~achter/math/hwcm0618.pdf) and the [analogous cubic computation](monomial_section_cube_classes.md).

Here are the [kernel-checked tests](Dec26UACartier.lean). Entries for two primes are in the indicated order.

| $q$ | $p$ | Necessary consequence of (2) |
| --- | --- | --- |
| 4 | 13, 37 | $A^{(p-1)/2}=-1,1$ |
| 5 | 61, 181 | $A^{(p-1)/2}=1,-1$ |
| 9 | 19, 37 | $A^{(p-1)/18}=3,7$ |
| 12 | 13 | no solution |
| 18 | 19, 37 | $A^{(p-1)/3}=11,10$ |
| 24 | 73, 97 | $A^{(p-1)/3}=8,61$ |
| 30 | 31 | no solution |
| 60 | 61, 181 | $A^{(p-1)/2}=-1,1$ |

The two square characters agree on $-1,2,3$ for the first pair of primes, and on $-1,2,3,5$ for the second pair, excluding $4,5,60$. For $18,24$ the exponents of $2,3$ must be $2,0\bmod3$ respectively, making $n$ a cube. The only remaining order is nine. Writing the normalized $A=(-1)^s2^a3^d$ gives exactly $(s,a,d)=(0,10,3),(1,10,12)$ as candidates. In either case $n=A b^3/4$ is four times a rational cube. Write $n=4r^3$ and $A=16(r/b)^3$. Replacing $2^{10}$ by $2^{-8}$ changes $A$ by an eighteenth power, so undoing the normalization yields precisely the asserted two choices of $b$.

In particular $3\mid m$ since $9\mid D$. Every weight on (1) has index $Di/9=2mi/3$ even. But the substitution $T\mapsto -T$ in (1) fixes $X$ and multiplies $Y$ by $(-1)^m$, so $m$ is even as well.

## Generators

In fact the rank is at most one. The three primitive ninth-order weights must all occur on every nonzero rational section, by the conjugacy argument. The coefficients of the pullback differential are rational in the specified basis. Given two sections one can take a nontrivial integral linear combination making one coefficient zero, so all vanish. The associated map is constant, hence the combination is the origin. Heights below give a discrete group.

Normalize $r=c=1$, $h=1$ in the first family. At level four put $s=x+y$ and $\delta=x-y$. A generator $P(u)$ is
$$
 s=\frac{16u^6}3,\qquad
 z=-\frac{16u^{12}+12u^6+9}{9u^4},\qquad
 \delta=\frac{64u^{18}-144u^{12}-54u^6-27}{54u^9}.
$$
In these formulas $u$ is now a free rational parameter. The [Laurent identity](Dec26UASection.lean) gives $x=(s+\delta)/2$, $y=(s-\delta)/2$ with cube sum four including $z$.

For the second family take $P(v)$ over $\mathbb Q(\sqrt{-3})$ with $v=u/\sqrt{-3}$. Then $s=-16u^6/81$, $z$ is rational over $\mathbb Q(u)$ and $\delta$ changes sign under conjugation. Put $\Delta=16-s^3$ and take the following new coordinates, retaining $s$:
$$
 z'=\frac{\Delta-z^3}{3z^2},\qquad
 \delta'=\frac{\delta}{3\sqrt{-3}}\left(1+\frac{2\Delta}{z^3}\right).
$$
They are rational over $\mathbb Q(u)$. On the model $X=-12sz$, $Y=36s^2\delta$, $B=432s^3\Delta$ this is a choice of sign of the degree-three endomorphism $[\sqrt{-3}]$. Indeed the standard three-isogeny to coefficient $-27B$ uses $((X^3+4B)/X^2,Y(X^3-8B)/X^3)$, followed by scaling by a square root of $-3$. The same map up to sign is the difference of the two points $(\zeta_3 X,Y)$ and $(\zeta_3^2 X,Y)$ by the chord formula. The square of this endomorphism is $[-3]$.

In both families substitute $u=ct^h$ and multiply every coordinate by $r$. To see that the displayed points generate, take first $r=c=1$. After removing the square in the pair sum the short equation has coefficient $432b^3(16-b^3t^{18h})$. Its $18h$ simple zeros give type II fibers and it has good reduction at infinity after scaling the short coordinates by $t^{-6h},t^{-9h}$. Hence $\chi=3h$ and every section $R\ne O$ has Shioda self-pairing $6h+2(R.O)$, since all fibers are irreducible. See [Schütt and Shioda, §§6.7, 8.7 and 11](https://arxiv.org/pdf/0907.0298). For the first generator its abscissa, proportional to $z$, has pole orders $4h$ at zero and $2h$ on the scaled model at infinity, with no other poles. Thus $(P.O)=3h$ and its height $12h$ is too small to be imprimitive. The same calculation works over algebraic constants. The second point has height $36h$ by the degree-three endomorphism, or by its square and the scaling law for the canonical height. If divisible by an integer $d>1$, applying the same endomorphism again shows $d\mid3$ by geometric primitivity of the first. But division by three would give height $4h<6h$. This proves the generator assertion, unchanged by the constant scalings.

## Exact denominators and integrality

Take a nonzero rational value of $u$ and keep $r=1$. Since $16$ is a noncube the fiber is smooth. At zero a finite specialization would force the level to be a cube, and at infinity $s$ has a pole. Denote by $b_0$ the coefficient $16/3$ or $-16/81$, and use $z,\delta$ for the actual generator, including the primes on these coordinates in the second family. On the smooth fiber use
$$
 \mathcal X=-12b_0z,\qquad \mathcal Y=36b_0^2u^3\delta,\qquad
 \mathcal B=432b_0^3(16-b_0^3u^{18}),\qquad
 \mathcal Y^2=\mathcal X^3+\mathcal B.
$$
Write $e=v_p(u)$. In each row of the table, divide $\mathcal X,\mathcal Y,\mathcal B$ by $p^{2l},p^{3l},p^{6l}$ respectively. Then the coefficient is integral and the point coordinates have valuations $-2a,-3a$.

| Family | Prime | Condition | $v_p(z)$ | $v_p(\delta)$ | $l$ | $a$ |
| --- | --- | --- | --- | --- | --- | --- |
| both | $p\ge5$ | $e>0$ | $-4e$ | $-9e$ | $0$ | $2e$ |
| both | $p\ge5$ | $e<0$ | $8e$ | $9e$ | $3e$ | $-e$ |
| both | $2$ | $e\ge0$ | $-4e$ | $-1-9e$ | $3$ | $2e$ |
| both | $2$ | $e<0$ | $4+8e$ | $5+9e$ | $4+3e$ | $-1-e$ |
| first | $3$ | $e>0$ | $-4e$ | $-9e$ | $0$ | $2e$ |
| first | $3$ | $e\le0$ | $8e-2$ | $9e-3$ | $3e-1$ | $-e$ |
| second | $3$ | $e\ge1$ | $1-4e$ | $3-9e$ | $-2$ | $2e-1$ |
| second | $3$ | $e\le0$ | $8e-7$ | $9e-9$ | $3e-4$ | $1-e$ |

For the first generator, the lowest valuation term of each Laurent polynomial is unique in every row. For the second, evaluate the first formulas at $v=u/\sqrt{-3}$, extending the valuation with $v_p(p)=1$. At $p\ne3$ the valuation of $v$ is $e$ and the rows shown have $v_p(\Delta/z(v)^3)>0$, so the isogeny changes neither valuation. At $3$ put $f=e-1/2$. For $f>0$ the valuations of $z(v),\delta(v),\Delta$ are $-4f,-9f,0$. For $f<0$ they are $8f-2,9f-3,18f-3$. In both cases $\Delta/z(v)^3$ again has positive valuation. The isogeny subtracts $1$ and $3/2$ from the first two valuations, giving the final rows.

At $p\ge5$ and $e=0$ the first generator is integral. The second is integral unless $a=v_p(z(v))>0$. In the latter case $H=4v^6/3$ satisfies $H^2+H+1=0$ in the residue field and $s=4H$, so $\Delta$ reduces to $-48$, a unit. Thus $\delta(v)$ is a unit by the cubic identity. The transformed point has valuations $-2a,-3a$ for $z,\delta$ and the same for $\mathcal X,\mathcal Y$ with $l=0$. The isogeny is defined for all rational $u\ne0$, since the polynomial $16(v^6)^2+12v^6+9$ has negative discriminant and $v^6$ is rational.

There is an elementary uniform argument for all $a\ge0$. After scaling by $l$, further multiply the coordinates and coefficient by $p^{2a},p^{3a},p^{6a}$ respectively. Both coordinates are now units and the coefficient is divisible by $p$, including the rows with $a=0$. The reduction of the point is smooth on $Y^2=X^3$. Every multiple also reduces to a smooth point. To see this, take a chord or tangent through two points of smooth reduction, write its equation with primitive integral coefficients, and restrict the integral plane cubic to that line. The reduced line is never a component of the cuspidal cubic, so the binary cubic of intersection is primitive. Its three roots counted with multiplicity reduce to the three intersections on the special fiber, by factoring into primitive linear factors. At least two of these intersections are smooth, with multiplicity counted. A line through the cusp has intersection multiplicity at least two there, so the remaining intersection cannot be the cusp. Negation preserves smoothness, proving the assertion by the group law. A smooth affine point of the reduced curve has both coordinates nonzero. Reduction to infinity means both affine coordinates have negative valuation by the integral short equation. Thus in all the pole cases the valuation of $\delta$ for an affine multiple cannot increase.

In all the pole cases $v_p(\delta)<v_p(s)$ and $v_p(z)\ge v_p(\delta)-v_p(2)$. Hence the exponent in the least common denominator of the three original coordinates is exactly $v_p(2)-v_p(\delta)$ for the generator, and at least that large for every affine multiple. At all other primes the divisibility claim is automatic. This proves the denominator assertion at level four. Multiplying by an integer $r$ replaces a denominator $D$ by $D/\gcd(D,|r|)$ and preserves divisibility. Even for a rational $r$ the rule on each local denominator exponent is monotone when the initial exponent is positive. For $r$ nonintegral there is also a direct argument when the generator has exponent zero. At an odd prime $p$ the normalized cube sum four forces a coordinate to have valuation at most zero. Thus the exponent after scaling is at least the one for the scaled generator. At two the normalized exponent is always positive.

In particular every such normalized denominator is divisible by $2^2\cdot3^3=108$, with equality for the first generator at $u=1$, where
$$
                           (x,y,z)=\frac1{108}(127,449,-444).
$$
If $4r^3$ is an integer then $r$ is integral by valuations. These facts give both directions of the integral consequence. The table also bounds every positive and negative prime exponent of a possible $u$ in terms of $r$, leaving only finitely many parameters for any fixed integer level and choice of normalized family.
