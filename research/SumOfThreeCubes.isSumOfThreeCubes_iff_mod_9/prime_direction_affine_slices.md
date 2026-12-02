# Prime directions at and beyond square-root height

Fix an aligned primitive source `P=(a,b,z)`, where `P₁+P₂≡0 mod 9`, `3∤ab`, `3|z`, and `F(P)=27n` for the sum of the three coordinate cubes. Assume that `n` is a noncube and the source has the open 3-adic direction supplied in the local construction. Put `L=(a+b)/3` and `k=a−b`; both are nonzero, and `3|L`. We use directions

```
V=(u,3−u,3h),      H=max |Vᵢ|,       q=F(V)/9=u²−3u+3+3h³,
m=ΣPᵢVᵢ²/3,         B=ΣPᵢ²Vᵢ/3,       Δ=m²−4qB.
```

In an aligned direction `(u,−u+3l,3h)` with the normalized leading coefficient a 3-adic unit, `u² l` is a unit modulo 3. Multiplication by the unit `1/l` sets `l=1` and multiplies the discriminant by a fourth power. Consequently one can prescribe a class `(u,h)≡(u₀,h₀) modulo 3^e` with `3∤u₀` on which `Δ` is a nonzero square over the 3-adic field. Every integral specialization of this class is primitive since its first two coordinates have gcd one. [Construction at three](ramified_prime_direction_square.md)

## An unconditional supply with at most two prime factors

Choose any fixed positive even `h≡h₀ mod 3^e`. The positive monic quadratic `f_h(u)=q` has negative discriminant `−3−12h³`. It is odd at every integer and is a 3-unit throughout the progression. At every prime `p>3` it has at most two roots modulo `p`. Furthermore

```
3m−(a+b)q=3(a−b)u+constant.
```

Since `a≠b`, the resultant of `q` and `3m` in `u` is nonzero. At each of its prime divisors above three choose, by CRT, a residue for `u` with `q` nonzero there. One can impose the same condition at any other finite list of primes. After this restriction the polynomial in the progression parameter is irreducible, has positive leading coefficient, and has no fixed prime divisor. Iwaniec's theorem gives infinitely many positive `q` having at most two prime factors counted with multiplicity. Once `u>3h³+2`, `(u−2)²<q<(u−1)²`, so these are primes or products of two distinct primes. We have `H/√q→1`, `m∼L u²`, and `B∼L k u`. Thus `Δ>0` for large `u`. At every prime factor `p|q` it reduces to the nonzero square `m²`, so it is a square over the corresponding local field by Hensel. Under the single-polynomial case of Schinzel's Hypothesis H, the same progression supplies infinitely many genuine primes. [Iwaniec, Invent. Math. 47 (1978), 171–188](https://doi.org/10.1007/BF01578070) · [Schinzel and Sierpiński, Acta Arith. 4 (1958), 185–208](https://pldml.icm.edu.pl/pldml/element/bwmeta1.element.bwnjournal-article-aav4i3p185bwm)

## Conditional genuine primes at linear height

Choose positive even `w≡h₀ mod 3^e` and positive `d≡u₀ mod 3^e` with `w≡0, d≡2 mod 7`. Put `c=2d−3>0` and let `t` range over multiples of `3^e`. Define

```
h=w−12t²,       u=72t³−9wt+d,
q=72c t³−27w²t²−9cw t+d²−3d+3+3w³.
```

Expansion gives the stated identity for `q=F(V)/9`. It is a positive-leading cubic with no rational root, since modulo seven it reduces to `2t³+1`. It has no fixed prime divisor on the progression. At 2 and 3 its values are units. For `p>3` all three nonconstant coefficients could vanish only if `p|c,w`, in which case the constant term is `3/4 mod p`. A nonzero cubic has fewer than `p` roots at all remaining primes.

One can arrange the resultant of `q(t)` and `3m(t)` to be nonzero. To verify this is an open condition in `(w,c)`, specialize initially to `w=0` in the field of rational functions in `c`. Modulo `q`, we have `t³=−(c²+3)/(288c)` and `u=(c²+6c−3)/(4c)`. The generic cubic `q` is irreducible over this field, since `(c²+3)/c` has a simple pole at `c=0`. The residue of `3m` is a rational constant plus `1296z t⁴`. If `z≠0`, the latter reduces to a nonzero multiple of `t`. If `z=0`, the constant is `a u²+b(3−u)²`, with nonzero leading coefficient in `u`. Hence the resultant is a nonzero polynomial in the parameters. The integral congruence classes contain a Zariski dense set of positive pairs, so there is a choice obeying all these requirements.

As `t→+∞`, `H/q→1/c`, `m/u²→L`, and `B/u→Lk`. Under the same single-polynomial Hypothesis H we get infinitely many primes, with the discriminant split at the real place, at three, and at each such prime apart from the finitely many dividing the resultant. The approximation deliberately stops before deleting the last cubic term. In the parametrization `h=w−3s², 2u−3=18s³−9ws+c`, setting `c=0` gives `2u−3=−9s(h+s²)`. For `h` 3-adically integral and `u` a unit, this identity is impossible: integral `s` gives a multiple of nine, while `v₃(s)<0` makes the right side have valuation `2+3v₃(s)<0`.

Even on this higher path eventual global splitting fails for a generic permissible choice of constants. For a square `Δ`, its small integral half-factor `r` satisfies `r(m−r)=qB`. As `qB/m²→0`, we have `r=qB/m+o(1)→kc`. Thus eventually `r=kc`. The polynomial `qB−kc m+(kc)²` has coefficient `−864c z²−648w²(a²−b²)` in degree five. This can be kept nonzero in the same parameter lattice since `a²−b²≠0`. There are then only finitely many globally split parameters. The path proves conditional supply for the height and the stated local conditions.

## Global split directions on the full affine chart

There is an effective obstruction for all normalized leading coefficients, including composite values. Put `E=qL²−Lm+B`. Two exact identities are

```
9L E = F(P)−(z−3Lh)³,
(Lm−2B)²−L²Δ=4BE.
```

Here `E≠0` by the noncube assumption, and `B≡a² mod 3` gives `B≠0`. If `Δ` is an integer square, both integer factors of `4BE` obtained from the difference of squares are nonzero. Their absolute values are at most `|4BE|`. Averaging them gives `|Lm−2B|≤|4BE|`. Since `m=L u²−2bu+3b+3z h²` and `B=Lku+b²+z²h`, the inequality implies

```
|u| ≪_P 1+|h|³.
```

Indeed, for `|u|/(1+|h|³)` sufficiently large the left side is at least `L²u²/2`, while the right side is at most a fixed multiple of `(|u|+1+|h|)(1+|h|³)`. In particular each fixed positive `h` admits a computable search bound for all globally split directions, including the prime candidates above.

There is a stronger finiteness assertion when `q` is positive prime. If `Δ` is square, the two integer half-factors have product `qB`. One is divisible by `q`, giving an integer root `t` of `q t²+m t+B=0`. This works even when `q|m`. If `q≥δH²` for fixed `δ>0`, then `|t|≪_{P,δ}1` by the elementary root bound and the estimates `m=O_P(H²),B=O_P(H)`. The integer `t` is nonzero because `B` is a unit at three. Now `(X,S−X,Z)=P+tV` is an integral point on `F=F(P)` with `S=a+b+3t`. There are only finitely many such `S`. For `S=0`, this would force `F(P)=Z³`. For `S≠0`, a direct change of variables gives

```
[(6S)²(2X−S)]² = (−12SZ)³ + 432 S³(4F(P)−S³).
```

The constant on the right is nonzero unless `S³=4F(P)`, which makes `n=2v³` for some integer `v` and gives a direct representation. For each other `S`, the Mordell equation has finitely many integral solutions, recoverable by classical cubic Thue methods. Each `(X,Z,t)` determines `V`. Thus, for `n` outside the cube and twice-cube classes, the chart admits only finitely many globally split prime directions with `q≥δH²`, simultaneously over all `u,h`. More generally the same reasoning works for primitive directions with finitely many allowed, nonzero values of `V₁+V₂`, provided `B≠0` and the normalized leading coefficient is prime. [Bennett and Ghadermarzi, Mordell's equation: a classical approach](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/CB62147F66768E3777082ABC1DBFCE27/S1461157015000182a.pdf/div-class-title-mordell-s-equation-a-classical-approach-div.pdf)

## Direct completion to a norm

For general pair sum `3l`, one has `4q=l(2u−3l)²+3l³+12h³`. Setting `l=s²` makes the first term a square. For a 3-adic unit `s` the remainder `3s⁶+12h³` is 3, 15 or 18 modulo 27. A square divisible by three is 0 or 9 modulo 27. Thus this particular completion cannot produce the Gaussian norm used in the prime theorems for a square plus a fourth power. Even with arbitrary fixed nonzero integer weights `l=D s²`, `3D³s⁶+12h³=C y⁴`, there are only finitely many pairs `(s,h)` on prime-leading directions. Indeed `(s,h)=1`: any common prime would divide `q=u²l−3ul²+3l³+3h³` to at least the second power. The resulting proper solutions to the generalized Fermat equation of signature `(6,3,4)` are finite since `1/6+1/3+1/4<1`. What remains for these finitely many pairs are one-variable quadratics in `u`. [Friedlander and Iwaniec's prime theorem](https://pmc.ncbi.nlm.nih.gov/articles/PMC19742/) · [Darmon and Granville, Theorem 2](https://www.math.mcgill.ca/darmon/pub/Articles/Research/12.Granville/pub12.pdf)

A free common multiplier in all three coefficients of the residual quadratic is also bounded for fixed primitive source. Its raw content at a primitive direction divides the absolute value of `F(P)²∏_{i<j}(Pᵢ³+Pⱼ³)`, nonzero for a noncube target. The prime-power statement rules out using an unbounded common normalization to raise the height of a fixed-sector prime. [Exact resultant](FixedSourcePolarResultant.lean) · [Prime-power content bound](FixedSourcePolarContent.lean)

## Raising the height of a homogeneous prime-producing cubic by polynomials

Let `G(r,s)` be any irreducible rational homogeneous binary cubic. Let `Xᵢ∈ℚ[r,s]` have maximum total degree `d≥2`, with `Σ Xᵢ³=G`. Then there exist rational univariate polynomials `Pᵢ(T)` of maximum degree at most `⌊d/3⌋` satisfying `ΣPᵢ(T)³=T`. In particular no such lift exists for `2≤d≤17`. This is a paper consequence of the finite-class results for curves on cubic twists. It applies to `9G` as well. [One-pole rigidity](quadric_target_rigidity.md) · [Two-pole degree contraction](failure_curves.md) · [Lower bound of six for the linear target](polynomial_degree_five/degree_five.md)

Infinitely many rational cube classes of `G(r,1)` occur for integral `r`, even after excluding finitely many slopes. Clear denominators. The nonconstant polynomial `G(r,1)` has infinitely many prime divisors among its nonzero values by Schur's elementary argument: after a translation with nonzero constant `a`, the polynomial `G(aMt,1)/a` is integral and 1 modulo every prime of a proposed finite product `M`. For a prime divisor outside the leading coefficient, content, and discriminant, start with a root modulo that prime and lift to a class modulo its square in which the valuation is exactly one. Choosing the prime outside the supports of any previous finite list of cube classes gives a new class.

Avoid the finitely many slopes where all the highest degree terms of the `Xᵢ` vanish. For each of the resulting levels `N=G(r,1)`, the map with coordinates `Xᵢ(λr,λ)/λ` has cube sum `N` and a pole at infinity. If all `Xᵢ(0,0)=0`, the maps are polynomial and nonconstant. In bounded degree their images on the constant cubic, obtained by cube-root scaling, belong to a finite set. A one-pole image cannot be invariant under the scalar order-three action: a nonidentity order-three automorphism of the normalized projective line fixes the pole and an affine point, and scalar multiplication fixes no affine point. Each nonstable image can descend in at most one rational cube class by the Kummer argument. This contradicts the infinitely many classes.

Otherwise `λ=0` is a simple pole. Both pole images are rational flexes by Fermat's theorem for cubes. If the two poles map to one puncture of the normalized image, that image has only a simple pole for its coordinates and hence is a line. A rational affine line on `F=N` forces `N` to be a rational cube: its direction is a rational flex, and the quadratic term in the line parameter forces the two variable coordinates to sum to zero. In all other cases the parametrization is birational: the simple puncture has the single simple preimage at zero. The case `d=2` can be excluded directly on any of these rays. Two quadratic coordinate polynomials have opposite leading terms and the third is at most linear. Unless the quadratic pair sums identically to zero, their cube sum has degree at least four, which cannot be canceled by the third coordinate or by the cubic target in the ray parameter. If the pair sums to zero, `N` is a cube. For `d≥3` the two-pole degree-contraction theorem applies with pole multiplicities `1,d−1`, giving the claimed universal identity of degree at most `⌊d/3⌋` once the finite exceptional set of cube classes is exhausted.

Conversely a universal polynomial identity over the rationals can be composed with `G` to give such polynomial lifts over the rationals; integer specializations impose further divisibility conditions. Thus using nonlinear polynomial coordinates to increase the archimedean height of a fixed binary cubic prime theorem entails this independent universal problem. The argument is confined to polynomial coordinates and a homogeneous cubic target.

The observation also controls rational lifts that take integral values on many prime-producing inputs. If a rational function `R(r,s)=A(r,s)/B(r,s)` in lowest terms has nonconstant denominator, then at most `O_{R,ε}(X^{1+ε})` integer pairs in a box of side `X` and coordinates `O(X)` give an integral value. Choose variable names so that `B` has positive degree in `r`. Bézout over `ℚ(s)[r]`, followed by clearing denominators, gives `U A+V B=D(s)` for integer polynomials and nonzero `D`, using integer numerator and denominator initially. At each integer `s` outside the finitely many zeros of `D` and the leading coefficient of `B`, the nonzero integer `B(r,s)` must divide `D(s)`. The elementary divisor bound supplies `O_{R,ε}(X^ε)` divisors, and at most `deg_r B` values of `r` for each. The exceptional fibers contribute `O_R(X)`. Thus integral outputs on `≫X^{1+δ}` distinct inputs along an unbounded sequence, for any fixed `δ>0`, force every coordinate to be polynomial. In particular the known fixed-sector binary-cubic prime lower bounds cannot give a nonlinear integral lift on a positive proportion of their prime inputs without the universal polynomial identity. A sparser prime set may escape the count. [Heath-Brown and Moroz, Theorem 2.1](https://ora.ox.ac.uk/objects/uuid%3Ae1fc87e1-42f5-4827-9b1e-acbc13c8bc99/files/m55653d0698350e03b318cdbb5ef1eccc#page=4)

The ring identities, the integer square-gap estimate, the two bounding consecutive squares, the cubic reduction modulo seven, the Gaussian obstruction modulo 27, and the map to Mordell's equation are formalized in [PrimeDirectionAffineSlices.lean](PrimeDirectionAffineSlices.lean). The prime and finiteness conclusions above are paper deductions using the stated arithmetic theorems. The construction does not prove the global square required for division by three. [Original integer-root criterion](RamifiedPrimeDirectionSquare.lean)
