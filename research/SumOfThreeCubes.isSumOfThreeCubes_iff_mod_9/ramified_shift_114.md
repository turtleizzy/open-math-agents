# The first viable larger shift at 114

Given a primitive input `27n=(u+3d)³+(6d−u)³+(3w)³`, prescribe the new pair sum `−d` and third coordinate `w+λd`. For `n≡3ε` modulo 9, every new coordinate is `ε` modulo 3. Thus `d≡ε`, `w≡−ε`, and `λ≡2` modulo 3. The shift 3 already overlaps at the real place but is excluded at 3. The shift 5 is the first positive shift which offers both archimedean overlap and the right residues. With `U=2u−3d` and `v=X−Y`, the exact quadratic relation is

```
U²+3v² = 3λ(2w+λd)²+(λ³−28)d².
```

The fixed-`n,d` equations are

```
U² = [4(n−w³)−27d³]/d,
v² = [4((w+λd)³−n)−d³]/(3d),
X=(−d+v)/2,   Y=(−d−v)/2.
```

The old and new inequalities for `d>0` are `n≥w³+27d³/4` and `n≤(w+λd)³−d³/4`. For `λ=2` they imply `|d|³≤8|n|`, also for negative `d` by negation. For example, when `n≥0` the second inequality gives `w>−3d/2`, and when `n≤0` the first gives `w<−7d/4`. For `λ=5` and fixed `n`, the limiting interval for `w/d` as `d→+∞` is `[-5+∛(1/4),−∛(27/4)]`, which has nonempty interior.

## Geometry

Each individual square equation is generically a genus-one curve. Simultaneous solubility means they attain squares at the **same** `w`. When the two cubics have six distinct finite roots their biquadratic cover of the `w`-line has genus four. There are seven geometric branch points including infinity, each with ramification index two. Riemann–Hurwitz gives `2g−2=−8+14=6`. There are two geometric points above infinity. They are conjugate over `ℚ(√−3)`, since `U²/v²` tends to `−3` there. Positive rank on either or both elliptic curves does not settle the genus-four problem.

Shared finite roots would have to satisfy `3λτ²+3λ²τ+λ³−7=0`, where `τ=w/d` and `τ³=n/d³−27/4`. When `λ≥4` the roots of this quadratic are nonreal. If their cubes were rational they would be rational multiples of the two nonreal cube roots of unity. Their sum `−λ` would therefore force their product to be `λ²`, whereas the product is `(λ³−7)/(3λ)`. For positive `λ` these cannot agree. The remaining degeneracies occur when one of the individual cubics has a triple root.

Let `d` vary and projectivize by inserting the cube of a homogenizing coordinate beside `n`. For `λ=5` the two equations define a smooth K3 surface over the rationals. It is a cyclic triple cover of the smooth quadric `U²+3v²=15(2w+5d)²+97d²`, branched over its intersection with the homogeneous cubic at target zero. On `d≠0` the branch curve is the smooth genus-four curve just described at `n=0,d=1`. At `d=0` one has `w=0` and `U²+3v²=0`, giving two geometric points. The derivative of the cubic in `d` is nonzero there, and the derivative of the quadric in `v` is nonzero. The cover is smooth in characteristic zero. Adjunction for a complete intersection of a quadric and a cubic in projective four-space gives trivial canonical bundle, and the complete intersection has irregularity zero.

This boundary has **no rational point**. For `d≠0`, Fermat's theorem for exponent three applied to the old zero-target triple and pair sum `3d` forces `w=−3d`. The new zero-target triple and pair sum `−d` force `w+λd=d`. This requires `λ=4`. At `d=0`, the boundary quadric forces the remaining coordinates to vanish over the rationals. `RamifiedShift114.boundary` checks this calculation using the proved FLT theorem in mathlib. In particular, a fixed nonzero target admits no nonconstant polynomial parametrization of these simultaneous representations at shift 5. Such a parametrization extends to the projective line, and its point at infinity would be a rational boundary point.

## A rational local–global failure on a fixed fiber

For `n=114, λ=5, d=−394`, the two equations have simultaneous integral solutions at **every** prime and a real solution. They have **no** simultaneous rational affine solution. The two points at infinity are nonrational, so the smooth projective genus-four curve is also everywhere locally soluble and has no rational point. Thus even for this specific target and move, testing all local places does not decide a chosen pair-sum fiber.

For the local proof put `f=456−4w³−27d³` and `g=4(w+5d)³−456−d³`. Away from the primes dividing `6d(456−27d³)(456+d³)Res(f,g)` the genus-four cover above has good, geometrically connected reduction. For every such prime `p≥73`, the Hasse–Weil bound `p+1−8√p>2` supplies a smooth affine point. This lifts to the integers of the local field by Hensel's lemma. For each remaining prime the script `ramified_shift_114_check.py` gives an explicit integer `w` for which `f/d` and `g/(3d)` are local integer squares. Their valuations are even, their units are squares in the residue field at odd primes, and their units at 2 are 1 modulo 8. The two roots have the required parity at 2. At 3 the input is primitive and `w` has the opposite sign. The script checks the set of remaining primes against the exact resultant and discriminants, giving 26 checks in total. The real example is `w=1200`. [Hasse–Weil bound and smooth projective curves, Stoll's notes](https://mathe2.uni-bayreuth.de/stoll/teaching/ArithHypKurven-SS2019/Skript-ArithHypCurves-pub-screen.pdf)

Over the ordinary integers the old and new signs imply `5≤w≤1974`. Reduction of the old equation modulo 394 gives `w≡164` modulo 394. The only five remaining values are 164, 558, 952, 1346 and 1740. The first required square is negative at the first two values and lies strictly between consecutive squares at the others. `RamifiedShift114.no_integral_at_neg394` verifies the full argument over the integers in Lean.

The stronger rational obstruction follows from the **second** elliptic quotient. If `n=X³+Y³+W³` and `X+Y=−d`, then `x=12dW, y=36d²(X−Y)` satisfy `y²=x³−432d³(4n+d³)`. At `n=114,d=−394` the constant is `−1616061335672254464`. This curve has rank zero and trivial torsion, so it has no affine rational point. In particular 114 has no rational representation with a pair sum of 394, for any shift. `RamifiedShift114.pair_mordell` verifies the map. The rank and torsion computation is certified in PARI outside Lean.

Run `gp -q ramified_shift_114_rank.gp` with PARI 2.15.4 to reproduce the computation. Its source `src/basemath/ellrank.c` constructs `K=ellrankinit(E)` with its number-field data in `K[3]`. In each example below that list has one entry. Before passing the **same** object `K` to `ellrank`, the script applies the full unconditional `bnfcertify` to that exact cubic-field entry. For the shift-5 fiber this succeeds at discriminant `−10959535638723`. `ellrank(K)` subsequently returns `[0,0,0,[]]` and `elltors(E)` returns `[1,[],[]]`. The zero upper bound is obtained by two-descent, without a BSD input. An attempt using the different first elliptic quotient had a much larger field discriminant and did not finish its independent class-group check in 110 seconds. The completed second-quotient computation is enough. [PARI 2.15.4 source](https://pari.math.u-bordeaux.fr/pub/pari/OLD/2.15/pari-2.15.4.tar.gz) [PARI elliptic-curve reference](https://pari.math.u-bordeaux.fr/dochtml/html/Elliptic_curves.html) [PARI number-field certification](https://pari.math.u-bordeaux.fr/dochtml/html/General_number_fields.html)

## A second fiber at shift 8

For `λ=8,d=−1`, the square conditions become `(2u+3)²=4w³−483` and `3v²=455−4(w−8)³`. Both have integral solutions together over every local field. The real choice `w=7` works, and the local check script supplies all 22 primes outside the same good-reduction and Hasse–Weil argument. Over the rationals there is no common affine point. In this case **both** elliptic quotients have rank zero and trivial torsion. Their respective short-model constants are `−7728` and `196560`. The same PARI script certifies the cubic fields for their two-descents at discriminants `−25195212` and `−2484300`. `RamifiedShift114.mordell_eight` checks the two maps in Lean.

Any rational common point for an integral `n,d,λ`, `d≠0`, is also restricted at denominator primes of `w`, provided both quadratics are nonzero. For an odd prime with negative valuation of `w`, the quotient `U²/v²` has leading term `−3`. At 3 its valuation would be one. At primes other than 3, its reduction forces `−3` to be a quadratic residue, so the prime is 1 modulo 3. At 2 write `k=−v₂(w)>0` and `e=v₂(d)`. From `U²` the parity of `k+e` is even. If `k+e≥3` the ratio of squares is 5 modulo 8, so a dyadic denominator requires `k+e=2`.

## The two ambient Brauer classes

On the variable-`d` surface at `n=114` the two maps to the affine three-cubes surface give two pullbacks of its order-three Brauer generator. All nine possible joint evaluations occur at 19. The resulting surface therefore has integral adelic points orthogonal to the subgroup generated by both pullbacks. This calculation leaves the rest of the K3 Brauer group open.

Colliot-Thélène and Wittenberg specify the generator as the corestriction of `((a+ωb)/(a+b),114)` for the two first coordinates `(a,b)`. Since 19 splits in the Eisenstein integers, fix `ω=7` in the residue field. The corestriction at 19 is twice the chosen cubic symbol by the conjugation identity in their proof of Proposition 2.1. This common factor permutes the three values. When its first argument is a unit, the local invariant is distinguished by its sixth power modulo 19, via the tame symbol and `v₁₉(114)=1`. The script checks smooth residue witnesses for the eight pairs other than `(1,1)`, which lift with `d,w` fixed. For the remaining pair choose `d=114,w=0`. After dividing both equations by 114 the roots `u=1`, `X=5` modulo 19 are simple. The valuations of the two symbol functions are both `−1`, and their tame residues are respectively 7 and 8, which are both cubes modulo 19. Since the fixed fiber already supplies local integral points at all other places, varying the point at 19 cancels any pair of accumulated invariants. [Colliot-Thélène and Wittenberg, Propositions 2.1 and 3.1](https://arxiv.org/abs/0911.3539)
