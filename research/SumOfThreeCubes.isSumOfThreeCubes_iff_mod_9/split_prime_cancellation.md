# Split-prime cancellation and division of the Richmond point

The first proposed reduction asks whether a representation of `p³·27m` by three integer cubes implies such a representation of `27m` whenever `p` is prime and congruent to 1 modulo 3. The results below give cancellation for explicit families. The unrestricted implication and the original conjecture remain open.

## Cancellation with a prescribed pair sum

Suppose `p³N=x³+y³+z³`. If `x+y=2p³Ts` and `z=−pUs`, write `a=x−p³Ts`. An auxiliary solution `U³+V³=2(p⁶−1)T³` gives the integer triple `(a+Ts,−a+Ts,Vs)` for `N`. The seed `(p²+p−1,p²−p−1,1)` works for every `p`. The tangent operation sends `(U,V,T)` to `(U(U³+2V³),−V(2U³+V³),T(U³−V³))`. For odd `p` the two numerators remain odd and the power of 2 dividing `T` increases by exactly one at each step. This gives infinitely many distinct slopes `U/T`.

Taking `s=9`, `T=1`, `a=9pk+4` gives unbounded positive `m=2(9pk+4)²+27(2+V³)` congruent to 5 modulo 9 for every split prime `p`. The original first coordinate is prime to `p`, and cancellation produces a representation of `27m`. More generally when `x+y=p³d` and `z=pw`, preserving `x−y` and taking the new pair sum to be `d` works if and only if `4(Z³−w³)=(p⁶−1)d³` has an integer root `Z`. See `SplitPrimeCancellation.lean`.

These quadratic values of `m` also have a positive density of squarefree values as `k` varies, by the elementary squarefree sieve. The leading coefficient is nonzero and the discriminant is nonzero. No prime square divides all the values. The polynomial is odd, takes value 5 modulo 9, and takes value 59 modulo `p` (the prime 59 is inert). At every other prime the reduction is a nonzero quadratic and the prime is greater than 2. Outside the finitely many primes dividing twice the leading coefficient or the discriminant, there are at most two roots modulo each prime square. On `1≤k≤X`, primes whose squares divide a value are bounded by `CₚX`. The contribution of primes greater than `Y` is at most `2X Σ_{q>Y} q⁻² + 2π(Cₚ X)`. Dividing by `X`, then sending `X` and `Y` to infinity proves the assertion using the Chinese remainder theorem. This density argument is outside the Lean file.

## The other two flexes at a split prime

Let `p=a²−ab+b²` and `(a+bω)³=A+Bω`, where `ω²+ω+1=0`. If `p|z`, `p∤x+y`, and `p∤B(2A−B)`, the input pair has, after a possible swap, the form `x=Au−Bv`, `y=Bu+(A−B)v`. This exhausts the stated branch because `(Bx−Ay)(Bx+(A−B)y)=B²(x²−xy+y²)−p³y²`, and at most one factor on the left is divisible by `p`. Its divisible factor must absorb `p³`. The normalized sum `(x³+y³)/p³` is `((A+B)u+(A−2B)v)(u²−uv+v²)`.

For `p=37`, take `(A,B)=(181,252)`. This binary cubic is the sum of the cubes of the four forms `−3u+v, −2u+3v, 5u−7v, 7u−2v`. Prescribing `z=−37(7u−2v)` yields three integer cubes after cancellation. For `p=43`, the corresponding data are `(A,B)=(323,126)` and `−3u+8v, 2u−7v, 5u+3v, 7u−5v`. The factor extraction and the identities are in `SplitPrimeCancellation.lean`.

For `p=37`, put `u=3v+9w`. Then `m=−v³+110v²w+1044vw²+2430w³`. For each sign `ε` select `v≡17ε`, `w≡2ε` modulo 333. In these classes `m≡5ε` modulo 9 and `37∤x+y`. The form is irreducible over the rationals, as its signed monic specialization has no root modulo 23. Two coprime values on each translated lattice exclude a fixed prime divisor. Heath-Brown and Moroz's translated binary cubic theorem therefore gives arbitrarily large **prime** cores `m` in each class. `SplitPrimeCorePrimes.lean` verifies the implication from the explicitly stated translated-prime-values theorem, including all form, lattice and output checks. The analytic theorem is external. [Heath-Brown and Moroz, Theorem 1](https://ora.ox.ac.uk/objects/uuid%3Af9bbed32-c170-427e-b683-8fd72a426827/files/m98f5c889f0f41496bdbd5f3cfca2b711)

## Prime cores on a nonrational flex for every split prime

For any prime `p≡1` modulo 3 choose `p=a²+ab+b²` with `3|a`. There is an elementary proof of this norm representation. Take a nontrivial cube root `r` modulo `p` and compare all `(i,j)↦i−rj` for `0≤i,j≤⌊√p⌋`. A collision gives a nonzero pair `(a,b)` in the difference box whose norm is a positive multiple of `p` smaller than `3p`. The value `2p` is impossible because the norm is a square modulo 3. Of the three directions `a,b,−a−b` exactly one vanishes modulo 3. Using this direction first gives the desired orientation.

Set `A₀=(a−b)a` and `B=(a−b)b`. The integral pair `(sA₀,sB)` on its Fermat cubic doubles to the rational pair with denominator `p` and numerators `x=−sb(2a³+b³)`, `y=sa(a³+2b³)`. In particular `x+y=s(a−b)³(a+b)` is a unit modulo `p` whenever `s` is. For any `w`, the input `(x,y,pw)` cancels to `(sA₀,sB,w)`. This construction at each split prime prescribes the ratio of `x` to `y` and allows an arbitrary integral third coordinate.

Taking `w=9k−sB` gives `27m=(sA₀)³+(sB)³+w³`, where

```
m = (A₀/3)³s³ + B²s²k − 9Bsk² + 27k³.
```

For either `u=4` or `u=5`, choose `k=l` at `s=1` to obtain `m≡u` modulo 9. This is possible because `B` is a unit modulo 9. By the Chinese remainder theorem also arrange `9l≡B` modulo `p`. At this point `27m≡2B³` modulo `p` by `a³≡b³` and `B≠0` in the residue field. Write `k=ls+j`. The binary cubic now has coefficients `(L,R²,9R,27)` with `R=9l−B` and `27L=A₀³+B³+R³`. Its first and last coefficients are coprime because `L≡u` modulo 9. If its cubic polynomial had a rational root `r`, then `(A₀r)³+(Br)³=(−Rr−9)³`. All three entries would be nonzero since `A₀³+B³≡2B³` modulo `p`. This contradicts Fermat's theorem for exponent three.

In the lattice `s≡1, j≡0` modulo `9p`, the base value `L` avoids `3` and `p`. At any other prime `q` one can choose `s≡0` and `j` nonzero modulo `q`, yielding a nonzero value `27j³`. There is consequently no fixed prime divisor. Heath-Brown and Moroz's theorem supplies arbitrarily large **prime** cores `m≡u` modulo 9. This proves the construction simultaneously for every split denominator `p` and both exceptional classes, with `p∤x+y`. `SplitPrimeDouble.all_split_prime_cores` checks this implication from the named analytic theorem, including the norm representation and both congruence classes. It still varies `m`. [Heath-Brown and Moroz, Theorem 1](https://ora.ox.ac.uk/objects/uuid%3Af9bbed32-c170-427e-b683-8fd72a426827/files/m98f5c889f0f41496bdbd5f3cfca2b711)

The same argument also supplies prime cores on the rational flex as an external extension. Take `a=3, b=3−p`, and `c=a²+ab+b²`, so `a³−b³=pc`. Double the integral pair `(sca,scb)` and use the same third coordinate with `A₀=ca, B=cb`. Here `c` and `B` are units at 3 and `p`, and `A₀³+B³≡2B³` modulo `p`. Since `a≡b` modulo `p`, the doubled numerators are opposite nonzero residues for `p∤s`. The preceding FLT and translated prime-values proof applies with these two constants.

## Division with the third coordinate fixed

If `z=pw`, the other two coordinates define a rational point `P=(x:y:p)` on `C_M: a³+b³=M c³` with `M=N−w³`. An integer affine pair on this curve gives a triple for `N`.

Suppose `p∤x+y`, and `P=±[3]Q` on this smooth Fermat cubic. If `Q=(a:b:c)` is primitive, `c=±1`. For a prime `q|c`, reduce the triples defining `[3]Q`. The two numerators reduce to opposite nonzero ninth powers and the denominator vanishes. Projective equality forces `q=p` and then `p|x+y`. `SplitPrimeThreeDivision.lean` verifies the tangent and chord identities and the full denominator argument, including bad reduction. Its theorem uses the explicit projective equations. Moreover when `p≥5`, the original denominator must be 1 modulo 9. Remove `gcd(a,b)` and use the tripling formula modulo `p` to see that both reduced `a,b` are units and `(a/b)⁶+(a/b)³+1=0`. This gives an element of multiplicative order 9. The theorem `prime_of_three_division` includes this conclusion.

For cube-free nonzero `M` and a nontorsion `Q`, if `P=[k]Q` in primitive coordinates of prime denominator `p`, then `Q` has denominator one for every `k≥2`. Write `Wᵢ` for the positive primitive denominator of `[i]Q`. The divisibility property gives `W₁|Wₖ=p`. Theorem 1.2 of Everest, Ingram and Stevens supplies a primitive divisor of `Wₖ`, so its prime factor `p` cannot divide `W₁`. This corollary is external to Lean. [Everest, Ingram and Stevens](https://arxiv.org/abs/math/0703553)

## Which Richmond points admit division?

For the seed for `9t`, fix the third coordinate `t+1` and define `M=9t−(t+1)³`, `D=t²−t+1`, `U=3t−1−t³`, `V=3t(1−t)`. The pair `P=(U:V:D)` is on `C_M`, with Mordell coordinates `X=12D`, `Y=−36(t³−3t²+1)` on `Y²=X³−432M²`. The integer `M` is always odd, hence nonzero. The reduction uses `t=3m`.

**The rational 3-isogeny has no preimage of `P`, for every integer `t`.** Its source is `y²=x³+16M²`. Any finite preimage of `P` has `x³−12D x²+64M²=0`, so `x` is integral. If `t≢−1` modulo 3, the equation modulo 3 forces `x≡−1`. Since `M²≡1` modulo 9 and `D≡1` modulo 3, the left side is 6 modulo 9. If `t≡−1` modulo 3 then `v₃(M)=2` and `9|12D`. For `v₃(x)≤1` the cubic term has uniquely least valuation. For `v₃(x)≥2`, or `x=0`, the constant term has uniquely least valuation. `RichmondFiberDivision.no_isogeny_preimage` verifies the rational-root obstruction. Every rational triple multiple factors through this isogeny. [Everest, Phuksuwan and Stevens, equations (4)–(5)](https://arxiv.org/pdf/1003.2131)

**The integer parameters with `P=[2]Q` for rational `Q` are exactly `t=0,1,−4`.** If `r` is the first coordinate of `Q` divided by its second, it satisfies `−(2r³+1)V=r(r³+2)U`. A half with second coordinate zero would force `U=0`, which is impossible modulo 2. The curve of ratios is rational, with

```
t = k(k³+2)/(2(k+1)³−1)
r = −3k(k+1)/(k³−3k−1).
```

The Lean proof certifies completeness algebraically. The linear subresultant in `k` of the two cleared equations is `Ak+B` up to a constant. A Bézout identity shows `A≠0` on the ratio curve for real `t`, using `D>0`. Substitution `k=−B/A` then verifies the required equation for `t`. Its polynomial in `k` is monic of degree four, so rational `k` is integral. The denominator `d=2(k+1)³−1` divides 9 by the identity

```
(−12k²−32k−28) k(k³+2) + (6k³−2k²+2k+9) d = 9.
```

Thus `−2≤k≤0`, yielding the three values. Their actual affine halves are `(0,−1)`, `(0,1)`, `(−2,−1)`, respectively. `RichmondFiberDivision.hasHalf_iff` checks both directions including the explicit doubling equations. In particular every nonzero `t=3m` used in the reduction fails this halving criterion.

## Other multiplication indices

For each fixed integer `k≥2`, only finitely many integral `t` can have `P=[k]Q` on this fixed fiber. On the constant Fermat curve `E₁` the ratio map `u/v` is the quotient by the order-three automorphism `(u,v)↦(ωu,ωv)`. Its branch values are `r³=−1`. Multiplication by `k` commutes with the automorphism and descends to a map `hₖ` of degree `k²` on the projective line. Because `[k]` is étale and the ratio map is unramified above infinity, `hₖ` is unramified there. This ratio formula is unchanged by cubic twisting because the same scaling applies to both coordinates.

The function `R(t)=U/V` has degree three and a pole at infinity. On any geometric irreducible component of the fiber product `hₖ(r)=R(t)`, the degrees `e` and `f` of its projections to `t` and `r` satisfy `3e=k²f`. Hence `e≥k²/gcd(3,k²)≥3`. Each component of the normalized cover has `e` distinct points over infinity. Remove them and enlarge the finite set `S` of places to spread out the finite morphism to the affine `t`-line. Rational points with integer `t` lift to `S`-integral points on the normalizations apart from finitely many singular points. Siegel's theorem now gives finiteness. This geometric argument and the following height argument are external to Lean. [Aaron Levin, introduction on Siegel's theorem](https://jtnb.centre-mersenne.org/item/10.5802/jtnb.818.pdf)

On **cube-free fibers** the indices can also be bounded uniformly as `|t|` grows. Scale the Mordell coordinate of any rational point `Q` to `x₀=X(Q)/M^(2/3)` on the fixed curve `E₁`. Use the canonical height normalized to agree with the Weil height `h(x₀)` to within an absolute additive constant on this fixed curve over the algebraic closure. For nonzero `X(Q)` the number `x₀³=X(Q)³/M²` is rational. Each prime dividing cube-free `M` has nonzero valuation of `x₀³` because its exponent modulo 3 is `−2vₚ(M)`. Applying the product formula to this rational number gives `3h(x₀)≥½log(rad |M|)≥¼log|M|`. The case `X(Q)=0` cannot occur over the rationals on `Y²=X³−432M²`. For Richmond's point, `x₀³=1728D³/M²` has height at most `2log|M|+O(1)`. If `P=[k]Q`, the quadraticity of the canonical height gives `k²≤8+o(1)` for cube-free `|M|→∞`. Exact halving therefore excludes every nontrivial integer multiplication on all sufficiently large cube-free Richmond fibers. The same estimates imply a uniform bound on `k` where the cube-free part of `|M|` is at least `|t|^δ` for fixed `δ>0`. Combined with the preceding fixed-index finiteness, this again leaves finitely many exceptional integral parameters on such a subset. [Silverman, The Arithmetic of Elliptic Curves, Chapter VIII §9](https://doi.org/10.1007/978-0-387-09494-6)

These restrictions concern division of one chosen representation with its chosen third coordinate. Other representations, third coordinates and cancellation procedures remain possible.
