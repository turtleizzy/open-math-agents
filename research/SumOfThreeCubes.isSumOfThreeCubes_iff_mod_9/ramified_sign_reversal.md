# Moving the output pair sum

Write `n = core(u,d,w) = w³+d(u²−3du+9d²)`. Then `27n` has integral coordinates `(u+3d,6d−u,3w)`. Suppose `n≡3 (mod 9)` and `w≡−1 (mod 3)`. Every successful output coordinate is 1 modulo 3. Changing the sign of `w` meets that requirement. The new pair sum is free.

## An integral family on the simultaneous cubic threefold

The equation for sign reversal is `F = 2w³+d(u²−3du+9d²)−X³−Y³ = 0`. Its projectivization in `(u,d,w,X,Y)` is a smooth geometrically integral cubic threefold over the rationals. The invertible change `(u,d) ↦ (u+3d,6d−u)` diagonalizes its equation. A starting point is `P = (−5,1,2,1,4)`. It represents `n=57`, with output `(1,4,−2)`.

For integers `s,t`, set `k=d(2u−3d)`, `i=3(3X²s+3Y²t−2w²)`, and `V=(i,0,k,3ks,3kt)`. On the tangent line, `F(P+zV) = q z² + r z³`. The integral vector `rP−qV` is another point. Its five entries have the same residues modulo 3 as the seed whenever `P` has those residues. The output pair sum changes with `s,t`. The theorem `RamifiedSignReversal.family_witnesses` applies this formula twice, first with `(a,0)` and then with `(b,c)`. It gives the input, output, target residue and primitiveness at 3 for every triple of integer parameters. Polarization and the residue conditions were checked in Lean. Classical third-intersection constructions for smooth cubic hypersurfaces are treated in [Kollár, *Unirationality of cubic hypersurfaces*](https://arxiv.org/abs/math/0005146).

The image of these integral parameters is Zariski dense on the projective threefold. Each tangent output is homogeneous of degree seven in the input point, so the intermediate point can be rescaled before the second step. To check dominance, set `d=1` projectively and take the Jacobian of `(w/d,X/d,Y/d)` following the two steps at `a=b=c=0`. Over `F₁₀₁` the rows are `(38,65,30)`, `(100,85,0)`, `(0,0,85)`. Its determinant is 2 modulo 101. Both tangent maps have invertible denominators at this parameter. The three output rational functions are consequently algebraically independent, and the threefold has dimension three. Integer triples are Zariski dense in parameter space. In particular, the represented normalized input pairs `(u/d,w/d)` are dense because projection to that pair is dominant. Dominance does not provide an integral point above an individually specified target.

Already for the first step with `(s,t)=(a,0)` the integral targets have unbounded cube-free kernels. After removing the constant content 6591, the target polynomial has degree nine and is coprime to its derivative over the rationals. Schur's prime-divisor theorem supplies arbitrarily large primes dividing values of this polynomial. Omit the finitely many primes dividing the content, leading coefficient or discriminant. If `p | f(a)`, the derivative is a unit modulo `p`, so among `a+hp` modulo `p²` at most one lift has `p² | f(a+hp)`. Thus arbitrarily large primes occur to exponent exactly one in actual targets. The exact Jacobian and polynomial gcd calculations can be reproduced with `python ramified_sign_reversal_check.py`. They were checked with SymPy, outside Lean.

## An exact finite test and infinitely many failed sign reversals

With `M=n+w³ ≠ 0`, the output exists precisely when a nonzero divisor `s` of `M` has `4M/s−s² = 3v²` for an integer `v≡s (mod 2)`. This is `RamifiedSignReversal.divisor_criterion`. A prime `q≡2 (mod 3)` dividing a nonzero sum `M=X³+Y³` divides `X+Y` by injectivity of cubing modulo `q`. The identity `4M=(X+Y)((X+Y)²+3(X−Y)²)` gives `q³≤4|M|` after choosing the sign of `M`.

For every prime `q≡17 (mod 18)`, take `d=1`, `u=(5q+3)/2`, `w=−(q+3)/2`. These are genuine inputs with `n≡3 (mod 9)` and `w≡2 (mod 3)`. Here `4M=−q(q²−16q+27)` lies strictly between `−q³` and zero. Hence no integral sign reversal exists for that input. The family begins with `q=17`, `n=813`. Theorems `failed_reversal` and `unbounded_failed_inputs` include the bound and the use of Dirichlet's theorem for arbitrarily large such primes. Other choices of the third coordinate are permitted in the original conjecture.

## A progression passing all local tests

Choose `W=w−7+21t` for any integer `t` on the same opposite-residue branch. Since `W≡1 (mod 3)`, the residual `M=n−W³` is 2 modulo 9. Hence `M−1` has a cube root in the 3-adic integers. At 7 the equality `W≡w (mod 7)` preserves the old pair of cube residues, because 3 is invertible there. For any prime `p≥11`, the nonsingular binary form `X³+Y³` represents each nonzero element of the prime field, by `BinaryCubicValues.of_projective_root`. A zero residual is represented smoothly at `(1,−1)`. The cases `p=2,5` are finite. At `p≠3` every nonzero pair has a nonzero partial derivative and lifts by Hensel's lemma. This proves that each individual candidate `W` in the progression yields an integral *local* pair in every `ℤ_p`. `RamifiedLocalShift.local_pair` and `opposite_progression` are checked in Lean. Negating all coordinates treats targets congruent to −3 modulo 9.

For the concrete input `(u,d,w)=(−1,1,2)` at `n=21`, the old residual 13 equals `(2/3)³+(7/3)³`. Its point `(52,−260)` on `Y²=X³−432·13²` has infinite order. The first local selection `W=w−7=−5` gives the new residual 146. `RamifiedLocalShift.no_integer_at_21` formally excludes integral output. The same coordinate fails over the rational numbers. Each rational affine representation would give the Mordell point `X=12M/(a+b)`, `Y=36M(a−b)/(a+b)` by `RamifiedLocalShift.binary_mordell`. For `M=146`, a certified PARI 2-descent on `Y²=X³−432·146²` gives rank zero and trivial rational torsion. The integral equation still has solutions over all `ℤ_p`. The diagnostic is reproduced by `gp -q ramified_local_shift_rank.gp`; it calls `bnfcertify` on the cubic field actually used by `ellrankinit`, of discriminant −15987. The rank and torsion calculation is outside Lean. The target itself has the integral solution `21=16³−14³−11³`.

## How far a new coordinate can have to move

For real `B≥10` consider positive `u,w≤B` with `u≡8 (mod 9)`, `w≡2 (mod 3)`, and put `d=1`. There are `B²/27+O(B)` inputs. Every one supplies a 3-primitive integral representation of `27n`, with `n≡3 (mod 9)`. For `1≤H≤B` and each `ε>0`, the number with **any** integral representation of `n` containing a coordinate within `H` of `w` is

`O_ε(B^(4/3+ε) H^(5/3)).`

Here and below “3-primitive” means the supplied triple has a coordinate indivisible by 3. In fact the pair of numerator coordinates has sum 9 and both are units modulo 3, so their gcd is 1. These inputs are primitive at every prime.

To prove the estimate, let `W=w+h` be one such coordinate. Modulo 3 it must be 1, so `h≡2 (mod 3)` and `h≠0`. The residual

`M=n−W³ = u²−3u+9−3h w²−3h²w−h³`

is nonzero, and `|M|≪HB²`. There are `O(X^(2/3))` nonzero integers of magnitude at most `X` which are sums of two integer cubes. Indeed, for each pair `(x,y)` put `s=|x+y|` and `v=x−y`. Then `4|M|=s(s²+3v²)`, so `1≤s≤(4X)^(1/3)` and `|v|≤(4X/(3s))^(1/2)`. Summing over `s` and allowing both signs gives the bound with an absolute constant.

For a fixed `h,M`, put `N=4M+h³−27`, `U=2u−3`, and `V=2w+h`. The remaining equation is

`U²−3h V²=N`.

Since `h≡2 (mod 3)`, the valuation at 3 of `3h` is one, so it is nonsquare. Also `N≠0`, since a zero norm would force `U=0` and `U` is odd. The algebraic integer `α=U+V√(3h)` in the quadratic field `K=ℚ(√(3h))` has norm `N`. The map `(u,w)↦α` is injective at fixed `h`. Its principal ideal divides `(N)` because `α·ᾱ=N`. At a split rational prime with exponent `e` in `|N|`, there are at most `(e+1)²` ideal divisor choices. An inert prime contributes `e+1`, and a ramified prime contributes `2e+1≤(e+1)²`. Thus there are at most `τ(|N|)²` possible ideals, uniformly in `K`.

Both conjugates of any representative in the box have absolute value at most `C B^(3/2)`, with an absolute `C`, since `|h|≤B`. As their product has magnitude at least 1, they each have magnitude at least `1/(C B^(3/2))`. Generators of the same ideal differ by a unit. In an imaginary quadratic field there are at most six units. In a real quadratic field the absolute value of a real unit outside `{±1}` which has absolute value greater than one is at least `(1+√5)/2`. This follows by applying integral trace to the positive unit or its negative, and using its norm `±1`. Consecutive distinct generator magnitudes for the same ideal differ by at least this factor. Therefore each ideal contributes `O(log B)` elements, uniformly in the field. Finally `|N|≪HB²≤B³` and the elementary divisor bound `τ(m)≪_η m^η` applies for every `η>0`. The multiplicity of each fixed `h,M` is `O_ε(B^ε)`.

Multiplying by `O(H)` shifts and `O((HB²)^(2/3))` representable residuals proves the estimate. For every `δ<2/5` with `δ≥0`, a proportion tending to one has no output coordinate within `B^δ` of the original `w`. The result persists on `B/2≤w≤B`, where `n` has order `B³`. On this restricted box the targets are distinct for large `B`. Consecutive allowed `w` differ by at least 3 and their cube difference exceeds `B²`, the entire range of `u²−3u+9`; that expression is strictly increasing for allowed positive `u`. In particular there are order `B²` distinct admissible targets with a supplied primitive input for which any output, if it exists, must move every coordinate farther than `n^β` from `w`, for each fixed `0≤β<2/15` and all sufficiently large `B`. Choose `3β<δ<2/5` to absorb fixed constants. The counting estimate and its asymptotic corollaries are mathematical arguments outside Lean. They place no restriction on the existence of outputs with more distant coordinates.

## A successful Pell orbit on the primitive pair-sum fiber

Begin with `s=0,u=17`, at which `w=14` and `n=2991`. An output is `(−17,22,−14)`. Use `w=s+14` and change those output coordinates with slopes `−8,9,−6`. Their cubes of slopes sum to 1, so the highest-degree terms cancel when the desired output is matched to `core(u,1,w)`. What remains is the affine conic

`u²−3u+9 = 528s²+2016s+247`.

In the quadratic field `ℚ(√33)` this fixes the norm of `(264s+504)+(2u−3)√33` at `222303`. Multiplication by `(23+4√33)²` gives the integer recurrence

`(s,u) ↦ (1057s+46u+1947, 24288s+1057u+44784)`.

Modulo 3 this map sends `(s,u)` to `(s+u,u)` and preserves both residues after three steps. At every third step the target is positive, congruent to 3 modulo 9, and the old input remains primitive. The supplied output `(−17−8s,22+9s,−14−6s)` represents `n=s³+570s²+2604s+2991`. `RamifiedPell.step_eqn` checks the recurrence invariant and `RamifiedPell.witnesses` checks both representations, residues and growth along the whole orbit in Lean. Each displayed coordinate has distance of linear order in `s` from `w`. The target polynomial is squarefree, since its reduction modulo 5 is `s³+4s+1` with discriminant 2. Its values along the orbit have unbounded cube-free kernels. For each fixed positive kernel `k`, the smooth projective cubic completing `s³+570s²+2604s+2991 = k v³` has genus one. Siegel's theorem gives only finitely many integral pairs `(s,v)`. The orbit has unbounded `s`. This last application of Siegel is outside Lean. [Silverman, *The Arithmetic of Elliptic Curves*, Chapter IX](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf)

At the first nonzero three-step parameter, `s=12204415035`, `u=280436106977` and `w=12204415049`. The target is `1817820199841221944214556120256`. The verified output is `(−97635320297,109839735337,−73226490224)`. In this example every integral output has all three coordinates more than 10000 from `w`. The standalone PARI run `gp -q ramified_pell_window.gp` checks that assertion outside Lean. It eliminates all 6667 residue-compatible shifts in the interval by factoring the nonzero residual, proving primality of every factor with `isprime`, checking the factorization product, and testing every positive divisor after choosing the residual sign. For the other shifts it uses the forced common residue of the three output coordinates.

## Affine rules with variable slope

There is a related density obstruction for affine functions of `w` with arbitrary rational slopes. Here take `1≤u≤B`, `1≤w≤B^(2/3)`, retaining `u≡8 (mod 9), w≡2 (mod 3), d=1`. The number of incoming witnesses has order `B^(5/3)`. For any fixed finite collection of rational affine expressions `W=(a w+b)/c`, a proportion tending to one admits no output whose coordinate is any member of that collection. This is compatible with the Zariski density of successful sign reversals in the larger projective threefold, which allows all `d` and uses a different height model.

Take integral coefficients with `c≥1`. When `a=c`, rational `W` is an integer only for an integral additive shift; this case follows from the quadratic divisor estimate. For `a≠c`, fix `M=n−W³` and write `U=2u−3`. The equation in `U,w` is

`(c³U)² = 4c³((aw+b)³−c³w³+c³M)−27c⁶`.

Its right side has leading coefficient `D=4c³(a³−c³)≠0`. The change `X=Dw`, `Y=Dc³U` gives a monic cubic `Y²=f_M(X)` with integer coefficients. At fixed `a,b,c`, at most two rational values of `M` give repeated roots because the polynomial depends on `M` in its constant coefficient with nonzero coefficient and its quadratic derivative is independent of `M`. These singular fibers contribute at most `O(B^(2/3))` input pairs per affine rule since each `w` allows at most two values of `u`.

For smooth fibers use the Main Theorem of Mendes da Costa in its origin-centered box, for nonsingular monic integral cubic right sides. There is an absolute `0<δ<1/3` such that a box `|X|,|Y|≤T` contains `O(T^(1/3−δ))` integral points, uniformly in `f_M`. Here `T=O_{a,b,c}(B)`. There are `O_{a,b,c}(B^(4/3))` possible nonzero two-cube residuals `M`, because `|M|=O_{a,b,c}(B²)`. Thus `O_{a,b,c}(B^(5/3−δ))` inputs admit the given affine rule, giving the asserted density after taking the finite union. This argument invokes the external Main Theorem, outside Lean. [Mendes da Costa, *Integral Points on Elliptic Curves and the Bombieri–Pila Bounds*, p. 3](https://arxiv.org/pdf/1301.4116)

Uniformity also allows the coefficient height to grow. If `|a|,|b|,c≤H` and `H≥1`, then `T≪H⁹ B`, and `|M|≪H³B²`. There are `O(H³)` triples. The smooth terms in the union are `O(H^(8−9δ) B^(5/3−δ))`, and the singular terms are `O(H³ B^(2/3))`. For `a=c` there are only `O(H)` distinct integral shifts and their contribution is `O_ε(B^(4/3+ε)H^(5/3))` by the stronger additive estimate. Consequently, for some absolute `η>0`, a proportion tending to one defeats every rational affine expression of coefficient height at most `B^η`. Inputs here are counted by `(u,w)`; distinctness of all targets was asserted only for the separate additive result in the isotropic subbox.
