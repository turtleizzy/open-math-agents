# Actual prime directions in the intermediate height range

Fix an aligned integral source `P=(a,−a+9b,3c)` satisfying `F(P)=27n`, `3∤a`, and `n≡±2,±3 mod9`. For `V=(u,3−u,3h)`, write `H=max |Vᵢ|`, `q=F(V)/9`, and `Δ=(ΣPᵢVᵢ²/3)²−4q(ΣPᵢ²Vᵢ/3)`.

For **every** such source there are four distinct actual primes `23,834,263≤q≤40,269,651,049` with primitive directions satisfying
```
H³ ≤ q² ≤ 4H³,       Δ>0,       Δ a nonzero square in the 3-adic field.
```
For **every** source of height at most `10¹⁰`, at least one of these four groups has a candidate also giving a nonzero square at its own prime `q`. The number of primes asserted for each individual source is finite. This exponent is in the interior of the necessary range for unbounded sequences of globally split prime directions on this chart. [Fixed-source restrictions at the two ends](prime_direction_affine_slices.md)

The [finite data](interior_prime_directions.json) have 676 distinct directions and four disjoint groups of primes. For each candidate put `x=u,y=3−u,z=3h`. Use the three real source variables `α=(P₁+P₂)/2, β=(P₁−P₂)/2, γ=P₃`. The matrix of `9Δ` is the difference between the outer product of `(x²+y²,x²−y²,z²)` with itself and
```
12 q · [[3, x−y, 0], [x−y, 3, 0], [0, 0, z]].
```
Within each of the 972 normalized hard residue classes, each group supplies a triple of directions which all pass the nonzero square test modulo 243. The sum of their three matrices weighted by `1/Hᵢ²` is positive definite: the checker clears denominators and verifies its three strictly positive leading principal minors. At least one member therefore gives `Δ>0`. The four groups contain respectively 158, 166, 161 and 157 different primes. The same congruence-lattice criterion as for the larger height ratios supplies the moving-prime square through `10¹⁰`, using 176 source-class profiles and 19,590 exact lattice tests. The Python checker uses only the standard library; primality is verified by trial division by a complete sieved list of primes. [Interior checker](check_interior_prime_directions.py) · [Source and lattice proof](high_prime_directions.md)

One group has a separate end-to-end Lean proof for all hard sources, including the prime, primitive direction, exact cubic identity, two height inequalities, real positivity and a square root in the 3-adic integers. All 158 primes have recursive Lucas certificates, and the kernel checks the 3-adic class cover and each positive-definite matrix. The theorem is `ThreeCubesResearch.InteriorDirectionKernel.for_source`. The axiom audit reports only `propext`, `Classical.choice`, and `Quot.sound`. The simultaneous four-prime statement and the moving-prime square through source height `10¹⁰` use the exact Python verification above. [Lucas verifier](InteriorPrimeLucas.lean) · [Prime certificates](InteriorPrimeDirectionPrimes.lean) · [Finite cover](InteriorPrimeDirectionKernel.lean) · [All-source theorem](InteriorPrimeDirectionTheorem.lean)

## A globally split chord in the same range

One catalog direction also gives an explicit global square for a particular integral source. Fix `q=151313059` and `V=(−217373,217376,−7512)`. After fixing this direction, the diagonal quadric
```
V₁W₁²+V₂W₂²+V₃W₃²+3q s²=0
```
was used to construct two integral points on the same cubic surface, since `F(W+sV)−F(W−sV)=6s ΣVᵢWᵢ²+2s³ F(V)=0`. The resulting source, parameter, and target are
```
P = (182132385784, −182098558123, 6706279638),       t=1676144,
n = 135829580554698745758023603167.
```
Its real and local square is actually the integer square `Δ=580282695683931912²`. The point `P/3` has exact denominator three, and
```
(P+tV)/3 = (−60738687976, 60751640007, −1961638030)
```
has cube sum `n≡7 mod9`. The prime, height range, complete square, chord and target are kernel-checked from the displayed integers. This construction determines its own target and supplies no prescribed-target global square. [Lean witness](InteriorPrimeDirectionWitness.lean)
