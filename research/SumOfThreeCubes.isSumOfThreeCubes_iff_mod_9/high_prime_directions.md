# Explicit prime directions for every denominator-three source in the four hard classes

Let `P=(a,−a+9b,3c)` be any integral source with `3∤a` and `F(P)=27n`, where `F` is the sum of the three cubes and `n≡±2,±3 mod 9`. Write `H=max |Vᵢ|` for a primitive direction, `q=F(V)/9`, and
`Δ=(ΣPᵢVᵢ²/3)²−4q(ΣPᵢ²Vᵢ/3)`. The following finite results are unconditional.

* There exists a prime `q>10⁶` and a direction `V=(u,3−u,3h)` with `H≥1000q`, `Δ>0`, and `Δ` a nonzero square in the 3-adic field.
* There are also at least five **distinct** primes `q>10⁶`, each with such a direction and `H≥125q`. This holds at every source height.
* Whenever `max |Pᵢ|≤10¹⁰`, at least one direction with `H≥125q` satisfies those conclusions and `Δ` is a nonzero square in the `q`-adic field.

These are source-by-source statements about actual primes. A rational square, which would give an integral representation of `n`, remains unproved. The assertions count primes in a fixed finite catalog. For the infinite conditional and unconditional almost-prime results see [the affine families](prime_direction_affine_slices.md).

## The finite data and the 3-adic condition

The [catalog](high_prime_directions.json) contains 1,009 directions. They were found by taking `h=−v<0` and using `u` immediately above the positive zero of `u²−3u+3−3v³`, sometimes exchanging `u` and `3−u`. The [arithmetic checker](check_high_prime_directions.py) verifies all cube identities, primitiveness, height inequalities and primalities by exact integer arithmetic. It uses trial division through the square root for primality.

Normalize the source at three by dividing by the 3-adic unit `a`. The resulting second and third parameters are `b'=b/a` and `c'=c/a`. Discriminants change by a unit square. The hard residue conditions persist since `a³≡±1 mod9`, and `n/a³≡b'+c'³ mod9`. For the normalized source write

```
m=2u−3+3b'(u−3)²+9c'h²,
B=(1−9b')²+3b'(2−9b')u+9c'²h.
```

Their residues modulo 243 depend only on `b' mod 81` and `c' mod 27`. These ranges have 972 hard source classes. The checker tests `m²−4qB` against the complete set of nonzero square residues modulo 243. Such a residue has even valuation at most four and unit part 1 modulo 3, which suffices for a nonzero square over the 3-adic field.

## The real condition

For a candidate direction put `d=(V₁²,V₂²,V₃²)/H`. For each source class, each catalog group supplies three candidates that all pass the 3-adic test. Form the matrix `D` with their three rows `d`. For `K=1000` or `125` as specified in the group, the checker verifies

```
Hᵢ ≥ K qᵢ,                 36 ||D⁻¹||²_F < K.
```

If all three discriminants were nonpositive, their exact formula would give `(dᵢ·P)²≤12 qᵢ ||P||²/Hᵢ≤12||P||²/K`. Summing and applying Cauchy–Schwarz to `P=D⁻¹DP` contradicts the strict bound because `P≠0`. The checker clears all denominators by the adjugate identity. With `Aᵢⱼ=Vᵢⱼ²`, cofactors `Cᵢⱼ`, it tests `36 Σᵢⱼ Hᵢ² Cᵢⱼ² < K det(A)²`. The high-ratio group contains 161 distinct primes. The five groups at ratio 125 contain, respectively, 171, 162, 162, 165, and 167 primes, and their prime sets are pairwise disjoint. The higher-ratio group may overlap those five.

## The local condition at the prime itself

At an odd `q>10⁶` from a direction, `ΣPⱼVⱼ²≠0 mod q` makes `Δ` a nonzero square modulo `q` and hence a square over the local field. To certify the bound `max |Pᵢ|≤10¹⁰`, fix the normalized 3-adic class and take the first covering triple in each of the five disjoint groups. If every candidate that passes the real test fails the nonvanishing test, at least one row among each triple has

```
V₁² P₁+V₂² P₂+V₃² P₃≡0 mod q.
```

Explore the tree of those choices in order. For a node carrying some distinct primes, write `Q` for their product. A certificate consists of three independent integer row vectors `wⱼ`. Modulo each chosen prime, each row is a scalar multiple of the corresponding squared-coordinate vector. Therefore every source meeting the chosen congruences satisfies `Q | wⱼ·P` for all three rows. Once `10¹⁰ maxⱼ ||wⱼ||₁ < Q`, all three scalar products must vanish for a source in the stated box. Independence then forces `P=0`, excluded by `3∤a`.

The [source-height checker](check_high_prime_source_bound.py) uses integer LLL only to find certificates. It checks modular proportionality, determinant and strict norm inequalities independently of the reduction algorithm. There are 178 distinct ordered profiles of triples and 36,024 distinct nodes requiring a lattice test. Each branch ends in a certificate by the fifth group. Both checkers use only the Python standard library. The figures can be reproduced by running `python3 check_high_prime_source_bound.py` in this directory, with Python assertions enabled.

The first assertion, including the actual 3-adic square root for the specified integer source, has a complete independent Lean proof. The finite arithmetic and primalities, the exact real discriminant, and the normalized-source specialization with Hensel lifting are in [the catalog module](HighPrimeDirectionKernel.lean), [the real proof](HighPrimeDirectionKernelReal.lean), and [the fixed-source theorem](HighPrimeDirectionTheorem.lean). The kernel reports only `propext`, `Classical.choice`, and `Quot.sound`. The five-group and bounded-source enumerations use the exact Python checks. Their general real inequalities and divisibility-to-vanishing implication have a separate [Lean proof](HighPrimeDirectionCertificate.lean).

A [second catalog](interior_prime_directions.md) covers the separate intermediate range `H³≤q²≤4H³` for the same source classes.
