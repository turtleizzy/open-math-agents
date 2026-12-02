# Canceling the last factor of 3

For targets `n≡3ε` modulo 9, where `ε=±1`, every coordinate of every integral representation of `n` is `ε` modulo 3. A primitive representation of `27n` has, after permuting its coordinates, the form

```
(x,y,z) = (u+3d, 6d−u, 3w),       3∤u,
n = w³ + d(u²−3du+9d²).
```

The old numerator coordinates have three different residues modulo 3. Consequently, retaining any old numerator pair difference modulo 3 precludes an integral output. The unique input coordinate which remains integral after division by 3 is `w`. It can survive in the output only if `w≡ε` modulo 3. Negating the full representation interchanges the two signs.

## When `w≡ε`

Take `3∤s`, `w=s+3k`. Then `n=w³−7s³` has the simultaneous triples

```
27n = (−4s)³ + (−5s)³ + (3w)³,
  n =    s³  + (−2s)³ +    w³.
```

The input pair sum is `−9s`, so exactly two factors of 3 divide it. The integer pair `(s,−2s)` doubles to `(-4s/3,−5s/3)` on its two-cube curve. Its two coordinates and `w` all have the same nonzero residue. Here `n/3=−2s³+3s²k+9sk²+9k³`.

## When `3|w`

The following identities change the third coordinate. With `3∤s`, let

```
27n = (5s−15k)³ + (22s+15k)³ + (9k)³,
  n = (−2s−9k)³ +  (4s+9k)³ + (7s+3k)³.
```

Here the only integral input coordinate after division is `3k`, and every output coordinate is congruent to `s` modulo 3. The cofactor is `n/3=133s³+255s²k+225sk²+9k³`.

For either family and either sign `ε`, the cofactor `n/3` ranges over arbitrarily large primes congruent to `ε` modulo 3. Apply the translated binary cubic theorem on the lattice `s=ε+3i`, `k=3j`. Both forms are irreducible, as their signed monic polynomials obtained by clearing the leading coefficient have no root modulo 13. Evaluations at `(s,k)=(ε,0)` and `(ε,3)` are coprime in each of the four cases. `RamifiedPrimeCores.lean` checks these hypotheses and the simultaneous representations, with the analytic prime-values theorem supplied explicitly. [Heath-Brown and Moroz, Theorem 1](https://ora.ox.ac.uk/objects/uuid%3Af9bbed32-c170-427e-b683-8fd72a426827/files/m98f5c889f0f41496bdbd5f3cfca2b711)

## When `w≡−ε`

The integer `n−w³` is `4ε` modulo 9, so keeping `w` cannot even pass the original modular criterion. A direct change of third coordinate yields a quadratic condition. For `d≠0`, prescribe a new pair sum `−d` and third coordinate `w+2d`. Such a pair exists if and only if there is an integer `v≡d` modulo 2 satisfying

```
(2u−3d)² + 3v² = 4(d²+12dw+6w²).
```

The output is `((−d+v)/2,(−d−v)/2,w+2d)`. On the slice `w=2d`, the right side is `(14d)²`. Rationally parametrizing this conic gives an explicit family. Take any `j∈ℤ` and set

```
k = 12j+3,        d = (1+3k²)/4 = 108j²+54j+7,
2u = 7−11d,      v = 7k,         w = 2d.
```

Then `u≡d≡1`, `w≡−1` modulo 3. The input `(u+3d,6d−u,3w)` is primitive at 3. The output `(-54j²+15j+7,−54j²−69j−14,4d)` has all three coordinates congruent to 1 modulo 3. The target is congruent to 3 modulo 9.

For every prime `q>7` congruent to 1 modulo 3, an instance has `v_q(n)=1`. Choose a nontrivial cube root `r` modulo `q`, then solve `18j+4≡r` modulo `q`. The identity `3d=(18j+4)²+(18j+4)+1` shows `q|d`. The discriminant of `108j²+54j+7` is `−108`, so the derivative is nonzero modulo `q` at such a root. At least one of `j` and `j+q` gives exactly one factor of `q` in `d`. Since `2u=7−11d`, `u` is a unit at `q`. Now `n=d(u²−3du+17d²)` shows `v_q(n)=1`. In particular the cube-free kernels are unbounded. The criterion, the family and this factor-valuation property are in `RamifiedCancellation.lean`.

## Rational lines through opposite-residue witnesses

No rational line of simultaneous linear representations passes through any primitive witness in the opposite-residue branch. It suffices to treat `ε=1`. On a rational vector plane generating such a projective line, choose a nonzero direction in the kernel of the linear form `d`. Scale the direction to primitive integers `(I,T,A,B,C)` in the remaining coordinates. The integer line would satisfy, for every `k`,

```
(w+kT)³+d((u+kI)²−3d(u+kI)+9d²) = (x+kA)³+(y+kB)³+(z+kC)³.
```

From the cubic coefficient, `T≡A+B+C` modulo 3. The linear coefficient gives `3w²T+d(2u−3d)I=3(x²A+y²B+z²C)`. Both `u` and `d` are units at 3, forcing `3|I`. Divide by 3. Since the four squares `w²,x²,y²,z²` are 1 modulo 3, the cubic coefficient now gives `9|I`. The term multiplied by `d` therefore stays `4` modulo 9 for every `k`. If `3∤T`, choosing `k` to make `w+kT` divisible by 3 would represent 4 modulo 9. Hence `3|T`, and for every `k` the target stays 3 modulo 9. In particular each of `x,y,z` and `x+A,y+B,z+C` is 1 modulo 3. All five direction coordinates are divisible by 3, contradicting primitivity. `line_content` in `RamifiedCancellation.lean` verifies this common divisibility. The theorem `line_vanishes` divides the direction by 3, interpolates its identities at four parameters and iterates to prove that all five coordinates vanish.

These results establish cancellation on explicit subfamilies in all three residue cases for `w`. The criterion for a new third coordinate is restricted to the specified value `w+2d` and pair sum `−d`. The general implication from a representation of `27n` to one of `n` for admissible `n` remains open.
