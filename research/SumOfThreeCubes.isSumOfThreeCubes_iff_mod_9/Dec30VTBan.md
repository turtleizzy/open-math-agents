# Shared prime divisors obstruct the global cube test

The [main local constructions](Dec30NXLocal.md) produce primitive triples
of integers with sum \(n\), product a cube and strong local properties.
The following result concerns a possible way to obtain a global lift from
these triples.

**Theorem.** Start at any of the five families in the table below.
Allow any finite sequence of the following operations, in any order.

* Permute the three entries.
* Multiply each entry by an arbitrary integer. The factors may differ.
* If the old product is \(D^3\), change the entries by arbitrary multiples
  of \(D\).

The positive integers \(n\) for which the final entries can be cubes with
sum \(n\) or \(-n\) have natural density zero. Intermediate sums need
not stay fixed, and no primitivity is required. The same conclusion holds
if we allow arbitrary cube multiples of the resulting levels.

Here are the families. Both signs for the level are included. Write
\(H=w+1\) and \(V(t)=t^2-t+1\).

| Starting triple | Positive level \(n\) | Divisor of two entries |
|---|---|---|
| [Turn.first](Dec30CBTurnSeeds.lean) with \(w\equiv4\bmod9\) | \(\pm3w\) | \(H\) |
| [Turn.second](Dec30CBTurnSeeds.lean) with the same condition | \(\pm3w\) | \(H\) |
| [Degree14.A, B, C](Dec30NXFourteen.lean) | \(\pm3w\) | \(H\) |
| [Degree42.A, B, C](Dec30NXFortyTwo.lean) with arbitrary \(f,g\) | \(\pm3w\) | \(V(w)\) |
| [High.Frame](Dec30NXHRow.lean) at \(w\) | \(\pm w\) | \(V(\ell p w)\), where \(\ell p=9\) or \(243\) |

See [Origin and origin_zero](Dec30VTOrigin.lean) and
[the scaling and ratio versions](Dec30VTGlobal.lean) in
`ThreeCubesResearch.VT.Ban`. Here natural density zero means that
the number of successes in \(1\le n\le N\), divided by \(N\), tends to zero.
The checked proofs use only `propext`, `Classical.choice` and `Quot.sound`.

In particular the operations include all integral substitutions
\((A,B,C)\mapsto(AFG,BF^2,CG^2)\) with arbitrary pivot changes.
A Pell move that preserves the coordinates modulo the old \(D\)
is included as well. The [path definition](Dec30VTWalk.lean) specifies
the precise scope. Other Pell moves, changes of seed, divisions and
cancellations need separate treatment. The extra identity named
`Degree14.second` is outside the table.

## Proof

If a prime \(p\) divides two entries it continues to divide two entries.
For the third operation, \(p\mid D^3\) implies \(p\mid D\).
At a successful endpoint the remaining entry shows that \(n\) is a
cube modulo \(p\). The sign makes no difference.

Let \(S(m)\) be the primes \(p\equiv1\bmod3\) at which \(m\) is a
noncube. For each integer \(m\) which is a noncube over \(\mathbb Q\),
the [prime series result](Dec30CubeDetectProgression.lean) with modulus
three implies
\[
                    \sum_{p\in S(m)}1/p=\infty .
\]
[Proof of the divergence used here](Dec30VTDiverges.lean).
A set missing one residue \(r_p\) modulo each such prime has density
zero, even if \(r_p\) varies with \(p\). Indeed, on a finite subset
\(T\) put \(M=\prod_{p\in T}p\). A simultaneous translation by CRT
leaves only units modulo \(M\), bounding the upper density by
\[
       \frac{\varphi(M)}M
       =\prod_{p\in T}(1-1/p)
       \le \exp\left(-\sum_{p\in T}1/p\right).
\]
[Fixed translations](Dec30VTThin.lean) and
[arbitrary translations](Dec30VTAvoid.lean).

For \(n=3w\), every prime in \(S(-3)\) forbids \(n\equiv-3\bmod p\)
on the first three families. In this residue class \(p\mid w+1\)
would force \(n\) to be a cube modulo \(p\). With \(n=-3w\) the
fixed value becomes \(3\).
[Linear obstruction](Dec30VTWalk.lean).

For the last two families write \(3t=d^3 n\), where \(d\) is one
of \(\pm1,\pm3,\pm9\). Fix \(p\in S(3)\) and take a primitive
cube root of unity \(\zeta\) modulo \(p\). The roots of \(V\)
are \(-\zeta,-\zeta^2\). For at least one root \(r\), \(3r\) is
a noncube, since the product of the two candidates is \(9\),
itself a noncube. Thus \(n\equiv 3r/d^3\bmod p\) is forbidden.
For that class \(p\mid V(t)\) would force \(n\) to be a cube.
[Finite field argument](Dec30VTForbidden.lean),
[quadratic obstruction](Dec30VTQuadZero.lean) and
[finite union](Dec30VTCut.lean).

Finally, on a primitive endpoint with nonzero product a cube, one
rational cube ratio already yields three integer cubes by
[Row.ratio](Dec30NXKappa.lean). Permutations allow any ordered pair.
The density-zero conclusion survives multiplying the output by an
arbitrary \(g^k\), \(k\ge2\). For each fixed \(g\ge1\) the density is
still zero, and the frequencies are bounded by the summable \(g^{-k}\).
[Scale and cubed_ratio_zero](Dec30VTGlobal.lean).

## Consequence for finding lifts

Any route from these seeds covering a positive proportion of levels
has to break preservation of a common prime in two entries. For the
linear and quadratic obstructions above, the prime can be read from
the level before choosing any points on the conics. The theorem
leaves unrestricted three-cube representations open.
