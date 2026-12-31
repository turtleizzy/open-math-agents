# Denominators supported on a fixed set of primes

For the [five families and signed levels](Dec30VTBan.md), we can
extend the allowed paths by **arbitrarily many divisions** provided
the primes in their denominators belong to a fixed finite set.

Choose a nonzero integer \(d\). At each step take either a previously
allowed path or divide the three entries by any \(q\mid d^s\) with
\(s\ge0\), keeping all three results integral. All exponents and path
lengths may vary with the level. In particular, one may multiply each
entry by a rational number whose reduced denominator has prime factors
only among those of \(d\), provided the resulting entries are integral.
One first multiplies by appropriate integers to use a common denominator.

**Theorem.** The positive levels where any such path from the five
families reaches three cubes with the right sum, up to sign, have
natural density zero. Arbitrary cube multiples of these levels still
have density zero. See [Ray.fraction, ray_zero and ray_cubed_zero](Dec30VTRay.lean).
The primitive rational cube-ratio criterion is covered by `Ray.ratio`.

The key is to demand only the following weak condition on the starting
triple. For each prime \(p\nmid d\) dividing two entries, the level
must be a cube modulo \(p\). Every allowed operation preserves the
property of having two entries divisible by \(p\), so the condition
is necessary. [WeakHit and weak_zero](Dec30VTWeak.lean) already give
natural density zero under this condition alone.

To discard the finitely many primes dividing \(d\) in the sieve,
replace an integer noncube \(m\) by \(d^3m\). It is still a noncube over
\(\mathbb Q\), and every prime detecting it also detects \(m\) and
misses \(d\). Thus the prime series still diverges on a sufficient
set of primes. For the linear cases the proof additionally discards
the prime three. See [skip, unskip and escape_zero](Dec30VTProtect.lean).

This applies, for instance, to all powers of two as denominators,
or to denominators bounded by any fixed constant \(B\) by taking
\(d=B!\). It gives no exclusion when the allowed prime set varies
with the level. In particular, a search using one denominator per
level can still evade the proof if those denominators introduce
new primes. The original conjecture remains open.

The Lean proofs are in `ThreeCubesResearch.VT.Ban` and use only
`propext`, `Classical.choice` and `Quot.sound`.
