# Finite search for full local lifts over all integral reciprocal slopes

Take any integer \(n\) with \(|n|>1\). In the namespace
`ThreeCubesResearch.Bridge.Reflect.Screen`, `Start n k` means that
a primitive row \(a+b+c=n,\ abc=d^3,\ d\ne0,\ a=kd\)
has all three entries individually cubed modulo every power of \(3n\).

The Lean theorems `iff_probe` and `exhaustive` in
`Dec30CBScreenPairs.lean` give an exact finite test for a prescribed
\(k\) and for the union over all integers \(k\). The theorem
`Probe.grid` produces the full local grid at every successful level,
including the variant avoiding any prescribed finite set of rational
cube classes. The resulting grid can move to other slopes. The test
does not assert that the three entries are cubes in the integers.

## The test

Enumerate nonzero signed integers \(k,b\) with
\[
 |k|^3 b^2\le64n^2.
\]
For each such pair set \(z=k^3 b\), \(H=2(n-b)+z\), and take
\[
 c=\left\lfloor\frac{H+\sqrt{z(z+4(n-b))}}{2}\right\rfloor,
 \qquad a=n-b-c .
\]
A negative discriminant can be discarded. Lean uses integer square
root and explicitly checks the conic. Require
\[
 a^2=k^3bc,\quad \gcd(b,c)=1,\quad
 b,c\ \text{both cubes modulo }n.
\]
Write \(k=3^s u\) where \(3\nmid u\), and \(M=3^{3s+2}\).
Starting from \((b,c)\), check the first \(M^2\) states, including
the initial state, under
\[
 T(B,C)=(2n-C+(k^3-2)B,\ B).
\]
The test succeeds if some state has both entries cubed modulo \(M\),
with neither entry divisible by \(M/3\). Only residues modulo \(M\)
are needed for these iterations. In particular \(M=9\) when \(3\nmid k\).

The theorem `candidates_bound` counts at most
\(32|n|\sum_{j\ge1} j^{-3/2}\) candidate pairs over **all** slopes.
This bounds the outer search. The modular tests have their own costs.

## Proof

The descent in `Dec30CBReflectDescent.lean` can preserve conditions
stable under swapping and reflecting. The cube tests modulo \(n\) are
stable because \(cc'=(n-b)^2\) and both \(b,c\) are units modulo \(n\).
The ordered reduced row has \(|b|\le|c|\), hence
\(|k|^3b^2\le a^2\le64n^2\). Either root of the quadratic for \(c\)
is interchangeable by reflection, so the larger root suffices.

At three, the local condition may change under reflection. Instead
keep the condition that the orbit of the pair contains a successful
state. The map \(T\) is the reflection followed by swapping and is
invertible modulo \(M\), so every such orbit returns within \(M^2\)
steps. Swapping reverses the orbit and preserves the successful
states. See `Dec30CBScreenOrbit.lean`.

The key precision issue is treated in `Dec30CBScreenThree.lean`.
A cube modulo \(3^{3s+2}\) with valuation at most \(3s\) lifts at
every power of three by successively removing factors \(27\). If a
local cube \(c\) has higher valuation, \(3^{3s+3}\mid c\),
\(3^{3s+2}\mid a\), and \(3\nmid b\). One reflection gives
\(c'\equiv k^3 b\pmod{3^{3s+2}}\), which passes the test. The case
of \(b\) follows by symmetry. Conversely the local cubes for the two
entries give the third via \(a^2=k^3bc\) at three and \(abc=d^3\)
at the primes of the level. The integer \(d=a/k\) exists by the conic
equation. This accounts for all primes, including nonunit entries.

For a negative \(k\) the sign of \(a\) is already opposite to \(d\).
For \(k>1\) a positive return time yields a mixed sign if needed.
For \(k=1\) the conic and cube residues exclude the exceptional
classes modulo \(27\), so the existing regular-grid theorem applies.
See `Dec30CBScreenCriterion.lean`. For the density limitation of
this method, see `Dec30CBReflect.md`.
