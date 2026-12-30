# One universal sequence with a power saving on every interval

[Log.all_windows](Dec30VTLate.lean) proves the unit test estimate on
all intervals in Lean. The argument here simplifies the paper proof in
[the finite construction](Dec30VTLog.md) by allowing an initial delay
that depends only on the support. All test polynomials and label
polynomials can then come from a common dictionary.

For \(m\ne0\), put
\[
 S(m)=\{p:3\nmid v_p(m)\},\qquad R(m)=\prod_{p\in S(m)}p .
\]
Fix any starting bound \(B\). There is one
[universal sequence](Dec30Monitor.md) \(f\), \(f(0)=B\), such that if
\(m\) is a noncube and a nonzero cube at all of
\(f(k+1),\ldots,f(k+t)\), then for every integer \(u\ge1\)
\[
            (3^t)^{3u}\le 3^{E(u)}(k+1)^{12u+4} R(m)^{2u+1}.       \tag{1}
\]
Here \(E(u)\) is [Log.overhead](Dec30VTFare.lean), an explicit
constant. In particular \(3^t\ll_\epsilon
(k+1)^{4+\epsilon} R(m)^{2/3+\epsilon}\) for every \(\epsilon>0\).

## Application to the signed problem

Let \(A+B+C=n,\ ABC=D^3,\ D\ne0\), with \(\gcd(A,B,C)=1\).
Use
\[
 G=\gcd(AB,BC,CA),\qquad W=\prod_{p\mid\gcd(G,D)}p .
\]
Every prime dividing two entries divides \(G,D\), and every prime
dividing \(G\) divides at least two entries. Thus \(W\) counts each
shared prime once. [Log.weight_bound](Dec30VTStream.lean) and
[Log.upper](Dec30VTStream.lean) give
\[
              R(AB^2)\le W\le \min(G,|D|).
\]
Passing a test asks for a common multiplier taking \(A,B\) to
nonzero cubes at the test prime. This makes \(AB^2\) a nonzero cube.
If the row passes the interval and
\[
            3^{E(u)}(k+1)^{12u+4} W^{2u+1}<(3^t)^{3u}              \tag{2}
\]
for any \(u\), then (1) makes \(AB^2\) a rational cube. Hence \(A/B\)
is a rational cube, and [primitive recovery](Dec30NXKappa.lean)
makes all three entries integer cubes.

[Log.flows](Dec30VTRiver.lean) gives, on each mixed Pell walk, an
arithmetic progression of passing points for every sufficiently late
starting index and every length. [Log.remaining](Dec30VTStream.lean)
proves that the original signed conjecture is equivalent to the
following assertion for this one sequence.

For every admissible nonzero signed \(n\), either \(n\) is a sum of
two signed cubes or \(n=g^3m\) for \(g>0\), with a passing primitive
row at \(m\) satisfying (2) for some \(u,k,t\).

The converse takes a known row of integer cubes, starts late enough
to avoid their prime divisors, and chooses \(t\) large enough.
**The missing step is to find a passing row satisfying (2) in the
absence of a known solution.** Neither the test primes nor the
heights of the passing rows on a Pell walk have a useful upper bound
from this argument.

## Proof of (1)

Write \(l(x)=1+\lfloor\log_3 x\rfloor\) for \(x\ge1\), \(l(0)=1\),
and \(s(x)=l(x)+l(l(x))+2\).
[Log.dictionary](Dec30VTDictionary.lean) assigns pairwise coprime,
nonconstant separable polynomials over \(\mathbf F_3\) to all
natural numbers \(a\), of degree at most \(s(a)\). It uses a minimal
polynomial over the field of three elements of an element in
\(\mathbf F_{3^{s(a)}}\) avoiding zero and all earlier roots.
There are at most \(1+a s(a)<3^{s(a)}\) forbidden elements.

Give the polynomial at index \(p\) to the prime \(p\) and denote
it \(P_p\). Give the polynomial at \(2j+4\) to test block \(j\) and
denote it \(B_j\). The indices are disjoint because \(2j+4\) is
composite. Let \(d_j=\deg B_j\), \(a_j=2\sum_{i<j} d_i\).
[Log.page](Dec30VTPage.lean) partitions the test indices into
\([a_j,a_{j+1})\).

In block \(j\) take \(H_j=3^{3^{a_j}}\) and \(T\) all primes up to
\(H_j\). For a finite set \(T\), use
\[
 N_T(m)=\sum_{p\in T}v_p(m)P'_p\prod_{q\in T\setminus\{p\}}P_q .
\]
Each of the \(2d_j\) coefficients of \(N_T(m)\bmod B_j^2\)
is an additive character on multiplicative cube classes.
[Log.construct](Dec30VTTrack.lean) uses [AP.realize](Dec30APRealize.lean)
on the nonzero integers of absolute value at most \(H_j^2\), one
prime per coefficient. Each prime has the strong period properties
needed by the Pell walk. If \(R(m)\le H_j\), reduction of the
valuations modulo three gives \(m=bz^3\) with
\(0<|b|\le H_j^2\). Passing a unit test makes \(b\) a cube there,
so the corresponding coefficient vanishes for \(b\) and for \(m\).

For a full passing block with \(R(m)\le H_j\), it follows that
\(B_j^2\mid N_T(m)\). Put \(F=\prod_{p\in T}P_p^{v_p(m)}\).
Then \(F N_T=(\prod_{p\in T}P_p) F'\), hence \(B_j^2\mid F'\).
Write \(F'=B_j^2 L\). Twice differentiating and reducing modulo \(B_j\)
gives \(0=F'''\equiv 2(B'_j)^2 L\). The first equality holds for
all polynomials in characteristic three. Since \(B_j\) is separable,
\(B_j\mid L\). All factors \(P_p\) are coprime to \(B_j\), giving
\(B_j^3\mid N_T\), hence also \(B_j^3\mid N_{S(m)}\).
See [Log.deepen](Dec30VTDiff.lean) and
[Log.receives](Dec30VTPlace.lean).

For a noncube \(m\), the numerator \(N_{S(m)}\) is nonzero by
reduction modulo any label polynomial of its support. Its degree is
less than \(\sum_{p\in S(m)}s(p)\). Distinct blocks use coprime
polynomials, so \(3\sum_j d_j\) over the full blocks just considered
is strictly below this degree budget.

Now \(a_j\ge l(l(R(m)))\) suffices for \(R(m)\le H_j\).
Start counting full blocks at \(\max(k,l(l(R(m))))\).
Beyond this initial delay, discarding the two partial blocks costs
at most \(4s(2(k+t)+4)\) tests, since \(a_j\ge j\).
[Log.interval](Dec30VTInterval.lean) proves
\[
 3t\le 2\sum_{p\in S(m)}s(p)+3 l(l(R(m)))+12s(2(k+t)+4).
\]
[Log.adjusted](Dec30VTFare.lean) multiplies by \(q=7u+1\), bounds
\(q s(p)\) by \((q+1)\lfloor\log_3 p\rfloor\) outside a finite
set, and absorbs the endpoint term in \(\log_3(t+1)\) using
\(d\lfloor\log_3(t+1)\rfloor\le t+1+d^2\) for \(d=12(q+1)\).
This gives (1). On every tail beyond the prime divisors of a noncube,
(1) precludes an infinite run of cubes. This proves universality.

[The Lean 4.33.1 audit](Dec30VTRiver.lean) for these results in
`ThreeCubesResearch.VT.Log` reports only `propext`, `Classical.choice`
and `Quot.sound`.
