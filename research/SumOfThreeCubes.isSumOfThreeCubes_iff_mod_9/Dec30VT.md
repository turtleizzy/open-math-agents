# Independent cube classes on every mixed Pell orbit

A mixed [toric row](Dec30NXToric.md) consists of integers satisfying
\[
 A+B+C=n,\quad ABC=D^3,\quad CD<0,\quad \gcd(A,B,C)=1.
\]
Write \(\kappa=[A/C]\in\mathbb Q^\times/\mathbb Q^{\times3}\).
Equivalently \(\kappa=[AC^2]=[AB^2]^{-1}\).
The [primitive recovery theorem](Dec30NXKappa.lean) makes \(\kappa=1\)
equivalent to all three entries being signed integer cubes.

**Independence.** Fix any [Pell seed](Dec30PellGridSeed.lean) at nonzero
level \(n\) and any positive length \(L\). Every infinite arithmetic
progression of nonnegative indices contains a subprogression such that
the \(L\) consecutive classes starting at every index of this
subprogression are linearly independent over \(\mathbf F_3\).
Each has a prime with valuation nonzero modulo three that divides
none of the other integer labels \(AC^2\).

**Prescribed local behavior.** After a sufficiently late start in any
[universal sequence](Dec30MonitorSequence.lean), fix any finite number
of successive test primes. For arbitrarily long finite arithmetic
progressions of indices, every class is nontrivial, every one passes
all those tests, and **one additional prime can give any prescribed
binary pattern** of outcomes on that progression. The progression is
chosen before the pattern. One may require the new prime to satisfy
[Strong](Dec30MonitorBlock.lean) with an arbitrary lower bound.

**The remaining problem.** Given an admissible level, these results
produce arbitrarily many locally passing rows. To recover integer
cubes one needs an early hit in the sense below. The reverse direction
of the reduction uses a solution to select a seed. No result here
forces a solution on a predetermined orbit.

The Lean 4.33.1 statements are in `ThreeCubesResearch.VT`. See the
[axiom audit](Dec30VTFinal.lean). The checked theorems use only
`propext`, `Classical.choice` and `Quot.sound`. See also the
[quartic maps](Dec30VTQuartic.md) for a different height bound.

## The walk and avoidance of finitely many classes

Use \(u<0<v\) for the fixed slope \(D/C=u/v\),
\(\ell=v^3-4u^3\), \(\Delta=v\ell\).
The [seed](Dec30PellGridSeed.lean) gives
\[
 X_i=\ell C_i-v^3n,\quad Y_i=v(A_i-B_i),\quad
 X_i+Y_i\sqrt\Delta=(X_0+Y_0\sqrt\Delta)(U+V\sqrt\Delta)^i.
\]
The row has \(v^3 A_iB_i=u^3 C_i^2\) and is determined by
\(n,X_i,Y_i\). All indices preserve the seed's original test.

Fix \(z\in\mathbb Q^\times\) and set
\(m=\operatorname{num}(z)\operatorname{den}(z)^2\), so \([m]=[z]\).
If \(A/C\) is in this class then \(A(Cm)^2\) is an integer cube.
To prevent this, choose a sufficiently large strong prime \(p\)
where 2 is a noncube and \(m\) is a unit. In the split
coordinates of the [Pell grid](Dec30PellGrid.md), one has
\[
 A=f(\xi Z-\eta)^2,\qquad C=f(\xi Z-\eta)(Z-1)
\]
with \(f,\xi,\eta\) nonzero and \(\xi\ne\eta\).
Use the two-binomial lemma with \(\xi,\eta\) divided by \(2m\).
In any prescribed progression the long period permits a choice with
\[
             \xi Z-\eta=2m x^3,\qquad Z-1=y^3
\]
for nonzero \(x,y\) modulo \(p\). Thus \(A/(Cm)\) is a noncube.
The period \(p-1\) propagates the exclusion to a subprogression.
Iteration handles any finite set of pairs (offset, forbidden class).
See [Index.exclude](Dec30VTTag.lean) and
[Index.pattern](Dec30VTFree.lean).

## Separating the prime supports

Put \(m_i=A_i C_i^2\). If \(p\nmid nuv\) divides \(m_i\), the slope
equation implies \(C_i=0\) and \(A_iB_i=0\) modulo \(p\). Hence
\[
 X_i=-v^3n,\qquad Y_i^2=(vn)^2\pmod p .
\]
Write \(x_d+y_d\sqrt\Delta=(U+V\sqrt\Delta)^d\).
If \(p\) also divides \(m_{i+d}\), the formula for \(X_{i+d}\) implies
\[
             p\mid\delta_d=(v(x_d-1))^2-(\ell y_d)^2.
\]
For \(d>0\) the unit has \(y_d\ne0\) and \(v\mid y_d\).
If \(\delta_d=0\), change the sign of \(y_d\) as necessary to have
\(v(x_d-1)=\ell y_d\). The unit equation gives \(x_d+1=v^2y_d\)
and hence \(2v=4u^3y_d\), which contradicts \(v\mid y_d\).
Consequently every prime shared by two labels at distance at most
\(L\) divides the fixed positive integer
\[
                 H=|nuv| \prod_{d=1}^L|\delta_d|.
\]
See [Index.delta_ne](Dec30VTGap.lean) and
[Index.separated](Dec30VTSeparation.lean).

Let \(R(m)\) be the product of primes whose valuation in \(m\) is
nonzero modulo three. If all these primes divide \(H\), then
\(R(m)\le H\). Removing cubes gives \(m=r t^3\) with
\(|r|\le R(m)^2\). Avoid all integer classes with \(|r|\le H^2\)
at every one of the \(L\) offsets. Each resulting label has its own
prime away from \(H\). This proves [Index.many](Dec30VTPrivate.lean).
Taking valuations in a product proves [Private.independent](Dec30VTReadout.lean).

For arbitrary \(c_i\in\mathbf F_3\), take the sum of the valuation
characters at the chosen primes, each scaled to take the value \(c_i\)
on its own label. `Private.readout` applies `AP.realize` to this
character, obtaining a strong prime making \(m_i\) a unit cube exactly
where \(c_i=0\).

## Tests along a progression

For \(p=f(k+i+1)\), \(0\le i<t\), require that a common multiplier
makes \(A_j,B_j\) unit cubes at \(p\). The multiplier may depend on
the prime. Denote this by `Listens s f k t j`. With \(f(k)\)
at least the seed bound, [Index.offer](Dec30VTOffer.lean) gives a
whole progression \(a+Mj\) of such indices, even with multiplier one.
Apply `Index.many` to the starts of such progressions, with
independence length \(M(L+1)\). Applying `Private.readout` to the
chosen offsets \(Mi\), \(0\le i\le L\), gives the claimed binary
patterns. The new test uses \(A,C\) with a common multiplier,
equivalent to testing \(AC^2\) on these units.
See [Index.Window.arbitrary](Dec30VTReadout.lean).

## Counting the indices instead of the coordinates

For \(h\ge1\) put \(b(h)=h(d+1)(d+2)(d+3)\),
\(d=\lfloor\log_2 h\rfloor\). For any integer table \(T(i,j)\),
[Index.indexed](Dec30VTIndex.lean) constructs a universal \(f\) such
that any noncube \(T(i,j)\) passing \(t\) successive unit-cube tests
after step \(k\) obeys
\[
                   2\cdot3^t\le9\cdot2^k b((i+2)(j+1)).
\]
Append a spare row listing all integers. Give each integer the
weight \(1/b(h)\) for its least product of one-based indices \(h\).
Distinct labels give distinct chosen pairs. The [pair sum](Dec30WTDyadic.lean)
is at most \(1/2\), so the [weighted detector](Dec30WT.md) applies.
[Index.common](Dec30VTUniversal.lean) uses one such \(f\) for a
chosen seed at each admissible signed level with labels \(A_jB_j^2\).
An index passing the tests and satisfying the strict reverse inequality
exists exactly when its particular orbit contains a trivial class.

There is also a direct height estimate for individual tests on \(A,B\).
Outside \(uv\), any \(p\mid A\) divides \(C\), misses \(B\) by
primitivity, and therefore satisfies \(p^2\mid A\). Thus
\(R(A)^2\mid |uvA|\) and \(R(B)^2\mid |uvB|\).
[Slope.reach and Slope.solve](Dec30VTReach.lean) give passing
points for any finite test length at all admissible levels together
with a sufficient square-root height bound for recovery.

## Exact signed reduction

For a finite prefix the logarithmic factor can be removed. If
\(2J+1<3^{t+1}\), [Index.front](Dec30VTPrefix.lean) gives a universal
sequence with arbitrarily large initial value for which precisely the
trivial classes among \(j<J\) pass the first \(t\) tests. Apply
`AP.prefix_test` to the noncube labels in that finite prefix. Make
the initial bound large enough to keep all the actual cube entries
units. An unrestricted progression still passes the very same tests.

Let `Fast s` mean that there exist \(t,J,B\) with the displayed
inequality and \(B\) at least the seed bound for which **every**
universal \(f\) with \(f(0)\ge B\) admits a passing \(j<J\).
`Index.fast_iff` proves this equivalent to the existence of a trivial
class somewhere on the orbit.

Fix any \(L\ge0\). [Index.signed_iff](Dec30VTBranch.lean) proves
that \(n\) is a sum of three signed integer cubes exactly when one
of the following holds.

1. \(n\) is a sum of two signed integer cubes.
2. There is a representation with each cube of absolute value at most \(|n|\).
3. \(n=g^3m\), \(g>0\), and some mixed seed at \(m\) is `Fast`,
   has a private prime for each of its first \(L+1\) labels, and
   keeps all three entries individually cubes modulo every power of \(3m\).

For necessity remove a common gcd. Unless the bounded case or a
zero coordinate applies, reorder a primitive solution to make it mixed.
Start a Pell seed at that solution. Find an independent block after it.
[Reverse the walk](Dec30VTReverse.lean) from the end of the block, so
the new orbit begins with that block in reverse order and eventually
reaches the solution. The converse uses primitive recovery and scaling.

[Index.remaining](Dec30VTBranch.lean) is the resulting equivalence
for the original full signed conjecture. `Index.supply` gives the
independent prefix and the local progression property at every nonzero
admissible level, with a common multiplier congruent to one modulo
\(n\) permitted at \(n\equiv\pm12\bmod27\). Outside these two
classes `Index.full` gives the individual conditions. **Producing a
seed with the required early hit remains open.**
