# Simultaneous gradient and tangent estimates with a subpower loss

Let \(F(X)=\sum_iX_i^3\), \(J(X)=(X_i^2)_i\), and use maximum norms.
Suppose that a row of integral triples \(T(q)\) satisfies
\[
 d\mid q\ \Longrightarrow\ T(q)\equiv T(d)\pmod d,\qquad
 F(T(q))\equiv n\pmod{q^2},\qquad \|T(q)\|^3\le Cq^4
\]
for positive moduli, with the height condition only required eventually.
A prime \(p\) is active if there is no rational point \(A/D\), \(D\ne0\),
such that \(A\equiv DT(p^j)\pmod{p^j}\) for all \(j\).
Let \(S\) be a fixed finite set of active primes, and put
\[
 \begin{aligned}
 K&=2160\cdot10^8 \prod_{p\in S}p, &
 \mathcal I_b&=[2^{3b^2},2^{3b^2+b}],\\
 A_b&=2^{2b^2-(K+1)b}, &
 B_b&=2^{b^2-(2K+10)b}, &
 H_b&=2^{b^2+(K+10)b}.
 \end{aligned}
\]
Use sufficiently large integers \(b\) so that all exponents are positive.
The losses here are exponential in the square root of the logarithm
of the modulus. They are smaller than every fixed power of the modulus.

**[Window theorem](Dec30QCSwellInterval.lean).** If \(n\) is not
represented by three signed integer cubes, there are arbitrarily
large \(b\) with the following property simultaneously for every
\(q\in\mathcal I_b\) supported on \(S\).
\[
 0\ne v\in\mathbb Z^3,\quad v\equiv xJ(T(q))\pmod q
           \quad\Longrightarrow\quad q^2<2^{Kb}\|v\|^3.
\]
There is no coprimality restriction with \(3n\).

**[Balanced lattices](Dec30QCSwellBalanced.lean).** On those same
windows, for all sufficiently large \(b\), the following hold at every
such \(q\).

* If \(0\ne v\) and \(v\times J(T(q))\equiv0\bmod q\), then
  \(\|v\|>A_b\).
* If \(0\ne v\) and \(3v\cdot J(T(q))\equiv0\bmod q\), then
  \(\|v\|>B_b\).
* There are three independent integer vectors \(u\) of norm at most
  \(H_b\) satisfying \(u\cdot J(T(q))\equiv0\bmod q\).

Consequently there are also [three independent](Dec30QCSwellTriple.lean)
vectors on the modular gradient line with norms at most \(2H_b^2\)
in the cross product formulation, or \(2|n|H_b^2\) in the scalar
multiple formulation.

**[Equivalent criterion](Dec30QCSwellCriterion.lean).** Prescribe any
three nonempty pairwise disjoint finite sets of odd primes, independently
of \(n\). Then \(n\) is represented by three signed integer cubes if and
only if there is one row as above such that, for each of the three sets
\(S\) and every sufficiently large \(b\), some modulus in \(\mathcal I_b\)
supported on \(S\) fails at least one of the three balanced lattice
conditions. The offending modulus and failed condition can both vary.
For the constant row from a nonzero integral representation, \(J(T(q))\)
itself violates the first condition. One can choose a nonzero triple
also for \(n=0\). Each large interval contains a power of any prescribed
prime. Conversely, if each set contains a rational local limit, the
[three-prime theorem](Dec30QCTunnel.md) gives a representation.
Otherwise apply the window theorem to a wholly active set.
This is a reduction of the full signed theorem. Existence of the
qualifying rows at general admissible levels remains open.

## Quadratic schedule

The [previous recurrence](Dec30QCSurge.md) used a fixed multiplier \(k\)
and blocks of length \(b\) on the logarithmic scale. Its starting
conditions [hold uniformly](Dec30QCSwellUniform.lean) for all large
\(b\) and all \(k\) satisfying
\[
          100\left(\prod_{p\in S}p\right)10^{10}(k+100)\le b.
\]
Let \(G\ge10^{15}\prod_{p\in S}p\) and take \(b=G(k+100)\).
For a test at parameter \(k\) look for a nonzero observation on the
modular gradient line, in the scalar multiple formulation, with
\[
    2^{(3k+116)b}\le q\le2^{(3k+120)b},\qquad
                        \|v\|\le2^{2kb}.
\]
This [one test](Dec30QCSwellBlock.lean) supplies a trial as used in
the previous proof for each of \(i=k,k+1,k+2\) at fixed \(b\), since
\(3i+110\le3k+116\).

Suppose every sufficiently late test succeeds in finding such a
vector. At a large [rank-one strip](Dec30QCBandSparse.lean) parameter
\(a\) use \(k=a\) and \(k=10^8a^2\). They [fit](Dec30QCSwellSpot.lean)
in the strip for \(a\ge16\cdot10^{16}G\). Their common primitive
normal \(N\) gives a last supported modulus \(r\) for \(W=nN\) with
\[
 r\ge2^{G(10^8a^2+100)^2},\qquad
 \|W\|\le2^{a+2aG(a+100)} .
\]
For \(d=\lfloor\log_2 r\rfloor\) take
\[
       k+100=\lfloor\sqrt{d/G}\rfloor,\qquad
       b=G(k+100),\qquad i+100=\lfloor d/b\rfloor.
\]
Then \(k\ge10^8a^2\), \(k\le i\le k+2\) and
\(2^{(i+100)b}\le r\le2^{(i+101)b}\), by
[rounding](Dec30QCSwellRound.lean). The upper bound on \(\|W\|\)
is at most \(2^{b/120000}\).

Use the test at \(k\) for the main observation and the one at \(b\)
for the terminal observation. The latter has logarithmic parameter
\(G(b+100)\). Its [upper logarithmic bound](Dec30QCSwellTerminal.lean)
is at most \(8Gb^2\le b^3\), so it fits in the same rank strip.
Its modulus divided by its height is at least
\(2^{(b+110)G(b+100)}\), more than enough for the terminal
prime argument. The [prime run and finite tangent obstruction](Dec30QCSwellMiddle.lean)
from the previous proof apply. This contradicts success of both tests.

It follows that the tests [fail](Dec30QCSwellReturn.lean) for
arbitrarily large \(k\). Set \(P=10^8\prod_{p\in S}p\), \(G=9P^2\)
and \(t=P(3k+209)\). The [elementary comparisons](Dec30QCSwellNormalize.lean)
for \(k\ge2000\) are
\[
  (3k+116)b\le3t^2,\qquad
  3t^2+t\le(3k+120)b,\qquad 240b\le2160Pt .
\]
Thus every nonzero observation in \(\mathcal I_t\) has
\(q^2\le 2^{(6k+240)b}<2^{Kt}\|v\|^3\).

## Transference and rational approximation

If \(v\times J(T(q))\equiv0\bmod q\), then
\(nv\equiv(v\cdot T(q))J(T(q))\bmod q\) by the level condition.
This gives the [gradient bound](Dec30QCSwellNormal.lean) for
\(|n|\le2^b\). In particular the nonzero cross product of any two
tangent vectors has norm greater than \(A_b\).

Here is the [general tangent estimate](Dec30QCSwellFrame.lean).
For \(U\in\mathbb Z^3\) let \(\Gamma=\{v:q\mid v\cdot J(U)\}\).
Assume every nonzero cross product of two elements of \(\Gamma\)
has norm at least \(D>0\), \(D^3\le q^2\), and \(16q\le HD\),
where \(D,H\) are integers. A shortest nonzero \(u\in\Gamma\)
has norm \(L\) satisfying \(D^2\le16qL\).
Indeed otherwise pigeonhole the congruence and the label
\(\lfloor x_i/L\rfloor\) on a box of side
\(\lfloor(D-1)/(2L)\rfloor\), choosing \(i\) with \(|u_i|=L\).
The difference \(v\in\Gamma\) has \(|v_i|<L\), so is independent
of \(u\) by minimality, but \(\|u\times v\|<D\).

Also \(L\le H\) by the ordinary box argument. For any nonzero
normal \(N\) annihilating \(u\), choose \(j\) with \(|N_j|=\|N\|\)
and repeat the pigeonhole argument on \([0,H]^3\), adding a label
of width \(D\) for \((u\times x)_j\). The
[count](Dec30QCSwellLattice.lean) uses
\[
       q(\lfloor H/L\rfloor+1)(\lfloor4HL/D\rfloor+1)<(H+1)^3 .
\]
Then \(|(u\times v)_j|<D\) rules out \(u\times v\) parallel to \(N\),
hence \(N\cdot v\ne0\). This supplies three independent vectors in
the box. Apply these statements with \(D=A_b\), \(H=H_b\).
For the tangent condition with the extra factor three, apply the
minimum bound to \(3v\). The [size comparisons](Dec30QCSwellBounds.lean)
give the claimed inequalities.

One further [simultaneous conclusion](Dec30QCSwellFill.lean) for
nonempty \(S\) concerns **every** supported \(d\le2^{3b^2+b}\).
For \(v\ne0\),
\[
 \begin{aligned}
 d\mid v\times J(T(d)) &\ \Longrightarrow\
                         dA_b<2^{3b^2+b}\|v\|,\\
 d\mid 3v\cdot J(T(d)) &\ \Longrightarrow\
                         dB_b<2^{3b^2+b}\|v\|.
 \end{aligned}
\]
Choose a multiple \(q\) inside the window by adding powers of a
single prime of \(S\), then use \((q/d)v\) at \(q\).
In particular if \(d\mid X-ET(d)\) with \(X\ne0\), take \(v=J(X)\)
to get the [rational approximation bound](Dec30QCSwellApprox.lean)
\(dA_b<2^{3b^2+b}\|X\|^2\), independent of \(E\).

## Verification

Lean 4.33.1 checked the 21 modules prefixed Dec30QCSwell in the namespace
ThreeCubesResearch.QC.Swell. The chain starts at Dec30QCSurgeRecurrence,
with additional imports Dec30QCDrawEscape and Dec29FXMeshLattice, and
ends at Dec30QCSwellCriterion. Printed dependencies are confined to
propext, Classical.choice and Quot.sound.
