# A compatible pair agreeing outside large primes

For an integer \(n\), write \(F(X)=X_0^3+X_1^3+X_2^3\). Use maximum
norm and the [row convention](Dec30HA.md). The new
[Lean equivalence](Dec30HAChordSelector.lean) holds for any bound \(L\).

**Theorem.** The condition \(n\not\equiv4,5\bmod9\) is equivalent
to the existence of a squarefree \(d>L\) with all prime divisors
above \(L\), two rows \(T,U\), and the selection described below.
For \(q>0\), decompose \(q=gB\) with \((d,g)=1\) and \(B\) supported
on the prime divisors of \(d\). Use the first row if \(B\le g^2\)
and the second otherwise. The result \(V(q)\) satisfies

\[
 q^2\mid F(V(q))-n,\qquad \|V(q)\|^3\le C^3q^4.
\]

Whenever \(q\mid r\) and \(r>0\), always \(V(q)\equiv V(r)\bmod g\).
Congruence holds modulo the full \(q\) if the two moduli belong to
the same region or \(q\) is coprime to \(d\). The selection is
compatible on every tower \(q^j\). Each region is closed under
multiplication of positive integers.

The [stronger bounds](Dec30HAChordPair.lean) are

\[
 T(q)\equiv U(q)\pmod g,\qquad
 \|T(q)\|\le C q\lfloor\sqrt B\rfloor,\qquad
 \|U(q)\|\le C qg .
\]

The squarefree theorem is unconditional in Lean. For the single-prime
version of [the complementary pair](Dec30SCritPair.md), the theorem
`selected_prime` explicitly takes binary cubic prime values as an argument.
All proofs use only the usual three axioms. The selection need not be
compatible at the exceptional prime powers on links between regions,
which remains a gap for the original problem.

## Proof

Constant rows suffice for represented levels. In the remaining case
the [tangent pencil](Dec30HAChordPencil.lean) retains the rational
point \(X/D\) at which all its points lie in one tangent plane.
Its irreducible binary cubic denominator has coprime endpoint values.
Resultants bound the common divisor of each numerator with the
denominator at every primitive parameter pair. The
[squarefree sieve](SquarefreeCubicPositive.lean) therefore produces a
[point](Dec30HAChordValue.lean) \(Y/d\) with the required
denominator, avoiding all primes dividing \(6Dn\), with all three
numerators coprime to \(d\). We have
\[
 F(X)=nD^3,\quad F(Y)=nd^3,\quad \sum_i X_i^2 Y_i=ndD^2 .
\]

Take \(T\) from the [quadratic lift](Dec29QuadLift.md) at \(Y/d\).
To make [the second row](Dec30HAChordRow.lean), take
\(aD+bd=1,\ g^2\mid a,\ B\mid b\) with \(|a|,|b|\ll Bg^2\),
and put \(U(q)=aX+bY\). This lies in the tangent plane of \(X/D\).
It reduces to \(X/D\bmod B\) and \(Y/d\bmod g^2\). The first
congruence gives double precision by tangency, the second gives
double precision directly. The rows agree modulo \(g\) by their
common reduction to \(Y/d\). Finally \(B\le g^2\) is equivalent to
\(B^3\le q^2\), giving the [two regions](Dec30HAChordZone.lean).
