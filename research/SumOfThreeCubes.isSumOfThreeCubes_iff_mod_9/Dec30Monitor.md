# One sequence for all signed levels

There is a strictly increasing sequence of primes \(p_j\equiv1\bmod3\)
with the following **two simultaneous properties**. The sequence is
chosen before the integer \(n\). See [Monitor.uniform](Dec30MonitorUniversal.lean).

1. For \(n\ne0\), admissibility modulo nine is equivalent to the
   [finite prescriptions](Dec30PellGridInfinite.md) with \(T\) a
   tail of this sequence. The initial index and the multiplier at
   \(3n\) may depend on \(n\). All choices of a finite subset of the
   tail, its individual multipliers and a finite list of excluded
   rational cube classes are then allowed.
2. For every signed \(n\), representation as a sum of three signed
   integer cubes is equivalent to the following [fixed row condition](Dec30MonitorCriterion.lean).
   Either \(n\) is a sum of two cubes, or \(n=g^3m\) for some positive
   integer \(g\) and a signed level \(m\) with one primitive row
   \[
     A+B+C=m,\qquad ABC=D^3,\qquad D\ne0
   \]
   such that at every sufficiently late \(p_j\) there is a common
   multiplier \(t_j\) making \(t_jA,t_jB\) nonzero cubes modulo \(p_j\).

## Constructing the sequence

Set \(f(0)=1\) and \(p_j=f(j+1)\). At step \(j\), let \(B=f(j)\)
and prescribe one integer \(m_j\) from a [schedule](Dec30MonitorSequence.lean)
repeating every integer infinitely often. Apply the
[prime theorem](Dec30CubeDetect.md) to \(L=3B!\), \(C=3000B!\)
and the product of the absolute values of all the Pell
[Lucas recurrences](Dec30PellGridLucas.lean) with \(0<|U|\le B\).
The product is positive and bounded exponentially at positive indices.
If \(m_j\) is a rational cube, use the [original sieve](Dec30Sieve.md)
without a noncube test. Otherwise require \(m_j\) to remain a noncube.
In both cases choose a prime above \(B\).
This gives [Strong](Dec30MonitorBlock.lean) at every step.

Every fixed Pell seed has a [threshold](Dec30MonitorLong.lean).
Past it the discriminant splits and the order of the reduced unit
exceeds \(3000B!\sqrt{p_j}\). In a finite prescription, induct on the
largest selected prime \(p_j\). The stride \(B!\) preserves every
earlier choice at \(q<p_j\) since \(q-1\mid B!\). The order bound
allows the required new shift from any starting exponent.
[Lifting and varying](Dec30MonitorTail.lean) gives the grid and all
the prime-power requirements. This works for every fixed seed with a
stable local test. Specializing to the seeds at \(3n\) proves the
first property, including the two exceptional residues modulo 27
where a multiplier at \(3n\) is allowed.

## Why a fixed row suffices

At a prime where \(x^3=tA,\ y^3=tB\) are nonzero,
\((xy^2/t)^3=AB^2\). If \(A/B\) were a noncube in \(\mathbb Q\),
then so would be \(AB^2\). The schedule [detects](Dec30MonitorReflect.lean)
that integer arbitrarily late. Thus \(A/B\) is a rational cube,
and [primitivity](Dec30NXToric.md) forces all three entries to
be integer cubes. Conversely divide a solution with three nonzero
coordinates by their positive gcd. Its primitive row passes every
sufficiently late test with multiplier one. The case of a zero
coordinate accounts for the two-cube alternative.

[Monitor.remaining](Dec30MonitorUniversal.lean) states the resulting
equivalence with the full conjecture. Finite prescriptions can be
satisfied even when the trivial class is excluded. No fixed row
satisfying an entire tail is obtained from them here.
