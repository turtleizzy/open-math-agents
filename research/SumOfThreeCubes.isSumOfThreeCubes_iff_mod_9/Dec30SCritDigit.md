# Excluding a single residue at a fresh prime

This paper criterion uses [Linked](Dec30SCritLinked.md), with
the same notation and dependencies. It replaces all recurring
tower primes by distinct growing primes. One extra condition at
a scale, when required, prohibits exactly **one scalar residue**
at that scale's tower prime. This is a reduction, with no Lean
verification of the combined argument.

## The tests

Fix a nonzero signed \(n\) and \(\epsilon>0\).
At scale \(j\) use \(t=2^j,\ Y=t^{1+\delta}\), with \(\delta\)
from Linked. Take one prime \(p_j\) in \((t/2,t]\). These primes
are distinct and tend to infinity. Use the tests of Linked
including its star edges, the same two comparisons there,
and precision one in the second comparison. Require the same
uniform gain (1) or critical height condition at each base.
One may also impose a single row for all bases and scales.

Fix **any** infinite subset of the scales. On this subset run
through a sequence of pairs
\[
             (i,\alpha),\qquad i\in\{1,2,3\},\quad
                   \alpha\in\mathbb Q\setminus\mathbb Z ,
\]
in which every pair occurs infinitely often. Require
\(\operatorname{ht}(\alpha)\le j\) in reduced numerator and
denominator size. This is possible, for example by taking
progressively longer initial segments of an enumeration, with
a fixed allowed pair used in any intervening unused positions.
One can start at \(j\ge2\). For \((i_j,\alpha_j)\) assigned
at the current scale, require
\[
                     U_{j,B,p_j,i_j}\ne\alpha_j\bmod p_j         \tag{1}
\]
in the tower row, where \(B\) is the tower base.
The residue on the right is defined at all sufficiently large
scales.

**Theorem.** Existence of the rows with the indicated tests,
comparisons and (1), starting at any sufficiently late scale,
is equivalent to representation by three signed integer cubes.
The total number of height or gain tests through \(X\) is still
at most \((\log X)^{1+\epsilon}\) eventually, with the same
bound \((\log q)^{1+\epsilon}\) on the prime divisors of a
tested modulus \(q\). The scales using (1) may be as sparse
as desired provided the assigned pairs recur.

For the forward implication take an integral point \(Z\).
When \(\alpha_j=a/b\) the nonzero integer \(bZ_{i_j}-a\)
has size at most \(j(1+\|Z\|_\infty)<p_j\) eventually.
Thus it cannot vanish modulo \(p_j\).

Conversely suppose there is no integral point.
[The stabilization and block argument](Dec30SCritLinked.md#stabilization-and-the-direction-of-a-block-normal)
uses no recurrence of the tower prime, and gives a fixed
\(P=A/D\) of level \(n\). Put \(p=p_j\) and write \(U\)
for the local value in the tower row there.
The block with normal parallel to \(J(P)\), (2) of Linked
and precision one of the comparison give
\[
                              J(P)\cdot U\equiv n\bmod p .
\]
The tower normal \(w\) lies in \(L(p^e)\), has size at most
\(\exp(0.7t)\), and satisfies
\[
                      w\cdot(U-P)\equiv0\bmod p^{2e}
\]
by (4) there and Taylor expansion. Since \(p^e\ge\exp(t)\),
one can divide the gradient-line congruence by the common
power of \(p\) of the coordinates of \(w\) and retain at least
one digit. Thus \(J(U)\cdot P\equiv n\bmod p\).
Here and below omit the finitely many primes dividing \(3nD\)
or the fixed content of \(J(A)\).

The [fifth-power calculation](Dec30SCritLogTests.md#two-contacts)
now gives \(U\equiv P\bmod p\) at every sufficiently large
scale. Its finitely many exceptional primes are harmless since
\(p_j\to\infty\). If any coordinate \(P_i\) is nonintegral,
the pair \((i,P_i)\) occurs infinitely often in (1), an
immediate contradiction. Thus \(P\) is integral.

## A version with no tower bases

Delete all tower bases and comparison 2 in Linked. Use only
comparison 1 and its squarefree-base rows, with the original
multipliers. At a scale assigned a pair as above, impose (1)
at all primes of the squarefree blocks using their common
residue there. It is enough to impose it outside a set of log
weight at most \(t\log t/5\) among the primes of these blocks.
The exceptional set can depend on the rows and on the scale.

The same equivalence holds. Indeed the finite recovery in
Linked requires only the squarefree bases. At least
\(0.3t\log t-O(t)\) in log weight of the block primes then
agree with the fixed \(P\) modulo the corresponding prime.
This uses the nonzero normals at each block, with the same
losses in transport and recovery. Thus at a late occurrence
of \((i,P_i)\) for a nonintegral coordinate there is a
contradiction. Integral points again pass (1), now because the
block primes are at least \(Y/8\).

The new residue exclusions alone are inexpensive even on every
block. For example, at a prime \(\ell\) the number of triples
modulo \(\ell\) of level \(n\) with any specified first
coordinate is at most \(3\ell\), by fixing a second coordinate.
One can also enforce them deterministically at all large primes
by the local construction below, without any counting theorem.

## What a rational tangent construction achieves

Use the first row of [Pair](Dec30SCritPair.md) at an admissible
noncube level. It equals one rational point \(P=A/p_0\) away
from one fixed prime \(p_0\) and has \(M(q)\ll q\sqrt{p_0^{\nu_{p_0}(q)}}\).
It passes all the height tests in either version with the much
smaller uniform height \(q^{1+o(1)}\), because no sufficiently
late base has prime factor \(p_0\) and the multipliers are
polynomial in \(t\). It satisfies every comparison using one
row. For the scalar test its only failures eventually are the
scales with
\[
                               \alpha_j=P_{i_j}.
\]
Indeed a nonzero cleared difference has size \(O_P(j)\),
smaller than the tested primes. At least one coordinate is
nonintegral since \(p_0\) is a genuine denominator. In the
version with towers one can therefore have all the required
heights, with just one failing scalar test at each of an
arbitrarily sparse sequence of scales.

Independently, one can meet *all* the scalar exclusions for
either version by a single row with the same local choices
outside the affected primes. For each of the three indices,
use \(P\) and a permutation of \(P\) moving a different
coordinate to that index. There are at least two
distinct entries, since three equal entries at an integral
level would have common denominator one. At every large
affected prime at least one of the two values for the
specified coordinate avoids the forbidden residue by reduction.
Primes of the block sets at different scales do not overlap
eventually, since \(2^{1+\delta}>2\). The tower primes in
the other version are distinct. Thus the choices are
simultaneous. These changed rows have no asserted height bound
at the mixed moduli.

This leaves a specific joint construction problem. In the
first version one must retain the height or gain bound while
avoiding a single prescribed residue of one coordinate at
each of the selected fresh primes.
