# The finite density test for one critical row

Let \(F(X)=\sum_{i=0}^2 X_i^3\), with the maximum norm on triples.
A row assigns an integral triple \(T(q)\) to each positive modulus,
with
\[
     b\mid q\Longrightarrow T(b)\equiv T(q)\pmod b,\qquad
     F(T(q))\equiv n\pmod {q^2}.
\]
Its height is critical if some \(C\) satisfies
\(\|T(q)\|^3\le Cq^4\) for every sufficiently large \(q\).
Both the level and the three input coordinates are signed integers.

## Checked implication

Let \(q\) be eligible if it is positive and coprime to \(3|n|\).
Write
\[
 \mathcal C(q)=\{X\in\mathbb Z^3:X\equiv T(q)\pmod q,\
                   F(X)\equiv n\pmod {q^2}\}.
\]
For \(m\ge0\), put \(H=65536m^4\) and
\(\epsilon_m=2^{-4H/3}\). Write \(a_m(q)=1\) if both of the
following hold, and \(a_m(q)=0\) otherwise.

* Every \(X\in\mathcal C(q)\) has \(\|X\|>\epsilon_m q^{4/3}\).
* Every pair of distinct \(X,Y\in\mathcal C(q)\) has
  \(\|X-Y\|>\epsilon_m q^{4/3}\).

The [Lean definition](Dec30LCDifference.lean) tests these properties
by cubing and clearing denominators.

**Theorem** ([frequent](Dec30LCDensity.lean)). Assume that a critical
row exists and that \(n\) has no integral representation. For that row,
for all sufficiently large \(m\), for every finite list of eligible
integers \(y_1,\ldots,y_l\) and every \(R\), there exists an eligible
\(r\ge R\) with
\[
                        4\sum_{i=1}^l a_m(y_i r)\ \ge\ l.        \tag{1}
\]
The list can include repetitions. The lower bound on \(m\) is
independent of the list.

In particular the following condition suffices to derive a representation
from a critical row.

**Density.** For each \(m\) there is a finite set \(A\) of eligible
integers and an \(R\) such that for every eligible \(r\ge R\),
\[
                      4\sum_{y\in A}a_m(yr)<\# A.                 \tag{2}
\]
The quantifiers are part of [Density](Dec30LCDensity.lean). The
[criterion](Dec30LCCriterion.lean) checks the exact signed conjecture
against existence of a critical row satisfying (2) at every admissible
level. A representation supplies the constant row, for which \(A=\{1\}\)
works at every \(m\). The same file proves the equivalence with critical
height alone **conditional** on the universal density implication.

## How the estimate fits into the window

Use the [one-prime window](Dec30SCritVerified.md) at a prime outside
\(3n\) and take a sufficiently large good scale \(b\). Choose a
power \(d\) of that prime in \([2^{660b},2^{661b}]\). The
[dyadic scale lemma](Dec30LCWindow.lean) chooses
\(a=m2^j\) so that \(b^{1024}\le 2^{a^4}\le b^{16384}\).
Use all eligible primes up to \(2^{(8a)^2+8a}\) as the common
Boolean cube and take one more prime in
\[
                  (2^{2048a^4},2^{2048a^4+1}]
\]
outside the excluded set. At each \(y_i\) use base \(dy_i\),
before and after adjoining this extra prime. Every outcome has
the large divisor \(d\) and fits in the window
\([2^{660b},2^{670b}]\), including the moduli before the extra
prime. The [cost bounds](Dec30LCCost.lean) ensure
\[
 64 b^{1400000} < 2^{(8a+1)^4},\qquad
 3q^4+|n|\le 2^{2^{a^4}}.
\]
Thus the [setup from a lower bound](Dec30SCritSetup.lean) and
[regularity theorem](Dec30LCZone.lean) give all finite inputs of
[the affine estimate](Dec30LCFinite.lean). The product bound includes
every prime in the cube. No prime independence condition on the base
or on the list is needed.

The affine count gives separation for at least one quarter of the
triples consisting of a list index, a subset of the cube and an
extra prime. Holding the last two choices fixed at a suitable
[corner](Dec30LCCorner.lean) gives the desired
[common multiplier](Dec30LCTranslate.lean). Its size is at least
\(2^{660b}\). This proves (1) in Lean.

## Relation to the paper density theorem

This section is **outside Lean**. For \(n\ne0\), take all primes
outside \(3n\) as \(\mathcal P\). At each prime, compatibility defines
\(U_p=\lim_j T(p^j)\), and precision gives \(F(U_p)=n\) in
\(\mathbb Z_p\). At any modulus \(q\), \(X\equiv T(q)\bmod q\)
is equivalent to agreement with these local data modulo all
prime powers exactly dividing \(q\). The cosets in the
[affine density theorem](Dec29FXAffineRigid.md) are precisely
\(\mathcal C(q)\). Its height bound holds since \(T(q)\in\mathcal C(q)\).

Suppose (2) fails for some \(m\). Enumerate the eligible primes
\(p_1,p_2,\ldots\). Use
\[
   A_i=\left\{\prod_{j=1}^i p_j^{3e_j}:0\le e_j<i\right\}.
\]
For \(i\ge1\) the elements are distinct by unique factorization.
Take \(r_i\ge i\) eligible with \(4\sum_{y\in A_i}a_m(yr_i)\ge\#A_i\).
The uniform probability on \(r_iA_i\) differs from its pushforward
by multiplication by \(p_j^3\) by at most \(2/i\) in total
variation once \(i\ge j\). Indeed the overlap misses just the
two outer faces of the \(j\)-th exponent interval. The arbitrary
factor \(r_i\) cancels from the overlap test.

These are exactly the invariances required in (1) of the paper
density theorem. At every point with \(a_m=1\) the two minima
there are larger than the fixed positive number
\(\epsilon_m\) after normalizing by \(q^{4/3}\). Its conclusion
(2) forces their joint event to have probability tending to zero.
This contradicts the lower bound \(1/4\). For \(n=0\), the target
itself has the immediate representation \((0,0,0)\).

The outstanding paper-to-Lean step is the affine density input.
Constructing even one critical row for every admissible \(n\)
also remains open. Pointwise selection among
[several short rows](Dec30BAAnchor.md) allows the selected row
to depend on the moduli and does not provide that construction.
