# Local rationality, gradient relations and short observations at critical growth

Use \(F(X)=\sum_i X_i^3,\ J(X)=(X_i^2)_i\), with maximum norm.
Let \(T\) assign integral triples to positive integer moduli, satisfying
\[
 q\mid r\Rightarrow T(r)\equiv T(q)\pmod q,\qquad
 F(T(q))\equiv n\pmod{q^2},\qquad
 \|T(q)\|^3\le Cq^4.
\]
Only the height bound can be postponed to sufficiently large moduli.
The constant is arbitrary. For a prime \(p\) write \(U_j=T(p^j)\).
Consider three conditions at that prime.

* **Rationality.** There are \(D\in\mathbb Z\setminus\{0\}\) and
  \(A\in\mathbb Z^3\) with \(p^j\mid A-DU_j\) for all \(j\).
* **A gradient relation.** Some fixed \(0\ne L\in\mathbb Z^3\)
  satisfies \(p^j\mid L\cdot J(U_j)\) at every depth.
* **Persistent short observations.** For every sufficiently large \(j\),
  there are \(v_j\in\mathbb Z^3\setminus\{0\}\) and \(c_j\in\mathbb Z\) with
  \[
     v_j\equiv c_j J(U_j)\pmod{p^j},\qquad j^{700000}\|v_j\|^3\le p^{2j}.
  \]

**Local theorem.** If \(n\) is a noncube, rationality is equivalent
to a gradient relation. Either implies persistent short observations.
If \(n\) lacks a representation by three signed cubes, all three
conditions are equivalent. The prime can divide \(3n\), and \(2\) is allowed.
See [local_iff and collapse_iff](Dec30QCLocalClassify.lean).

The first assertion proves the critical-exponent case of the
[plane obstruction](Dec29FXPlane.md) entirely in Lean. It applies even
when \(n\) is represented. The second removes the independence hypothesis
from the [recurrence theorem](Dec30QCReturn.md) at any irrational local
limit.

**Consequences at three primes.** For any three distinct odd primes,
a noncube level with a gradient relation at all three has an integral
solution \(Z\) with \(T(q)\equiv Z\pmod q\) for every positive modulus.
Indeed the local theorem gives rationality at each and the
[three-prime theorem](Dec30QCTunnel.md) applies. The three relations
can be different. If the level has no integral solution, at all but at
most two odd primes the squared coordinates of the local limit are
linearly independent over \(\mathbb Q\) and there are arbitrarily large
depths where every nonzero observation violates the size bound above.

For every signed \(n\), existence of such a row with persistent short
observations at three prescribed distinct odd primes is equivalent to
representation. So is existence of such a row with a gradient relation
at each of those primes. For the converse one can take a constant
nonzero solution, using \((1,-1,0)\) at zero.
The [criterion](Dec30QCLocalCriterion.lean) retains the full signed
modulo-nine statement. Existence of the required row for general
admissible \(n\) remains open.

## Why the fixed relation is enough

Rationality gives an integral relation by choosing \(L\ne0\) perpendicular
to \(J(A)\) and cancelling the fixed \(D^2\) with extra precision.
Conversely, suppose \(L\cdot J(U_j)\equiv0\pmod{p^j}\) for all \(j\).
Choose \(i\) with \(L_i\ne0\). A
[two-variable pigeonhole argument](Dec30QCLocalPigeon.lean) gives
\(V\ne0\) vanishing at coordinate \(i\), with \(V\cdot J(U_j)\)
divisible by \(p^j\) and \(\|V\|\le p^{\lceil j/2\rceil+1}\). Then
\(v_j=n(L\times V)\) is nonzero and perpendicular to \(L\).
As \((L\times V)\times J(U_j)\equiv0\), contracting with \(U_j\)
gives the required congruence to a multiple of the gradient.
The square-root bound absorbs every prescribed logarithmic loss for
large \(j\), including the exponent used here.

A key point is that these witnesses all lie in one fixed plane. Thus
their affine charges have the required rank condition even if \(n\)
has integral solutions. Indeed their determinant vanishes, and by the
[strip theorem](Dec30QCPatchRigid.lean) the Cramer numerators either
vanish directly or come from a common point, which also makes them zero.
For an unrepresented level, the rank condition holds for arbitrary short
witnesses, without specifying a fixed plane. Both cases are covered by
[Walk.flat](Dec30QCLocalWalk.lean).

## Removing exceptional-coordinate assumptions

Write \(K=10^{10}\). First exclude a pair of parallel observations at
large depths \(a,Ka\) when the local point is irrational. The argument
of the [recurrence theorem](Dec30QCReturn.md) applies with the following
changes, which permit zero entries, repeated squares and represented
noncube levels.

* A primitive normal \(W\) tracking the gradient indefinitely would
  give bounded rational approximations to arbitrary precision. Such
  approximations [force rationality](Dec30QCLocalLock.lean) by comparing
  cross-products at one common precision exceeding twice their height
  exponent. Hence there is a last depth of tracking.
* With \(nW\equiv tJ(U)\) and \(t\ne0\), use the earlier radical formula.
  If its factor \(d\) vanishes, high precision forces \(x=y\) or \(x=z\)
  for the three entries of the normal. Substitution gives
  \(t^3=nz^3\) or \(t^3=ny^3\), impossible for a noncube.
  This [removes distinctness](Dec30QCLocalRadical.lean).
* If a tracked normal has a zero coordinate at sufficiently large depth,
  the corresponding local coordinate vanishes to every precision.
  Indeed divisibility of the square to unbounded depth implies divisibility
  of the coordinate to unbounded depth. Compatibility and the finite
  number of coordinates make this uniform. Set that numerator coordinate
  equal to zero during the recovery. All subsequent short observations
  also vanish there by size. The common tangent direction then forces
  the second point to have the same zero. If both points have zero in
  coordinate \(i\), the primitive chord is parallel to \(J(A)\times e_i\)
  and has norm at most \(2\|A\|^2\). This
  [replaces the quartic bound](Dec30QCLocalAxis.lean) in that case.
* On an affine line \(A+tv\), the restricted polynomial
  \(F(A+tv)-nD^3\) may have degree below three. It cannot vanish
  identically. Indeed \(F(v)=A\cdot J(v)=v\cdot J(A)=0\) and
  \(F(A)=nD^3\) contradict the fifth-degree identity for any nonzero
  coordinate of \(v\), since \(n\) is a noncube. For a quadratic one
  uses its derivative directly, and lower degrees cannot have both
  value and derivative vanishing to sufficient precision.
  See [line_any](Dec30QCLocalAny.lean).

As before, the last tracking depth supplies a first rational point and
the subsequent direction change supplies a second, distinct point. Their
agreement exceeds the separation bound, proving
[Walk.split](Dec30QCLocalSplit.lean).

## The alternative to a long return

If \(v_a,v_{Ka}\) are independent at every sufficiently large starting
depth, their two affine observations cut out a line. Every point meeting
the pair at \(a+1,K(a+1)\) meets the pair at \(a,Ka\) by the vanishing
Cramer numerators. The underlying linear planes also agree, by vanishing
determinants. Iteration gives one fixed line and a fixed normal
\(e=v_a\times v_{Ka}\) annihilating every later observation.

Every later interval has a consecutive change \(v_{m-1},v_m\)
between independent directions. The one-step comparison puts \(U_m\)
on both corresponding affine planes, and hence on the fixed line.
Also \(p^{\lfloor m/3\rfloor}\mid e\cdot J(U_m)\), by cancelling a
nonzero coordinate of \(v_m\) of size at most \(p^{2m/3}\).
The line and its two charges are fixed. Applying the approximate
double-root reconstruction on it therefore gives bounded rational
approximations to unbounded precision. This proves rationality, as
formalized by [Walk.visit](Dec30QCLocalPersistent.lean) and
[Walk.false](Dec30QCLocalObstruct.lean).

The 26 Dec30QCLocal Lean modules form an import chain ending at
Dec30QCLocalCriterion. Outside imports are Dec30QCReturnInfinity,
Dec30QCTunnelThree, Dec30AxesKernel, Dec30QCTunnelCriterion and
Dec29SwitchGrowth. The final declarations use only propext,
Classical.choice and Quot.sound.
