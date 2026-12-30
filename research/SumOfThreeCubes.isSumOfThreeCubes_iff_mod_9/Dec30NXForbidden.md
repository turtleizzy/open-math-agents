# A forbidden pair sum with arbitrary exact norm approximations

Let \(u\) be any odd integer in the classes \(2,4,5,7\bmod9\), and set
\[
             N=7u^3+27u,\qquad Q(x+\omega y)=x^2-xy+y^2,
             \qquad F(x+\omega y)=x+y .
\]

1. \(N\equiv\pm2\bmod9\). No integer triple has
   \(x^3+y^3+z^3=N,\ x+y=u\).
2. At every prime \(p\) there is such a triple over \(\mathbf Z_p\).
   For each \(M\ge1\) there is an integer triple with the exact pair
   sum \(u\) and the sum of cubes congruent to \(N\bmod M\).
3. For every \(M\ge1\) there are infinitely many integer triples
   satisfying
   \[
                z^3+uQ(x+\omega y)=N,\qquad x+y\equiv u\bmod M .
   \]
4. For \(u=m^3\pm2\), where \(m\) is any odd multiple of 3, there are
   rational triples with \(x^3+y^3+z^3=N,\ x+y=u\) and the reduced
   denominator of \(z\) divisible by arbitrarily large powers of 3.

Items 1, 2 and 4 have Lean proofs. Item 3 is a paper proof below.
These statements concern the prescribed value \(x+y=u\).
For example \(m=3,\ u=29,\ N=171506\) gives
\[
   171506=(-12)^3+19^3+55^3=(524/9)^3+(-263/9)^3+(-29/3)^3.
\]
The first triple has pair sum 7 and the second has pair sum 29.

## The integral obstruction

For \(3\nmid u\), reduction modulo nine forces any exact integral
triple with the prescribed sum into
\[
       x=3b+2u,\qquad y=-3b-u,\qquad z=-3d.
\]
Indeed \(N\equiv-2u^3\bmod9\). The cube residues are
\(0,\pm1\bmod9\), so two are \(-u^3\) and one is 0. The sum of
the first two bases is \(u\), so their cubes are both \(-u^3\).
Now
\[
       x^3+y^3+z^3-N=27\big(u((b+u)b-1)-d^3\big).
\]
The [tangent restriction](Dec30NXTangent.md) at \(a=b+u\)
would force \(u\equiv\pm1\bmod9\).

## Local witnesses

The equation \(u((b+u)b-1)=d^3\) has integral local solutions for
every odd \(u\). At 2 take \(b=0,\ d=1\bmod2\) and lift in \(d\).
At odd \(p\mid u\) lift \((b+u)b=1\) from \(b=1\), with \(d=0\).
At 3 for unit \(u\), take \(b=0,\ d=-u\bmod3\) and lift in \(b\).
At all other primes use
\[
    Y^2=X^3+c,\quad c=16u^4(u^2+4),\quad
    X=4ud,\quad Y=4u^2(2b+u).
\]
This curve has a smooth affine point modulo \(p\ge5\) by
[the finite Mordell lemma](PairSumFibers.lean). The coordinate
change is invertible, so we may again lift by a simple derivative.
Reduction to prime powers and CRT give item 2.

## Exact norm approximations

Use [FixedOne](Dec29FXFixedOne.md) and the local product criterion
of [FixedCoefficient](Dec29FXFixedCoefficient.md).
Every prime of \(u\) divides \(N\). It suffices to show that one
of the nonempty local Artin sets \(B_p(u)\), \(p\mid6N\), fills
the entire cubic group for \(\mathbf Q(\omega,\sqrt[3]N)/\mathbf Q(\omega)\).

The integer \(R=7u^2+27\) has \(v_2(R)=1\), \(3\nmid R\), and
\(R\equiv1,4\bmod9\), excluding \(R=2s^3\). Pick an odd prime
\(p\mid R\) with \(3\nmid v_p(R)\). Then \(p\nmid3u\) and
\(3\nmid v_p(N)\). Consequently the local extensions above \(p\)
are totally ramified of degree 3. In each component the local Artin
map on units induces an isomorphism of the residue field's
multiplicative group modulo cubes onto the cubic group. Indeed a
unit norm must reduce to a cube, since the three conjugates have
the same residue. Conversely a unit reducing to a cube is a cube
by simple lifting. Apply [local reciprocity, Theorem 27.2](https://math.mit.edu/classes/18.785/2021fa/LectureNotes27.pdf#page=2)
for the norm kernel.

It suffices to arrange \(X=x+\omega y\) over the residue ring with
\(F(X)=u\), any desired total Artin value, and \(-uQ(X)\) a nonzero
cube. Lift \(x\) arbitrarily, set \(y=u-x\), and lift the corresponding
nonzero cube root in \(z\).

* At an inert prime \(p\equiv2\bmod3\), \(X\) ranges over an affine
  line missing the origin in \(\mathbf F_{p^2}\), meeting every
  direction except \(\ker F\). The \(p+1\) directions split into
  three equal cubic classes, since every rational scalar is cubic.
  Here \(p\ge5\), so no class is lost. The norm condition is automatic.
* At a split prime write \(X=(\lambda,\mu)\) in the two factors
  \(\mathbf F_p\). The two Artin maps on units differ by inversion,
  since conjugation interchanges the places, fixes a real cube root
  and inverts the cubic group. Thus prescribing the Artin value fixes
  the class of \(\lambda/\mu\), and the norm condition fixes that of
  \(\lambda\mu\). These determine both cubic classes, since squaring
  is bijective on a group of order 3. The linear form \(F\) has both
  coefficients nonzero, as \(\ker F\) is spanned by \(1-\omega\),
  a unit at \(p\). Thus it suffices to solve
  \(A s^3+B t^3=1\) with \(A,B,s,t\ne0\) in \(\mathbf F_p\).
  The primes 7 and 13 cannot divide \(R\), as 27 is nonzero modulo
  seven and \(-27/7\equiv11\bmod13\) is nonsquare. Thus \(p\ge19\).

For the last assertion, let \(\chi\) be a nontrivial cubic
character on \(\mathbf F_p^\times\). Count the solutions with both
coordinates nonzero by summing
\[
  (1+\chi(r/A)+\bar\chi(r/A))
  (1+\chi((1-r)/B)+\bar\chi((1-r)/B))
\]
over \(r\ne0,1\). The constant contributes \(p-2\), the four single
character sums have modulus 1, and both mixed inverse sums have
modulus 1 by \(r\mapsto r/(1-r)\). The last two have modulus
\(\sqrt p\) by the [Jacobi sum identity](Dec26CubicJacobi.lean).
The count is at least \(p-8-2\sqrt p>0\).

This proves the full local product condition and item 3.
The cited approximation theorem also gives polynomial height bounds
for one such triple at each modulus. No limit is taken inside
\(\mathbf Z\).

## Rational triples with growing denominators

When \(u=m^3\pm2\), a rational point is \(b=2/m^3,\ d=u/m^2\).
To enlarge the denominators, write \(X=A/L^2,\ Y=B/L^3\),
so \(A^3+cL^6=B^2\), and start with
\[
         A=4u^2,\qquad B=4u^2(4+um^3),\qquad L=m .
\]
Set \(q=cL^6\), and replace \((A,B,L)\) by
\[
\begin{aligned}
 A'&=A^9-96qA^6+48q^2A^3+64q^3,\\
 B'&=B(A^3-8q)(A^9+228qA^6+48q^2A^3+64q^3),\\
 L'&=3LA(A^3+4q).
\end{aligned}
\]
Direct multiplication proves the relation is preserved. Here
\(3\nmid A,\ 3\mid L\) persist and \(v_3(L)\) increases by one at
each step. In particular \(L\) never vanishes. Now
\(z=-3A/(4uL^2)\) gives the desired reduced denominator growth.

## Lean files

The namespace is `ThreeCubesResearch.NX.Tangent`.
[UTransfer](Dec30NXUTransfer.lean) gives the obstruction.
[UFinite](Dec30NXUFinite.lean), [ULift](Dec30NXULift.lean),
[UAdic](Dec30NXUAdic.lean) and [UCRT](Dec30NXUCRT.lean) prove the
local and congruence assertions. [UMordell](Dec30NXUMordell.lean)
and [URational](Dec30NXURational.lean) give the rational triples.
[UConclusions](Dec30NXUConclusions.lean) combines these into
`blocked`, `family` and `twenty_nine`.
Checks used Lean 4.33.1 with only propext, Classical.choice and
Quot.sound. The use of local fields, Artin maps and approximation
in item 3 is on paper.
