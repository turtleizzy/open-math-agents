# A norm construction in the two remaining classes

Write \(n=\pm3w\), where \(w\equiv4\bmod9\).
The [preceding result](Dec30NXSeven.md) used a common local
multiplier in these classes. The multiplier can be removed for every
such \(w\) satisfying
\[
  2\nmid w,\qquad r^2\equiv6\bmod w\text{ for some }r\in\mathbb Z,
  \qquad 3\nmid\varphi(|w|).
\]
In particular, it suffices that every prime divisor of \(|w|\)
be congruent to 5 or 23 modulo 24. This includes
\(n=\pm15\cdot5^{6j}\) for \(j\ge0\).

The precise conclusion is a dense grid of primitive integral points
\(A+B+C=n,\ ABC=D^3,\ D\ne0\) for which \(A,B,C\) are each cubes
modulo every power of \(3n\). As before, it survives removal of any
finite set of rational cube classes of \(A/C\).
[`Split.grid`](Dec30NXSixGrid.lean) and
[`supported_grid`](Dec30NXSixCRT.lean) are the Lean 4.33.1
theorems in namespace `ThreeCubesResearch.NX.Toric.Six`.
Both use only the standard axioms.

## Primitive norms

Work with \(N(x,y)=x^2-6y^2\). For every \(d\ne0\) and \(a,b\)
there are \(u,v\) congruent to \(a,b\) modulo \(d\) with
\(|N(u,v)|<d^2\). For the [division estimate](Dec30NXSixReduce.lean),
take absolute values \(r,s\le|d|/2\) of the centered residues. Restore
their signs separately at the end. If \(6s^2-r^2<d^2\), the pair
\(r,s\) works. Otherwise use \(r+|d|,s\). The only equality case
would require \(2r=|d|\) and \(6s^2-r^2=d^2\), when
\(r+|d|,s-|d|\) gives the strict bound.

In the [lattice](Dec30NXSixLattice.lean)
\(L=\{(x,y):x\equiv ry\bmod w\}\) choose a point with
\(|N(x,y)|\) minimal and positive. This norm is divisible by \(w\).
The lattice is closed under multiplication by \(\sqrt6\), identifying
pairs with \(x+y\sqrt6\). To divide any other element of \(L\) by
\(x+y\sqrt6\), first multiply by the conjugate and apply the division
estimate with \(d=N(x,y)\). The remainder is in \(L\) and its absolute
norm is strictly smaller, hence zero. In particular both \((w,0)\)
and \((r,1)\) are multiples in \(\mathbb Z[\sqrt6]\). Their determinant
gives \(N(x,y)\mid w\) and the second vector gives \(\gcd(x,y)=1\).

Thus \(N(x,y)=w\), with the sign forced modulo three. Multiply by
\(3+\sqrt6\) to get a [primitive pair](Dec30NXSixPrimitive.lean)
\[
            X=3x+6y,\qquad Y=x+3y,\qquad X^2-6Y^2=3w .
\]

## The slope \(-1/2\)

Write \(f=X+2Y\). The desired point is
\[
      A=f^2,\qquad B=-2Y^2,\qquad C=-4fY,\qquad D=2fY .
\]
As \(X^2-6Y^2\equiv12\bmod27\), at most two multiplications
of \(X+Y\sqrt6\) by \(5+2\sqrt6\) suffice to make all three
entries one modulo nine. This is a
[finite calculation](Dec30NXSixTable.lean).

The entries are [units modulo \(w\)](Dec30NXSixUnit.lean) by
primitivity and the oddness of \(w\). They are cubes there by Euler's
theorem since cubing acts bijectively on the unit group.
[Lifting](Dec30NXFCRT.lean) gives cubes at every power of \(3w\).
The point has \(D/C=-1/2\), and \(A\) is prime to the level.
The [two conics](Dec30NXToric.md) then give the grid.

For the explicit prime classes, [quadratic reciprocity](Dec30NXSixLeg.lean)
gives a square root of six at each prime, and an elementary correction
gives one at every prime power. Combine these by
[CRT](Dec30NXSixCRT.lean). Neither the primes nor their predecessors
are divisible by three, as required for the totient.

The norm representation and local cubes only give weighted points.
Recovering a global trivial cube class is still open in general.
