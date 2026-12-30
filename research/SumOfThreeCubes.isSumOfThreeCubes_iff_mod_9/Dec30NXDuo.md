# A dense integral family with simultaneous local cube conditions

For each odd integer \(n\equiv\pm2\bmod9\), there is a Zariski dense
family of primitive integral points
\[
 a+b+c=n,\qquad abc=d^3,\qquad d\ne0
\]
whose three entries satisfy the following conditions **for every**
\(k\ge1\), all at the same point.

* The integers \(a,b,c\) are cubes modulo \(3^k\).
* The integers \(4a,4b,4c\) are cubes modulo \(n^k\).

Density here uses the coordinates \(s=d/c,\ r=d/a\) of
[the two conics](Dec30NXToric.md). In fact there are infinitely many
negative \(s\) each admitting infinitely many negative \(r\).
The theorem is [checked in Lean](Dec30NXDuoGrid.lean), under
`ThreeCubesResearch.NX.Toric.checked_grid` and `checked_dense`
with only `propext`, `Classical.choice`, and `Quot.sound`.

For each pair, \(s/r=a/c\) is a cube over every \(\mathbb Q_p\) for
\(p\mid 3n\). Indeed a nonzero integer that is a cube modulo every
power of \(p\) is a cube in \(\mathbb Z_p\) by compactness.
The factors of four cancel in ratios. This interpretation is on paper.
If just one such ratio is a rational cube, the level \(n\) would be a
sum of three integer cubes. This remaining condition is open here.

## The polynomial point

Choose the sign so \(n\equiv7\bmod9\). Define
\[
 \begin{aligned}
 T&=1+6n,& V&=1+4n,&
 R&=1-30n+216n^2+2016n^3+3456n^4,\\
 u&=(1+3n)/2,&
 v&=(-1+15n+96n^2+144n^3)/2,&
 W&=-4uV^2v.
 \end{aligned}
\]
For odd \(n\), both \(u\) and \(v\) are integral. Then take
\[
 a=Tu^2 V R^2,\quad b=-T^2v^2 R,\quad
 c=432 n^3W,\quad d=12nTuVRv.
\]
[The identities](Dec30NXDuodecic.lean) give the required level and
product, with
\[
    4a\equiv1,\quad 4b\equiv-1,\quad W\equiv1\pmod n .
\]
In particular \(\gcd(a,n)=1\) proves primitivity.
Every factor is nonzero. The inequalities \(R>0,\ TV>0\) give
\(cd<0\). These facts are [checked here](Dec30NXDuoMixed.lean).

Since \(3\nmid n\), every integer congruent to one modulo \(n\)
is a cube modulo all powers of \(n\). Apply this to \(4a,-4b,W\),
noting that \(4c=(12n)^3W\). At three we have
\[
       a\equiv b\equiv-1,\qquad c/27=16n^3 W\equiv1\pmod9.
\]
Every integer congruent to one modulo nine is a cube modulo all
powers of three. [Elementary lifting](Dec30NXDuoLift.lean) and
[residues](Dec30NXDuoLocal.lean) prove both statements.
To pass to \(n\equiv2\bmod9\) negate all four entries.

All these conditions persist in a single integral congruence class.
For instance replacing \(a\) by \(a+9nabc t\) multiplies it by
\(1+9nbct\), simultaneously a cube at all the indicated moduli.
Thus after fixing \(9nabc\) one applies the two conics successively,
choosing the modulus afresh after each step.
See [openness](Dec30NXDuoStable.lean) and [the conclusion](Dec30NXDuoGrid.lean).

## Discovery and two related identities

The following search details and smaller identities are on paper.
For \(A,B,C\) monic of degrees \(m,m,m-3\), require \(ABC\) to be
a cube and \(A-B-C\) to be linear. Assign a monic factor to each of
the nine patterns \((i,j,k)\) of nonnegative exponents summing to
three, excluding \((1,1,1)\). Multiply these factors raised to the
corresponding powers to obtain the three polynomials.
The degrees of the factors add to \(m-1\).
After translating the variable to kill the second coefficient of
\(C\), vanishing of the coefficients of degrees \(m-1\) through two
of \(A-B-C\) gives a square system. Search modulo a small prime,
lift nonsingular solutions, reconstruct rationals and test the
identities directly. This is a way to find examples. It gives no
exhaustiveness assertion.

At degree five a second point at level \(3t\), with \(v=t^2-t+1\),
is
\[
   (a,b,c,d)=(-v^2(t+1),vt^3,(t+1)^2,-vt(t+1)).
\]
Here \(a/b=-(t^3+1)/t^3\), which excludes a rational cube by
Fermat's theorem in exponent three when \(t(t+1)\ne0\).

At degree eight another rational point, at level \(3t\), has
\[
 \begin{aligned}
  4a &= (t+1)^2(2t-1)^5(2t+1),\\
  4b &= -(t-1)^2(2t-1)(2t+1)^5,\\
  c &= -16t^3(t^2-1),\\
  d &= t(t^2-1)(4t^2-1)^2 .
 \end{aligned}
\]
It is integral if \(t\) is odd.

The degree twelve point above came from the monic factors of degrees
\((0,0,1,4,1,3,0,1,1)\) in the order
\(300,030,003,210,120,021,012,102,201\).
After reconstruction, the independent variable was replaced by
\(1+6n\), and the output was rescaled to level \(n\).
Only the resulting identity and the stated density theorem are needed
for the Lean proofs.
