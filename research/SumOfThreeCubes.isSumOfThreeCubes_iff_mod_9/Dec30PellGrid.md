# Simultaneous cubic residues on a Pell orbit

The theorem [PellGrid.simultaneous](Dec30PellGridColors.lean) concerns a
nonzero signed integer \(n\) outside the two forbidden residues modulo \(9\).
It starts with a primitive integer row
\[
 A+B+C=n,\qquad ABC=D^3,\qquad CD<0.
\]
Primitive means that an integer linear combination of \(A,B,C\) equals
one. There is a multiplier \(s\), prime to \(3n\), with \(n\mid s-1\).
We can take \(s=1\) except possibly when \(n\equiv\pm12\bmod27\).
The integers \(sA,sB,sC\) are cubes modulo every power of \(3n\).
The [initial seed](Dec30PellGridLevel.lean), including its multiplier,
is chosen before any additional primes.

For every finite set satisfying the conditions below we may require
\(t_p A,t_p B,t_p C\) to be nonzero cubic residues at each additional
prime \(p\), for any prescribed multiplier \(t_p\) prime to \(p\).
They are also cubes modulo all powers of that prime. At the same time,
the class of \(A/C\) in \(\mathbb Q^\times/\mathbb Q^{\times3}\)
may avoid any finite list. The result gives a [grid](Dec30NXTorGrid.lean)
of such rows. Infinitely many negative values of \(D/C\) each admit
infinitely many negative values of \(D/A\).

## The finite set

Write \(u/v=D/C\) at the initial seed, \(u<0<v\). Put
\(\Delta=v(v^3-4u^3)\). The seed specifies a [Pell unit](Dec30PellGridSeed.lean)
\(U+V\sqrt\Delta\) of norm one with \(V\ne0\).
Each prime \(p\) in the set must avoid \(6nuv\Delta\). We require
a square root \(r\) of \(\Delta\) modulo \(p\), a prime \(\ell\)
and a positive integer \(e\) with
\[
 p-1=e\ell,\qquad 3\mid e,\qquad 10^{12}e^2<p,\qquad
 (U+rV)^e\ne1\bmod p.
\]
Also \(\ell\) must divide none of the other \(q-1\).
These are the [selection conditions](Dec30PellGridBlock.lean) on
the finite set. They can be checked separately from the cube tests.

In the [split coordinates](Dec30PellGridCoordinates.lean) the exponent
\(j\) of the unit determines \(z=z_0(U+rV)^j\) in the prime field.
There are distinct nonzero \(x,y\) with \(x+y=-1\),
\(xy=(u/v)^3\), and the reduced coordinates are
\[
 A=f(xz-y)^2,\quad B=fxy(z-1)^2,\quad C=f(xz-y)(z-1),\qquad
 f=\frac{n}{(x-y)^2 z}.
\]
If \(M\) is the product of the other \(q-1\), then the powers of
\((U+rV)^M\) [include all \(e\)-th powers](Dec30PellGridOrbit.lean).
For \(z=z_0 w^e\) put \(d=t_p n/((x-y)^2 z_0)\). It suffices that
\(xz-y\) and \(z-1\) are both \(d\) times nonzero cubes.
Indeed \(t_pf=d/w^e\), and \(3\mid e\).
The local exponents we obtain are multiples of \(M\).
[Adding the exponents](Dec30PellGridExponent.lean) therefore preserves
every test. [Lifting and varying the row](Dec30PellGridGrid.lean)
gives the grid and the exclusions.

## An elementary two-binomial estimate

The [finite-field input](Dec30STMany.lean) has a smaller cutoff.
Let \(p=3k+1\) be prime and \(e>0\) with \(10^6 e^2<p\).
For \(F=a(X^e-r), G=b(X^e-s')\) with \(a,b,r,s'\)
nonzero in the prime field and \(r\ne s'\), at least \(p/26\)
nonzero arguments make both values nonzero cubes. In the preceding
application take
\[
  a=xz_0/d,\qquad b=z_0/d,\qquad r=y/(xz_0),\qquad s'=1/z_0 .
\]

Here is the count. For a polynomial \(f\) of degree at most \(3e\)
with a simple root over the algebraic closure, and any label \(\epsilon\),
the number of prime-field arguments with
\(f(w)\ne0,\ f(w)^k=\epsilon\) is [at most \(9p/25\)](Dec30STSize.lean).
Work over the algebraic closure and put
\[
 I=20000e^2,\quad J=50e,\quad T=145e.
\]
Use three blocks \(g_h=\sum_{i<I,\,j<J}c_{hij}X^{i+pj}\)
and \(\Psi=g_0+g_1 f^k+g_2 f^{2k}\).
For each \(l<T\), multiply the \(l\)-th derivative by \(f^l\).
The [derivative recurrence](Dec30NXStepJet.lean) for each term leaves
a factor \(X^{pj} f^{hk}\) times a polynomial of degree at most
\(i+l\deg f\). Replace the factor by \(X^j\epsilon^h\) and
require the resulting polynomial to vanish identically.
There are [fewer equations than unknowns](Dec30STLinear.lean), since
\[
 T(I+J+3eT+1)<3IJ .
\]

A nonzero coefficient vector gives [a nonzero polynomial](Dec30STSeparate.lean).
Indeed \(I\le k<p\) makes all powers within each block distinct.
The \(I\)-th derivative of each block vanishes. At the simple root
of \(f\), the order of each nonzero block thus has the form
\(pm+v,\ 0\le v<I\), by the [multiplicity lemma](Dec30NXStepOrder.lean).
The orders of the nonzero summands of \(\Psi\) occupy disjoint
intervals modulo \(p\). The lowest one cannot cancel.
Every matching argument has multiplicity at least \(T\), as \(T\le p\).
Thus [degree counting](Dec30STCount.lean) gives at most
\((I+pJ+2k\cdot3e)/T\) matches, proving the bound.

All of \(F,G,FG,FG^2\) have a simple root, by
[disjointness of the translates](Dec30STTranslate.lean).
Away from zero and the roots, each one has [at most \(18p/25\)
failures](Dec30STBad.lean) of its cube test. A pair of labels different
from \((1,1)\) causes at least three failures across the
[four tests](Dec30STDirections.lean). Among the eligible arguments,
at most \(24p/25\) can fail the pair. There are at most \(2e+1\)
ineligible arguments, leaving at least \(p/26\) successes.
The conversion from the power test to a cube uses
[the cyclic group argument](Dec26MAHallField.lean).

## The gap

The point may depend on the finite set and on the multipliers. A row
with \(A/C\) a rational cube would give an integral representation by
[PellGrid.solves](Dec30PellGridLevel.lean).
The finite exclusions show that local tests as above can all succeed
while this rational class is nontrivial.
