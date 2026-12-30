# Simultaneous lifts of all local pairs above one cube residue

Write \(E=\mathbf Z[\omega]\), \(\omega^2+\omega+1=0\),
\(Q(a+b\omega)=a^2-ab+b^2\) and \(F(a+b\omega)=a+b\).
The exact three-cube condition is
\[
 z^3+hQ(A)=n,\qquad h=F(A).
\]
The following result forces many exact norm equations at one integer
\(z\), with prescribed congruences on every pair and its sum.
The equality \(h=F(A)\) remains open.

## The theorem

For \(n\ne0\), admissibility \(n\bmod9\notin\{4,5\}\) is equivalent to
the following property in [Sync.criterion](Dec30NXSyncIff.lean).

There is a sign \(\sigma\in\{1,-1\}\) working for every nonzero
\(B,m,D\in\mathbf Z\) and every \(H,s\in\mathbf Z\) with
\[
 3n\mid B,\quad (B,m)=1,\quad (n-s^3,m)=1.
\]
In particular \(s=0\) is always allowed. For each pair
\[
 x^3+y^3+s^3\equiv n\pmod m
\]
one can choose an integer \(h=h(x,y)\) with
\[
 \begin{gathered}
  h\equiv x+y\pmod m,\qquad h\equiv\sigma\pmod{B^{25}},\qquad
  (h,BmD)=1,\\
  \sigma h>|H|,\qquad \sigma h=Q(R)\quad(R\in E).
 \end{gathered}
\]
At every prime dividing \(h\), \(n\) is a cube modulo that prime.
Two different residue pairs have coprime coefficients.

**After all these choices**, there are integers \(z\equiv s\bmod m\)
with arbitrarily large \(|z|\) such that every pair simultaneously has
a lift \(a\equiv x,\ b\equiv y\bmod m\) satisfying
\[
 z^3+h(a^2-ab+b^2)=n,\qquad a+b\equiv h\pmod{Bm}.
\]
There is also \(Y\in E\) with \(z^3+\sigma Q(Y)=n\) and
\(F(Y)\equiv\sigma\bmod B\) at that same \(z\).

The proof gives the additional relation \(R(a+b\omega)=Y\) for every
row. In [Sync.signed](Dec30NXSyncSigned.lean), one can choose any
finite list of local pairs, with repeats allowed and pairwise
coprimality even for different indices having the same residue pair.
One may prescribe \(Y\bmod m\) arbitrarily subject to
\(s^3+\sigma Q(Y)\equiv n\bmod m\) and \((Q(Y),m)=1\).

Lean 4.33.1 checked the stated criterion with
propext, Classical.choice and Quot.sound as its only axioms.

## Integral construction

Negate the level and all pair and cube coordinates as needed to work
with \(n\equiv0,1,2,6\bmod9\), \(\sigma=1\). The reverse implication
uses \(B=9n,\ m=1\) and just the row \(Y\).
We use the two cubic norms of [Solid](Dec30NXSolid.md).
Write
\[
 C_n(A,L,U)=A^3+nL^3+n^2U^3-3nALU .
\]

* [Unit images](Dec30NXSyncCRT.lean) give \(T\in E\) with
  \(Q(T)\equiv n-s^3\bmod m\). Away from 3 every unit is a
  norm modulo every prime power. Modulo an odd prime solve
  \(a^2+3b^2=n-s^3\) by the finite quadratic image bound, and take
  \((a+b)+2b\omega\). Modulo 2 a unit is 1. The two partial
  derivatives of \(Q\) cannot both vanish on a unit, so lifting
  works. Also for every unit \(V\in E\bmod m\), \(27V\) lies in the
  image of \(C_n\) there, by the split and cube sections from Solid.
* [Prescribed factors](Dec30NXSyncAvoid.lean) lift any such \(V\) to
  \(R\in E\) with \(R\equiv1\bmod B^{25}\). One can require
  \(Q(R)>|H|\), \((Q(R),mD)=1\) and that \(n\) be a cube at every
  prime of \(Q(R)\). First add to \(B\) the part of \(D\) away from
  \(m\). For size take \(a=1+|H|\) and an auxiliary modulus
  \(q>a^2,\ q\equiv1\bmod Bma\). Impose \(R\equiv a\bmod q\) so
  \(Q(R)\ge a^2\). At the combined modulus to the 30th power, choose
  the input of \(C_n\) by CRT, with target \(27\) on the base and
  27 times the required unit on the other part. The first norm
  argument of Solid gives a global lift with the required support
  outside the modulus. At primes of the modulus the norm is a unit.
* For the local pairs \(X_i=x_i+y_i\omega\), use the factors above
  in the classes \(V_i=T/X_i\bmod m\). Indeed
  \(F(X_i)Q(X_i)\equiv Q(T)\) is a unit. Inductively include
  previous norms in the avoidance integer to obtain
  [pairwise coprime factors](Dec30NXSyncFamily.lean) \(R_i\).
  Then \(Q(R_i)\equiv F(X_i)\bmod m\).
* Write \(P=\prod_iR_i\). [The prescribed divisor argument](Dec30NXSyncFiber.lean)
  produces \(Y=PZ\) with \(Y\equiv T\bmod m\), \(F(Y)\equiv1\bmod B\)
  and \(z^3+Q(Y)=n\), with \(z\equiv s\bmod m\) and \(|z|\)
  arbitrarily large. Thus \(A_i=Y/R_i\) is integral, and reducing
  \(R_i A_i=Y\) modulo \(m\) gives \(A_i\equiv X_i\). Modulo \(B\)
  we get \(A_i\equiv Y\). This proves all the required relations.
  See [Sync.bundle](Dec30NXSyncBundle.lean).

## The prescribed divisor step

There is no unit hypothesis on \(s\). Choose
\(s'=du\equiv s\bmod m\) with \(d\mid m,\ (u,m)=1\), by dividing
out the gcd and choosing the unit part by CRT. Keep \(T\bmod m\)
while arranging \(Q(T')\equiv n-(s')^3\bmod m^{25}\).
Multiplying \(T\) by \(1+mt\omega\) changes its norm by a factor
\(1-mt+m^2t^2\). After subtracting the target and dividing by \(m\),
one solves a quadratic with linear coefficient \(-Q(T)\), a unit
modulo \(m\). See [Sync.norm_refine](Dec30NXSyncRefine.lean).

At \(B^{30}\) use the norm seed \(X_0,S\) from Solid.
At \(m^{30}\) use a unit lifting \(T'/P\bmod m^{25}\).
The first cubic norm and CRT give \(V\in E\) satisfying
\[
 V\equiv X_0\bmod B^{25},\qquad PV\equiv T'\bmod m^{25},
\]
with the desired prime support away from \(Bm\).
Hence \(K=Q(PV)\) also has that support, and the unit condition at
\(m\) together with the base bounds ensures
\(K=kv\) with \(k\mid Bm,\ (v,Bm)=1\).
The cube root \(S\) at \(B^{25}\) and \(s'\) at \(m^{25}\)
[combine](Dec30NXSyncPart.lean) to a root of \(n-K\)
modulo \((Bm)^{25}\) whose part at \(Bm\) divides \((Bm)^2\).

In the second norm of Solid the denominator
[retains the chosen root](Dec30NXSyncDatum.lean) modulo \((Bm)^{10}\).
The [final formula](Dec30NXSyncCover.lean) takes the multiplier
\(E'\equiv1\bmod Bm\) and \(z\) in that root class modulo \(Bm\).
It yields \(z^3+KQ(E')=n\) for arbitrarily large \(|z|\).
Set \(Z=VE'\). This proves the claim used above.
