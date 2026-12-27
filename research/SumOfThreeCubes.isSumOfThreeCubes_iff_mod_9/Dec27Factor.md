# How short can a vector in the row lattice be?

Use the integers \(s,z,n\) from the [two-divisor test](Dec27IDDivisor.md). In this note assume
\[
 s\ge8,\quad -s<z<0,\quad |n|\le s^2,\quad (s,3z)=1,\quad
 n\text{ is not an integer cube}.
\]
Suppose \(Q=s^2-2sz+3z^2\) and \(d,l\) are positive integers with
\[
 3dl=Q^3-ns^3,\quad \tfrac12 l\le d\le 2l,\quad
 d\equiv 3z^2(s-z)\pmod{s^2}.
\]
Then **every** nonzero integral pair \((a,b)\) with \(d\mid sa-Qb\) satisfies
\[
             s^4\le244 |n| (|a|+|b|)^3 .
\]
This is [pair_bound](Dec27FactorPair.lean). In particular at fixed \(n\), a construction relying on such a vector with \(|a|+|b|\le C s\) can only work up to \(s\le 244|n|C^3\).

## The transfer

The divisor theorem gives \(x,y\in\mathbb Z\) with \(x+y=s,\ x^3+y^3+z^3=n\) and
\(d=3z^2(s-z)+s^2(x-2z)\). Define
\[
 A=s(x-z)+z^2,\qquad B=y^2+z^2-x^2.
\]
The vectors \((A,z),(B,s-2z)\) have determinant \(d\) and give an integral basis of the lattice. More precisely for \(a=pA+qB,\ b=pz+q(s-2z)\),
\[
 sa-Qb=(p-2q)d .
\]
The converse uses \((s,d)=1\). Put \(U=x+z,\ k=x^2-xz+z^2\) and
\[
 \begin{aligned}
 T &= k p^3+3y^2 p^2 q-3Uy p q^2+U^2 q^3,\\
 E &= 3q(p^2-pq+q^2).
 \end{aligned}
\]
The [basis and transfer identities](Dec27FactorLattice.lean) give
\[
 a^3-nb^3=d(sT-nE),\qquad U T=(qU-py)^3+np^3.
\]
If \(T=0\), noncubeness first gives \(p=0\), then \(q=0\) since \(U\ne0\). Thus \(|T|\ge1\) on all the nonzero vectors.

## Size estimates

In this range the [sign inequalities](Dec27FactorPair.lean) give \(0\le x,y\le s\) and \(2z\le-s\). The determinant is at least \(s^3\), and all four basis entries have absolute value at most \(3s^2\). Hence with \(V=|a|+|b|\) we have \(|sp|,|sq|\le3V\) by inversion, so \(|s^3 E|\le243 V^3\). Using \(|a^3-nb^3|\le |n|V^3\) now gives
\[
 s^4\le |s^4 T|\le s^3|a^3-nb^3|/d+|n|\,|s^3 E|\le244|n|V^3.
\]
See the [entry estimates](Dec27FactorBounds.lean) and [lower bound](Dec27FactorLower.lean). This argument gives a necessary restriction on a representation. It leaves open the existence of the required divisors at any given admissible level.

The cubic \(sT-nE\) also leads to a [quartic test valid at every signed level](Dec27Pencil.md). The signs there are chosen independently of the sign range in this note.
