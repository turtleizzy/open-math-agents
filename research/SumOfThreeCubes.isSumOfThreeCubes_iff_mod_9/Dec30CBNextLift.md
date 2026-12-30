# Removing a cubed denominator on the slope −1/2

Consider the rational slice
\[
           x^3+y^3+z^3=n,\qquad z^2+2xy=0.                       \tag{1}
\]
The second equation is the [toric slope](Dec30NXToric.md)
\(D/C=-1/2\) on the nonzero part of the cubic lift
\((A,B,C,D)=(x^3,y^3,z^3,xyz)\).

**Theorem.** If \(n\) is a cube-free integer divisible by three and
(1) has a rational solution, the toric surface
\[
   A+B+C=n,\qquad ABC=D^3,\qquad D\ne0
\]
has a Zariski dense grid of primitive integer rows whose first three
entries are each cubes modulo \((3n)^j\) for every positive \(j\).
The grid persists after excluding any finite list of global rational
cube classes of \(A/C\). Existence on (1) forces
\(n\equiv\pm12\bmod27\) whenever \(3\mid n,\ 27\nmid n\).

An integral cube lift of the original row is a stronger condition. In
fact there are infinitely many cube classes of levels
\(n\equiv12\bmod27\) satisfying the full local grid conclusion,
with rational points on (1) but **no primitive exact lift anywhere on
the starting conic**. These examples allow an arbitrary odd power of
five as the exact common denominator of the rational triple. Each
level has a prime factor \(163\equiv1\bmod3\), outside both earlier
totient tests at [six](Dec30NXSix.md) and
[465](Dec30NXBinary.md). The examples do not assert cube-freeness
of the levels.

The Lean 4.33.1 theorems in namespace
`ThreeCubesResearch.Bridge.Extract` are
[Slice.grid, slice_iff, Slice.allowed](Dec30CBNextLift.lean),
[Source.seed and Source.grid](Dec30CBNextGrid.lean),
[no_conic](Dec30CBNextConic.lean) and
[Levels.family](Dec30CBNextFamily.lean).
The printed dependencies use only propext, Classical.choice and
Quot.sound or subsets of them.

## A sextic source

Write
\[
 F(s,t)=s^6-8s^3t^3-8t^6.
\]
The constructive hypothesis is
\[
 F(s,t)=m^3 n,\quad (s,t)=1,\quad s\ \text{odd},\quad
 s\equiv t\equiv1\bmod3 .                                      \tag{2}
\]
No coprimality between \(m\) and \(n\) is needed. These conditions give
a rational point \((s^2,-2t^2,-2st)/m\) on (1).

Conversely, for nonzero \(n\) use a [rational point](Dec30CBNextSlice.lean)
to write \(n=q^3 F(s,t)\) with \(s,t\) coprime, by taking
\(t/s=-z/(2x)\) and \(q=x/s^2\). Interchange the first two
coordinates if \(x=0\). If \(s\) is even replace \((s,t,q)\) by
\((t,-s/2,-2q)\) to make the first parameter odd.
Write \(q=g/m\) in lowest terms. Then \(g^3\mid n\), and
\(F(s,t)=m^3(n/g^3)\). When \(3\mid n,\ 27\nmid n\), the factor
\(n/g^3\) is still divisible by three. Modulo three
\(F(s,t)=(s-t)^2\), so a simultaneous sign change achieves the
residues in (2). This gives (2) at the reduced level. If \(n\) is
cube-free, absorb the unit \(g\) into \(m\).

## The quadratic division

Use \(r=\sqrt6\) and \(N(X,Y)=X^2-6Y^2\). The element
\[
 \beta=a+br=s^3-4t^3+2t^3r,\qquad N(a,b)=F(s,t)
\]
has \((b,F)=1\) by (2). There are integers \(u,v,X,Y\) such that
\[
 \beta=(u+vr)^3(X+Yr),\quad N(u,v)=\epsilon m,\quad
 N(X,Y)=\epsilon n,\quad \epsilon=\pm1.                           \tag{3}
\]
Here is a [direct proof](Dec30CBNextStrip.lean). More generally
assume \((b,m)=1,\ m\ne0,\ N(a,b)=m^3 n\). Take
\(R\equiv a/b\bmod m\). Then \(R^2\equiv6\bmod m\).
In the lattice \(x\equiv R y\bmod m\) choose a nonzero element
\(\delta=u+vr\) of least absolute norm.
By the [norm division lemma](Dec30NXSixLattice.lean), its norm is
\(\pm m\) and it divides every element of this lattice.

Divide \(\beta\) by \(\delta\), writing the quotient \(x+yr\).
Then \(b=xv+yu\equiv v(x+Ry)\bmod m\), hence \(x+Ry\)
is a unit modulo \(m\). Since \(m\) divides \(N(x,y)\), we must
have \(x-Ry\equiv0\bmod m\). This also makes \(y\) a unit
modulo \(m\). Repeat once more and divide a third time, obtaining
(3).

## Why the individual cube congruences survive

Put \(f=X+2Y\) and \(3w=N(X,Y)\). Use the toric row
\[
     (A,B,C,D)=(f^2,-2Y^2,-4fY,2fY).
\]
At the prime three the [residue calculation](Dec30CBNextThree.lean)
gives \(F(s,t)\equiv12\bmod27\). The norm \(N(u,v)\) is a unit
modulo three, hence is one there. Thus \(N(u,v)^3\equiv1\bmod9\)
and \(w\equiv4\bmod9\). Also
\((u+vr)^3\equiv\pm1\bmod9\) in the quadratic ring.
It follows from (3) that \(f,Y\equiv\pm(1,2)\bmod9\), with
the same sign. All three entries are one modulo nine.

Set \(L=uY+vX\). With \(X^2\equiv6Y^2\bmod w\), the
[scalar identities](Dec30CBNextScalar.lean) give
\[
  L^3 X\equiv Y^3 a,\qquad L^3 Y\equiv Y^3 b\pmod w.
\]
Indeed multiplication by \(Y r\) on \(X+Yr\) agrees with
multiplication by \(X\) modulo \(w\). Now \(Y\) is a unit modulo
\(w\), since a common prime would divide \(X\) and then \(b\).
The second identity makes \(L\) a unit too. Hence
\[
        L^3f\equiv(Ys)^3,\qquad L^3(4Y)\equiv(2Yt)^3\pmod w.
\]
These are cubed units since \((2st,w)=1\).
Lift at every power of \(w\) and combine with the congruences at
three, using \(8B=-(4Y)^2\) and \(C=-f(4Y)\).
The first entry is coprime to \(3w\), giving primitivity.
The sign condition \(CD<0\) holds because \(C=-2D\ne0\).
Restore the sign of the level and use the two successive conics
with [local conditions and exclusions](Dec30NXHGrid.lean).

## A family that must leave the initial conic

Fix \(d=5^{2k+1}\), \(k\ge0\), and take
\[
            P(t)=8t^6+8t^3-1,\qquad n=P(t)/d^3.
\]
Use \(s=1,\ m=-d\) in (2). Choose \(t\equiv31\bmod489\)
and \(P(t)\equiv0\bmod d^3\). This is possible by CRT since
\(2\) is a [simple root modulo five](Dec30CBNextRoot.lean).
Then \(t\equiv1\bmod3\) and \(163\mid n\). For large positive \(t\)
the level is positive with \(n\equiv12\bmod27\) and
\(n\equiv3\bmod8\). The rational point
\((-1,2t^2,2t)/d\) has exact denominator \(d\).

To avoid any finite set of classes of the level \(n\), choose \(H\)
larger than the modulus and all numerators and denominators of the
nonzero representatives in absolute value. Take a prime \(p\)
dividing \(P((H+10)!)\). It exceeds \(H+10\) since \(P(0)=-1\).
It is a simple root condition by
\[
   2t(2t^3+1)(t^3+1)P'(t)-3P(t)(P(t)+4)=9.
\]
At one of \((H+10)!\) and \((H+10)!+p\), the value of \(P\)
has valuation one. Add this congruence modulo \(p^2\) to the
[CRT choices](Dec30CBNextAvoid.lean) and take \(t\) arbitrarily large.

Finally suppose a primitive row at any level \(n\equiv\pm3\bmod8\)
has \(2D+C=0,\ D\ne0\). Then \(C^2=-8AB\) and
\((A,B)=1\) by primitivity. One of \(A,B\) is odd, say \(A\).
Thus \(A\) is a signed square and \(A\equiv\pm1\bmod8\).
If \(A/C\) were a rational cube, all three entries would be integer
cubes by [primitive recovery](Dec30NXKappa.lean). Both even entries
would be multiples of eight, contradicting the residue of \(n\).
This rules out a global lift confined to that conic.
It leaves the unrestricted three-cubes question open.
