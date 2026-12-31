# A short vector recovering all small residues

The Lean theorem [LG.transport](Dec30LGMain.lean) covers all
nonzero signed levels. It treats both the isolated direction in
[Read](Dec30LGRead.md) and the two-direction case of
[Cross](Dec30SCritCross.md). Here we keep the content of the
gradient and use the maximum norm throughout.

## Precisely what is verified

Let \(n\in\mathbb Z\setminus\{0\}\).
A [row](Dec29DyadicCountRow.lean) \(T\) assigns an integer triple
to each positive integer and satisfies
\[
 q\mid r\ \Longrightarrow\ T(r)\equiv T(q)\pmod q,\qquad
 q^2\mid\sum_i T_i(q)^3-n.
\]
For \(J(X)=(X_i^2)_i\) use the [lattice](Dec30LGLeast.lean)
and lengths
\[
 L(q)=\mathbb Z J(T(q))+q\mathbb Z^3,\qquad
 H(q)=\min_{0\ne v\in L(q)}\|v\|_\infty,\qquad M(q)=\|T(q)\|_\infty .
\]
Fix positive integers \(b,Y\) with \(Y\ge601\). Assume
\[
 \begin{aligned}
 Y^{64} H(b)^3 &\le b^2,\\
 10^6 |n|\,H(q) M(q)&<q^2
      &&(q=bm,\quad 1\le m\le |n|Y^{58}).
 \end{aligned}
\]
Then for some \(1\le m\le |n|Y^{55}\) and a shortest nonzero
vector \(v\in L(bm)\),
\[
                 v\cdot T(bm)\equiv v\cdot T(h)\pmod h
                       \qquad(1\le h\le Y).                  \tag{1}
\]
The same \(m,v\) work for all \(h\). The theorem
[transport_power](Dec30LGMain.lean) permits replacing the factor
\(|n|\) in the saving by \(2^j\), and in the two multiplier bounds
by \(4^j\), whenever \(8^{j+1}\nmid n\). If even one coordinate
of \(T(2)\) is odd, [Stage.output](Dec30LGTransport.lean)
takes all three factors equal to one.

The input concerns the actual representatives. No minimization
over triples in the same residue class is required. The production
of suitable rows and the deduction of a global representation
still need separate arguments.

## Proof guide for the odd case

Assume the conclusion fails. For every \(q=bm,\ m\le Y^{55}\),
[the isolated case](Dec30LGRead.lean) forces the existence of two
independent vectors in \(L(q)\) of length at most \(Y^3 H(q)\).
All such short vectors, over all these moduli, lie in
[one plane](Dec30LGPlane.lean) \(N^\perp\) with \(N\) integral
and having an odd coordinate. Indeed, the determinant of any
three vectors in \(L(b)\) is divisible by \(b^2\). Take a shortest
vector at \(b\) and an independent one of length at most \(Y^3H(b)\).
Every vector under consideration has length at most \(Y^{58}H(b)\),
so its determinant with the chosen two is less than \(b^2\)
in absolute value.

### What happens when doubling preserves the shape

Call a modulus \(q\) [live](Dec30LGDepth.lean) if
\(q\mid c N\cdot J(T(q))\) for some odd \(c\). If this fails,
the planar lattice can only double at each further doubling.
The [shortest vectors scale](Dec30LGScale.lean) and their
dot products, with the original vector held fixed, stay constant
under the fixed saving.

For \(q=bm,\ m\le Y^{34}\), failure would thus give a shortest
vector \(v_t\) at each \(qt,\ t\le Y^5\), whose dot product
persists to \(qtD\) for one power of two \(Y^{15}\le D\le Y^{16}\).
The [comparison at \(qD\)](Dec30LGPersist.lean) makes sufficiently
short relations among these vectors exact relations among their
dot products. A [weighted pigeonhole argument](Dec30LGRelation.lean)
supplies the relations in the plane. In particular, for \(t\le Y^4\),
if \(v_t\) fails (1) at \(qt\), [Flat.split](Dec30LGFlat.lean) gives
\[
 t\mid 3r\,v_1\cdot(T(q)-T(qt)),\qquad 0<|r|\le200Y .
\]
For each prime power \(p^i\le Y\), take \(t=p^{i+k}\) where \(p^k\)
is the first power exceeding \(600Y\). This keeps \(t\le Y^4\)
and [leaves the factor](Dec30LGPrime.lean) \(p^i\) in the dot
product difference. Hence \(v_1\) satisfies (1), a contradiction.
This proves [liveness](Dec30LGLive.lean) at the stated moduli
and at their multiples by any power of three.

### The rectangle

Take \(Y^4\le2^k\le Y^5\) and \(Y^{40}\le3^j\le Y^{41}\).
For each \(1\le h\le Y\), use the [array](Dec30LGNet.lean)
\[
                 q_{i,t}=bh\,2^i3^t,\qquad
                 0\le i\le 2k,\quad 0\le t\le j .
\]
Call a site balanced when some shortest vector has an independent
partner of length at most \(100H(q_{i,t})\).
At neighboring unbalanced sites the shortest directions are
parallel, since multiplying a vector by six puts it in the other
lattice and \(6^2<100\).

[Opposite sides](Dec30LGApart.lean) cannot have parallel
unbalanced directions. Work throughout with the gradient at the
upper right corner. The [endpoint calculation](Dec30LGEnds.lean)
uses an odd coordinate of this gradient and liveness on the right
edge. If the directions were parallel, on one of their horizontal
lines at \(i=k\) the ratio of the two planar minima would be at
least \(99\cdot2^k\). This [contradicts](Dec30LGNoGap.lean)
the existence of the two short independent vectors there.
The [finite crossing theorem](Dec30LGCrossing.lean) now gives
a [balanced path](Dec30LGPath.lean) from the bottom to the top.

For consecutive moduli \(q,q'\) on this path write \(d=\gcd(q,q')\).
Both moduli divide \(6d\). For each of the two test vectors
\(v\) at \(q\), Taylor expansion gives
\(d^2\mid3v\cdot(T(q)-T(q'))\). Since \(H(q)\le6H(q')\),
the saving bounds the absolute value by
\(9\cdot100\cdot(36+216)d^2/10^6<d^2\).
[Two tests](Dec30LGJoin.lean) give equality in every direction
in the plane. Thus a bottom modulus \(P_h=bm_h\), with
\(h\mid m_h,\ m_h\le Y^{11}\), has the [same projections](Dec30LGRoutes.lean)
as a top modulus \(Q_h\) divisible by \(b3^j\).

Take \(v\) shortest at \(P_1\). Since \(3^jv\in L(b3^j)\),
[comparison at the top](Dec30LGCommon.lean) gives
\[
 b^2 3^j\mid 3v\cdot(T(Q_1)-T(Q_h))
           =3v\cdot(T(P_1)-T(P_h)).
\]
The latter expression has absolute value below \(b^2 3^j\)
by \(H(P_1)\le Y^{11}H(P_h)\), the saving at the bottom,
and \(3^j\ge Y^{40}\). Hence it is zero. Compatibility and
\(h\mid P_h\) give (1).

## Even rows

If all coordinates at 2 are even, \(8\mid n\) and
\(U(q)=T(4q)/2\) is [a row of level \(n/8\)](Dec30LGEven.lean).
There is an [exact lattice equality](Dec30LGFour.lean)
\(L_T(4q)=4L_U(q)\).
An initial vector at \(b\) therefore belongs to \(L_U(b)\).
The saving coefficient can be halved and the multiplier range
divided by four. A recovered vector for \(U\) [lifts back](Dec30LGDescent.lean)
by multiplication by four. Induction gives the stated power bounds.
