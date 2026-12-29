# An exact recovery theorem with growing integer steps

Let \(F(x)=x_1^3+x_2^3+x_3^3\) and use the maximum norm.
For \(j\ge0\) define
\[
      Q_j=2^j\prod_{h=1}^j(1+v_2(h)).
\]
In particular \(Q_0=1\). For **every signed integer** \(n\), these two
conditions are equivalent.

1. Some \(x\in\mathbb Z^3\) satisfies \(F(x)=n\).
2. There exists one sequence \(T_j\in\mathbb Z^3\) satisfying
   \[
   \begin{aligned}
    T_{j+1}&\equiv T_j\pmod{Q_j}                 &&\text{for all } j,\\
    F(T_j)&\equiv n\pmod{Q_j^2}                 &&\text{eventually},\\
    \|T_j\|&\le Q_j 2^{\lfloor j/c\rfloor}
           &&\text{eventually for each integer }c>0 .
   \end{aligned}                                                     \tag{1}
   \]

The starting depth of the last condition can depend on \(c\).
There is no bound independent of \(j\) imposed on the steps
\(v_j=(T_{j+1}-T_j)/Q_j\). No additional congruences are imposed on
the squared coordinates. The theorem is [criterion](Dec29StrideCriterion.lean)
in the Lean namespace ThreeCubesResearch.Stride. Its converse direction
from a solution to a sequence uses a constant sequence.

## Precision and size

The following elementary estimates explain the choice of moduli.
\[
 2^j\mid Q_j,\qquad Q_j\le 2^{2j},\qquad
 \frac{Q_{j+1}}{Q_j}\le 2(j+1),\qquad
 p^{\lfloor j/2^p\rfloor}\mid Q_j\quad(p\ge2).
\]
Use \(1+r\le2^r\), \(v_2(j!)\le j\), and in each block of \(2^p\)
consecutive factors starting at \(h=1\bmod 2^p\) use the factor at
\(h=2^{p-1}\bmod 2^p\).
[Moduli](Dec29StrideModulus.lean)

Here is a more general sufficient condition proved in
[Precise.recover](Dec29StrideRecover.lean).
Take a sequence with \(T_{j+1}=T_j+q_jv_j\) for integers \(q_j\)
and integral triples \(T_j,v_j\). Write \(N=10^{12}\).
For each prime \(p\) require some integer \(e>0\) such that eventually,
with \(r_j=\lfloor j/e\rfloor\),
\[
 \begin{gathered}
 q_j\ne0,\qquad q_j\mid q_{j+1},\qquad
 p^{r_j}\mid q_j,\qquad q_jp^{r_j}\mid F(T_j)-n,\\
 \|v_j\|\le 2^{\lfloor r_j/N\rfloor}.
 \end{gathered}                                                       \tag{2}
\]
At two require (2) with \(e=1\), and also \(\|T_j\|\le2^{4j}\)
eventually. For (1) take \(q_j=Q_j\), \(e=1\) at two and \(e=2^p\)
otherwise. The estimate
\[
 \|v_j\|\le 2(j+1)2^{\lfloor (j+1)/c\rfloor}+2^{\lfloor j/c\rfloor}
\]
for \(c=10eN\) gives the required step bound at sufficiently large \(j\).
[Growth](Dec29StrideGrowth.lean) · [Rates](Dec29StrideFit.lean)

## The plane containing all late steps

Suppose there is no integer solution. Then \(n\ne0\) and \(F(T_j)-n\)
never vanishes. Write \([a,x]=\sum a_i x_i^2\).
By Taylor expansion at \(T_i\) and division by \(q_i\), (2) implies
\[
                 p^{r_i}\mid 3[v_i,T_k]\qquad(k\ge i)
                                                                    \tag{3}
\]
for late \(i\). Indeed all later points are congruent to \(T_i\)
modulo \(p^{r_i}\). At two cancel the factor three.
[Tangency](Dec29StrideRate.lean)

Choose \(J\ge N\) so the dyadic hypotheses hold and
\(|n|\le 2^{\lfloor j/N\rfloor}\) for \(j\ge J\). Call a step
active if it is nonzero. Two observations give control within a
bounded ratio of indices.

* If \(J\le i<k\) with no active steps strictly between, then \(k\le8i\).
  Indeed \(T_k=T_{i+1}\), so \(2^{2k}\) divides a nonzero number of
  absolute value at most \(3\cdot 2^{12(i+1)}+|n|\).
* Any three steps in \([L,10^8 L]\) with \(L\ge J\) have determinant
  zero. Pair all three with the squared coordinates at the last index
  \(k\). By (3) and the adjugate identity, \(2^L\) divides the determinant
  times each squared coordinate, hence also the determinant times
  \(F(T_k)\), and thus times \(n\). Its absolute value after multiplication
  by \(n\) is less than \(2^L\) by the step bounds.

[Determinants](Dec29StrideDet.lean) · [Local bounds](Dec29StridePath.lean) ·
[Setup](Dec29StrideReady.lean)

It remains to handle an arbitrarily long run in a single direction.
Suppose \(i\ge10^6J,\ i<j\le8i,\ j<k\), the steps \(a=v_i,b=v_j\)
are independent and all steps in \([j,k)\) are parallel to \(b\),
allowing zero. We prove \(\det(a,b,v_k)=0\). For \(k\le65536i\)
use the second observation above. Otherwise set
\(L=\lfloor i/10^6\rfloor,\ m=\lfloor k/16\rfloor\ge4096i\).
Every step in \([L,j]\) is in the plane of \(a,b\) by the second
observation. Choose a nonzero coordinate \(d=(a\times b)_s\).
Plane coordinates give
\[
 dT_k=dT_L+A a+t b,\qquad A=((T_j-T_L)\times b)_s,\quad
 t=(a\times(T_k-T_L))_s.
\]
In particular \(|A|\le 2^{64i}\), regardless of \(k\).
The last active step before \(k\) has index \(l\ge k/8\).
By (3) at \(l\), and cancellation of a nonzero component of \(v_l\)
of size at most \(2^{\lfloor l/N\rfloor}\), we have
\(2^m\mid[b,T_k]\). At first we have only \(2^i\mid[a,T_k]\).
[Plane coordinates](Dec29StrideClamp.lean)

Consider
\[
 P(S,x)=F(dT_L+Sa+xb)-d^3n=fx^3+3g(S)x^2+3h(S)x+c(S).
\]
At \((A,t)\), the value is nonzero and both \(P,P_x/3\) vanish
modulo \(2^m\), while \(P_S\) vanishes modulo \(2^i\).
The argument below upgrades this to \(2^{\lfloor m/5\rfloor}\mid P_S\).
Since \(P_S=3d^2[a,T_k]\) there and \(|d|\le2^{2L+1}\), this gives
\(2^{\lfloor m/6\rfloor}\mid[a,T_k]\). Apply the determinant argument
again with \(a,b,v_k\) at this precision. Their sizes and \(|n|\) are
at most \(2^{\lfloor k/10000\rfloor}\), giving determinant zero.
[Transfer](Dec29StrideTransport.lean) · [Clearing the minor](Dec29StrideScaled.lean) ·
[Long intervals](Dec29StrideBridge.lean)

Consequently **every triple of steps from \(10^6J\) on is dependent**.
In fact, until two independent steps occur this holds trivially.
Thereafter take the last two successive distinct active directions
before a new step. At their transition there are consecutive active
indices \(i,j\) as above. By induction their plane already contains
all preceding steps in the tail. The result just proved puts the new
step in it too.
[Direction changes](Dec29StrideTurns.lean) · [Tail](Dec29StrideTail.lean)

## Why a short transverse coordinate suffices

We record the estimates to explain the gap between the two precisions.
For a polynomial in \(S\), say the bounds are \((H,d_0)\) if its degree
is at most \(d_0\) and both it and its derivative have absolute value at
most \(2^{H+d_0 l}\) on integers of absolute value at most \(2^l\).
For a polynomial with bounds \((H,18)\) vanishing at an integer \(A\),
\[
 2^i\mid P'(A),\quad i\ge20(H+100)\quad\Longrightarrow\quad P'(A)=0 .
                                                                    \tag{4}
\]
Indeed if the polynomial is nonzero it has a nonzero value at some
\(u\in\{0,\ldots,18\}\). Then \(u-A\) divides that value, whence
\(|A|\le 2^{H+91}\). The derivative bound proves (4).
[Polynomial estimates](Dec29StrideGrain.lean) · [Integer roots](Dec29StrideRoot.lean)

In the plane above, \(dT_L,a,b,d^3 n\) are bounded by \(2^{16L}\).
One may take \(H=64L+12\) for the bound on \(f\) in bits and the
bounds \((H,3)\) on \(g,h,c\). Here \(i\ge1000(H+100)\).
[Restriction to a plane](Dec29StridePlane.lean)

If \(f\ne0\), put
\[
 B=g^2-fh,\qquad C=f^2c-3fgh+2g^3,\qquad y=ft+g(A),\qquad Z=f^2P_S(A,t).
\]
At \(A\), modulo \(2^m\), the two equations in the long direction give
\[
 B\equiv y^2,\qquad C\equiv2y^3,\qquad C'-3yB'\equiv Z .
\]
Thus \(\Delta=C^2-4B^3\) satisfies \(\Delta(A)\equiv0\) and
\(\Delta'(A)\equiv2C(A)Z\). Bounds for \(B,C\) are
\((3H+10,6),(3H+10,9)\), respectively, and for \(\Delta\)
they are \((9H+36,18)\). As \(|A|\le2^{64i}\) and \(m\ge4096i\)
we get \(\Delta(A)=0\) exactly. Then \(2^i\mid\Delta'(A)\) implies
\(\Delta'(A)=0\) by (4).

If \(C(A)\ne0\), cancel \(2C(A)\) using its size bound. If \(C(A)=0\),
then \(2^{\lfloor m/4\rfloor}\mid y\), so \(C'(A)\equiv Z\) at
this precision. Now \(2^i\mid C'(A)\) gives \(C'(A)=0\) by (4).
In both cases \(2^{\lfloor m/4\rfloor}\mid Z\), leaving the claimed
precision after cancelling \(f^2\).
[Identities](Dec29StrideEliminate.lean) · [Discriminant](Dec29StridePropagation.lean) ·
[Cubic case](Dec29StrideCubic.lean)

If \(f=0\) use \(\Delta=4gc-3h^2\). Then \(\Delta(A)\equiv0\)
and \(\Delta'(A)\equiv4g(A)P_S(A,t)\) modulo \(2^m\).
Here the bounds \((2H+6,18)\) suffice for the same argument.
If \(g(A)=0\), first \(h(A)\) and then \(c(A)\) vanish exactly by
their size bounds. That would give \(P(A,t)=0\), which was excluded.
[Degree drops](Dec29StrideQuadratic.lean)

## All completions give the same squared coordinates

Pass to a further tail on which the span of the remaining steps never
drops. It has dimension one or two since a constant tail would give
an integer solution. For each prime \(p\), (2) gives an integral
\(p\)-adic limit \(P_p\) satisfying \(F(P_p)=n\). For each fixed step
\(v\) on this tail, \([v,P_p]=0\). To see this in dimension two, take
an independent pair of arbitrarily late steps \(v_i,v_j\) with
\(i<j\le8i\). Express \(v\) in this basis after multiplying by a
nonzero two by two minor. Its absolute value is at most
\(2^{1+\lfloor i/(eN)\rfloor+\lfloor j/(eN)\rfloor}\). Thus (3)
gives arbitrarily high precision after cancelling the minor and
the factor three. In dimension one use a single late active step
and a nonzero component.
[Cancellation](Dec29StridePolar.lean) · [Persistence](Dec29StridePersist.lean) ·
[Limits](Dec29StrideLimit.lean)

All limits lie in the same rational affine line or plane through
a tail point \(U\), with the same tangent directions. The recovery
argument of [Radix](Dec29Radix.md) now applies. In dimension two the
squared coordinates are proportional to a common normal, with
\([U,P_p]=n\) fixing the scale. In dimension one the line polynomial
has a multiple root, uniquely determined and rational since its
constant term is nonzero. Thus the three squares are common rational
numbers. As in the earlier argument, a cancelling pair forces an
integer cube, and otherwise the three dyadic coordinates are rational.
Their squares are integral at every prime, so these coordinates are
integers, a contradiction.
[Affine support](Dec29StrideCarrier.lean) · [Common squares](Dec29StrideSquare.lean) ·
[Recovery](Dec29StrideRecover.lean)

The open direction is constructing **one** sequence satisfying (1) for
each \(n\not\equiv4,5\bmod9\).
