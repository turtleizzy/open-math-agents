# A finite list of congruences to avoid

Let \(n\) be a signed integer and write \(F(X)=\sum X_i^3\),
\(J(X)=(X_i^2)_i\). Use the maximum norm on triples.

The following condition is equivalent in Lean to existence of a
[compatible row](Dec30HA.md) with \(\|T(q)\|\ll q^{4/3}\). It gives
an explicit list to avoid on each finite cubic surface. Each entry
in the list can be generated without knowing a point on that surface.

## Constructing the list

Fix positive integers \(C,L\). For a triple \(V=(a,b,c)\) put
\[
 \begin{split}
 K(t,u,v,w)&=(t-u-v-w)^2-4(uv+vw+wu),\\
 P(t,u,v,w)&=K(t,u,v,w)^2-64tuvw,\\
 \Phi(n,z,V)&=P(z^3,na^3,nb^3,nc^3).
 \end{split}
\]
Take every \(B\mid q\mid L\) with positive \(B,q\), every primitive
integer \(V\) and every integer \(z\) satisfying
\[
 \begin{split}
 C\|V\|^3 q&<B^3,\qquad -qB<2z\le qB,\\
 C\|V\|^3 q^4&<|z|^3,\qquad B^2\mid n^8\Phi(n,z,V).          \tag{1}
 \end{split}
\]
These are [the marks](Dec30LFMark.lean). A mark removes precisely
those \(X\bmod L^2\) satisfying
\[
            V\cdot X\equiv z\bmod qB,\qquad
            nV\equiv zJ(X)\bmod B .                            \tag{2}
\]
For fixed \(n,C,L\) the list is finite since \(q\le L\),
\(\|V\|^3<B^2\) and \(2|z|\le L^2\).

**Theorem** ([avoids_iff](Dec30LFForbidden.lean)). A critical row
exists if and only if some \(C\) works for every \(L\), in the sense
that at least one \(X\bmod L^2\) with \(F(X)\equiv n\bmod L^2\)
survives the list. Only \(C\) must be chosen in advance.
For the original signed three-cube conjecture,
[avoids_criterion](Dec30LFForbidden.lean) retains the
[affine density implication](Dec30LCDensity.md) as a hypothesis.

## The dot-product criterion

First, for all \(q\mid L\) and every integer \(V\), impose
\[
 \begin{gathered}
       nV\equiv (V\cdot X)J(X)\bmod q\\
    \Longrightarrow\quad
       |V\cdot X|_{q^2}^3\le C\|V\|^3q^4 ,                    \tag{3}
 \end{gathered}
\]
with least absolute residues. This is [Faces](Dec30LFContact.lean).
A different lift of the scalar can be used for every \(V\).

For necessity take \(n\ne0\), \(d=|3n|\), \(X=T(dL)\),
\(Y=T(dq)\). Compatibility gives \(dq\mid X-Y\), and Taylor
expansion gives \((dq)^2\mid3J(X)\cdot(X-Y)\). Pairing the
congruence in (3) with \(3(X-Y)\) therefore gives
\(dq^2\mid 3n V\cdot(X-Y)\), so \(q^2\mid V\cdot(X-Y)\).
The [upper bound](Dec30LFDot.lean) follows with \(C=27Md^4\)
if \(\|T(r)\|^3\le Mr^4\). The zero level uses zero triples.

For sufficiency take \(A=X\bmod q\) in \([0,q)^3\), \(X=A+qW\).
Test any \(k\bmod q\) for the [finite Fourier lemma](Dec30LF.md)
with \(48^3Cr^3\le q^2\). Use the centered triple
\(V\equiv 3kJ(A)\bmod q\) of size at most \(2r\).
Euler's identity gives the congruence in (3). Taking a small
representative \(z\equiv V\cdot X\bmod q^2\) from (3) gives
\[
  q |k(n-F(A))/q|_q=q|V\cdot W|_q
            \le |z|+|V\cdot A|\le q^2/4 .
\]
This is [checks_of_faces](Dec30LFRoom.lean). Thus the
[finite Fourier criterion](Dec30LFPlanes.lean) gives a critical row.

## Dividing out common factors

For \(B\mid q\), multiply a direction by \(q/B\) in (3).
[Canceling the same factor](Dec30LFMultiply.lean) gives
\[
 nV\equiv (V\cdot X)J(X)\bmod B\quad\Longrightarrow\quad
 |V\cdot X|_{qB}^3\le C\|V\|^3q^4.                              \tag{4}
\]
Conversely (4) includes (3). To check (4) it suffices to take
primitive \(V\). If \(V=pW\) for a prime \(p\), apply (4) to \(W\)
with \(B'=B/\gcd(B,p)\). The left congruence holds at \(B'\),
and multiplying the resulting scalar lift by \(p\) suffices since
\(B\mid pB'\). [Induct](Dec30LFPrimitive.lean) on the size of
the direction, treating zero separately. If \(B^3\le C\|V\|^3q\),
the right inequality of (4) holds even with the crude bound \(qB\).

A failure of (4) now gives all of (1) and (2) except for the
dual congruence. That congruence is automatic. The polynomial
\(P\) vanishes on \(((x+y+w)^2,x^2,y^2,w^2)\).
At that point \(xP_2=yP_3=wP_4\), where the subscripts denote
the four partial derivatives. These are
[polynomial identities](Dec30LFDiscriminant.lean), valid also
after common scaling. Modulo \(B^2\) write
\(nV=zJ(X)+BU\). From (2) and the level equation one has
\(B U\cdot X=0\bmod B^2\). Apply the
[first-order expansion](Dec30LFNilpotent.lean) to
\[
 P(n^2 z^3,(na)^3,(nb)^3,(nc)^3)=n^8\Phi(n,z,V).
\]
The constant term vanishes by taking \(x,y,w\) to be the three
cubes of the entries of \(X\), with scale \(z^3\).
The linear term is a multiple of \(B U\cdot X\) by the derivative
identity. This proves [the required divisibility](Dec30LFEliminate.lean)
even at primes dividing \(n\). Conversely, every removal by (2)
violates (4) by the centered interval and size bound in (1).

## How many classes can one direction remove?

Evaluate the partial derivatives \(P_i\) at
\((z^3,na^3,nb^3,nc^3)\) and put
\[
        D=z^2P_1,\qquad N=(-na^2P_2,-nb^2P_3,-nc^2P_4).
\]
For a mark with \(\gcd(B,nD)=1\) the second part of (2) is equivalent,
on the surface, to
\[
                              DX\equiv N\bmod B.
\]
This [linear test](Dec30LFIndex.lean) uses
[polynomial identities](Dec30LFGradient.lean) on the partial derivatives.
In fact any dual root with \(D\) a unit in a commutative ring
[recovers the triple](Dec30LFRecover.lean) \(N/D\) on the cubic
surface, with dot product \(z\).

**[Class bound](Dec30LFClasses.lean).** Fix \(V,B\). All the marks
with \(\gcd(B,3nD)=1\) in that direction together remove points
in at most \(12^{\omega(B)}\) classes modulo \(B\), where \(\omega\)
counts distinct prime factors. Here \(q\) and \(z\) can vary.
Indeed \(\Phi\) has [degree twelve](Dec30LFPolynomial.lean)
in \(z\) over every prime field, with derivative \(3D\).
Simple roots modulo \(B^2\) are
[determined by their prime residues](Dec30LFSimple.lean).
This gives [at most twelve options per prime](Dec30LFOptions.lean),
independently of its exponent, and the linear test then determines
the residue triple. This bound does not treat multiple roots.
No noncoverage assertion for all directions and moduli follows
from counting one direction at a time.
