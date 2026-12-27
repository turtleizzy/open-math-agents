# Two simultaneous exact trace equations at every level

Use the [matrix space](Dec26GCMatrix.md)
\[
 M(x,y,z)=\begin{pmatrix}
 0&y&x-y+z\\
 -x-y+z&-y+z&-y-z\\
 -z&-x&y-z
 \end{pmatrix},
 \qquad T_i(U)=\operatorname{tr}(U M(e_i)).
\]
The criterion for a representation of \(n\) is an integral matrix
\(U\) with determinant \(n\), \(\operatorname{tr}U=\operatorname{tr}U^2=0\)
and all three \(T_i(U)=0\).

**Theorem.** Fix any signed integer \(n\). For arbitrarily large primes
\(p\equiv2\bmod3\), for every \(e>0\), there are integral matrices of
determinant \(n\) with
\[
 \operatorname{tr}U=\operatorname{tr}U^2=0,\quad
 T_1(U)=T_2(U)=t,\quad T_3(U)=0,\quad p^{2e}\mid t,
\]
and \(|t|\) arbitrarily large.
[Lean theorem](Dec26GUConeUniversal.lean) · [Definitions](Dec26GUConeLift.lean)

For \(n\ge0\), all such primes work except possibly divisors of
\[
 B(n)=3(n+3)CA\left((n+3)^2C^2+A^3\right)
                 \left((n+3)^3C^2+A^3\right),
 \quad C=n^2+3n+3,\qquad A=2n^2+5n+5.
\]
One can also replace \(p^e\) by any \(m>1\) coprime to \(B(n)\)
for which cubing is surjective on the group of units modulo \(m\).
Negating matrices gives the result for negative levels.

The two exact equations and arbitrarily high divisibility of the
third hold even at the excluded residues modulo nine. Hence they
alone cannot force the desired zero of \(t\). The matrices vary with
\(e\). No height upper bound relative to \(p^{2e}\) is asserted.

## Conic coordinates

Every traceless matrix with \(T_1=T_2=t,\ T_3=0\) has the form
\[
 U=\begin{pmatrix}
 a&b&4G-H+2a-2b-3t+z\\
 H+z&G-b-t+z&-b-t-z\\
 -z&-2G+H-a+b+t&-G-a+b+t-z
 \end{pmatrix}.
\]
Now \(\operatorname{tr}U^2=0\) is
\[
                   Ht=a^2+aG+G^2 .
\]
Write \(g=G-H\) and
\[
 D=H^2-2GH-H(2a+G)+2Hb+2Ht-(2a+G)z .
\]
The determinant equation gives
\[
 4H n+3D^2=3(g-z)^2H^2+2(g+z)(2g-z)(g-2z)H-9g^2z^2 .       \tag{1}
\]
This condition suffices given the other equations if \(H\ne0\).
For fixed \(g,z,n\) it is a conic in \(H,D\). Equivalently
\[
  (3(H+g)(H+z)-H^2)^2+3D^2=4H((H+g+z)^3-n).
\]
When the first square is \(H^4\) and \(D=H(2x+H)\), the output
\((x,-H-x,H+g+z)\) is an integral triple of level \(n\).
[Lean dictionary and extraction](Dec26GUCone.lean)

## Integral conic points

Choose \(q,r,z,v\) satisfying
\[
 q r=z^3+n+3,\qquad 3v=r^2+3rz-q .
\]
Take
\[
 g=z+r,\quad u=2v-gz,\quad H=v^2-vgz+g^2z^2,\quad D=Hr+u.
\]
Then \(4H=u^2+3g^2z^2\) and
\[
         4n+12+6ru=2(g+z)(2g-z)(g-2z),
\]
giving (1). Suppose \((H,z)=(m,H)=1\), \(H\ne0\) and \(m\mid H+g=G\).
Choose arbitrarily large \(a\equiv0\bmod m\) satisfying
\(az+v=Hi\). Then \(H\mid a^2+aG+G^2\) by multiplying by \(z^2\).
Use this quotient as \(t\), so \(m^2\mid t\). Finally
\(b=2G-H+a-t+i\) gives the prescribed \(D\).
[Lean construction and growth](Dec26GUConeLift.lean)

## Lifting a seed modulo \(m\)

Work first modulo \(m\). Choose units \(g,W\) through
\[
 Cg^3=-1,\qquad Q=-A g^2,\qquad W^3=Q-(n+3).
\]
Indeed \(C^2 Q^3=-A^3\), so \(Q-(n+3)\) is a unit by the
last factor of \(B(n)\). The remaining seed is
\[
 Z=-(n+1)g,\quad R=(n+2)g,\quad V=g^2 .
\]
Then \(QR=Z^3+n+3,\ 3V=R^2+3RZ-Q\). Also \(Z+R=g\) and
\(V^2-VgZ+g^2 Z^2=-g\). [Lean seed](Dec26GUConeSeed.lean)

Lift \(W\) to an integer \(w\equiv1-(n+3)\bmod 3(n+3)\) and put
\(q=w^3+n+3,\ L=(n+3)^2-q^3\).
Then \(q\equiv1\bmod3\) and \((q,n+3)=1\), hence \((q,3L)=1\).
Also \(m\) is coprime to \(3qL\) by the assumptions on \(B(n)\).
Choose \(s\in\{1,-1\}\) so that \((s^3+n+3)^2\equiv1\bmod3\).
Lift \(Z\) to \(z\equiv w\bmod q,\ z\equiv s\bmod 3L\).
This gives integral \(r,v\) in the two equations above, with
\(r\equiv R,\ v\equiv V\bmod m\). The coprimality \((z,H)=1\)
follows from \((z,L)=1\) since \(H\equiv v^2\bmod z\) and
\(L\equiv3q^2v\bmod z\).
[Lean remainders](Dec26GUConePatch.lean) ·
[Lean lift](Dec26GUConeGlobal.lean)

There is a limitation of this particular supply of points. If it gave
\(t=0\), we would have \(a=G=0\), forcing \(H\mid v\) and \(g=-H\).
Then \(H=v^2-vgz+g^2z^2\) implies \(H^2\mid H\), thus \(H=1\).
The full conic (1) allows a varying cofactor in the norm equation.

## The cyclic determinant

In fact all supplied matrices in the theorem have a unimodular matrix
\(P\) with rows \(e_3^\top,e_3^\top U,e_3^\top U^2\). It satisfies
\[
                   PU=\begin{pmatrix}0&1&0\\0&0&1\\n&0&0\end{pmatrix}P .
\]
For an arbitrary matrix in the conic chart with trace square zero,
put \(d=U_{32}\) using one-based indices, \(r=g-z\),
\(v=Hd-az,\ q=r^2+3rz-3v\). Then \(k=-\det P\) satisfies
\[
          qr=z^3+n+3k,\qquad H k=v^2-vgz+g^2 z^2.
\]
[Lean cofactor and conjugation](Dec26GUConeCyclic.lean)

At \(t=0\), the frame of \(U=M(x,y,z)\) has determinant
\((x+y)(x^2-xz+z^2)\). If this is a unit then
\(|n|\in\{0,1,2,6,7\}\). [Lean proof of the bound](Dec26GUConeUnit.lean)
The unit restriction concerns the designated row \(e_3^\top\).
A different cyclic row could generate a unimodular frame for a matrix
with \(t=0\) at a larger level.
