# Primitive integral triples from a prescribed rational denominator

Let \(F(x)=x_1^3+x_2^3+x_3^3\) and
\([x,y,z]=\sum_i x_i y_i z_i\).
For every positive integer \(m_0\) prime to three there are arbitrarily
large integers \(k>0\) with the following property. At level
\[
                   n=(1+2m_0^6) k^4\equiv3\bmod9
\]
one has a rational triple of denominator **exactly** \(m_0\) and an
explicit affine transformation of it into a **primitive integral** triple
at the same level. Both triples represent the level as three cubes.
Primitivity here means that any common divisor of the three coordinates
divides one.

The theorem for every **even** \(m_0=2c\) is verified in
[Lean](Dec27IDGeneralTransfer.lean), as
ThreeCubesResearch.ID.Translate.prescribed. The same argument with
a different parity choice below treats odd \(m_0\) on paper.
This extends an earlier [denominator-two calculation](Dec27IDAffineTransfer.lean).
The construction selects the level and the rational source. It does not
remove denominators from an arbitrary given point. The fourth-power
factor \(k^4\) in the level is not prescribed.

## The transformation

Suppose \(A,V\) are triples with
\[
 F(A)=m^3 GK,\quad F(V)=GB^3,\quad
 [V,V,A]=m GB^3,\quad [V,A,A]=3m^2 GB^3.
\]
Put \(P=A/m\). Then \(F(KP)=GK^4\). If \(K-27B^3=mh\), the
transformation
\[
       Q=3KV+hA
        =3KV+\left(1-\frac{27B^3}{K}\right)KP
\]
also gives \(F(Q)=GK^4\). Indeed on expanding, the common coefficient
is
\[
 GK\bigl(27B^3(K^2+mhK+m^2h^2)+(mh)^3\bigr)=GK^4.
\]
All three coordinates can shift, unlike the [two-coordinate version](Dec28PairJet.lean)
which is obstructed at these levels.

To derive the construction write \(P=V+W\). The mixed equations
become \([V,V,W]=0,\ [V,W,W]=2F(V)\), a plane conic. Take
\(V=B(1,m^2,m^2)\), \(W=(-2TD,(D+Z)/m,(D-Z)/m)\) with \(T=m^3\).
The remaining equation is \(Z^2=(1+2T^2)(B^2-D^2)\).
This gives the following coefficients.

## Parameters and identities

Choose the sign \(m=\pm m_0\) with \(m\equiv-1\bmod3\). Write
\[
 T=m^3,\quad G=1+2T^2,\quad J=1+T^2,\quad
 q=\begin{cases}1&m\text{ even},\\2&m\text{ odd}.\end{cases}
\]
Let \(t\) range through the integers satisfying \(3t+10\equiv0\bmod m\)
and tending to \(+\infty\). Take
\[
 s=G(Jt-T),\quad r=1+Ts,\quad Z=qGr,\quad
 B=\frac q2(G+r^2),\quad D=\frac q2(G-r^2),\quad
 v=q(T-s-Ts^2/2).
\]
Here \(D=Tv\), \(B+D=qG\), \(B-D=qr^2\). If \(m\) is even,
\(T\) is divisible by eight and \(B\) is odd. If \(m\) is odd,
\(J\) is even, \(s\) odd, \(r\) even, and \(B\) again odd.
All the quantities are integers. Put
\[
 X=B-2TD,\quad Y=TB+D,\quad
 K=7B^3+2v\bigl(3B^2-(G+1)D^2\bigr),\qquad
 A=(mX,Y+Z,Y-Z).
\]
The identities of the preceding section follow from
\[
 X+2TY=GB,\qquad X^2+2Y^2+2Z^2=3GB^2,\qquad
 T X^3+2Y^3+6YZ^2=T G K.
\]
These follow by expansion using \(Z^2=G(B^2-D^2)\).
[Lean identities](Dec27IDGeneralFrame.lean) for even \(m\) use
\(c=m/2,\ a=c^3,\ T=8a\).

## Divisibility and exact denominator

Since \(G,J\equiv1\bmod m\), one has \(s\equiv t\bmod m\).
Consequently \(v\equiv-qs,\ r\equiv1,\ D\equiv0,\ B\equiv q\bmod m\).
For the assertion about \(v\), use \(2\mid m^2\) when \(q=1\).
Thus
\[
 K\equiv q^3(7-6s)\equiv27q^3\equiv27B^3\pmod m.
\]
In particular \(h=(K-27B^3)/m\) is integral. Also \(Y+Z\equiv q\bmod m\).
As \(q\) and \(3\) are both prime to \(m\), the second coordinate
of \(KP\) has exact denominator \(|m|\).
[Parameter choices](Dec27IDGeneralSelect.lean) ·
[Prime divisors](Dec27IDGeneralSeed.lean) ·
[Shift](Dec27IDGeneralMultiplier.lean)

## Primitivity

By construction \(r\equiv1\bmod G\) and \(r\equiv0\bmod J\).
The latter follows from \(s\equiv T\bmod J\).
Therefore \(2B\equiv q\bmod G\) and \(2B\equiv-q\bmod J\).
As \(B\) is odd, it is coprime to \(G,J\), and then to \(D=qG-B\)
and \(v\). Reducing the formula for \(K\) modulo \(B\) leaves
\(-2v(G+1)D^2\), coprime to \(B\) since \(G+1=2J\).
Modulo \(G\), use \(D\equiv-B\) to get
\[
                TK\equiv(7T-4)B^3.
\]
The identity \(49G-2(7T+4)(7T-4)=81\) and \(T\equiv-1\bmod3\)
give \(\gcd(G,7T-4)=1\). Thus \(G,K\) are coprime. In particular
\(3\nmid K\) and \(G K^4\equiv3\bmod9\), since \(G\equiv3\bmod9\).

Finally \(Q_1=3KB+(K-27B^3)X\). Reducing modulo \(G\) gives
\[
 T(Q_1+KB)\equiv
  \big((5+2T)(7T-4)-27T(1+2T)\big)B^4=-20G B^4.
\]
This proves \(\gcd(Q_1,G)=1\). Also
\[
       Q_1+m^4(Q_2+Q_3)=GB(4K-27B^3)
\]
is prime to \(K\). Every common divisor of the \(Q_i\) is therefore
prime to \(G K^4=F(Q)\), proving the assertion.
[Lean integral output and primitivity](Dec27IDGeneralIntegral.lean)

As \(t\) grows, \(B\to+\infty\), \(D/B\to-1\), whence
\[
                    K/B^3\longrightarrow 7+4T-2/T\ne0.
\]
Indeed the equation \(4T^2+7T-2=0\) has roots \(-2,1/4\), neither
an integral cube. Taking \(k=|K|\) finishes the proof.
The even-denominator [Lean growth bound](Dec27IDGeneralGrowth.lean)
uses inequalities directly, with \(|K|\ge B^3\) once \(B\ge5G\).
