# A quartic family with an exact lift at the start of each finite test window

Use \(j\ge0\) integral and put
\[
\begin{split}
 Z&=81j+44,\qquad V=-320917793840,\\
 U&=167154601153869594951638400j+90800030256422989852663340,\\
 A&=V^3 Z^2,\quad B=1,\quad C=Z U^3,\quad D=V Z U,\quad n_j=A+B+C.
\end{split}
\]
The levels are positive, strictly increasing and \(12\bmod27\).
This gives the following [primitive mixed rows](Dec30VTNRow.lean).

* \(ABC=D^3\), and each of \(A,B,C\) is a cube modulo **every power**
  of \(3n_j\). Thus both signed levels have
  [grids](Dec30VTNLift.lean) with local cubes and multiplier one,
  despite lying among the [exceptional residues](Dec30NXHBridge.lean).
* \(A/B\) is a rational cube exactly when \(Z\) is an integer cube.
  In this case \(Z=r^3\) gives
  \(n_j=(V r^2)^3+1^3+(rU)^3\).
* Fix **any** positive modulus \(m\) and any integer \(h\ge0\).
  There are arbitrarily large starting indices \(j\) such that
  the rows at \(j,j+m,\dots,j+hm\) all pass the extra cube tests
  at every power of \(m\). Each label \(Z\) is a unit modulo \(m\),
  and all these levels are congruent modulo \(m\).
  [Exactly the starting row lifts](Dec30VTNWindow.lean).
  This asserts nothing about other rows at the same levels.

## Proof

The [norm identity](Dec30VTNRow.lean) is
\[
 N=a^3+b^3 Z+c^3 Z^2-3abc Z=729 n_j
\]
where
\[
\begin{split}
 a&=5930907421380547200 Z+9,\\
 b&=18572733461541066105737600 Z+23723180,\\
 c&=7544198628960.
\end{split}
\]
Since \(-721228c-406615666683(3b-9394549a)=3\), these
coefficients cannot all vanish at a prime \(p\ne3\) dividing
\(n_j\). The identity
\[
 (c^2 Z-ab)^3-Z(b^2-ac)^3=(c^3 Z-b^3)N
\]
makes \(Z\) a cube modulo \(p\) unless \(b^2=ac\).
Then \(c^2 Z=ab\), so \(c\ne0\) and \(Z=(b/c)^3\).
As \(n_j\equiv1\bmod Z\), the roots are units and
[lift to all powers](Dec30VTNTest.lean). At three use
\(Z\equiv-1\bmod9\). Multiplying by cubes and squaring gives the
claims for \(A,B,C\). Globally a cube ratio would make \(C\) a cube
by [primitive recovery](Dec30NXKappa.lean), forcing \(Z\) to be a cube.

To obtain the window take \(r=5+27u\) coprime to \(9m\)
with \(u\ge mh\) arbitrarily large, using the Chinese remainder theorem.
Then \(j=(r^3-44)/81=1+25u+135u^2+243u^3\).
The successive labels \(r^3+81mi\) are congruent to \(r^3\)
modulo \(9m\), hence they are unit cubes at all powers of \(m\).
For \(1\le i\le h\) they lie strictly between \(r^3\) and
\((r+1)^3\). See [the parameter and lifting lemmas](Dec30VTNUnit.lean).

With \(m=\prod_{i=1}^t f(k+i)\) in the
[universal sequence](Dec30VTStream.md), each label passes that
interval of unit tests. On every non-lifting row in the window
[the cost](Dec30VTNPay.lean) is
\[
 (3^t)^{12u}\le
    \left(3^{E(u)}(k+1)^{12u+4}\right)^4 n_j^{2u+1}
 \qquad (u\in\mathbb N),
\]
writing \(j\) for that row's index and \(E\) for
[Log.overhead](Dec30VTFare.lean). Indeed \(R(Z)\le Z<n_j^{1/4}\).
This is a construction at varying levels. It does not find a
passing row below the cost bound for any prescribed \(n\).

## How the constants were found

Take \(X=tu-e,\ g=t/k\) and seek
\(n=1+X^2/g^3+Xu^3\). For the norm try
\[
 t^3 n=(pX+t)^3+X(X+s)^3+q^3 X^2-3q X(pX+t)(X+s).
\]
Matching coefficients requires
\[
 3e=p^3+3s-3pq,\quad e^3=s^3+3pt^2-3qst,\quad
 k^3=3p^2t+3s^2+q^3-3q(ps+t)-3e^2 .
\]
Take \(p=3,\ q=3(1-x),\ s=3B,\ e=3C,\ t=3D,\ k=3R\).
Then \(C=B+3x\). Parametrizing the second equation by \(D=3x^2+yC\)
gives
\[
 C=\frac{-3x(x^2+xy+2x+y)}{xy-3x+y^2-y},\qquad
 R^3=\frac{-(x+y-1)(x^2+x+1)(xy-3x-y)}{xy-3x+y^2-y}.
\]
Writing \(M=x^2+x+1\), the discriminant in \(y\) is
\[
 (x^2+10x+1)R^6+2(x-1)M(M+6x)R^3+M^4 .
\]
A rational search for squares gave
\[
 x=-219/20,\quad R=-183/40,\quad y=27333/9740.
\]
Here \(e=1075783/1120,\ t=84550941/22400,\ g=-154009/560\).
Set \(K=9394549,\ X=K^3 Z,\ U=K u,\ V=K^2/g\).
Multiplying the norm formula by \((9/t)^3\) gives the integral
identity above. The search is only a derivation of the constants.
Lean checks the integral identity directly.

Lean 4.33.1 reports only `propext`, `Classical.choice` and
`Quot.sound` in the audits in `ThreeCubesResearch.VT.Quart` and
`ThreeCubesResearch.VT.NTest`.
