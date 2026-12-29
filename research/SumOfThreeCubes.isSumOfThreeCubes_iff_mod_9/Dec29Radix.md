# Recovering integer points from one sequence and sparse scalar congruences

Write \(F(x,y,z)=x^3+y^3+z^3\), and let \(n\) be **any** integer. A row in
base \(q\ge2\) is a sequence of triples \(T_j=(x_j,y_j,z_j)\in\mathbb Z^3\)
with
\[
              T_{j+1}=T_j+q^j v_j,\qquad \sup_j\|v_j\|_\infty<\infty.
\]
The bound can depend on the row, and the initial triple is unrestricted.
Call the row accurate if
\[
     \forall r\ge0\quad \exists J\quad\forall j\ge J,\qquad
                         q^{j+r}\mid F(T_j)-n.                       \tag{1}
\]
Call it strong if \(q^{2j}\mid F(T_j)-n\) for all \(j\ge0\).
Every strong row is accurate.

The [earlier recovery theorem](Dec28XSRecovery.md) deals with a bound of
two on the steps in base two. With an arbitrary finite bound the limits
can have denominators. The following statements, including the finite
constructions, are checked in Lean in namespace ThreeCubesResearch.Radix.

## One scalar congruence at each of arbitrarily large indices

Let \(M_k=\prod_{p\le k}p\) over primes, and say that a dyadic row passes
index \(k\) if there exist \(r\ge0\) and integers \(w,h\) with
\[
 \begin{split}
       w&\equiv M_k\pmod {M_k^2},\\
       x_r^2+w y_r^2&\equiv h\pmod {2^r},\\
       k(1+|w|+|h|)&<2^r .
 \end{split}                                                       \tag{2}
\]
Neither the depth nor the two integers have to recur.

* [sparse](Dec29RadixUniform.lean) proves that \(n\) is a sum of three
  integer cubes if and only if **one accurate dyadic row passes an
  unbounded set of indices**.
* [finite_exact](Dec29RadixAllDepths.lean) proves that for every
  \(n\ne0\) avoiding \(4,5\bmod9\) and every \(K\), a strong dyadic row
  passes every \(k\le K\). For each such index there are fixed \(w,h\)
  making the first two conditions in (2) true at **all depths**, so the
  last holds at every sufficiently large depth. The very same row fails
  (2) for **every sufficiently large index**.

This last statement applies even to a nonzero \(n\) already known to be a
sum of three cubes. The row constructed for \(K\) depends on \(K\).

## How a row determines a rational point

Assume \(n\) has no integral representation. For \(p\mid q\), write
\(P=(X,Y,Z)\) for the limit in \(\mathbb Z_p^3\) of an accurate row.
It satisfies \(F(P)=n\). At two consecutive depths of precision (1),
Taylor expansion gives
\[
        3v_j\cdot(x_j^2,y_j^2,z_j^2)\equiv0\bmod q^r
                   \qquad(j\ge r).
\]
There are only finitely many steps. If a step occurs infinitely often it
annihilates \(L=(X^2,Y^2,Z^2)\) exactly. Thus from some depth \(J\)
onwards every step annihilates \(L\). The point \(P\) lies in the affine
space through \(U=T_J\) spanned by these steps, so \(L\cdot U=n\).
[Limits](Dec29RadixCore.lean) · [Tangency](Dec29RadixTangent.lean) ·
[Affine space](Dec29RadixSupport.lean)

Choose \(J\) large enough for two given prime divisors of the base.
The same three rational numbers give the squares of the coordinates at
both completions.

* Two independent steps have nonzero cross product \(m\), giving
  \(L=nm/(m\cdot U)\) since \(n\ne0\).
* If the steps span a line with direction \(v\), the parameter of
  \(P=U+t v\) is a multiple root of
  \(F(U+t v)-n=f t^3+3g t^2+3h t+c\). The constant \(c\) is nonzero
  by our assumption on \(n\). Elimination gives \(t=(gh-fc)/(2(fh-g^2))\)
  when \(fh\ne g^2\), and \(t=-g/f\) otherwise. This includes degree drops.
* Zero steps give the point \(U\) itself.

[Line](Dec29RadixLine.lean) · [Plane](Dec29RadixPlane.lean) ·
[Common squares](Dec29RadixRigidity.lean)

For the dyadic limit, rationality of the squares implies rationality of
the three coordinates here. In fact for \(a=X^3,b=Y^3,c=Z^3\),
put \(u=n^2+a^2-b^2-c^2=2(a+b)(a+c)\). Then
\[
                     4nua=u^2+4n^2 a^2-4b^2c^2 .
\]
A vanishing pair sum would give a single cube with rational square and
nonzero integer cube, hence an integer cube. Otherwise the formula gives
\(a\in\mathbb Q\), and then \(X\in\mathbb Q\). Rotate the coordinates.
At least one of the first two rational coordinates has a denominator
divisible by an odd prime \(p\), since integrality of both forces
integrality of the last.
[Rationality](Dec29RadixFraction.lean) · [Pair obstruction](Dec29RadixPair.lean)

## Two ways to test a denominator

For such a prime \(p\), take \(p\nmid c,\ p\parallel d\). If
\(c X^2+dY^2=h\in\mathbb Z\), both rational coordinates would be
integral at \(p\), by the different parities of the two valuations.
Clearing the denominators of \(X^2,Y^2\) as \(X^2=A/L,\ Y^2=B/L\) with
\(L=(\operatorname{den}(X)\operatorname{den}(Y))^2\), a congruence
\(c x_r^2+d y_r^2\equiv h\bmod 2^r\) therefore gives
\[
        2^r\le |cA+dB-hL|\le (|A|+|B|+L)(|c|+|d|+|h|).              \tag{3}
\]
This contradicts (2) for \(k\ge\max(p,|A|+|B|+L)\), with \(c=1,d=w\).
Conversely, a constant integral row witnesses (2) at sufficiently large
depths for each \(k\). More generally, allowing arbitrary \(c,d\) of
these orders at each odd prime and requiring an arbitrarily small ratio
\((|c|+|d|+|h|)/2^r\) gives an equivalent criterion.
[Denominator lemma](Dec29RadixWeights.lean) · [Bound](Dec29RadixLower.lean) ·
[Scalar criterion](Dec29RadixTest.lean)

Alternatively, for each odd \(p\) and each of the first two columns
separately, ask for an accurate row at level \(n\) in some base divisible
by \(2p\) whose first column has matching squares modulo every \(2^r\)
at some depths at least \(r\). The common square in that row is integral
at \(p\) and equals the square of the specified dyadic limit. This is
again necessary and sufficient. The auxiliary rows may all be different.
[Comparison](Dec29RadixMark.lean) · [Separated criterion](Dec29RadixPair.lean)

## Constructing the finite witnesses

Take \(n\ne0\) admissible and \(K\) fixed. Use
[finite_avoidance](UniformPrimeDenominatorTheorem.lean) to obtain integers
\(A,B,C,D\) satisfying
\[
 A^3+B^3+C^3=nD^3,\quad |D|>1,\qquad \gcd(D,2M_KABC)=1 .
\]
This step uses no prime-values hypothesis. For each \(q\ge2\) coprime
to \(D\), choose integers \(a,b\) with \(aD+bA^2=1\), and put
\[
 U=a(A,B,C)+(bnD^2,0,0),\qquad
 T_j=U+t_j((A,B,C)-DU),
\]
where \(t_j\) is the least nonnegative inverse of \(D\bmod q^j\).
Then the steps are bounded, \(DT_j\equiv(A,B,C)\bmod q^j\) and
\((A^2,B^2,C^2)\cdot T_j=nD^2\). Expanding gives
\[
 D^3(F(T_j)-n)=\sum_{i=1}^3(D T_{ji}-A_i)^2(D T_{ji}+2A_i),
                   \qquad (A_1,A_2,A_3)=(A,B,C).
\]
This proves strong precision.
[Inverse digits](Dec29RadixInverse.lean) · [Tangent lift](Dec29RadixLift.lean)

In base two, every \(p\nmid D\) passes the general scalar test, using
\(c=D^2,d=pD^2,h=A^2+pB^2\). The auxiliary rows in base \(2p\) give both
matching columns after rotation. Every prime of \(D\) fails the scalar
test by (3), since \(A,B\) are units at that prime. This exact description
of successful primes holds without any hypothesis of nonrepresentation.
[Spectrum](Dec29RadixSpectrum.lean) · [Simultaneous finite sets](Dec29RadixCofinite.lean)

For (2), when \(k\le K\) choose \(w=M_k+M_k^2 t\) with
\(A^2+w B^2\equiv0\bmod D^2\). This is possible since \(M_k B\) is
invertible. Put \(h=(A^2+wB^2)/D^2\). This gives the fixed pair at all
depths. Any prime of \(D\) eventually rules out every choice of \(w,h,r\)
in (2), proving the last assertion of [finite_exact](Dec29RadixAllDepths.lean).
Thus arbitrary finite success alone cannot justify passage to a single row.
