# Two short directions and collinear cubic lifts

Let \(M>0\). Choose a primitive projective direction \(P_p\) in
\(\mathbb Z_p^3\) at every prime \(p\nmid M\). For positive \(q\)
prime to \(M\), write
\[
 L(q)=\{W\in\mathbb Z^3:W\bmod p^e\in(\mathbb Z/p^e)P_p
                         \text{ for every }p^e\Vert q\}.
\]
Write \(\lambda_i(q)\) for the successive minima of \(L(q)\)
**divided by** \(q^{2/3}\), in the maximum norm. The index is
\(q^2\). A rational ray means a one-dimensional rational subspace.

**Theorem.** Suppose \(s\nmid M\) is prime and \(P_s\) lies on no
rational ray. Then, for every \(k\) and \(\eta>0\), some \(q\)
prime to \(M\) satisfies
\[
                  s^k\mid q,\qquad \lambda_2(q)<\eta.             \tag{1}
\]
The [Lean reduction](Dec30LBSecond.lean) proves this from two
approximation hypotheses. Their justification uses
[(13) of the rigidity argument](Dec29FXRigid.md) on paper.
The [balanced variant](Dec30LBBalance.md) also controls the ratio
of the two minima.

In particular the normalized second minimum can be bounded away
from zero on the entire semigroup only when all the local directions
lie on the same rational ray. Indeed, if the directions are rational
with distinct rays \(U,V\) at \(s,t\), take \(q=s^h t^j\) with
the powers comparable and tending to infinity. The independent
vectors \(t^jU,s^hV\) work, taking integral generators. If one
primitive integral vector \(U\) spans all the directions, every
vector \(V\) independent of \(U\) in \(L(q)\) satisfies
\(q\le\|U\times V\|\le 2\|U\|\|V\|\).

## What Lean assumes

The [profile](Dec30LBLine.lean) uses compatible integer vectors
\(P(q)\) with a unit functional modulo each good \(q\). Only positive
moduli enter compatibility. Such a profile exists by choosing
primitive representatives locally, filling in arbitrary vectors at
the excluded primes and applying the Chinese remainder theorem.
Conversely these hypotheses give precisely the primitive local data
at the good primes. Membership in \(L(q)\) can be checked using
the two-by-two minors with \(P(q)\).

* [Planar](Dec30LBSecond.lean) says that for any \(E,H>0\) there is
  \(N>0\) prime to \(E\) with the following finite test. For any
  integers \(x,y\) with \(\gcd(x,y,N)=1\), some \(b\mid N\) admits
  integers \(g,u,v\) with \((u,v)\ne0\),
  \((u,v)\equiv g(x,y)\pmod b\) and
  \(H\max(|u|,|v|)^2<b\).
* [Sparks](Dec30LBEntry.lean) says that for all \(A,E>0\) with
  \((E,s)=1\) there is a bound \(B\) such that for every \(h\) some
  \(1\le b\le B\) prime to \(ME\) has a nonzero
  \(X\in L(s^h b)\) with \(A\|X\|^3<(s^h b)^2\).
  [Spatial](Dec30LBAnywhere.lean) quantifies this over all profiles
  and good primes.

For the first input use the dimension-two estimate at starting
modulus one, excluding the primes of \(E\) and with threshold
\(H^{-1/2}\). Take \(N\) to be the lcm of the finitely many allowed
multipliers up to its uniform bound. For each tested pair use the
pair itself at every prime dividing \(N\) and extend arbitrarily
by primitive vectors elsewhere. This gives exactly the finite test.
For the second input use the dimension-three estimate at \(s^h\)
with threshold \(A^{-1/3}\), excluding the primes of \(ME\).
These two estimates are the only external inputs to the Lean
implication. In particular the use of measure rigidity in their
paper proof is outside the formalization.

## Preparing one vector

Use a fixed second good prime \(r\ne s\). To prove (1) choose an
integer \(D>0\) with \(D^{-1/3}\le\eta\). Put
\[
 A=27Ds^2r,\qquad C=64(100A^2)^3,\qquad H=27Ds^2C.
\]
Use the planar input at \(H\), excluding primes dividing
\(Ms r(6C)!\). Keep its \(N\) fixed.

The [preparation](Dec30LBReserve.lean) gives a good \(Q\) divisible
by \(s^k\) and a vector \(W\in L(Qs^N)\), shortest on its ray in
\(L(Q)\), with
\[
  Q^2\le A\|W\|^3<r Q^2,\qquad
  W\notin L(Qp)\quad(p\mid N).                                   \tag{2}
\]

Here are details of the losses in this step. Start with the
dimension-three input at \(A s^{2N}\) and \(E=rN\), so
\(X\in L(m)\), \(m=s^h b\) with \(b\) bounded. Write \(X=dW_0\)
for a primitive \(W_0\) and positive \(d\). Dividing the modulus by
\(g=\gcd(m,d)\) gives \(m'=m/g\). Then \(W_0\in L(m')\), and
\[
    A s^{2N}\|W_0\|^3 g < (m')^2,\qquad m<(m')^3.
\]
See [content cancellation](Dec30LBGain.lean) and
[retained prime depth](Dec30LBPrimitive.lean). Thus arbitrarily
many powers of \(s\) remain in \(m'\). Remove \(s^N\) from the
modulus to get \(Q_0\), with \(A\|W_0\|^3<Q_0^2\).

At each prime of \(rN\) an exact rational match to a primitive ray
would specify that ray uniquely. Each such fixed ray fails at
some finite depth of \(s\) by hypothesis. Consequently, choosing
\(h\) sufficiently large, \(W_0\) has finite matching depth at
each prime of \(rN\). Multiply \(Q_0\) by all these last matching
powers to obtain \(Q_1\). This preserves the spare \(s\)-precision
and only improves the size bound. See [last matches](Dec30LBEnd.lean).

Finally pass to \(Q=Q_1r^j\), \(W=r^jW_0\), taking the first
\(j\) for which the lower bound in (2) holds. The ratio grows by
\(r\) each step. The first failed digit at \(r\) forces every
multiple of \(W_0\) in \(L(Q)\) to have coefficient divisible
by \(r^j\). The other last matches are unchanged, as \(r\) is a
unit there. See [shortest](Dec30LBContent.lean),
[crossing](Dec30LBCrossing.lean) and [watch](Dec30LBWatch.lean).

## Lifting an independent vector

If there are already two independent vectors of cubed norm below
\(Q^2/D\), we are done. Otherwise (2) implies every nonzero vector
in \(L(Q)\) has cubed length at least \(Q^2/A\). Indeed a shorter
one could neither lie on the ray of \(W\) nor be independent of it.
The [grid argument](Dec30LBFrame.lean) now supplies \(U,V\in L(Q)\)
with \(W,U,V\) independent and cubed lengths at most \(C Q^2\).
It counts collisions after adding multiples of the primitive
direction to grid points, with extra labels to avoid containment
in any given plane.

Put \(R=P(QN)\). All of \(W,U,V,R\) lie in \(L(Q)\). Every
determinant of three of them is divisible by \(Q^2\). Thus
[Cramer's rule](Dec30LBCoordinates.lean) gives
\[
       c R=aW+xU+yV,\qquad
       c=\det(W,U,V)/Q^2,\qquad 1\le|c|\le6C .
\]
In particular \(c\) is a unit modulo \(N\). For \(p\mid N\),
simultaneous divisibility of \(x,y\) by \(p\) would put \(aW\)
in \(L(Qp)\), since \(pL(Q)\subset L(Qp)\). By (2), this forces
\(p\mid a\), contrary to primitivity of \(R\) at \(p\).
So the [pair is eligible](Dec30LBPair.lean) for the planar test.

Take \(b,g,u,v\) from that test and a power \(l\) of \(s\)
with \(l^2\le b\le s^2 l^2\), \(l\mid s^N\). Choose
\(0\le z<b\) congruent to \(lga\bmod b\). In \(L(Qbl)\) use
\[
               bW,\qquad Z=zW+l(uU+vV).
\]
The second vector is in \(L(Qb)\) because it differs from
\(lgcR\) by an element of \(bL(Q)\). Both vectors are in \(L(Ql)\)
by the spare precision. Since \((b,l)=1\) this proves membership
at \(Qbl\). They are independent by \((u,v)\ne0\).
Each of \(bW,zW,luU,lvV\) has cubed norm less than
\((Qbl)^2/(27D)\). For the first two use (2) and \(b\le s^2l^2\).
For the last two use \(H\max(|u|,|v|)^2<b\), \(l^2\le b\) and the
frame bounds. Thus both desired vectors have cubed norm less than
\((Qbl)^2/D\). This completes (1).
See [membership](Dec30LBLift.lean), [estimates](Dec30LBCost.lean)
and [assembly](Dec30LBPaired.lean).

## Cubic application

Put \(F(X)=\sum X_i^3\) and \(J(X)=(X_i^2)_i\). Let \(T(q)\)
be an integral row satisfying \(F(T(q))\equiv n\bmod q^2\) and
\(T(r)\equiv T(q)\bmod q\) for positive \(q\mid r\).
For \(n\ne0\), \(P(q)=J(T(q))\) is a [profile](Dec30LBGradient.lean)
outside \(3n\), since \(T(q)\cdot J(T(q))\equiv n\bmod q\).

For any integer \(B>0\), define the ball at \(q\) by
\[
 \{ X\in\mathbb Z^3:X\equiv T(q)\bmod q,\quad
        F(X)\equiv n\bmod q^2,\quad\|X\|^3\le B q^4\}.
\]
If \(q\) is prime to \(3n\) and
\(\lambda_2(q)<(216B)^{-1/3}\), the entire ball is collinear.
Indeed for any \(X,Y\) in the ball the expansion of \(F(Y)-F(X)\)
at \(X\) gives \(q^2\mid 3J(X)\cdot(Y-X)\). Replacing \(J(X)\)
by any vector \(w\in L(q)\) and canceling 3 gives
\(q^2\mid w\cdot(Y-X)\). For both short independent vectors this
scalar is strictly below \(q^2\) in absolute value, so all
differences are on their common perpendicular. See
[the scalar step](Dec30LBBall.lean) and
[the collinearity step](Dec30LBThin.lean).

Suppose now that \(\|T(q)\|^3\ll q^4\) eventually and \(n\)
is not represented by three signed integer cubes. By the
[three-prime theorem for gradient relations](Dec30QCLocal.md),
there is a prime with irrational gradient outside any given finite
set. This deduction is [formalized here](Dec30LBActive.lean).
Apply (1), enlarging the excluded set as desired.

* [thin_anywhere](Dec30LBAnywhere.lean) gives arbitrarily large
  good \(q\) outside that set with a collinear ball for any
  prescribed \(B>0\).
* [cells](Dec30LBCells.lean) gives arbitrarily large such \(q\)
  with \(T(q),T(2q),\ldots,T(Hq)\) collinear for any fixed
  positive integer \(H\). Enlarge \(B\) by a factor \(H^4\)
  to include all those representatives in the ball.

The two approximation hypotheses are explicit parameters of both
Lean theorems. No existence of a critical row follows from this
argument. The existence of an integral representation for all
admissible levels remains open.
