# One initial modulus and a second list of probes

The [Lean criterion and reduction](Dec31ACCriterion.lean) apply to
all signed integer levels. They require only one triple per queried
modulus. The remaining problem is the existence of a strategy at
each level outside \(4,5\bmod9\). Nothing in this argument constructs
such strategies in general.

## Exact test

Put \(F(X)=\sum X_i^3,\ J(X)=(X_i^2)_i\) and use the maximum norm.
Given \(n\in\mathbb Z\), choose a natural number \(j\) and put
\(M=2^j,\ Y=4000000j\). Require
\[
     M\ge\max(16,|n|,(8|n|)^4),\qquad 1\le Y\le M.
\]
Every modulus lies in \([M,M^{1800000}]\).

* For each squarefree opening modulus \(m\) with all its prime
  divisors at most \(Y\), choose an integer triple \(X\).
* Given any set \(E\) of at most \(\pi(Y)+2\) further moduli, provide
  triples \(Z_q\) for \(q\in E\cup\{m\}\) with \(Z_m=X\).
  Here \(\pi(Y)\) counts primes through \(Y\).
  Within this set require
  \[
      q^2\mid F(Z_q)-n,\qquad
      Z_q\equiv Z_r\bmod\gcd(q,r),\qquad
      46656(|n|+1)Y^4\|Z_q\|^3<q^4 .                         \tag{1}
  \]
  Only \(X\) has to persist when \(E\) changes.

[Play](Dec31ACPlay.lean) gives the quantifiers, and
[Table](Dec31ACTable.lean) asks for the congruences at every common
divisor, equivalently at the gcd. The height asks for a saving of
order \((\log q)^{4/3}\) over \(q^{4/3}\) at fixed \(n\).

**Theorem.** An integer representation exists if and only if this
test succeeds for **one** allowed \(j\). An integer point gives
constant answers for every sufficiently large \(j\). The proof
of sufficiency is finite, including the choice of the moduli.
No input about homogeneous dynamics or the distribution of primes
represented by polynomials is used.

## The common equations

Assume there is no representation, so \(n\ne0\) and in particular
\(n\) is not an integer cube. By the
[explicit Chebyshev estimate](Dec31ACMass.lean) the product of
the primes through \(Y\) exceeds \((M^2)^{804848}\).
[Pack](Dec31ACPack.lean) chooses 804848 pairwise coprime squarefree
bases \(M<b\le M^2\), all made from these primes.
Use their product for \(m\), and fix the first answer \(X\).
Set \(R=M^4\), so \(m>(R^{50303})^4\).

Ask separately about \(b\) and \(b\ell\) for every prime
\(\ell\mid m\). Their answers agree modulo \(b\) through \(X\).
They also agree with \(X\) modulo \(\ell\) at the latter moduli.
[Single](Dec31ACSingle.lean) checks that the answers can come from
entirely different continuations. By (1), each such triple \(Z\)
satisfies
\[
       b^2\mid F(Z)-n,\qquad 46656|n|\|Z\|^3<b^4 .
\]
The [box argument](Dec31ACBox.lean) gives
\(0\ne W\equiv cJ(Z_b)\bmod b\) with
\(\|W\|^3\le8|n|b^2\). It includes primes dividing \(n\) by using
only a short interval of scalars in the pigeonhole argument.
Taylor expansion gives
\(b^2\mid3W\cdot(Z_b-Z_{b\ell})\).
[The height estimate](Dec31ACHit.lean) makes this an equality
to zero. Consequently
\[
       a=W\cdot Z_b,\qquad W\cdot X\equiv a\bmod m ,
       \qquad |a|\le b^2,\quad \|W\|^4\le b^3 .
\]
This gives one [affine equation](Dec31ACFan.lean) per base.

For each common integer direction \(V\), meaning \(W\cdot V=0\)
for every such normal, we have
\(b\mid\|W\| V\cdot J(X)\). Indeed, take a largest coordinate
of \(W\) and use its proportionality to the gradient modulo \(b\).
Let \(g\) be the product of the norms. Then \(m\mid g V\cdot J(X)\)
and \(g^4\le m^3\). Remove the common divisor with \(g\).
[Product](Dec31ACProduct.lean) and [Fit](Dec31ACFit.lean) give
a single squarefree divisor \(s\mid m,\ s>R^{50303}\) with
\(s\mid V\cdot J(X)\) for every common integer direction.
The same divisor works for all of them.

## Rational reconstruction over a composite modulus

All coefficients and constants of the equations are bounded by \(R\).
[Read](Dec31ACRead.lean) actually works with any sufficiently large
modulus and produces, for each coordinate, a relation
\[
         s\mid (u-vX_i)^2,\qquad v\ne0,\quad |u|,|v|\le R^{100}.
\]

* [Rank three](Dec31ACThree.lean) uses integral cofactors.
* In [rank two](Dec31ACLine.lean) use two independent normals
  and their cross product \(N\). For \(N_i\ne0\) the scaled point
  \(N_i X\) is congruent to \(V+X_i N\) with a bounded integral
  intercept \(V\). The resulting cubic
  \(f(t)=F(V+tN)-nN_i^3\) and its derivative vanish at \(X_i\)
  modulo \(s\). If \(f=at^3+bt^2+ct+d\), use
  \[
         9af-(3at+b)f'=9ad-bc-2(b^2-3ac)t.
  \]
  The [degenerate cases](Dec31ACCubic.lean) include a squared
  linear factor, and the fifth-power identity excludes a line
  entirely on the level surface.
* In [rank one](Dec31ACSquares.lean) the equation \(W\cdot X=a\)
  gives \(a X_i^2\equiv nW_i\bmod s\). The cubic value and these
  three squares give a [linear recovery formula](Dec31ACOne.lean)
  with a separate case for zero entries.

Squarefreeness removes the square in each relation. Taking the
product of the denominators and using the modulus once more gives
[an exact center](Dec31ACCenter.lean)
\[
  P=A/D,\quad D\ne0,\quad F(A)=nD^3,\quad
  \max(\|A\|,|D|)\le R^{300},\quad A\equiv D X\bmod s .
\]
No division by an unknown unit modulo \(s\) has been made.

## One possible denominator prime

For each prime \(p\le R^{300}\) choose a power
\(R^{20000}<q=p^k\le R^{20300}\). The second list is now
\[
               q,\quad qs,\quad q\ell\quad(\ell\mid s,\ \ell
               \text{ prime}).
\]
[Range](Dec31ACRange.lean) checks the range and cardinality.
Different primes \(p\) may receive different continuations.
Use the same box and equality argument at \(q\) to obtain a
nonzero \(W\) with \(\|W\|^4\le q^3\) and
\(W\cdot X\equiv a=W\cdot Z_q\bmod s\).
Thus \(W\cdot A=Da\) by size.

Write \(Y'=Z_{qs}\) and \(V=A-DY'\). This time \(V\) is divisible
by \(s\), so Taylor expansion gives \(s^2\mid 3V\cdot J(A)\).
[Sizes](Dec31ACSizes.lean) and [Touch](Dec31ACTouch.lean) give
\(V\cdot J(A)=0\). For each entry \(W_j\), the congruence at \(q\)
gives \(q\mid W_j V\cdot J(Y')\). The
[fifth-power identity](Dec31ACTest.lean) now yields
\[
        q\mid W_j F(A)
          (F(A)-A_{i+1}^3)(F(A)-A_{i+2}^3) V_i^5
\]
with cyclic indices. Choose \(W_j\ne0\). All displayed factors
preceding \(V_i^5\) are nonzero since \(n\) is a noncube.
The [size margin](Dec31ACPole.lean) covers these factors
and the fifth power of the entire \(p\)-part of \(D\).
That part divides \(V_i\) and hence \(A_i\). Repeating this
deduction independently for each prime gives \(D\mid A_i\) for
every coordinate, a contradiction.

The [assembly](Dec31ACFinish.lean) is also available without
specifying the entire game. In particular the height at \(qs\)
only needs the bound in [Bridge](Dec31ACTouch.lean), and the other
children need the level condition only modulo the square of the
base. This leaves room for constructions that use different kinds
of answers at these moduli.
