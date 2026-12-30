# Two cubes and the polynomial \(X^p-X\)

Let \(k\) be algebraically closed of prime characteristic \(p\). Then
\[
       X^p-X=x^3+y^3,\quad x,y\in k(X)
       \quad\Longleftrightarrow\quad p\equiv2\bmod3 .
\]
In the positive case polynomials suffice. The negative case for
\(p\equiv1\bmod3\) is unchanged on replacing the right target by
\(c(X^p-X)^{p^j}\), for any \(j\ge0\) and \(c\in k^\times\).

These statements are checked in [Dec30IXPair.lean](Dec30IXPair.lean),
namespace `ThreeCubesResearch.IX.AS`, theorems `iff_pair`, `pair_poly` and
`frobenius_lift`. The result enters [the obstruction to rational
pairs along a Pell orbit](Dec30IXTorus.md) when the power substitution
is divisible by the residue characteristic.

## Constructions and characteristic three

Pick \(c^{p-1}=-1\), \(a^p-a=c\), \(b=a+c\). Then \(a^p=b\),
\(b^p=a\), \(a\ne b\). Hence
\[
       (X+a)^{p+1}-(X+b)^{p+1}=(a-b)(X^p-X).
\]
For \(3\mid p+1\) take the two cubes whose bases are
\(d(X+a)^{(p+1)/3}\) and \(-d(X+b)^{(p+1)/3}\) with
\(d^3=(a-b)^{-1}\). This also works in characteristic two.
In characteristic three every sum of two cubes is a cube, and
its derivative is zero, whereas \((X^3-X)'=-1\).

## The obstruction in characteristic \(p=3h+1\)

Write \(F=X^p-X\), and assume
\(A^3+B^3=F D^3\) with \(A,B,D\in k[X]\), \(D\ne0\), minimizing
\(\deg D\). Then \(A,D\) are coprime by cancellation.
Also \(A,B\) are coprime since any common zero would be a
multiple zero of \(F\). With
\[
             W=AB'-A'B
\]
we have \(D^2\mid W\), by the identity
\[
       3A^2W=3(A^3+B^3)B'-(A^3+B^3)'B .
\]
Write \(W=H D^2\).
[Lean normalization](Dec30IXNormalize.lean)

Let \(\Pi(P)\) retain just those terms of \(X P\) whose exponent
is divisible by \(p\). Thus
\[
    \Pi(P')=0,\qquad
    \Pi(P Q^p)=\Pi(P)Q^p,\qquad
    \Pi(P' P^{p-1})=X^p(P')^p .
\]
For the last equality check constants and \(P=X-a\), then use
the product rule and factorization over \(k\).
[Lean coefficient projection](Dec30IXExtract.lean)

The key calculation is
\[
   \Pi\bigl(W(A^3+B^3)^{2h}\bigr)
     =\binom{2h}{h} X^p W^p .
\]
Indeed, in the expansion set \(i=3s\), \(j=3(2h-s)\).
Then \(i+j+2=2p\) and
\((i+1)W A^i B^j=-(A^{i+1}B^{j+1})'\).
The projection kills every summand except \(s=h\). For this one
\(W A^{p-1}B^{p-1} = B' B^{p-1} A^p-A' A^{p-1} B^p\), so
the displayed rules give the result.
The binomial coefficient is nonzero in \(k\) since \(2h<p\).
[Lean Wronskian identity](Dec30IXWronskian.lean)

Substitution and cancellation of \(D^{2p}\) yield
\[
               \Pi(H F^{2h})=\binom{2h}{h} X^p H^p .
\]
Suppose \(H\ne0\), \(d=\deg H\), and inspect the coefficient
of \(X^{p(d+1)}\). It is nonzero on the right. On the left the
summand with \(i\) copies of \(X^p\) and \(2h-i\) copies of
\(-X\) requires a term of \(H\) in degree
\[
           p(d+1)-1-pi-(2h-i)=p(d-i)+h+i .
\]
For \(i\le d\) this exceeds \(d\). For \(i>d\) it is negative
since \(h+i\le3h=p-1\). Thus \(W=0\).
[Lean missing coefficient](Dec30IXGap.lean)

Coprimality now forces \(A'=B'=0\), so \(A=A_0(X^p)\),
\(B=B_0(X^p)\). With \(Q=A_0^3+B_0^3\) we have
\(Q(X^p)=F D^3\). As \(Q(X^p)\equiv Q\bmod F\), write \(Q=F R\).
Then
\[
        D^3=F^{p-1} R(X^p),\qquad D=F^h d,\qquad d^3=R(X^p).
\]
Taking derivatives gives \(d'=0\), hence \(d=E(X^p)\) and
\(Q=F E^3\). The new denominator has strictly smaller degree,
a contradiction.
[Lean descent](Dec30IXContract.lean)
and [rational function theorem](Dec30IXAbsence.lean).

Finally \(c F^{p^j}\) equals \(F\) times a cube because
\(p^j\equiv1\bmod3\). The same obstruction applies.

Lean 4.33.1 reports only `propext`, `Classical.choice` and
`Quot.sound` for the three theorems above.
