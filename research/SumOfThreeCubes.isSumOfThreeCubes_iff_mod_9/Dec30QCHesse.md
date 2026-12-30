# A linear height bound for integer input to the rotated secant

Fix a cube-free integer \(n\equiv2,3,6,7\bmod9\).
Take an ordered integer triple \((x,y,u)\) and write \(s=x+y\).
Consider the [rotated secant](Dec26GURotateSecant.lean) with
input sum \(p\in\mathbb Z\), third coordinate \(q\in\mathbb Z\setminus\{0\}\)
and quadratic shift \(h\in\mathbb Q\). These are the equations of
[Center.Hit](Dec30QCIncHit.lean) with \(g=p,\ z=q\).

**Theorem.** If \(x\ne y\), then \(\gcd(p,q)=1\),
\(h=qk\) for a nonzero integer \(k\), and
\[
 |p|\le3984+164|n|,\qquad |q|\le1992+82|n|.
\]
When \(q\) is odd, the constants \(3984,1992\) improve to \(996,498\).
See [Center.height and Center.odd_height](Dec30QCIncBound.lean).
For a fixed level this is a finite test of the integer-input family.
Given \(p,q\), the input equation determines \(k\) and the three
return equations determine \(s,u,y\). The right side of the equation
for \(s\) is nonzero, so a zero determinant rejects the input.
[Separate denominators](Dec30QCRat.md) treats the rational family.

## Clearing the shift

Put \(T=2p^2+3h\) and \(W=h^2 T-3pn(p^2+2h)-3n^2\).
The input, weight, third coordinate and centered pair equations are
\[
 q^3=n+pT,\quad Ws=3pn(n+q^3),\quad q^2u=n-(p^2+h)s,
 \quad 3q^3y=p(3p^2+4h)s-3pn+hT.
\]
The surface \(n=s(s^2-3sy+3y^2)+u^3\) implies \(3\nmid s\),
since otherwise \(n\equiv u^3\bmod9\). Put \(m=q^3-n-2p^3=3ph\).
Then \(9h^2=9q^3 y-9p^3s-4ms+9pn-2pm\), so \(3h\) is integral.
The third equation gives integral \(hs\), hence integral \(h\).
If \(h=0\), the first two equations give \(s=-2p\) and the
remaining equations give \(x=y\). The nonvanishing assumptions here
follow from the excluded cube residues of \(n\).
[Clearing](Dec30QCIncClear.lean) · [Nontriviality](Dec30QCIncHit.lean)

Eliminating \(s\) gives
\[
 h^2 T=q^2 L,\qquad L=3q(p^2+h)y+p(3p^2+4h)u-pqh.
\]
If a prime \(r\) divides both \(p,q\), then \(r^2\mid3h^3\), hence \(r\mid h\).
Write \(p=ra,\ q=rb,\ h=rc\). Then \(r^2\mid n\). If \(r^3\nmid n\)
the input equation forces \(r\nmid3c\), and the third equation forces
\(r\mid s\). The centered pair equation now gives \(r^3\mid3h^2\),
a contradiction. This proves primitivity.
[Center.coprime](Dec30QCIncPrimitive.lean)

Reduce \(h/q=A/B\). Any prime \(r\mid B\) divides \(q\).
Since \(A^2 T=B^2 L\), we get \(r^2\mid T\), hence \(r\mid n\).
The equality \(3(p^2+h)-T=p^2\) implies \(r\nmid p^2+h\).
Consequently \(r\mid s\), then \(r\mid u\) by the surface,
so \(r\mid L\). This would give \(r^3\mid T\) and \(r^3\mid n\).
Thus \(h=qk\) with \(k\in\mathbb Z\).
[Center.divide](Dec30QCIncMultiple.lean)

## The quartic divisibility

Define \(F=k(3k^3+13kpq-3n)\). For coprime \(p,q\) and
\(n=q^3-2p^3-3pqk\), the single condition \(W\mid3pn(n+q^3)\)
already implies
\[
 W\mid1536F,\qquad
 W\mid3F\ \text{if }2\nmid q,\qquad
 W\mid12F\ \text{if }8\nmid n.
\]
Indeed \(q^9F=WA+pn(n+q^3)B\) with the explicit polynomials
\(A,B\) in [HesseQuartic](Dec30QCHesseQuartic.lean). Also
\(W=qM-6p^6\) with \(3\mid M\) whenever \(3\mid q\).
Take \(e=3\) if \(3\mid q\), otherwise \(e=1\).
Then \(W/e\) and \(q\) generate an ideal containing \(2\).
Now \(W/e\mid q^9(3/e)F\) gives \(W/e\mid2^9(3/e)F\).
If \(q\) is odd, combine the two divisibilities to cancel \(2^9\).
If \(q\) is even, \(p\) is odd, \(n\) is even and
\(W\equiv-3n(p^3+2pqk+n)\bmod8\). Hence \(8\nmid n\)
allows the loss at two to be reduced to \(4\).
[HesseTwo](Dec30QCHesseTwo.lean)

## Comparing absolute values

Let \(A=|p|,\ B=|q|,\ K=|k|,\ M=|n|\) and suppose \(W\mid CF\)
for a positive integer \(C\). Assume \(npqk(n+q^3)\ne0\).
The following argument uses the [two estimates](Dec30QCHesseTriangle.lean)
from eliminating \(pT\) or eliminating \(k\).

If \(A\le2B,\ B\ge M\), the level equation gives \(AK\le6B^2\).
When \(F=0\), \(k\mid3n\), so \(K\le3M\).
The inequality \(13KAB\le3M+3K^3\) then gives \(A\le3M\),
whence \(B^3\le M+2A^3+3ABK\le82MB^2\).
Otherwise \(A|W|\le CA|F|\le166CB^4K^2\). The identity
\[
 q^5k^2=pW+n(q^2k^2+3p^2(p^2+2qk)+3pn)
\]
gives \(B^5K^2\le A|W|+79MB^4K^2\), proving \(B\le166C+82M\).
[HesseNear](Dec30QCHesseNear.lean)

If \(A\ge2B\), use \(|W|\le3AM(M+B^3)\) and
\[
 p^6(4q^3+5n)=9p^3W+p^3(4q^6+10q^3n+13n^2)-(q^3-n)^3.
\]
When \(B^3\ge8M\), the left side has size at least \(3A^6B^3\)
while the last two terms together have size at most \(2A^6B^3\).
Thus \(A^2\le54M\). For \(B^3<8M\), if \(4q^3+5n=0\),
the level equation gives \(p\mid9q^3\) and therefore \(p\mid9\).
Otherwise \(A^6\le243A^4M^2+349A^3M^2+729M^3\), giving
\(A\le37M\). [HesseFar](Dec30QCHesseFar.lean)

Combining gives \(A\le332C+164M,\ B\le166C+82M\).
[HesseHeight](Dec30QCHesseHeight.lean) includes the uniform version
without any restriction on \(n\bmod8\). These bounds apply only to
this family of integral parameters. They do not bound all integral
representations.

The named Lean theorems were checked using Lean 4.33.1 with
only `propext`, `Classical.choice` and `Quot.sound`.
The files below are in dependency order, with the common prefix
`Dec30QC` omitted. They additionally use
[Dec30QCNormPrime](Dec30QCNormPrime.lean) and
[Dec30SecFiber](Dec30SecFiber.lean).

```
HesseQuartic HesseTwo HesseTriangle HesseNear HesseFar HesseHeight
IncPrimitive IncMultiple IncClear IncHit IncBound
```
