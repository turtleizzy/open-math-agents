# Separate divisor tests for every rational input of the rotated secant

Let \(n\equiv2,3,6,7\bmod9\) be cube-free. Fix the nonzero rational input
third coordinate \(z=b/c\) in lowest terms with \(c>0\). The following
finite test gives **all** ordered integer outputs \(x,y,u\) of the
[rotated secant](Dec26GURotateSecant.lean) at this \(z\). It does not
presuppose a solution to \(x^3+y^3+u^3=n\).

Write \(B=b^3,\ N=nc^3\) and \(\Theta=8B^2+11BN+8N^2\).

1. Choose a signed divisor \(p\mid B-N\) and a positive divisor
   \(d\mid\Theta\). Require \(\gcd(p,bcd)=1\). We may reject
   \(3\mid cd\) and \(\gcd(d,bc)\nmid2\).
2. Set \(v=(B-N)/p,\ k=(d^3v-2p^2)/(3bc)\) and require integral \(k\).
   Put
   \[
   J=b^2k^2v-3pnc(p^2+2bck)-3n^2d^3c^4.
   \]
   Reject \(J=0\). Require \(w=3pn(B+N)/J\) to be integral.
3. Require both displayed quotients to be integers and take
   \[
   u=\frac{nc^2-(p^2+bck)w}{b^2},\qquad
   y=\frac{p(3p^2+4bck)w-3pnc^2+bkv}{3db^3},\qquad x=d^2w-y .
   \]
   Extra filters are \(d^2\mid n-u^3\) and **\(d\mid 2b^2-bcu+2c^2u^2\)**.

Every accepted instance gives a representation and realizes input
sum \(g=p/(dc)\) and shift \(h=bck/(dc)^2\). Conversely every such
incidence passes the tests. There is no condition \(x\ne y\) here.
The quantities \(B-N\) and \(B+N\) cannot vanish since \(n\) is
not a rational cube. Also \(32\Theta=(16N+11B)^2+135B^2>0\).
This proves finiteness for a fixed \(z\). There is no uniform bound
on \(b,c\) proved here. See [the integer-input height bound](Dec30QCHesse.md)
for the case \(c=d=1\).

[Data](Dec30QCRatData.lean) is the integer system of steps 1–3, with
the consequences about divisors, nonzero values and extra filters
derived separately. The exact equivalences are
[hit_iff and image_integer_iff](Dec30QCRatIff.lean), respectively
at fixed inputs \(g,z,h\) and with only \(z\) fixed.
The second equivalence has no output cubic hypothesis in either direction.
The same file contains Data.represents, Data.nonzero and Data.filters.
The organization as an enumeration above is a mathematical consequence,
with no executable enumeration required by the Lean statements.

## Separating the denominators

Write \(cg=p/d\) in lowest terms with \(d>0\), put \(r=dc,\ q=db\)
and \(a=r^2h\). Write \(s=x+y\). The scaled input has level \(nr^3\),
sum \(p\), third coordinate \(q\), and output \(rx,ry,ru\).
As in [the integer case](Dec30QCHesse.md), \(3a\) is integral.
This time use the unscaled \(3\nmid s\) and
\(q^2u=nr^2-(p^2+a)s\) to conclude \(a\in\mathbb Z\).
[scale_of_hit](Dec30QCRatHit.lean)

If a prime divides \(p,b\), it misses \(dc\) by construction.
The common prime argument at the scaled level forces its cube
to divide \(nr^3\), contradicting cube-freeness of \(n\).
Clearing the input gives \(d^3(B-N)=p(2p^2+3a)\).
Coprimality of \(p,d\) gives
\[
 pv=B-N,\qquad 2p^2+3a=d^3v.
\]
Both \(p,v\) are coprime to \(c\). Since \(3(p^2+a)=p^2+d^3v\),
we have \(\gcd(d,p^2+a)=1\). Thus \(s=d^2w\) for some integer \(w\).
[Scale](Dec30QCRatScale.lean)

Now
\[
 3db^3cy=p(3p^2+4a)cw-3pnc^3+av,
\]
so \(c\mid a\). Eliminating \(w\) gives
\[
 a^2v=b^2\bigl(3dbc(p^2+a)y+p(3p^2+4a)cu-pba\bigr).
\]
If a prime \(\ell\) divides the reduced denominator of \(a/b\),
it divides \(b\) and \(\ell^2\mid v\). Thus \(\ell\mid n\) and
\(\ell\nmid p^2+a\), so \(\ell\mid w\) and the surface forces \(\ell\mid u\).
The bracket is divisible by \(\ell\), implying \(\ell^3\mid v\) and
then \(\ell^3\mid n\). Hence \(b\mid a\), so \(a=bck\).
[Scale.factor](Dec30QCRatProduct.lean)

The scaled determinant equals \(d^3c^2J\). Cancelling gives
\(Jw=3pn(B+N)\) and the two coordinate formulas.
The reverse substitutions recover the scaled secant equations, which
give the output cubic by the split identity. Dividing by \(r\)
recovers the input and output exactly.
[Scale.data](Dec30QCRatData.lean) · [Data.output and Data.hit](Dec30QCRatBack.lean)

## The two restrictions on the extra denominator

Write \(X=cu,\ A=b^2X\) and set
\[
 E=2B+4N+3A,\qquad R=(5B+4N)N+(4B+5N)A.
\]
The coordinate equations imply
\[
 pE=d^3v(3pcw+v)-9db^3cy .
\]
Expansion of \(9c^2J\) using the level equations gives
\(9c^2J\equiv p^3(4B+5N)\bmod d^3\).
Combining this with \(Jw=3pn(B+N)\) and the third coordinate gives
\(d^3\mid3R\). Hence \(d\mid E\) and
\(d\mid(4B+5N)E-3R=\Theta\).
[Data.denominator](Dec30QCRatDen.lean)

The level equation and \(\gcd(p,d)=1\) give \(\gcd(d,bc)\mid2\)
and \(3\nmid d\). If \(3\mid c\), then \((db)^3\equiv2p^3\bmod9\)
with \(3\nmid p\), which is impossible.
[Data.common, Data.d3 and Data.c3](Dec30QCRatLocal.lean)

Put \(Q=2b^2-bX+2X^2\). The output gives \(d^2\mid n-u^3\),
so \(N\equiv X^3\bmod d^2\). Substitution in \(E,R\) gives
\[
 d\mid(b+2X)Q,\qquad d^2\mid X(b+X)Q^2 .
\]
Subtracting four times the second multiple from the square of the first
gives \(d^2\mid b^2Q^2\), hence \(d\mid bQ\).
Reduce \(Q/d=A_0/e\). Then \(e\mid b\) and \(e^2\mid X(b+X)\).
Any prime \(\ell\mid e\) divides \(b,X\), hence \(u,Q\).
It follows from \(A_0d=eQ\) that \(\ell^2\mid d\), so
\(d^2\mid n-u^3\) gives \(\ell^3\mid n\), impossible. Thus
\(e=1\), proving \(d\mid Q\) including its full part at two.
[Data.norm](Dec30QCRatNorm.lean)

One immediate consequence on paper is that an odd prime \(\ell\mid d\)
has \(-15\) a square modulo \(\ell\). Indeed \(b\) is a unit and
\(8Q=(4X-b)^2+15b^2\).

The named Lean theorems were checked using Lean 4.33.1 with
only `propext`, `Classical.choice` and `Quot.sound`.
After the prerequisites in [the integer case](Dec30QCHesse.md),
the following additional files are in dependency order, with the prefix
`Dec30QC` omitted.

```
RatScale RatHit RatProduct RatData RatDen RatBack RatLocal RatNorm RatIff
```
