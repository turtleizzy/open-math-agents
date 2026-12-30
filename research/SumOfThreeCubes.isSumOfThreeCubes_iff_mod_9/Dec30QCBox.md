# A single polynomial test for the rotated quintic

Take the notation of [the degree-nine inverse](Dec30Secant.md).
On a rational output \(s,l,U\) with \(s^3+3sl^2+4U^3=4n\),
let \(F(z)\) be the polynomial in (1) of that note. Put
\(m=z^3,\ b=(n-Uz^2)/s\), and \(C=b^2s^2-2bs(m+2n)+3n(m+n)\).
The following tests are exact.

* If \(snm(m+n)\ne0\), a rational secant incidence exists at \(z\)
  exactly when \(F(z)=0\) and \(C\ne0\).
  [General test](Dec30QCSecFull.lean)
* Suppose \(n,s\) are integers. Assume no prime \(p\equiv1\bmod3\)
  has \(p^3\mid n\). Then \(F(z)=0\) alone suffices.
  The hypotheses \(snm(m+n)\ne0\) may all be dropped if \(n\) is
  neither a rational cube nor twice a rational cube.
  [Normalized test](Dec30QCSecClean.lean)
* For any ordered integer triple \(X,Y,U\) of such a generic normalized level,
  set \(s=X+Y,\ l=X-Y\). The triple is a specialization of
  [the rational two-parameter quintic](Dec30QCSix.md) if and only if
  \(F\) has a rational root. At a root take scale \(\alpha=-1/z\)
  and parameter \(y=\alpha g\), using the unique recovered input sum \(g\).
  Indeed scaling the incidence by \(\alpha\) gives input third coordinate
  \(-1\). At level \(t=n\alpha^3\notin\{0,1,-1\}\) we have \(y\ne0\) and
  \(\alpha s\,\mathrm{den}(y,t)=486y^6t(1-t)\ne0\), so the defining
  denominator is automatically valid.
  [Unit scale](Dec30QCSecUnit.lean) · [Equivalence](Dec30QCSecChart.lean)

Removing split prime cubes preserves admissibility modulo nine, since
\(p^3\equiv\pm1\bmod9\). Any integral solution after removal scales back.
The exclusion of some roots is necessary for statements at every level.
For \(n=-46305,\ (s,l,U,z)=(-54,-20,21,42)\), the surface and \(F(z)=0\)
both hold with \(C=0\). There is no incidence at that \(z\).

## Why an actual incidence has nonzero coefficient

Write \(G,S,L\) for the [residuals](Dec30SecElim.lean). Suppose
\(G=S=C=0\). Here \(b\ne0\). Set
\[
 u=(bs-m-2n)/b,\qquad v=(u-g)g .
\]
Then
\[
 b^2u^2=m^2+mn+n^2,\qquad 3b=u^2-v,\qquad m-n=uv .
\]
The first equality gives \(u\ne0\). Substitution yields
\[
 u^6-2u^4v-8u^2v^2+27muv-27m^2=0.
\]
With \(r=(2g-u)/(3u),\ x=-u^3/m\), this becomes
\[
 2r^2(1-3r^2)x^2+(9r^2-1)x-4=0.
\]
The discriminant \((1-r^2)(1+15r^2)\) must be a rational square.
The descent below gives only \(r=0,x=-4\) and \(r^2=1,x=1\).
These force \(n=0\) and \(m+n=0\), respectively.
[Reduction](Dec30QCSecBranch.lean) · [Final substitution](Dec30QCBoxBranch.lean)

Conversely, when \(C\ne0\) the inverse in the original note gives
\(S=L=0\) from the surface and \(F=0\), and \(G=0\) if \(b\ne0\).
For \(b=0\) write \(H=m^2(s^3+3sl^2-4n)+4n^3\). Then
\[
 3H+12n(m+n)G+4(s^2+gs+g^2)S
    +s\big((m+2n)(s+2g)+3ml\big)L=0.
\]
This proves \(G=0\) here too. The input sum \(g\) is unique for
a fixed \(z\). [Recovery](Dec30QCSecFull.lean)

## Elementary descent on the quartic

If \(0<|r|<1\), write \(|r|=a/b\) in lowest terms. The two factors
\(b^2-a^2,\ b^2+15a^2\) have gcd dividing 16. Their product being a
square, they are both squares or both twice squares. In the latter
case put \(b^2=2w^2+a^2,\ q^2=w^2+8a^2\).
Then \(a,b\) are odd and \(w,q\) even. Even squares are 0 or 4
modulo 16, so their difference cannot equal \(8a^2\).
[Integer calculation](Dec30QCBoxOdd.lean) · [Quartic](Dec30QCBoxQuartic.lean)

It remains to exclude positive integer boxes
\[
 b^2=s^2+a^2,\qquad t^2=s^2+16a^2 .
\]
Choose minimal \(t\). We have \(s<b<s+a\), hence \(a>1\)
and \(t>8\). Write
\[
 d=b-s,\quad e=t+s,\quad c=b+t,\quad u=e/d>4.
\]
Then \((u+1)d=c,\ (u+16)a^2=ec\), so \(u(u+1)(u+16)\)
is a square. Write \(u=m/n\) with coprime positive integers.
The product \(nm(m+n)(m+16n)\) is square, and \(n\) is coprime
to the remaining factors. Thus \(n=h^2\). The gcd of \(m\) with
\((m+n)(m+16n)\) divides 16. If \(m=2j^2\), the product
\((2j^2+h^2)(j^2+8h^2)\) is square, impossible modulo 8 for odd
\(j\). For even \(j=2i\), \(h\) is odd and
\((8i^2+h^2)(i^2+2h^2)\) would be square, again impossible modulo 8.
Thus \(m\) is square. Now \(\gcd(m+n,m+16n)\mid15\).
Three cannot divide \(m+n\) by coprimality and the square residues.
Consequently, with positive rational \(x,y,z\) and \(k=1\) or \(5\),
\[
 u=x^2,\quad u+1=ky^2,\quad u+16=kz^2.
\]
[Square factors](Dec30QCBoxSquare.lean) · [Two-adic check](Dec30QCBoxTwo.lean)
· [Classes](Dec30QCBoxClass.lean)

Whenever \(w,w+1,w+16\) are positive rational squares and
\((w+16)D=N\) with positive integers \(D,N\), there is a box
with \(t'^2\le N\). Indeed, writing \(w=M/P\) in lowest terms,
\(M,P,M+P,M+16P\) are squares and \(M+16P\mid N\).
For \(k=1\) use \(w=u,\ D=d,\ N=e+16d<8t\).
[Height bound](Dec30QCBoxHeight.lean)

For \(k=5\) the integers \(cd=5(dy)^2,\ ce=5(az)^2\) are
both divisible by five, so \(5\mid c^2\) and \(5\mid c\).
We have \(5yza=cx\), \((5yz)^2-25x^2=(u-4)^2\).
Set \(w=4(c+5a)/(c-5a)>0\). Direct substitution gives
\[
 w=\left(\frac{10(yz+x)}{u-4}\right)^2,\quad
 w+1=\left(\frac{5(xz+4y)}{u-4}\right)^2,\quad
 w+16=\left(\frac{10(xy+z)}{u-4}\right)^2 .
\]
Use \(D=c/5-a,\ N=4(c-3a)<8t\). In either case
\(t'^2<8t<t^2\), contrary to minimality.
[Translation](Dec30QCBoxShift.lean) · [Descent](Dec30QCBoxStep.lean)

## Why rejected roots require a split prime cube

Assume \(C=F(z)=0\) on the surface. The polynomial identity
`back` in [the eliminant](Dec30SecElim.lean) forces the inverse
numerator \(A\) to vanish. Put \(v=U/z\). Eliminating \(b\) gives
\[
 n(2v+1)+mv(v+2)=0,\qquad
 9v(v+1)l=(1-v)(v+2)(2v+1)s.
\]
Squaring the second equation and using the surface gives
\[
 s^3(v+2)(v^2+v+1)^3
 =27n v^2(v+1)^3(2v^2-v+2).
\]
[Identities](Dec30QCSecNorm.lean)

Write \(v=a/b_0\) in lowest terms with \(b_0>0\), and set
\(D=a^2+ab_0+b_0^2,\ E=2D-3ab_0\).
Then
\[
 s^3(a+2b_0)D^3=27n a^2(a+b_0)^3 E.
\]
The values \(0,-1,1,-2,-1/2\) of \(v\) all violate the first
equation or the nonvanishing assumptions. Hence \(D>3\).
Coprimality gives \(9\nmid D\) since \(D=(a-b_0)^2+3ab_0\).
Choose a prime \(p\ne3\) dividing \(D\). It misses \(ab_0(a+b_0)E\),
so integrality of \(s,n\) forces \(p^3\mid n\).
As \(a/b_0\bmod p\) has order three, \(p\equiv1\bmod3\).
[Primitive norm](Dec30QCNormPrime.lean) · [Prime cube](Dec30QCNormCube.lean)
· [Clearing denominators](Dec30QCNormDisc.lean)

These tests concern a prescribed output. They leave existence of
integral outputs at a prescribed level open. The named Lean tests
and the example were checked with Lean 4.33.1 using only
`propext`, `Classical.choice` and `Quot.sound`.
