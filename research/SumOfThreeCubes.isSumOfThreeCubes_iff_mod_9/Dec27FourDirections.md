# One plane at a time for targets prime to three

Let \(n\equiv\pm1,\pm2\bmod9\). There exist primitive pairs \(u,v\)
with arbitrarily large \(|u|\), satisfying \(3v=1+u\), for which the following
binary equation has a solution \(k,l\in\mathbb Z_p\) for **every prime** \(p\).
The same pair \(u,v\) works at all primes.

\[
 \begin{split}
 A&=uv,\quad B=-(u-3v)(3u-v),\quad m=3u^2-2uv+3v^2,\\
 F(k,l)&=l^3+Ak((mk+3l)^2+3l^2)=n.
 \end{split}
\]

This is the [Lean theorem `supply`](Dec27FourSupply.lean). The real
equation is soluble by taking \(k=0\). Its integer counterpart remains open.
The [plane calculation](Dec26RSHesseLine.lean) gives

\[
 (x,y,z)=\big(kv(u+v)+l,\ ku(u+v)+l,\ -k(u-v)^2-l\big),\quad
 x^3+y^3+z^3=F(k,l).
\]

Thus [an integer solution suffices](Dec27FourLift.lean). These planes have a
built-in restriction which excludes some other admissible levels even locally,
as proved below.

## The common choice of the parameters

Change sign so that \(n\equiv -1,2\bmod9\). For any \(j\in\mathbb Z\) set
\[
 b=3(n+2),\qquad s=(1+21bnj)^3-b^3n,\qquad
 u=ns^3,\qquad v=(1+u)/3 .
\]
Indeed \(s\equiv1\bmod9\), and \(3v-u=1\). Also \(nb\ne0\),
so \(|u|\) is unbounded. If a prime divides \(s\) it cannot divide \(b\),
and \(n\) is a cube modulo that prime. These [scale identities](Dec27FourScale.lean)
also give \(s\equiv1\bmod p\) at every prime dividing \(n\).

The [diagonal identity](Dec26RSHesseLine.lean) reads
\[
  m F=A(mk+2l)^3-B l^3,\qquad 3B=8u-1,\quad 3m=8u^2+1.
\]

* If \(p\ne3\) divides \(n\), take \(l=0\). Dividing the resulting
  equation by \(n\) gives \(s^3 v m^2 k^3=1\). It has a simple root
  \(k=3\bmod p\), since \(3v=3m=1\bmod p\).
* Let \(p\ge11\) be prime to \(n\). When \(ABm=0\bmod p\), one of
  \(u,1+u,8u-1,8u^2+1\) vanishes. Then \(u\) is the cube of
  \(0,-1,4u,-2u\), respectively. If \(s\) is a unit divide this root by
  \(s\), otherwise use the scale identity. In either case \(n\) has a
  nonzero cube root which lifts with \(k=0\). In all other cases use
  [finite-field surjectivity and lifting](ResidualPadic.lean) on
  \(X^3-BA^2l^3=m n A^2\), then solve \(X=A(mk+2l)\).
  [Proof of both steps](Dec27FourLine.lean)
* Unit values at 2 and 5 are cubes. At 7, the noncube unit residues
  \(2,3,4,5\) give \(u=5,4,4,5\), respectively. The last diagonal
  equation has smooth roots \((X,l)=(0,1),(1,3),(3,1),(0,3)\)
  respectively. [Finite computation and all primes together](Dec27FourEvery.lean)
* At 3, use \(k=0\) if \(n\equiv-1\bmod9\). If \(n\equiv2\bmod9\)
  then \(u\equiv2\bmod9,\ v\equiv1\bmod3\). Both \(m,B\) are units
  and \(-B^2mn\equiv\pm1\bmod9\). Take a 3-adic cube root of
  \(-B^2mn\) and divide it by \(B\) to get \(l\). Then take
  \(k=-2l/m\). [Triadic proof](Dec27FourThree.lean)

## A restriction independent of parametrization

For the [integral lattice over the 3-adics](Dec27FourNine.lean),
\(9\mid F\) forces \(27\mid F\). More generally, for **any** integers
\(x,y,z\) satisfying
\[
 (x+y+2z)^2+8(x-y)^2=w^2
\]
for some integer \(w\), the same implication holds for the sum of their
cubes. Every plane above satisfies this square condition with \(w=mk\).

Write \(a=x+z,\ b=y+z,\ S=x+y+z\). Then
\(n=S^3-3ab(2S-a-b)\). If \(9\mid n\), then \(3\mid S\) and
\(ab(a+b)\equiv0\bmod3\). But
\(w^2=9(a^2+b^2)-14ab\equiv ab\bmod3\).
A nonzero square would force \(a=b\ne0\bmod3\), contradicting the
product congruence. Thus \(3\mid w\), so \(9\mid ab\), giving
\(27\mid n\). [Lean proof for the entire cone](Dec27FourSquare.lean)

For example \(9=1^3+2^3+0^3\). Its representations all lie outside
this cone. The obstruction concerns the extra square condition alone.
