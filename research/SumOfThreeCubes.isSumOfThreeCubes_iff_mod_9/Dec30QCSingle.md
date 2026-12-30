# One shifted divisibility for the entire rational secant return

Take a nonzero rational input third coordinate \(z=b/c\) in lowest
terms, \(c>0\), and a cube-free integer \(n\equiv2,3,6,7\bmod9\).
Write \(B=b^3,\ N=nc^3\).
By [separating the denominators](Dec30QCRat.md), candidate input sums
are \(p/(dc)\), where \(p\mid B-N,\ 0<d\mid 8B^2+11BN+8N^2\),
and \(\gcd(p,bcd)=1\).

**Theorem.** Set \(v=(B-N)/p\) and \(t=(d^3v-2p^2)/(9bc)\).
Reject nonintegral \(t\). Compute
\[
\begin{aligned}
 J &= 9b^2t^2v-3pnc(p^2+6bct)-3n^2d^3c^4,\\
 Z &= 3pn(B+N),\qquad S=9pnc^2-9btv,\\
 M &= \begin{cases}8d & 2\mid b,\ 2\mid d,\\d&\text{otherwise}.\end{cases}
\end{aligned}
\]
Take any \(a\) with \(p^3a\equiv1\bmod M\). An integer output
exists at this input exactly when
\[
                  \boxed{MJ\mid Z-aSJ.}
\]
No additional divisibility checks on the output coordinates are needed.
The case \(d=1\) reduces to \(J\mid Z\).
When the test passes, \(w=Z/J\) and
\[
 x=d^2w-y,\qquad
 y=\frac{p(p^2+4bct)w-pnc^2+btv}{db^3},\qquad
 u=\frac{nc^2-(p^2+3bct)w}{b^2}.
\]
They give \(x^3+y^3+u^3=n\). The input restriction on \(d\) speeds
enumeration and follows from the test. The sufficient direction
requires only cube-freeness and the primitive input equations.

The exact equivalence before enumerating \(p,d\) is
[Seed.test_iff](Dec30QCSingleTest.lean). At fixed \(z\), the equivalence
to existence of an integral output is
[single_iff](Dec30QCSingleIff.lean). These statements concern one
rational secant family. Whether all hard levels admit such inputs
is left open.

## Necessity of the extra three

Start with the previous integer system and its \(k\).
If \(3\mid v\), then \(3\mid p\) by the level equation and therefore
\(B\equiv N\bmod9\) with \(3\nmid c\). This contradicts the hard residues.
From the equations one obtains
\[
 3dJy=k^3v^2+3p^2n(3p^2+5bck)-3nd^3(bckv-3pN).
\]
Thus \(3\mid k\), so write \(k=3t\).
[Data.centered and Data.k3](Dec30QCSingleThree.lean)

## Automatic cancellation of the powers of \(b\)

Assume only the primitive input equations
\(pv=B-N,\ d^3v=2p^2+9bct\) and the existence of an integer
\(w\) with \(Jw=Z\). Put \(L=bct\) and
\[
 P=p^4+3p^2L-3L^2-pBd^3.
\]
We have \(\gcd(b,cP)=1\) and the exact identity
\(pJ=3ncP+9b^5t^2\). Hence
\[
 n(cPw-p^2(B+N))=-3b^5t^2w.
\]
Every prime has valuation at most two in \(n\), so the fifth power
on the right implies \(b^3\mid D=cPw-p^2N\).
[Free.cancel](Dec30QCSingleCube.lean) · [Seed.remainder](Dec30QCSingleInput.lean)

Write \(U,Y\) for the numerators in the displayed formulas for
\(u,y\), respectively. Then
\[
\begin{aligned}
 cP U&=-(p^2+3L)D-N(3L^2+pBd^3),\\
 pcP Y&=p^2(p^2+4L)D+N(3L^3+pBd^3(p^2+L))+cPbtB.
\end{aligned}
\]
Coprimality now gives \(b^2\mid U,\ b^3\mid Y\).
[Seed.third and Seed.pair](Dec30QCSinglePair.lean)

## The final modulus

The input equations give \(3\nmid d\), \(\gcd(b,d)\mid2\).
If \(b,d\) are even, dividing \(2p^2+9bct=d^3v\) by two
gives \(\gcd(b/2,d)=1\). Thus when \(b^3\mid Y\),
the condition \(db^3\mid Y\) is equivalent to \(M\mid Y\).
In all cases \(M\mid4d^3,\ M\mid d^4\) and \(\gcd(M,3p)=1\).
[Seed.mod_iff](Dec30QCSingleMod.lean)

As \(9Y=p^3w-S+4d^3pvw\), this last condition is
\(w\equiv aS\bmod M\). Combining it with \(Jw=Z\) gives precisely
the boxed test. Conversely a quotient \(q=(Z-aSJ)/(MJ)\) yields
\(w=aS+Mq\), and the argument above gives all three integer outputs.
[Seed.realize and Data.test](Dec30QCSingleTest.lean)

The named theorems were checked using Lean 4.33.1 with only
`propext`, `Classical.choice` and `Quot.sound`.
After [the preceding files](Dec30QCRat.md), compile the following
in order, omitting the common `Dec30QC` prefix in this list.

```
SingleCube SingleThree SingleInput SinglePair SingleMod SingleTest SingleIff
```
