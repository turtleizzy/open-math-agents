# A small relative error on a growing divisor

For every nonzero integer $n$, every positive integer $L$, and every
integer $B$, there exist integers $Y,d,X,Z$ such that
\[
 Y^3-n=d(X^2-XZ+Z^2),\qquad B<d,\qquad Ld<Y,\qquad
 L|X+Z-d|<d.
\]
[Lean statement and proof](Dec28RelativeAll.lean)

The normalization is by the divisor $d$. In fact the norm of the pair
can be much larger than $d^2$. The conclusion holds even for the two
excluded residues modulo nine. The equality $X+Z=d$ would imply
$n=Y^3+(-X)^3+(-Z)^3$ and is a separate requirement.

## Choosing a factor with coordinate sum two

In the [balanced construction](Dec28Balance.md) take
\[
 T=(1+3nv^3)+(1-3nv^3)\omega,\qquad m=|T|^2=1+27n^2v^6.
\]
The roots required in the construction are $q=-3nv^2$, $j=9nv^3$,
since $n-q^3=nm$, $j^2+3=3m$ and $m-3nv^3j=1$.
Only coprimality of $m$ with $CD(C^3+nD^3)$ is needed at this step.
[Lean verification](Dec28RelativeTwist.lean)

Use the unnormalized values $C_0=k^4+8nk$, $D_0=4(k^3-n)$.
The common positive scale cancels from the two strict inequalities
\[
 LC_0^2 < D_0^2 m,\qquad L|2D_0^3 m-C_0^3|<C_0^3.
\]
For fixed $k,v$, the inner progression in the parameter of the
balanced construction has $d\to\infty$ and
\[
 \frac{Y}{d}\to\frac{D_0^2m}{C_0^2},\qquad
 \frac{X+Z}{d}\to\frac{2D_0^3m}{C_0^3}.
\]
Hence the two inequalities suffice.
[Strict windows](Dec28RelativeNear.lean) · [Transfer](Dec28RelativeWindow.lean)

## Finding compatible values

Choose a quadratic $k(t)=at^2+bt+c$ with $a>0$ as in
[the split progression](Dec27CRTarget.lean). Thus $k(t)$ is coprime
to $n$ and the prime factors of $k(t)^3-n$ are all one modulo three.
Translate the variable so $c>80(|n|+2)$. The integer polynomial
\[
 F(t)=C_0D_0(C_0^3+nD_0^3)
\]
then satisfies $F(0)\ne0$.
[Nonvanishing](Dec28RelativeGuard.lean) · [Translation](Dec28RelativeGrowth.lean)

Take a prime $p$ avoiding $27nF(0)$. Choose positive $u,w$ with
$u\equiv0,\ w\equiv1\bmod p$ such that
\[
 L|3456 n^2 w^6-a^3 u^6|<a^3u^6.
\]
The ratios $u/w$ with these residues can approximate any positive
real number. The [power window lemma](Dec28RelativeRatio.lean)
implements the choice directly.

Set $t=ui$, $v=wi$. The first inequality in $C_0,D_0,m$ compares
degrees 16 and 18 and holds eventually. In the second, the two
degree-24 terms $2D_0^3m,C_0^3$ have leading coefficients
$(au^2)^9\cdot3456n^2w^6$ and $(au^2)^9\cdot a^3u^6$.
The strict window carries over to all sufficiently large $i$.
[Leading terms](Dec28RelativeMoving.lean)

Finally, modulo $p$ the polynomial $F(ui)$ becomes the nonzero
constant $F(0)$ and $m=1+27n^2w^6i^6$ retains degree six.
Their Sylvester resultant $J$ is therefore nonzero, even with the
original degree bound on $F$. The resultant identity shows that
every common divisor of the two values divides $J$. For any
multiple $i$ of $J$ we have $m\equiv1\bmod J$, so the two values
are coprime. Take such an $i$ sufficiently large and then take a
sufficiently large term of the inner progression.
[Resultant identity](Dec28RelativeResultant.lean) ·
[Simultaneous choice](Dec28RelativeDilate.lean)
