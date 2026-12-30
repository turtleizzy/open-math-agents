# Integral reciprocal slopes cover a set of density zero

All results here are formalized in Lean. The namespace is
`ThreeCubesResearch.Bridge.Reflect` and the main theorems are
`integral_zero` and `divisible_zero` in `Dec30CBReflectDirect.lean`.

* The positive integers \(n\) admitting a primitive row
  \(a+b+c=n,\ abc=d^3,\ d\ne0,\ d\mid a\)
  have natural density zero. No local cube assumption is needed.
* The positive integers \(n\) admitting a solution
  \(x^3+y^3+z^3=n\), \(yz\mid x^2\), have natural density zero.
  This includes arbitrary common factors and the two-cube case \(x=0\).

The variables can be permuted freely. Thus on a set of relative density one in
each admissible progression modulo nine, every solution must fail all three
divisibility tests. This places a limitation on a whole collection of
candidate starting conics. It does not obstruct arbitrary integral triples.

## Two integral reflections

Write \(k=a/d\). Cancelling \(d\ne0\) gives
\(a^2=k^3bc\), \(k\in\mathbb Z\setminus\{0\}\).
Primitivity implies \(\gcd(b,c)=\gcd(b,n)=\gcd(c,n)=1\).
Besides the swap \(b\leftrightarrow c\), use the involution
\[
 (a,b,c)\longmapsto(-a-k^3 b,\ b,\ c+2a+k^3 b).
\]
It preserves the equations and primitivity. The two possible values \(c,c'\)
satisfy \(cc'=(n-b)^2\). Minimize \(|b|+|c|\) and swap if necessary.
Then \(|b|\le |c|\le |n-b|\). The slightly weaker bound
\(|c|\le |n|+|b|\) suffices for all further estimates.

When \(|k|\ge2\), the conic gives \(8b^2\le a^2\), so
\(8|b|\le3|a|\le6|n|+6|b|\). For \(k=1\) use
\(2|a|\le |b+c|\). For \(k=-1\) use \(|b+c|=|c|-|b|\).
Thus one can take
\[
 |a|\le 8|n|,\qquad |b|\le3|n|,\qquad |c|\le4|n|.
\]
See `Dec30CBReflectDescent.lean`. The argument allows any extra
condition stable under both reflections.

## Counting without a fixed slope cutoff

For positive levels other than one, the indicated coprimalities force
\(b,c\ne0\). For level one the explicit row \((-1,1,1)\) suffices for
the upper bound. Squarefree decomposition gives
\[
 |k|=rsh^2,\quad |b|=rx^2,\quad |c|=sy^2,\quad
 |a|=r^2s^2 h^3xy
\]
with positive \(r,s,h,x,y\). Here \(r,s\) are coprime and squarefree.
For fixed \(r,s,h\) and \(n\le N\) the reduced bound and ordering imply
\[
 r^5s^3h^6x^4\le(8N)^2,\qquad sy^2\le 8N.
\]
These separate inequalities hold for the respective maxima of \(x,y\).
Multiplying the first by the square of the second bounds the number of
positive pairs. The three signs give at most eight possibilities per
pair. The resulting upper bound for the proportion of levels is
\[
 64\,r^{-5/4}s^{-5/4}h^{-3/2}.
\]
This is summable over all three indices, as proved in
`Dec30CBReflectHeights.lean`.

## An excluded progression for every fixed slope

Write \(\Delta=k^3(k^3-4)\). At any prime divisor of the level,
\(b\) is invertible and
\[
 (2c+(2-k^3)b)^2\equiv\Delta b^2\pmod p.
\]
For \(k=1\), \(\Delta=-3\). Otherwise
\(\Delta=(k^3-2)^2-4\) lies strictly between consecutive squares.
In each case a reduced residue class of primes makes \(\Delta\) a
nonsquare. For the positive case, remove a square factor. If the
remaining squarefree integer has an odd prime factor \(r\), impose a
quadratic nonresidue modulo \(r\) and \(1\) modulo four times the
remaining cofactor. Quadratic reciprocity gives the required sign.
The squarefree part \(2\) uses \(5\bmod 8\). Lifting the residue class
through the removed square factor keeps that factor invertible.
See `Dec30CBReflectExclude.lean`.

Primes in any such reduced progression have divergent reciprocal sum
by `Dec29ICNSectionMass.lean`. Avoiding them all gives density zero,
by taking a finite product of those primes with arbitrarily small
totient ratio. Each triple \(r,s,h\) permits at most two slopes.
Dominated convergence with the summable bound above yields density zero
for the union. A second application with majorant \(g^{-3}\) includes all
levels multiplied by any positive cube \(g^3\).
See `Dec30CBReflectLimit.lean`.

Finally a nonzero first coordinate with \(yz\mid x^2\) yields such a
primitive row after dividing by the common factor. For two cubes write
\(4n=h(h^2+3t^2)\) with \(h=|y+z|\), \(t=|y-z|\). At fixed \(h>0\)
the same prime exclusion works with \(-3h^2\), and
\(h^2(t+1)\le8N\) gives a summable bound \(8/h^2\). This completes
`Dec30CBReflectDirect.lean`.
