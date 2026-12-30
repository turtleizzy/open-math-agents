# A finite block criterion using primes shared by entries

There is one strictly increasing sequence of primes
\(p_i=f(i+1)\equiv1\bmod3\) with the following properties
**at every signed integer** \(n\). Write
\[
 L(H)=\lfloor\log_2 H\rfloor,\qquad
 b(H)=H(L(H)+1)(L(H)+2)(L(H)+3)\qquad(H\ge1).
\]
For a [primitive row](Dec30NXToric.md) at level \(m\)
\[
 A+B+C=m,\qquad ABC=D^3,\qquad D\ne0
\]
put \(G=\gcd(|AB|,|BC|,|CA|)\). Say a row passes a test on \(A,B\)
at \(p\) if there is a common multiplier making both entries nonzero
cubes modulo \(p\).

**Finite criterion.** [WT.window_iff](Dec30WTWindow.lean) gives
that \(n\) is a sum of three integer cubes precisely if it is a sum
of two cubes, or \(n=g^3m\) for a positive integer \(g\) and there
is a primitive row at \(m\) passing the \(t\) consecutive tests
on \(A,B\) from \(p_k\) through \(p_{k+t-1}\) for some \(k,t\ge0\)
with
\[
                             9\cdot2^k b(G)<3^t.                  \tag{1}
\]
This bounds the shared factors. No bound on the full coordinate
height or on \(|D|\) is assumed.

**Supply.** For each nonzero admissible \(n\) there is a starting
index \(k\) such that for every \(t\) one has a grid of primitive
rows at \(n\) passing this block, with \(A,C\) the tested entries.
One can exclude the trivial class from this entire grid.
[WT.combined](Dec30WTSupply.lean) includes this statement and the
exact remaining implication using the pinned three-cube predicate.
The grids excluding the trivial class necessarily violate (1),
including at represented levels. Producing a row in the required
range, subject to the two alternatives above, remains open.

## A weighted estimate for all intervals

Assign a positive cost \(W(m)\) to each integer that is a rational
noncube, with every finite sum at most \(C\), where \(C>0\).
There is a [universal sequence](Dec30Monitor.md) such that if a
noncube \(m\) is a cube modulo each of \(t\) consecutive primes
starting at index \(k\), then
\[
                             3^t W(m)\le9C\,2^k.                  \tag{2}
\]
To prove this [estimate](Dec30WTThrough.lean) start \(E_0=W\),
and write \(s_j=2^{-j}\). At step \(j\) choose a prime satisfying
the universal period and congruence conditions, with
\[
        E_{j+1}(m)=3 E_j(m)\,\mathbf1_{m\text{ cube mod }p_j}
                         +s_j W(m).
\]
Maintain \(E_j\ge s_jW\) and total mass at most \((9-8s_j)C\).
Indeed, take a finite subset within \(s_j C\) of the supremum of
the current finite sums. Use [weighted detection](Dec30AP.md)
to keep at most a third of its weight. The [tail](Dec30WTTrim.lean)
contributes at most \(3s_j C\) after tripling, and the new term adds
at most \(s_j C\). This proves the next [bound](Dec30WTBalance.lean).
Consecutive successes increase a cost at least threefold each time.
In particular (2) forces each noncube to fail arbitrarily late.

## Cost of a label

For each such signed label \(m\), minimize \(xy\) over positive
integers satisfying \(|m|=xy^2\). Use \(W(m)=1/b(xy)\) at the
minimum. Distinct absolute values have distinct minimizing pairs.
In the box \(2^i\le x<2^{i+1},\,2^j\le y<2^{j+1}\), the
[total cost](Dec30WTBox.lean) for one sign is at most
\[
                \frac1{(i+j+1)(i+j+2)(i+j+3)}.
\]
The [double sum](Dec30WTDyadic.lean) is at most \(1/2\) by
telescoping twice. Thus [both signs](Dec30WTPrice.lean) fit \(C=1\).

## From a row to a label

Let \(R\) be the product of all primes at which \(AB^2\) has
valuation nonzero modulo three. Then \(R\mid |D|\) and
\(R\mid G\) by [the row equation](Dec30WTOverlap.lean).
Indeed a prime appearing in only one of \(A,B,C\) has valuation
a multiple of three there. Write \(AB^2=r z^3\) with
\(r=xy^2\), \(xy=R\) by [removing cubes](Dec30WTSupport.lean).
Every successful common multiplier test on \(A,B\) makes \(r\)
a unit cube modulo that prime.

If \(A/B\) is a noncube, then \(r\) is a noncube.
[Applying (2)](Dec30WTMatches.lean) gives
\(3^t\le9\cdot2^k b(R)\le9\cdot2^k b(G)\).
Thus (1) forces the rational cube condition. Primitivity then gives
integer cubes. Conversely a primitive solution with nonzero
coordinates passes a full tail of tests on its cubed entries, so
one can take \(t\) large enough for (1).
