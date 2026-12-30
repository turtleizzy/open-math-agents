# An elementary common-pole obstruction on a finite set of primes

Write \(F(X)=\sum X_i^3\), \(J(X)=(X_i^2)_i\) and use maximum norm.
A [row](Dec30HA.md) \(T\) is compatible under divisibility with
\(F(T(q))\equiv n\bmod q^2\). A [hit](Dec30LCHit.lean) at \(q\)
is any integer triple \(X\) satisfying the same squared congruence
and \(X\equiv T(q)\bmod q\).

## Theorems in Lean

Let \(n\) be a noncube and take a nonempty finite list of rows.
Fix a positive integer \(M\) and a prime \(p\). Each row can have
its own rational center \(A/D\). Assume
\[
 D\ne0,\quad F(A)=nD^3,\quad p\mid D,\quad p\nmid A_l
 \ \text{for some }l,\qquad
 DT(g)\equiv A\bmod g\quad((g,M)=1).
\]
All local choices at \(p\) are allowed. In the
[lower bounds](Dec30HAPortMany.lean), *every* hit of *every* row at
the selected moduli \(q\) satisfies \(\|X\|^3\gg q^4\).

* There is a fixed integer \(H>0\) such that for **every**
  sufficiently large power \(Q\) of \(p\), one can take \(q=gQ^2\)
  with \(Q/(2H)\le g\le Q\), \((g,M)=1\), and \(g\mid H^j\) for
  some \(j\). Thus a fixed finite set of primes suffices.
* For any positive integer \(r\), choose new constants \(C,H>0\).
  At every \(Q=(p^e)^{r+1}>C\), one gets
  \(\lfloor (p^e)^r/(2MH)\rfloor\) **distinct** such moduli
  without the restriction on the prime factors of \(g\). Each
  satisfies \(Q^3\le 2Hq,\ q\le Q^3,\ q^4\le C^3\|X\|^3\).

The second statement implies \(\gg X^{1/3-\epsilon}\) failures
up to \(X\) for any fixed \(\epsilon>0\), by choosing \(r\) large
and \(Q^3\) the largest permitted scale below \(X\).
[The inverse-sum argument on paper](Dec30SCritPair.md) gives
exponent \(1/3\). The finite support assertion is specific to
the grid approach here.

For an admissible \(n\) without an integral representation, the
[matching pair](Dec30HAPortPair.lean) satisfies the hypotheses
simultaneously for each \(p\mid d\), with \(M=d\) the squarefree
exceptional denominator in [the upper bound](Dec30HAChord.md).
A nonzero integer cube is represented, as is zero. Hence the
noncube restriction holds in this application. The lower bounds
exclude a uniform improvement to \(o(q^{4/3})\) for this pair.
They allow a bound by a multiple of \(q^{4/3}\).

## A short linear reading on one slice

Put \(B=Q^2\), fix one row, let \(U=T(B)\) and \(W=A-DU\).
For \(q=gB,\ (g,M)=1\), seek an integer label \(z(X)\) for hits
satisfying
\[
 z(X)\ne0,\qquad g\mid z(X),\qquad |z(X)|\ll Q(1+\|X\|),
\]
\[
 z(X)\ne z(Y)\quad\Longrightarrow\quad
              q\min(g,Q)\ll\|X\|+\|Y\|.
\]
All constants are independent of \(Q,g\).

Write \(Y-X=qV\). Taylor expansion gives \(q\mid 3J(X)\cdot V\).
In particular \(g\mid 3J(A)\cdot V\) and \(B\mid 3J(U)\cdot V\).
If \(J(A)\cdot V\ne0\), then \(g\ll\|V\|\). If
\(B\nmid J(A)\cdot W\), use \(z(X)=J(A)\cdot(A-DX)\), and all
the conditions follow.

In the other case write \(l,j,k\) for a cyclic ordering with
\(p\nmid A_l\), and put
\[
 R=A_l^2 J(U)-U_l^2 J(A),\qquad
 c=F(A)(F(A)-A_j^3)(F(A)-A_k^3).
\]
Then \(R_l=0\) and \(c\ne0\), since otherwise \(n\) would be
a rational cube. The [moment identity](Dec30HAPortMoment.lean)
gives the following cancellation for every integer \(a\).
\[
           B\mid a R\cdot W\quad\Longrightarrow\quad B\mid ac .
\]
Indeed \(B\mid aJ(U)\cdot W\) since \(A_l\) is a unit.
The cubic identities imply divisibility by \(B\) of all three
moments \(aJ(A)\cdot W,\ aJ(W)\cdot A,\ aF(W)\).
The [fifth-power identity](Dec29BlockCoefficient.lean) gives
\(B\mid ac W_l^5\), and \(W_l\) is a unit.

Pigeonhole on \(\{0,\ldots,Q\}^2\) to obtain a nonzero pair
\((x,y)\) of norm at most \(Q\) with \(B\mid xR_k-yR_j\).
Use \(L(V)=xV_j+yV_k,\ z(X)=L(A-DX)\).
If \(B\mid L(W)\), both \(xR\cdot W\) and \(yR\cdot W\) vanish
modulo \(B\). Cancellation forces \(B\mid cx,cy\), impossible
for \(Q>|c|\). Since \(X\equiv U\bmod B\), this proves nonvanishing.

Suppose now \(J(A)\cdot V=0\). We have \(B\mid 3R\cdot V\).
By the [two-dimensional determinant identity](Dec30HAPortReading.lean),
\(B\mid 3L(V)R\cdot W\), so \(B\mid 3cL(V)\).
When the labels differ, \(L(V)\ne0\). Consequently
\(Q^2\le 6|c|Q\|V\|\). This proves
[the separation estimate](Dec30HAPortCenter.lean) in all cases.

## More than two coprime slices

The [strengthened crossing lemma](Dec30HAGridSlice.lean) says that
some color \(i\) has a common label at **every** slice perpendicular
to axis \(i\). To see this, give each cell a new tag. For every
index below its own coordinate in the color direction, record
whether that slice is missing the cell's color and label.
Touching cells of a common color have equal tags. A newly considered
index is occupied by one of the two cells. The
[opposite-face crossing](Dec30HAGrid.md) applied to the enlarged
label forces the missing-slice record to be empty.

On a grid \(x_i\in\{0,\ldots,kL\}\) with \(m\) colors, replace each
coordinate by the \(k\) coordinates
\[
                 \min(L,\max(0,x_i-jL)),\quad 0\le j<k .
\]
Use one [corner block](Dec30HAGridBlock.lean) in these \(km\)
coordinates with pairwise distinct primes avoiding \(M\). Put
\(K=2^L\). All block moduli \(b_x\) and common divisors for
touching cells lie in \([K/H,K]\), for a fixed \(H\).
The [slices](Dec30HAGridMulti.lean) at \(0,L,\ldots,kL\) in
any direction give pairwise coprime block moduli.
This also yields a [finite recovery criterion](Dec30HAGridMany.lean)
for arbitrary rows, using \(k+1\) coprime moduli in place of two.

## Forcing a failure

Choose \(a\) coprime to \(M\), and \(K\) the largest dyadic power
with \(aK\le Q\). Take \(g_x=ab_x\). All \(g_x\) and their
corresponding common divisors have size comparable to \(Q\).
If every vertex has a hit of size \(<\eta Q^4\), color by its row
and label by the reading above. At touching cells of one color the
hits descend to their common modulus. Their labels coincide for
sufficiently small \(\eta\). The common label from the crossing
is a nonzero integer divisible by all \(k+1\) coprime blocks. Thus
\[
            (K/H)^{k+1}\le |z|\ll Q(1+\eta Q^4).
\]
The [explicit constants](Dec30HAPortEscape.lean) give a
contradiction whenever \(Q\le K^s,\ k+1=5s\), for sufficiently
large \(Q\). All auxiliary primes divide \(H\). For the finite
support conclusion take \(a=1,\ s=2\).

Finally let \(S=p^e,\ Q=S^{r+1}\), and take \(s=r+1\).
Use the [same grid](Dec30HAPortPacket.lean) for
\[
 a=1+MHj,\qquad 0\le j<\lfloor S^r/(2MH)\rfloor .
\]
Then \(K\ge S\), and each failure has \(g=ab\) with \(b\) supported
on \(H\). Since \((a,H)=1\), the factor \(a\) can be recovered
from \(g\), proving [distinctness](Dec30HAPortCount.lean).
