# How often can a compatible triple be small?

For a signed integer \(n\), write \(F(X)=\sum X_i^3\) and
\([V,X]=\sum V_i X_i^2\). A row \(T\) assigns an integer triple to every
positive \(q\), with
\[
 q\mid r\ \Longrightarrow\ T(r)\equiv T(q)\bmod q,\qquad
 F(T(q))\equiv n\bmod q^2 .
\]
Use maximum norms. Call a row uniformly bounded at the square-root scale
if for some positive integer \(C\) and all \(b\ge1,\ j\ge0\),
\[
              \|T(2^j b)\|\le 2^j b\, C\lfloor\sqrt b\rfloor .       \tag{1}
\]
For an odd prime \(p\), \(b=p^h\), and \(K\ge1\), let
\[
 N_T(b,K,J)=\#\{J\le j<J+b^2:\ \|T(2^j b)\|\le2^j b K\}.
\]
The test at \(p\) is
\[
       \sup_{h,J\ge0,\ K\ge1}\frac{N_T(p^h,K,J)}{p^hK^2}=\infty .    \tag{2}
\]
Here \(h,J,K\) range over integers. Positive density in these intervals
with \(K=o(\sqrt b)\) suffices. The tests allow the successful indices
to be widely separated.

## Two characterizations

* The condition \(n\not\equiv4,5\bmod9\) is equivalent to the following.
  For every finite set of odd primes there is a row satisfying (1) and
  passing (2) at those primes.
* The existence of \(x,y,z\in\mathbb Z\) with \(x^3+y^3+z^3=n\) is
  equivalent to the existence of one row satisfying (1) and passing (2)
  at every odd prime. For this statement (1) can even be replaced by
  the single bound \(\|T(2^j)\|\le2^{j+\lfloor j/10^{13}\rfloor}\)
  for all sufficiently large \(j\).

The finite tests in Lean use the prime divisors of an arbitrary
positive \(m\). A finite subset of the interval witnesses the strict
inequality in the definition of [Many](Dec29DyadicCountRow.lean).
[Finite sets](Dec29DyadicCountMain.lean) ·
[All primes](Dec29DyadicCountCriterion.lean) ·
[Equivalence to the exact Formal Conjectures type](Dec29DyadicCountTarget.lean)

Passing from finite sets to one simultaneous row remains open. In
particular, (2) refers to arbitrarily large ratios. Success on one
family of rows indexed by the finite sets gives no such conclusion
for a limit of those rows.

## A counting bound for different local values

Suppose \(A\in\mathbb Z^3,\ D\ne0\), \(F(A)=nD^3\) and
\(DT(2^j)\equiv A\bmod 2^j\) for all \(j\).
Fix an odd prime \(p\), a coordinate \(i\), and \(r\) such that
\[
    p^r\nmid A_i-DT(p^r)_i,\qquad
    c_i=F(A)\prod_{k\ne i}(F(A)-A_k^3)\ne0 .
\]
Then, uniformly in \(h\ge r,\ J\ge0,\ K\ge1\), with \(b=p^h\),
\[
                     N_T(b,K,J)\ll_{A,D,p,r} b K^2.                 \tag{3}
\]
The omitted \(h<r\) give bounded ratios since \(N_T\le b^2\).

Put \(X_j=T(2^jb)\) and \(W_j=(A-DX_j)/2^j\in\mathbb Z^3\).
For a counted index \(\|W_j\|\ll bK\).
Expanding \(F(A-2^jW_j)=D^3F(X_j)\) gives
\(2^j\mid3[W_j,A]\). Except for an initial \(O(bK)\) indices,
the size bound forces \([W_j,A]=0\).
[Plane estimate](Dec29DyadicCountFit.lean)

If \(2^j\equiv2^k\bmod b\), then \(W_j\equiv W_k\bmod b\)
since all \(X_j\) agree modulo \(b\). Thus there are at most \(b\)
possible vector residues. For each, there are \(O(K)\) possible
values of each coordinate in the box. Two coordinates determine
the third by the exact plane equation, choosing a nonzero coordinate
of \(A\) to eliminate. This gives \(O(bK^2)\) distinct displacements.
[Projection](Dec29DyadicCountProjection.lean) ·
[Counting](Dec29DyadicCountPacked.lean)

To bound repetitions suppose \(W_j=W_k,\ j<k\), with both in the
plane. Set \(V=A-DX_j\). Then
\[
 (2^k-2^j)V=2^jD(X_j-X_k),\qquad b^2\mid3[X_j-X_k,X_j].
\]
The second relation follows from \(X_j\equiv X_k\bmod b\) and the
two cubic congruences modulo \(b^2\). Hence \(b^2\mid3(2^k-2^j)[V,X_j]\).
Using the [elimination identity](Dec29BlockEliminate.lean) with
\([V,A]=0\) gives
\[
                   b^2\mid 3(2^k-2^j)c_i V_i^5 .
\]
Here \(p^r\nmid V_i\) by compatibility. Lifting the exponent with
base \(2^{p-1}\) gives
\(v_p(2^k-2^j)\le v_p(2^{p-1}-1)+v_p(k-j)\).
Consequently
\[
                b^2\le 3|c_i|(2^{p-1}-1)p^{5r}(k-j).
\]
Only a bounded number of repetitions fit in the interval of length
\(b^2\). This proves (3).
[Collision](Dec29DyadicCountCollision.lean) · [Spacing](Dec29DyadicCountSpacing.lean) ·
[Full bound](Dec29DyadicCountBound.lean)

## Applying the bound

If there is no integer solution, the [dyadic argument](Dec29DyadicCountRational.lean)
under the weaker height hypothesis gives a rational center \(A/D\)
as above. Every \(c_i\ne0\), since \(F(A)=0\) or \(F(A)=A_k^3\)
would make \(n\) an integer cube. By (3), success at all odd primes
forces \(A\equiv DT(p^r)\bmod p^r\) for every odd prime power.
This already holds at 2. Hence \(D\) divides all the coordinates
of \(A\), giving the desired contradiction. Conversely a constant
row at an integer point passes every test.
[Matching the limits and cancelling the denominator](Dec29DyadicCountIntegral.lean)

For nonzero admissible \(n\), the [quadratic construction](Dec29QuadLift.md)
gives (1) with any prescribed primes avoided by \(D\). If \(p\nmid D\)
the height on \(2^jp^h\) is \(O(2^jp^h)\), so (2) holds by taking one
fixed \(K\) and all \(b^2\) indices. If \(p\mid D\) all coordinates
of \(A\) are units modulo \(p\), and \(c_i\ne0\) also follows from the
coprimalities in the construction. Thus (3) applies. The
[exceptional primes](Dec29DyadicCountPrime.lean) are exactly the
divisors of this chosen denominator. Zero has the constant zero row.
Finally any row already gives the modulus-nine obstruction at \(q=3\).
