# The row can differ from its center at only one prime

Let \(T\) be a [centered row](Dec30Axes.md) of noncube level \(n\).
Suppose \(\|T(q)\|^b\le C q^{a+b}\) for all sufficiently large
positive integers \(q\), where \(a,b\) are natural numbers with
\(5a<2b\). Write \(A/D\) for the center and \(E\) for its progression
step. We say a prime \(p\) is **active** if for some \(h\ge1\)
\[
                      A\not\equiv DT(p^h)\pmod {p^h}.
\]

**Theorem.** [At most one prime is active](Dec30SupportUnique.lean).
This includes the primes of \(E\) which do not divide \(D\).
No reduction of the center is needed for this assertion.

If the center is reduced and nonintegral, then
\(|D|=p^j,\ j>0\), for the unique active prime \(p\).
For every \(q\) prime to \(p\) and every positive multiple \(m\)
of \(q\),
\[
                            DT(m)\equiv A\bmod q .
\]
In particular [the step \(E\) can be replaced by \(p\)](Dec30SupportStep.lean)
with the same row, center and bounds.

[The target module](Dec30SupportTarget.lean) states the remaining case
in Lean. For any fixed \(a,b\) as above, existence of a centered row
at that rate is equivalent to either an integral representation or
a noncube row at the same rate with prime step \(p\), denominator
of absolute value \(p^j>1\), first coordinate of \(A\) a unit at
\(p\), and failure of [balance](Dec30Ladder.md) at that prime.
The two alternatives are not asserted to be disjoint. The file also
checks the conditional exponent reduction against the type of the
original signed conjecture. It does not rule out the exceptional row
or supply the required general construction.

## A coordinate which detects both primes

Every active prime divides \(E\), by [agreement away from the
progression step](Dec30SupportActive.lean).
Write \(J(X)=(X_i^2)_i\) and \([V,X]=V\cdot J(X)\).
Applying the [short gradient test](Dec30LadderPin.lean)
at \((1+EB)B\) to \(B J(A)\) gives
\[
                 [A-DT((1+EB)B), A]=0
\]
for all sufficiently large \(B\).
[Dropping to each prime power](Dec30SupportTangent.lean)
shows that the following three quantities sum to zero modulo \(p^h\)
for every \(h\).
\[
                         (A_i-DT(p^h)_i)A_i^2 .
\]

At an active prime at least two of the three quantities are nonzero
at some precision. If all vanish at every precision, we can
[cancel the fixed \(A_i^2\)](Dec30SupportSilent.lean)
by using extra precision whenever \(A_i\ne0\).
At most one \(A_i\) can vanish since \(n\) is a noncube.
For a zero coordinate use the cube equation at \(p^{3h}\).
After removing the two agreeing cubes it gives
\(p^{3h}\mid(DT(p^{3h})_i)^3\), hence agreement modulo \(p^h\)
[also in this coordinate](Dec30SupportZero.lean).
This contradicts activity. The zero sum excludes just one
nonvanishing weighted discrepancy.

So for two active primes \(p,\ell\) we can
[choose a common coordinate](Dec30SupportBoth.lean), say zero,
with \(A_0\ne0\) and discrepancy nonzero at some precision at each.
Choose the detecting powers \(p^i,\ell^j\) and set \(M=p^i\ell^j\).

## Absorbing the losses

Take \(B\) supported on \(p,\ell\), let \(X=T((1+EB)B)\), and write
\(\delta=A_0-DX_0\). By compatibility, if \(p^i\mid B\)
then \(p^i\nmid\delta\), and likewise for \(\ell^j\).
Thus \(\gcd(B,\delta)\mid M\), and
[there is a multiplier](Dec30SupportFactor.lean) \(u\) with
\(u\delta\equiv M\bmod B\).

Replace \(A,D\) by \(HA,HD\) with \(H=A_0 M\ne0\).
The center as a rational point and the progression properties are
unchanged. Let \(C(A)=F(A)(F(A)-A_1^3)(F(A)-A_2^3)\), so
\(C(HA)=H^9 C(A)\). We need
\[
 B\mid t(HA_0)^2[H(A-DX),X]\quad\Longrightarrow\quad
 B\mid t C(HA).
\]
The left side is \(B\mid tH^3A_0^2[A-DX,X]\).
[Elimination](Dec29BlockEliminate.lean) at the original center
gives \(B\mid tH^3A_0^2 C(A)\delta^5\).
Multiplying by \(u^5\) replaces \(\delta^5\) by \(M^5\).
Multiplication by \(A_0^4M\) proves
[the claimed implication](Dec30SupportCut.lean).

This is precisely the divisibility needed for the
[projection argument](Dec30SupportProject.lean) and
[the mixed-modulus test](Dec30SupportTest.lean).
The [grid proof](Dec30AxesGrid.md) and
[interpolation](Dec30Axes.md) now apply to the scaled center.
Their [arithmetic inputs](Dec30AxesInput.lean) are separated from
the two-prime argument to allow this use.
They give a contradiction. Finally, every prime in a reduced
denominator is active. For moduli away from the unique active
prime, combine the individual prime powers to get the asserted
agreement at all multiples.
