# Restrictions from a tangent norm

Write \(E=\mathbf Z[\omega]\), \(\omega^2+\omega+1=0\),
\(J=1+2\omega\) so \(J^2=-3\).
For \(C=r+s\omega\), let \(I(C)=s\), \(Q(C)=r^2-rs+s^2\).

## Two integral consequences

For integers \(a,b,d\) set \(u=a-b\). Then
\[
 u(ab-1)=d^3
 \quad\Longrightarrow\quad
 \begin{cases}
 u\equiv\pm1\bmod9 & (3\nmid u),\\
 d\equiv u\bmod9   & (3\parallel u).
 \end{cases}
\]
There is no primitivity hypothesis. The first restriction cannot be
recovered from a calculation over \(\mathbf Z_3\) alone. For any unit
\(u\) there, take \(a=b+u\), \(b\equiv0\), \(d=-u\bmod3\), then lift
in \(b\) by the nonzero derivative \(u(2b+u)\bmod3\).
The [fixed pair-sum application](Dec30NXForbidden.md) gives an
obstruction over the integers even with solutions over every local ring.

For integers \(h,k\) with \(3\nmid h\), \(3\mid h+k\), put
\(\Delta=h(h^3+4k^3)\). Every integral solution of
\(x^2-\Delta y^2=1\) satisfies
\[
     9\mid y\quad\text{or}\quad
     2h^2y\equiv\pm1,\quad x\equiv\pm h^2y\pmod 9
\]
with the second pair of congruences simultaneous and signs independent.
Indeed, take \(a=x+h^2y,\ b=x-h^2y,\ d=2hky\).
Here \(u=2h^2y\). The case \(3\parallel y\) would force
\(2hy(k-h)\equiv0\bmod9\), impossible. For a unit \(y\) the congruence
for \(u\) gives \(x^2\equiv(h^2y)^2\bmod9\) using \(9\mid h^3+k^3\).

## Cubic reciprocity

Say \(n,C\) are good if \(n\) is a cube modulo \(Q(C)\),
\(\gcd(n,Q(C))=1,\ 3\nmid Q(C)\), and \(p\mid I(C)\) at every
prime \(p\mid n\). The last condition makes \(C\) real modulo \(p\).
We claim
\[
  3\nmid I(C)\ \Longrightarrow\ n\equiv\pm1\bmod9,\qquad
  3\parallel n\ \Longrightarrow\ 9\mid I(C).
\]
We use [primary cubic reciprocity](Dec26PrimaryReciprocity.lean)
in its [rational form](Dec26TripleReciprocity.lean). For every
\(D\in E\) with \(Q(D)=Q(C)\) and \(3\mid I(D)\), the product of
the local cubic values for \(D\) over the prime factors of \(|n|\),
counted with multiplicity, is 1. This follows because \(|n|\) is
a cube at every prime factor of \(Q(D)\).

Suppose \(3\nmid I(C)\). Then \(3\nmid n\).
Either \(r-s\equiv0\) or \(r\equiv0\bmod3\) since \(r+s\)
is a unit at 3. In the second case replace \(C\) by \(\bar C\).
Now \(D=\omega C\) has \(3\mid I(D)\). At each \(p\mid n\)
the real unit \(C\bmod p\) contributes 1. The factor \(\omega\)
has value \(\omega^{e(p)}\), \(e(p)=(p^2-1)/3\). For split \(p\)
this uses \(e(p)\equiv-(p-1)/3\bmod3\), for inert \(p\) it is the
defining exponent. Thus \(\sum_{p\mid n}v_p(n)e(p)\equiv0\bmod3\).
Multiplying the congruences \(p^2=1+3e(p)\) gives \(n^2\equiv1\bmod9\).
If instead \(3\parallel n\), then \(3\mid I(C)\) and we take \(D=C\).
At every \(p\ne3\) the contribution is 1, so the single ramified
value is 1, forcing \(9\mid I(C)\) by the supplementary law.

The same conclusions hold if the coprimality and cube hypotheses
are replaced by \(n(Q(C)-1)=t^3\) for an integer \(t\).
For any prime \(p\mid\gcd(n,Q(C))\), \(p\mid t,\ p^3\mid n\).
Divide \(n\) by \(p^3\) and \(t\) by \(p\), repeating until the
remaining coefficient \(m\) is coprime to \(Q(C)\) and thus good.
Here \(n\ne0\) in the cases of interest. With \(n=mz^3,\ 3\nmid z\),
both conclusions transfer to \(n\).

## The tangent identity

Take
\[
 C=(a+d)+(u+2d)\omega=\frac{a+b+J(u+2d)}2 .
\]
The equation \(u(ab-1)=d^3\) gives \(u(Q(C)-1)=(d+u)^3\), and
every prime dividing \(u\) divides \(d\), hence divides \(I(C)\).
The condition \(3\nmid Q(C)\) means \(3\nmid a+b\).
For a unit \(u\) with \(3\nmid a+b\), one of \(a,b\) vanishes
modulo 3 and \(d\equiv-u\bmod3\), so \(I(C)\) is a unit too.
When \(3\mid a+b\) and \(u\) is a unit, the equation gives
\(4d^3\equiv-u^3-4u\bmod9\). Reducing modulo 3 fixes \(d\bmod3\)
and consequently \(d^3\bmod9\), giving \(u\equiv\pm1\bmod9\).
For \(3\parallel u\), \(3\mid d\) forces \(3\nmid a+b\).
Now \(9\mid u+2d\), giving \(d\equiv u\bmod9\).

In the Pell application the same tangent becomes
\(C=x+Jh(h+2k)y\), with \(Q(C)=1+4h(h+k)^3y^2\).
The pair \(2h^2y,C\) is already good.

## Formal coverage

All stated implications for good pairs, the tangent and the Pell
equation are checked in Lean 4.33.1 in the namespace
`ThreeCubesResearch.NX.Tangent` with the standard axioms only.
The argument uses [QRoot](Dec30NXQRoot.lean), [QProd](Dec30NXQProd.lean),
[QData](Dec30NXQData.lean), [QTame](Dec30NXQTame.lean),
[QWild](Dec30NXQWild.lean), [QDisc](Dec30NXQDisc.lean),
[QPell](Dec30NXQPell.lean), [QNear](Dec30NXQNear.lean),
[QOpen](Dec30NXQOpen.lean) and [QSurface](Dec30NXQSurface.lean).
The last file gives `unit` and `once`. The Pell results are
`pell` and `pell_sign` in QPell, using the direct good pair.
