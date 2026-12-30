# A local cubic gap over every ramification index

Let \(\mathcal O\) be a characteristic-zero complete discrete
valuation ring with uniformizer \(\varpi\), residue field \(k\)
of characteristic three and \(3=w\varpi^e\) for a unit \(w\).
Put \(A=\mathcal O[[t]]\). Bars denote coefficientwise reduction
to \(k[[t]]\). No bound on \(e\) is needed.

**Gap theorem.** Suppose \(X,Y\in A\), \(\bar Y\ne0\), and
\[
               X^3-Y^2=\varpi^{r}\mu
       \qquad(r>3e,\ \mu\in A^\times).
\]
Then \(\bar Y(0)\ne0\).

**Application.** Suppose formal or polynomial coordinates \(x,y,z\)
over a finite extension of \(\mathbb Q_3\) satisfy
\[
             x^3+y^3+z^3=3N
\]
and are integral at zero. Take any rational weight \(\rho\) at
which the three Gauss minima exist and \(N\) is integral. Suppose
\(U=x+y\) is integral at this weight with \(U(0)\) a unit. Then
\[
                    v_\rho((x-y)/2)\ \ge -2.
\]
Indeed, substitute a scalar of valuation \(\rho\) times \(t\)
for the parameter, extending the coefficients as necessary.
If \(D=(x-y)/2\) has valuation \(-k<-2\), then \(U\) is a
unit of \(A\) and
\[
        (-z/U)^3=3(D/U)^2+1/4-3N/U^3.
\]
Take a constant \(\alpha\) of valuation \((2k-1)/3\) in a
sufficiently large finite extension. Put \(X=-\alpha z/U\) and
\(Y=\sqrt{3\alpha^3}\,D/U\). These belong to \(A\), with \(\bar Y\)
nonzero and vanishing at zero. But \(X^3-Y^2\) is a unit times a
scalar of valuation \(2k-1>3\), contradicting the theorem.

In particular, for an integral point of the type in
[the degree argument](Dec29WildNine.md), the pair with opposite
leading terms cannot grow past this bound on any disc where
its sum remains integral. This holds for rational weights of
arbitrary denominator. At integral positive weights the boundary
case is also excluded by the [constant quotient theorem](Dec29FXWildTwo.md).

## Approximation of two cubes

Here is the key assertion. For \(a,b\in A\) primitive modulo
\(\varpi\) and \(u,v\in A^\times\), suppose
\[
             u a^3-v b^3=\varpi^\ell h,\qquad 2\ell>3e.
\]
Then \(\bar b^2\mid\bar h\). In particular if \(h\) is a unit
then \(\bar b\) must be a unit.

Start with \(a=bc+\varpi^i d\) at \(i=0\) with \(c=0\).
We improve this approximation up to \(i=\ell-e\). Whenever
\(i>0\), \(\bar c\) is a unit. In fact \(\bar a,\bar b\)
have equal finite order in \(t\) by the equation modulo
\(\varpi\), and \(\bar a=\bar b\bar c\).

Set \(j=\min(3i,e+i)\). Expanding,
\[
\varpi^\ell h=(uc^3-v)b^3+
  u\big(\varpi^{e+i}w c^2 b^2 d+
        \varpi^{e+2i}w c b d^2+\varpi^{3i}d^3\big).
\]
For \(i\le\ell-e\), primitivity of \(b\) shows that
\(\varpi^j\mid uc^3-v\). If \(i<\ell-e\) then \(j<\ell\).
Divide by \(\varpi^j\) and reduce. The three possibilities are

* \(2i<e\), giving \(\bar b^3\mid\bar d^3\).
* \(2i=e\), giving
  \(\bar b^3\mid\bar d^3+\bar w\bar c^2\bar b^2\bar d\).
* \(2i>e\), giving
  \(\bar b^3\mid\bar w\bar c^2\bar b^2\bar d\).

Each implies \(\bar b\mid\bar d\). In the middle case, if
\(\bar d\) had strictly smaller order than \(\bar b\), its cube
would be the unique term of least order. Lifting the divisibility
improves the approximation by one. At \(i=\ell-e\) we have
\(j=e+i=\ell<3i\). Division and reduction now give
\(\bar b^2\mid\bar h\), as desired.

## Proof of the gap theorem

After a finite extension making the ramification index larger if
needed, \(r=2\ell\) is even and \(-\mu=\nu^2\) in \(A\). For
the square root first adjoin a square root of the constant term
and use that two is a unit for the remaining coefficients.
The strict inequality \(2\ell>3e\) persists.
Factor
\[
           X^3=(Y+\varpi^\ell\nu)(Y-\varpi^\ell\nu).
\]
The factors are coprime in the factorial ring \(A\). Indeed, any
common prime would divide their difference \(2\varpi^\ell\nu\),
hence be associated to \(\varpi\), impossible by \(\bar Y\ne0\).
Thus they are cubes up to units \(ua^3,vb^3\) respectively.
Their difference and the assertion just proved give
\(\bar b^2\mid2\bar\nu\). Consequently \(\bar Y=\bar v\bar b^3\)
is a unit. This proves the gap theorem.

The argument alone gives no conclusion where \(U\) has negative
Gauss valuation, or for isolated integer points.

## Lean scope

The [first reduction step](Dec29FXWildGapStep.lean),
[two valuation ranges](Dec29FXWildGapApprox.lean) and
[approximation and factorization](Dec29FXWildGap.lean)
prove the assertion for differences of cubes and the split form
of the gap theorem in the stated abstract ring hypotheses.
The [power series specialization](Dec29FXWildGapSeries.lean)
proves `Reduction.series_gap` over a principal ideal domain
with prime \(\varpi\), \(3=w\varpi^e\) and reduction to a field.
It assumes the right side is \(-\varpi^{2\ell}\nu^2\) with \(2\nu\)
a unit. Passing to a finite extension to arrange the split form,
and the Gauss valuation application, are paper arguments.
