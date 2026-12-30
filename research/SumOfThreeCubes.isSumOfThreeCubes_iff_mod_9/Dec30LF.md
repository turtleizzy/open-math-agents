# A finite scalar test for a critical row

Write \(F(X)=X_0^3+X_1^3+X_2^3\), use the maximum norm on triples,
and write \(|a|_q\) for the least absolute value of a representative
of \(a\bmod q\).

The following equivalence is [proved in Lean](Dec30LFSufficient.lean).
It applies to each fixed signed integer \(n\), including zero.

* There is a [compatible row](Dec30HA.md) of height \(O(q^{4/3})\).
* There is a positive integer \(C\) such that for each positive \(L\)
  one can choose a **single** triple \(X\bmod L\) with \(F(X)=n\bmod L\)
  satisfying the following tests at every \(q\mid L\). Put \(A_i\)
  equal to the representative of \(X_i\bmod q\) in \([0,q)\), and let
  \[
       v_i=3 A_i^2\bmod q,\qquad a=(n-F(A))/q\bmod q .
  \]
  For every positive integer \(r\) with \(Cr^3\le q^2\) and every
  \(k\bmod q\), require
  \[
            \max_i |k v_i|_q\le 2r
                \quad\Longrightarrow\quad 4|ka|_q\le q.       \tag{1}
  \]

For fixed \(n,C,L\) this is a finite search in residues. Only the
largest eligible radius at each modulus needs testing, by inclusion.
Only the test in the second bullet is at issue when constructing
a row. To conclude the original theorem from the existence of such
rows, the [density claim](Dec30LCDensity.md) still needs proof in
Lean. It is an explicit hypothesis of LF.criterion.

## A finite Fourier lemma

Fix \(q,r\ge1\) and arbitrary \(v,a\) over \(\mathbb Z/q\mathbb Z\).
Condition (1) gives a [solution](Dec30LFLinear.lean) to
\[
                v\cdot u=a,\qquad r\max_i |u_i|_q<q .
\]
Conversely, a solution with \(24r\max_i |u_i|_q\le q\) gives (1)
by [the triangle inequality](Dec30LFConverse.lean). This works
whether or not the coefficients generate the unit ideal.

Here is the Fourier argument for sufficiency. On the cyclic group take
\[
 b(x)=\big(\max(0,r^2-|x|_q^2)\big)^2,\qquad
 d(x)=4b(x)+r^2\big(b(x+1)+b(x-1)-2b(x)\big).
\]
Both are [nonnegative](Dec30LFCurve.lean) and supported on
\(|x|_q\le r\). Indeed, if \(b(x)>0\), use a centered integer
representative \(t\) and bound the neighboring values from below by
\((r^2-(t\pm1)^2)^2\). This gives \(d(x)\ge4t^4+4r^2t^2+2r^2\).
If \(b(x)=0\), nonnegativity is immediate.

On triples take
\[
 B(x)=\prod_i b(x_i),\qquad
 W(x)=B(x)+\sum_i d(x_i)\prod_{j\ne i}b(x_j).
\]
Write \(e_q(a)=\exp(2\pi i a/q)\), and take the Fourier transform by
summing against \(e_q(u\cdot x)\). Then
\[
       \widehat W(u)=f(u)\widehat B(u),\qquad
       f(u)=13-r^2\sum_i (2-2\Re e_q(u_i)).
\]
The correlation \(D(y)=\sum_x W(x)B(x+y)\) is nonnegative, is
positive at zero and vanishes if some \(|y_i|_q>2r\).
By [character orthogonality](Dec30LFSum.lean),
\[
 q\sum_{v\cdot u=a} f(u)|\widehat B(u)|^2
         =q^3\sum_{k\bmod q} \Re e_q(ka)\,D(kv)>0 .
\]
Indeed (1) gives nonnegativity term by term on the right,
and the term at \(k=0\) is positive. Some solution therefore has
\(f(u)>0\). The [bound](Dec30LFArc.lean)
\(2-2\Re e_q(t)\ge16|t|_q^2/q^2\) proves the asserted size.

## Returning to cubic lifts

At any given divisor, the [Taylor expansion](Dec30LFTaylor.lean)
gives \(q^2\mid F(A+qu)-n\) exactly when \(v\cdot u=a\bmod q\).
No division by 3 in the residue ring is involved.
If \(q^2\ge C\), the largest radius satisfies \(q^2\le 8Cr^3\).
Thus (1) gives a lift \(Y\) with
\[
                    \|Y\|^3\le8(8C+1)q^4 .
\]
In the other direction, a lift with \(\|Y\|^3\le Mq^4\)
has correction \(u=(Y-A)/q\) with \(\|u\|^3\le8(M+1)q\).
So (1) holds with \(C=24^3\cdot8(M+1)\).
[Enlarging \(M\)](Dec30LFNecessary.lean) handles any finite initial
segment of a critical row. Taking \(X\) from its value at \(L\)
proves the necessity of the tests.

For sufficiency, take the tops \(L=j!\). The residues of these
choices have a [common ultrafilter limit](Dec30LFProfile.lean)
\(A(q)\) at every fixed positive \(q\). The limit is compatible,
has level \(n\bmod q\) and passes (1). Lift each \(A(q)\) as above
when \(q^2\ge C\). At any remaining modulus one can use \(A(q^2)\).
The lifts are compatible because their reductions at each \(q\)
are the prescribed \(A(q)\). This gives one critical row.
