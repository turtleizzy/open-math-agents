# Matrix counts at the first transition

Fix an integer \(n\ne0\), and let \(W(A)\) be the coefficient indicator
in [the trace calculation](Dec29FXTrace.md). The two lower entries
\(A_{21},A_{32}\) first become free on the same scale. One can separate
all eight cases in which at least one of these entries is a unit,
with power savings and explicit positive local densities.

The [block content](Dec29FXBlockContent.lean),
[block factorization](Dec29FXFactor.lean) and
[coordinate calculations](Dec29FXTransition.lean) are Lean proofs.
The asymptotic formula and sieve estimates are paper proofs.
The upper triangular contribution remains unknown at general admissible levels.

## The formula

Write \(R=H^3\), \(a_R=\operatorname{diag}(R,1,R^{-1})\) and take a
continuously differentiable compactly supported test function \(w\)
on real \(3\times3\) matrices supported where \(|B_{21}|,|B_{32}|<2\).
Set
\[
 K_H=R^{-7}\sum_{\substack{A\in M_3(\mathbb Z)\\\operatorname{tr} A=n}}
       W(A)w(R^{-1}a_R^{-1}Aa_R).
\]
For all large \(H\), matrices contributing to this expression have the form
\[
 A=\begin{pmatrix}a&x&z\\ u&b&y\\0&v&c\end{pmatrix},
 \quad
 R^{-1}a_R^{-1}Aa_R=
 \begin{pmatrix}a/R&x/R^2&z/R^3\\u&b/R&y/R^2\\0&v&c/R\end{pmatrix},
 \qquad u,v\in\{-1,0,1\}.
\]
Indeed the scaled entry in position \(31\) is \(R A_{31}\).

Write \(w_{uv}(r,s,t,X,Y,Z)\) for \(w\) on the matrix with diagonal
\(r,s,t\), upper entries \(X,Y,Z\) in positions \(12,23,13\), lower entries
\(u,v\) in positions \(21,32\) and 0 in position \(31\). Define
\[
 J(p,q,r)=\int_{\mathbb R^3} w_{00}(p^3,q^3,r^3,X,Y,Z)\,dX\,dY\,dZ .
\]
Then for every \(\epsilon>0\),
\[
\begin{aligned}
 K_H={}&\alpha_n\sum_{u,v=\pm1} I_{uv}
       +\beta_n\sum_{u=\pm1}(I_{u0}+I_{0u})\\
 &+\sum_{\substack{x_1,x_2,x_3\in\mathbb Z\\
                   x_1^3+x_2^3+x_3^3=n}} J(x_1/H,x_2/H,x_3/H)
       +O_{n,w,\epsilon}(H^{-1+\epsilon}).
\end{aligned}                                                    \tag{1}
\]
The first line alone has no known strictly positive gap below the
limsup of \(K_H\) at every admissible \(n\). Establishing any such gap for
one nonnegative test function at each \(n\) would suffice. If \(J(0,0,0)>0\),
even a single representation contributes a positive limiting amount.

## Archimedean integrals

All integrals here are over \(\mathbb R^5\), with Lebesgue measure in the
five listed variables. All unspecified coordinates are set by the formulas.

* For \(uv\ne0\), integrate \(w_{uv}(r,s,t,X,Y,Z)\) in \(r,s,X,e,d\), where
  \[
   t=-r-s,\quad Y=v(rs+st+tr-uX-e),\quad
   Z=uv(d^3-rst+utX+vrY).
  \]
* For \(u=0,v\ne0\), integrate \(w_{0v}\) in \(p,s,X,d,Z\), where
  \(r=p^3,\ t=-p^3-s,\ Y=v(st-d^3)\).
* For \(u\ne0,v=0\), integrate \(w_{u0}\) in \(p,s,Y,d,Z\), where
  \(t=p^3,\ r=-p^3-s,\ X=u(rs-d^3)\).

Call these integrals \(I_{uv}\) with the indicated subscripts.
Their domains of nonvanishing are bounded. For example, in the first
case \(e,d^3\) are the second coefficient and determinant of the matrix
in the test. In the other two cases \(d^3\) is the determinant of the
quadratic block.

## Local densities

For a prime \(p\), put \(a_p=v_p(n)\) and
\[
 f_p(j,k)=
 {\bf1}_{6\mid\min(2a_p,j,2k)}
 {\bf1}_{6\mid\min(2j,a_p+3k,4k)}
 \qquad(j,k\ge0).
\]
Then
\[
 \alpha_n=\prod_p (1-1/p)^2
       \sum_{j,k\ge0}\frac{f_p(j,k)}{p^{j+k}}.
\]
Here the sum and the prefactor together constitute one Euler factor.
Outside \(p\mid n\) that factor is \((1-p^{-2})/(1-p^{-5})\).
For the second density let \(\rho(d)=\#\{b\bmod d:b^3\equiv n\bmod d\}\).
Then
\[
 \beta_n=\prod_p\left(\sum_{i\ge0}
       \left(\frac{\rho(p^{3i})}{p^{5i}}
            -\frac{\rho(p^{3i+1})}{p^{5i+2}}\right)\right).
\]
Outside \(p\mid3n\) this factor equals
\(1-\rho(p)(p^3-1)/(p^5-1)\).
Both products converge absolutely and are positive.

## Reduction by the two subdiagonal entries

The characteristic polynomial of \(A\) has second coefficient and determinant
\[
 E=ab+bc+ca-ux-vy,\qquad V=abc-ucx-vay+uvz.
\]
When \(uv\ne0\), fixing \(a,b,x,E,h\) gives a unique integral row of
parameters with \(a+b+c=n,\ V=h^3\). First solve for \(c\), then for \(y\),
then for \(z\). These are the first archimedean formulas with
\[
 (r,s,X,e,d)=(a/R,b/R,x/R^2,E/R^2,h/R)
\]
and \(t=n/R-r-s\). The product of the five scales is \(R^7\).
When \(E,h\ne0\) the weight is
\(\prod_p f_p(v_p(E),v_p(h))\). Omitting the two coordinate hyperplanes
\(Eh=0\) costs \(O_w(R^{-1})\) after normalization.

When \(u=0,v=\pm1\), use the factorization proved in
[block_factor](Dec29FXFactor.lean). The entry \(a\) must be a cube \(j^3\),
and \(bc-vy=\ell^3\). The remaining condition is that
\(\gcd((n-j^3)^2,\ell^3)\) be a sixth power. The free variables are
\(j,b,x,\ell,z\), with scales \(H,R,R^2,H^2,R^3\), again of product
\(R^7\). For \(u=\pm1,v=0\) use \(c=j^3,\ ab-ux=\ell^3\) and keep \(y\)
instead of \(x\). The height scales are unchanged. Omitting \(\ell=0\)
or \(n=j^3\) costs \(O_{n,w}(H^{-1})\).

In all eight cases the \(n/R\) in the scaled trace can be replaced by
zero at a cost \(O_{n,w}(R^{-1})\), by the mean value bound on the tests.
All parameters potentially contributing before or after replacement
range over a common compact set after scaling. The two sieves below
supply the densities and errors.

For \(u=v=0\), the test on the polynomial reduces to the three cube tests
on the diagonal. Summing over the free upper entries gives \(J\) with
error \(O_w(R^{-2})\) for each diagonal, by ordinary Riemann sums.
There are \(O_w(H^2)\) possible diagonals since any two entries determine
the last. Thus this error contributes \(O_w(H^{-4})\).

## First sieve

Extend \(f_p\) by zero if either index is negative. Use the mixed first
differences
\[
 c_p(i,j)=f_p(i,j)-f_p(i-1,j)-f_p(i,j-1)+f_p(i-1,j-1).
\]
Then \(c_p(0,0)=1\), \(|c_p|\le2\), and \(c_p\) is zero when exactly one
index is zero. The last assertion uses \(f_p(i,0)=f_p(0,j)=1\).
Put \(c(d,l)=\prod_p c_p(v_p(d),v_p(l))\) for positive integers \(d,l\).
For \(0<\delta<1\) one has
\[
 \sum_{d,l\ge1}\frac{|c(d,l)|}{dl}(d^{1-\delta}+l^{1-\delta})<\infty.
\]
Indeed both Euler products have factors \(1+O_\delta(p^{-1-\delta})\).
For \(Eh\ne0\), expand the indicator as
\(\sum_{d\mid E,\,l\mid h}c(d,l)\). The main term from the grids in
\(E,h\) has density \(\sum c(d,l)/(dl)=\alpha_n\). For
\(d\ll_w R^2,\ l\ll_w R\), the Riemann sum error for that grid, including
deletion of the axes, is bounded after normalization by
\[
  \ll_w (dl)^{-1}(d/R^2+l/R+1/R).
\]
This follows by dividing the compact box into the corresponding scaled
rectangles and using bounded first derivatives. The same bound, enlarged
by a fixed constant, covers grids with mesh bounded above by any fixed
constant. Beyond these ranges there are no points on the nonzero grid,
and one bounds the main term alone. Summing the errors and tails with
the displayed convergence gives \(O_{w,\delta}(R^{-1+\delta})\).
The factors of \(\alpha_n\) are positive since the case \(k=0\) always
contributes. Their deviations from 1 are \(O(p^{-2})\).

## Second sieve

For nonzero \(T,\ell\) the indicator that \(\gcd(T^2,\ell^3)\) is a
sixth power equals
\[
       \sum_{\substack{b,q\ge1\\b^3q\mid T,\ b^2q\mid \ell}}\mu(q).     \tag{2}
\]
At \(p\), put \(j=v_p(T),\ k=v_p(\ell)\). The local sum is
\[
 \sum_{i\ge0}\left(
 {\bf1}_{j\ge3i,\ k\ge2i}-{\bf1}_{j\ge3i+1,\ k\ge2i+1}\right),
\]
which is 1 exactly when \(\min(2j,3k)\) is divisible by 6. This also gives
the formula for the first Euler factor outside \(p\mid n\), by taking
\(T=E,\ell=h\) uniformly and independently modulo prime powers.

Use (2) with \(T=n-j^3\) and put \(d=b^3q,\ l=b^2q\).
We need \(\rho(d)\ll_{n,\delta} d^\delta\) for every \(\delta>0\).
To see this, use the Chinese remainder theorem. For \(p\nmid 3n\) the
number of roots at each positive power equals the number at \(p\),
at most 3, by a single digit lift. For \(p=3\) and unit targets, any
two roots modulo \(3^i\) are congruent modulo \(3^{i-1}\), since for
units congruent modulo 3 the valuation of their difference of cubes
is the valuation of their difference plus one. This bounds their
number by 3. At primes dividing \(n\) the powers up to \(v_p(n)\)
give a fixed bound. At higher powers roots require \(v_p(n)=3e\).
Divide the input by \(p^e\) and the equation by \(p^{3e}\), giving
at most \(3p^{2e}\) lifts. The claimed estimate follows by absorbing
the factor 3 at every sufficiently large prime into \(p^\delta\).

The expected density in (2) is
\(\sum_{b,q\ge1}\mu(q)\rho(b^3q)/(b^5q^2)=\beta_n\).
Convergence is absolute, even with an additional factor
\((b^3q)^{1-\delta}\) for \(0<\delta<1\), by using the preceding
bound with exponent \(\delta/2\). Each Euler factor is a probability:
it is the limit over uniform residue pairs of the test (2) at that
prime, because the probability of the omitted high powers tends to zero.
In particular it is at least \(1-1/p\) from \(\ell\) a unit. Outside
\(p\mid3n\) the displayed simplified factor follows by summing a
geometric series. This proves positivity.

For \(d\le H\) take the Riemann sum in each of the \(\rho(d)\) classes
of \(j\) and in multiples of \(l\) for \(\ell\). The error after normalization,
including omission of \(T\ell=0\), is
\[
  \ll_w \frac{\rho(d)}{dl}(d/H+l/H^2+1/R).
\]
Here \(l\le d\), and omission of \(T=0\) deletes at most one \(j\).
The weighted absolute convergence gives \(O_{n,w,\delta}(H^{-1+\delta})\)
for these errors and the tail of the expected density.

For completeness, the actual tail \(b^3q>H\) requires an extra argument.
Work with \(|j|\ll_w H,\ 0<|\ell|\ll_w H^2,\ T\ne0\).
For each \(j,b\), the number of possible \(q\) is
\(O_{n,w,\delta}(H^\delta)\), since \(q\mid T\) and
\(|T|\ll_{n,w}H^3\). This uses the elementary divisor bound, obtained
by bounding \(i+1\) by \(p^{i\delta/3}\) at sufficiently large primes
and allowing a constant at the finitely many smaller ones.
For \(b\le H^{1/3}\), there are \(O_{n,w,\delta}(H b^{-3+\delta})\)
choices for \(j\) since \(b^3\mid T\). Also \(l>H/b\), so there
are \(O_w(Hb)\) multiples available for \(\ell\). The resulting bound
is \(O_{n,w,\delta}(H^{2+\delta})\), taking \(0<\delta<1\) and summing
\(b^{-2+\delta}\). For \(b>H^{1/3}\) use
\(O_{n,w,\delta}(b^\delta)\) choices for \(j\), and \(O_w(H^2/b^2)\)
for \(\ell\), giving \(O_{n,w,\delta}(H^{5/3+4\delta/3})\).
Divide these two bounds by \(H^3\) for the \(j,\ell\) scales. This proves
the required power saving, and completes the proof of (1).
