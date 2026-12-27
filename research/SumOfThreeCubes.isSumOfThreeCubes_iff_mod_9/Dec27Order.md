# Tracing a cubic ring to the fixed-coordinate equation

Fix a nonzero integer \(R\). The application is \(R=n-z^3\) with
\(n\) prescribed and \(z\) variable in \(\mathbb Z\).

## Result

Take all commutative associative rings that have a \(\mathbb Z\)-basis
\(1,u,v\) with \(u^3+v^3=R\). We allow nonreduced rings. Each gives
a rational pair \(x^3+y^3=R\) by the formulas below. The pairs obtained
are **exactly** those satisfying
\[
                         3(x^2-xy+y^2)\in\mathbb Z .               \tag{1}
\]
In particular every prime \(p\ne3\) of a reduced pair denominator
satisfies \(p\equiv1\bmod3\). The exponent at three is at most one.

There is a positive integer \(L\) attached to the multiplication table.
Let the least positive common denominator of \(x,y\) be \(3^i d_0\)
with \(3\nmid d_0\), and \(s=x+y\).
For each pair in the image the following least \(L\) divides **all**
possible \(L\) and is attained.
\[
\begin{array}{c|c}
 \text{case}& L_{\min}\\ \hline
 i=1 & d_0\\
 i=0,\ v_3(s)=0 &3d_0\\
 i=0,\ v_3(s)>0 &9d_0
\end{array}
\]
In particular an integral pair exists precisely when a table exists
with \(L\in\{3,9\}\). We can test the output of an arbitrary table
for integrality by \(3\mid L,\ L\mid 3H\) with \(H\) defined below.

This is a structural test. It does not establish the existence of
such a table for some \(z\) at every admissible noncube \(n\).

## 1. The multiplication table

Write \(u=U+h,\ v=V+g\) with \(g,h\in\mathbb Z\) so that \(UV\)
is a scalar. Indeed \(g,h\) are the coefficients of \(u,v\) in \(uv\).
For integers \(a,b,c,d\) we have
\[
       U^2=-bd+aU+bV,\qquad V^2=-ac+cU+dV,\qquad UV=bc.            \tag{2}
\]
These constant coefficients follow by comparing \(U^2V,U V^2\)
with \(U(UV),V(UV)\). Conversely the formulas always give
an associative multiplication, since these comparisons are sufficient.
Set
\[
\begin{aligned}
 X&=a^2+3ah+3h^2-bd+c(d+3g),\\
 Y&=d^2+3dg+3g^2-ac+b(a+3h),\\
 D&=h^3+g^3-bd(a+3h)-ac(d+3g)+bc(b+c).
\end{aligned}
\]
Then \(u^3+v^3=D+XU+YV\). The entire input condition is
\(X=Y=0,\ D=R\).

Put
\[
\begin{aligned}
 A&=d+h+g-c,& C&=a+h+g-b,& L&=A^2+AC+C^2,\\
 P&=a+d+3h,& Q&=a+d+3g,& H&=A^2 b+AC(g+h)+C^2 c,\\
 e&=d-a-3h-c-2b,& f&=-b-c-g-h,& N&=e^2-3ef+3f^2 .
\end{aligned}
\]
Simple polynomial identities give
\[
\begin{aligned}
 CP-AQ &= X-Y,\\
 N &= L-AP-CP-CQ+2X+Y,\\
 D &= (A-P)(Ab+C(g+h))+(C-Q)Cc+(g+h)X,\\
 3H &=(C^2-A^2)e+(A^2-2AC-2C^2)f+(C-A)(X-Y).
\end{aligned}                                                       \tag{3}
\]
Thus \(L>0\). Indeed \(A=C=0\) would give \(D=0\).
There is a rational \(r\) such that \((P,Q)=r(A,C)\), and (3)
gives \(N=(1-r)L,\ R=(1-r)H\).

Use the Eisenstein integers \(E=\mathbb Z[\omega]\), with
\(\omega^2+\omega+1=0,\ J=1+2\omega\), and ordinary complex
conjugation. Write \(B=A-\omega C\), \(W=e-2f-\omega f\).
Define the pair by
\[
                   J(x+\omega y)=\frac{\bar B}{B} W .             \tag{4}
\]
Indeed \(B\bar B=L,\ W\bar W=N\), so \(3(x^2-xy+y^2)=N\).
Taking coordinates in (4) and using (3) gives \(x+y=3H/L\).
Multiplication now gives \(x^3+y^3=R\).

Here is the geometric origin of (4), which is unnecessary for
the algebraic test. With
\(E_0=-A(a+2h+g)-C(c+g)\), direct multiplication gives
\[
                 (u+v)(Au+Cv+E_0)+H=0.
\]
This conic through the three conjugates meets the boundary flex
\([1:-1:0]\) at least twice. Its fourth affine point has coordinates
\((x,y)\) as in (4) in the generic case. Indeed for \(A\ne C\)
solve the conic for the difference using the sum as variable,
and substitute in the two-cube equation. The coefficient of the
fourth power is proportional to \(L\); Vieta's formula gives
\(-3(A+C)E_0/L-(a+d+3g+3h)=3H/L\) for the last sum.
Substitution gives the same pair as (4). Under the elliptic group
law the sum of the conjugates is then the negative of this last
point, which just interchanges its two coordinates. Formula (4)
works also in the degenerate cases.

## 2. Integral tests and the primes of the denominator

Write \(x=p/d',\ y=q/d'\) in lowest common terms with \(d'>0\).
For any prime \(\ell\mid d'\), both \(p,q\) are units there since
\(p^3+q^3=R(d')^3\). If \(\ell\ne3\), (1) requires
\(\ell\mid p^2-pq+q^2\). Thus \(-p/q\) gives a nontrivial cube
root of unity modulo \(\ell\). At three, \(3\mid d'\) implies
\(p+q\equiv0\bmod3\), and \(p^2-pq+q^2=(p+q)^2-3pq\)
has valuation exactly one. This proves the denominator restrictions.
Conversely these local conditions, with the nontrivial root condition
imposed at each \(\ell\ne3\) of the denominator, suffice for (1),
since then \(\ell\nmid p+q\).

In (3), \(3\mid L\) implies \(A\equiv C\bmod3\), and \(P\equiv Q\bmod3\)
always. Thus \(3\mid N\). Conversely if \(3\nmid L\), then
\(A\not\equiv C\bmod3\) so \(CP=AQ\) forces both \(P,Q\)
to vanish modulo three. Then \(N\equiv L\equiv1\bmod3\).
Consequently \(3\mid L\) detects integrality of the norm of the
output. Together with \(L\mid3H\) this detects integrality of the
pair. Indeed if \(s\) and the norm are integral then
\(3(x-y)^2=4(x^2-xy+y^2)-s^2\) is integral, so \(x-y\) is integral
by its reduced denominator, and it has the required parity modulo two.

For any pair from the table, \(d_0\mid L\) by (4).
If \(i=1\) then \(3\nmid N\) by the calculation at three, and if
\(i=0\) then \(3\mid N\). If also \(v_3(s)>0\), then
\(9\mid N\), which implies \(3\mid e,f\) by the formula for \(N\).
If \(3\parallel L\), then \(1-r=N/L\) vanishes modulo three,
whereas \(A\equiv C\not\equiv0\bmod3\). But
\(3g=C+(1-r)A-f\), a contradiction. This proves all the
claimed divisibilities by \(L_{\min}\).

## 3. Inverse with the least possible norm

Suppose \(x^3+y^3=R\) satisfies (1). Write
\[
             Z=J(x+\omega y),\qquad N=Z\bar Z=3R/s.
\]
The ring \(E\) is norm Euclidean. In \(E\) the denominator ideal
\(\{\alpha\in E:\alpha Z\in E\}\) has norm \(d_0\). To check this,
at three integrality of \(N\) suffices by ramification. At a prime
\(\ell\ne3\) of denominator exponent \(\delta\), the prime splits.
At least one of the two valuations of \(Z\) is exactly \(-\delta\),
since \(\ell^\delta Z\) is integral there and does not vanish modulo
\(\ell E\) locally. And \(v_\ell(N)\ge\delta\) by \(\ell\nmid p+q\).
Thus the other valuation is at least \(2\delta\). At all remaining
primes \(Z\) is already integral.

Take a generator \(B_0\) of the denominator ideal. We have
\(B_0\bar B_0=d_0,\ d_0\mid N,\ d_0\equiv1\bmod3\). The valuation
bound just obtained gives \(Z B_0/\bar B_0\in E\).
In the three cases, respectively, choose
\[
 B=\pm B_0,\quad B=\pm J B_0,\quad B=\pm3B_0.
\]
Set \(L=B\bar B=L_{\min},\ T=N/L\), so \(T\in\mathbb Z\) by the
valuations at three in §2. Write
\(B=A-\omega C,\ W=ZB/\bar B=e-2f-\omega f\); both belong to \(E\).
Use the following inverse equations.
\[
\begin{aligned}
 3h&=A+TC-f,&3g&=C+TA-f,\\
 3b&=-(1+T)C-e+f,&3c&=-(1+T)A+e-2f,\\
 a&=b+C-h-g,&d&=c+A-h-g.
\end{aligned}                                                       \tag{5}
\]

Here are the sign choices, with congruences taken at three.

* For \(i=1\), put \(u_3=3x\), a 3-adic unit. Then \(v_3(s)\ge1\)
  since \(N=3R/s\) is a unit. By \(J(1-\omega)=-3\omega^2\)
  we have \(Z\equiv-u_3\omega^2\bmod3E\) locally. Thus \(N\equiv T
  \equiv1\bmod3\). Choose \(A-C\equiv-u_3\bmod3\).
  Then \(B^3\equiv A-C\equiv-u_3,\ B\bar B\equiv1\), whence
  \(W\equiv\omega^2\bar B\bmod3E\). Equivalently \(e\equiv A-C\)
  and \(f\equiv A+C\).
* For \(i=0\) with \(s\) a unit, \(T\equiv1\bmod3\).
  Choose \(A\equiv C\equiv s\bmod3\), possible as \(3\parallel L\).
  We have \(B/\bar B=-B_0/\bar B_0\equiv-1\bmod J\).
  Then \(W\equiv-Js\bmod3E\), as \(J^2=-3\).
  This again gives \(e\equiv A-C,\ f\equiv A+C\bmod3\).
* Otherwise \(3\mid A,C\), and \(W\equiv0\bmod3E\) by
  \(J\mid x+\omega y\) locally. Either sign works.

Consequently (5) consists of integers in every case. Substitution gives
back \(A,C,e,f\), and gives \(P=(1-T)A,\ Q=(1-T)C\).
The first two equations of (3) now give \(X=Y,\ 3X=N-TL=0\).
The pair in (4) is exactly the one we started with, so \(D=R\) by
the same identities. This proves the asserted description of the image.

For instance the table \((a,b,c,d,g,h)=(-9,-1,-2,-9,5,4)\)
gives \(R=48,\ L=7,\ (x,y)=(74/21,34/21)\). Even with two distinct
denominator primes the table exists. The integral test correctly fails
for this particular output.

## 4. What is formalized

[Dec27OrderTable.lean](Dec27OrderTable.lean) proves (3), positivity
for \(R\ne0\), the sum and norm formulas, and the cube identity for the
cleared numerators. [Dec27OrderIntegral.lean](Dec27OrderIntegral.lean)
proves the integrality test and integer recovery when \(L=3\) or \(9\).

[Dec27OrderSmall.lean](Dec27OrderSmall.lean) constructs tables for
**every ordered integral pair**, even when \(R=0\). Here one can choose
\(A=C=\pm1\) according to \(x+y\bmod3\), or \(A=3,\ C=0\)
if \(3\mid x+y\). The file proves the equivalence with the full
conjecture using only these small tables and one free integer \(z\).
This proof is independent of the ideal calculation. The geometric
explanation, the rational image theorem and the general minimality
calculation are on paper.
