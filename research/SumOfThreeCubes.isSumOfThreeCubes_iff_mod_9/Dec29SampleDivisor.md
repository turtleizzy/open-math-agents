# A stronger bound from the numerator divisor

Here is a paper refinement of the [interpolation bound](Dec28Sample.md).
Fix a seed as in that result and suppose $n$ is not a cube.
Under its same exact return hypotheses, write $b=\mathcal N(\beta)$,
$m=\mathcal N(\gamma)$ and $d=\gcd(b^2,m)$. Then
\[
                  d^5 Y^3 \ll m^8 b^3 .
\]
All constants may depend on the seed. In particular, if $m\ll b$ then
$b\gg Y^{3/11}$. This restricts the fractional construction at a fixed
seed. It still permits arbitrarily large denominators.

## A sextic of degree six over the rationals

Let $\theta$ be the real cube root of $n$ and $J=\sqrt{-3}$.
The integer polynomial
\[
 f_0(T)=N_{\rm cub}\bigl(3C^2T^2+(C+D\theta)^2(C-D\theta)\bigr)
\]
is irreducible over $\mathbb Q$. Indeed, with $U^2=C-D\theta$ a
root of $f_0$ is $w=J(C+D\theta)U/(3C)$. It is nonreal, and
\[
 -3C^2 w^2=C^3-nD^3+C^2D\theta-CD^2\theta^2
\]
is irrational in the real cubic field. It generates that field by
the tower law. Thus $w$ has degree six, equal to $\deg f_0$.

## A small pair of integers

Use $f=(f_0,f_1,f_2)$ and $q$ of the [return relation](Dec28Sample.md).
All three polynomials have integer coefficients and degree at most six.
The first entry of $q$ is $b^2$, the other two are divisible by $m$
and bounded by $O(m^{3/2}b^{1/2})$. Here $b,m>0$ by the hypotheses.
Take $q'=q/d$, $m'=m/d$ and $H=\|q'\|_\infty$. The entry $q'_0$ is
coprime to $m'$. For large $|t|$, since $|f_0(t)|\asymp |t|^6$, the
relation $f(t)\cdot q'=0$ gives
\[
                  H\ll m^{3/2}b^{1/2}/d,\qquad m'\mid f_0(t).
\]

For $p=f\cdot q'$, take the integer polynomial $h=p/(T-t)$ of
degree at most five. Use the nine samples $r_j=j$, $0\le j\le8$.
Let $\lambda_i$ be the row of $\operatorname{adj}(M)$ dual up to
$\det M$ to $T^2 f_i$. Write $\lambda_i(F)$ for the row applied to
the evaluations of $F$ at the nine samples. For $c_i=\lambda_i(h)$
the [scaling argument](Dec28SampleScale.lean) gives
\[
                |c_i|\ll H/|t|^3 .
\]
At least one $c_i$ is nonzero by [detection](Dec28SampleDetect.lean).
In fact $(c_1,c_2)\ne(0,0)$. Express $(\det M)h$ in the basis
$T^j f_i$, $0\le j,i\le2$. The equality at nine points is a polynomial
identity by the degree bound eight. If $c_1=c_2=0$, comparing degree
eight gives $c_0=0$ since $\deg f_0=6$.

## Eliminating the large parameter

Define polynomials of degree at most five in $T$ by
\[
 D_i(T)=\lambda_i\left(\frac{f_0(X)-f_0(T)}{X-T}\right),
 \qquad i=1,2,
\]
where the sample variable is $X$. They are independent over $\mathbb Q$.
Indeed a row in the span of $\lambda_1,\lambda_2$ killing the difference
quotient kills every polynomial in $X$ of degree at most five, by comparing
coefficients of $T^5,T^4,\ldots,T^0$ in order. At each step the pivot is
the leading coefficient of $f_0$. The row also kills $f_0,X f_0,X^2 f_0$,
so it kills all polynomials through degree eight. Interpolation makes
the row zero, and the two rows are independent.

Since $p(t)=0$, $h$ is the difference quotient of $p$ specialized at $t$.
Taking the difference quotient **before** reducing coefficients gives
$c_i\equiv q'_0 D_i(t)\pmod{m'}$, without dividing by any residue.
Thus $F=c_1D_2-c_2D_1$ vanishes at $t$ modulo $m'$. This nonzero
polynomial has degree less than six. The integer resultant
$\operatorname{Res}(f_0,F)$ is nonzero by irreducibility and divisible
by $m'$ by the integral Bézout identity evaluated at $t$. Its Sylvester
determinant has six rows from $F$ and the other rows fixed. Hence
\[
 \frac m d \le |\operatorname{Res}(f_0,F)|
 \ll \max(|c_1|,|c_2|)^6
 \ll \frac{m^9 b^3}{d^6 |t|^{18}} .
\]
This proves the claim for large $|t|$ since $Y\ll |t|^6$ there.
For bounded $t$ it follows from $d\le m$ and $b,m\ge1$.
