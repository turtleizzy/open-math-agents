# A split cubic transfer and explicit near-square rows

For integers \(a,t,c,\ell,d\), put
\[
 x=t-3a^2c,\qquad A=(6a^3+\ell)c-3at .
\]
The [transfer identity](Dec27IDSplit.lean) gives
\[
\begin{aligned}
 4x^3+c(c^2+3A^2)
 &=4t^3+c\big((dc)^2-(3at+3\ell c)^2\big)\\
 &\quad+c^3(1+36a^3\ell+12\ell^2-d^2).
\end{aligned}
\]
If \(d^2=1+36a^3\ell+12\ell^2\), \(c\equiv at+\ell c\bmod2\) and the first line on the right equals \(4n\), then \(n=x^3+((c+A)/2)^3+((c-A)/2)^3\).

One may instead seek integer factors \(u,v\) satisfying
\[
  n=t^3+cuv,\qquad u+v=dc,\qquad u-v=3at+3\ell c.
\]
The parity test then holds automatically, since \(d\) is odd. Two choices have a simple expression for every integer \(a\).

* With \(d=1,\ell=0\), it suffices to find \(n=t^3+uv(u+v)\) with \(u-v=3at\). The output triple is
\[
  \big(t-3a^2(u+v),\ v+3a^3(u+v),\ u-3a^3(u+v)\big).
\]
This branch cannot handle \(n\equiv\pm9\bmod27\). Indeed if \(3\mid n\), then \(t\equiv u\equiv v\bmod3\). Units would give \(4n\equiv4t^3+(u+v)^3\equiv12t^3\bmod9\), so \(9\mid n\) forces all three parameters divisible by three and \(27\mid n\).
* With \(d=7-36a^3,\ell=2-12a^3\), the other two output coordinates are \(v+(1-3a^3)c,\ u+(-7+39a^3)c\). The branch does include both \(n\equiv\pm9\bmod27\). For example \(a=0,c=2,t=4\) gives \(n=90\) via \(u=13,v=1\), and one can negate \(t,c,u,v\) together.

The identities and both transfer theorems are proved in Lean. The general existence of suitable parameters is open.

## Arbitrarily large near-square rows

Fix **any** signed integer \(n\). Take \(t\to-\infty\) in a class satisfying \(t\equiv n\bmod2\), \(t\not\equiv0,n\bmod3\). Put
\[
 a=(1-t^2)/3,\qquad c=n-t^3,\qquad x=t-3a^2c,\qquad A=6a^3c-3at.
\]
The exact equations
\[
 -12j=(t-n)(2c+t-n)+4,\qquad K=A^2-4j
\]
give integers \(j,K\) with
\[
 3cK=4(n-x^3)-c^3,\quad K\equiv c^2\bmod4,\quad
 x^3+\big((c+A)/2\big)^3+\big((c-A)/2\big)^3=n+3cj .
\]
Indeed \(3at=c+t-n\), so \(-12j=9a^2t^2-c^2+4\), divisible by three since \(3\nmid c\), and by four since \(2\mid c,t-n\). The rest follows by the transfer identity. [Lean proof](Dec27IDRows.lean) uses the [row definition](Dec27GERows.lean).

For \(H=\lvert A\rvert\) we have \(H\asymp |t|^9\), \(\lvert x\rvert\asymp H^{7/9}\), \(c\asymp H^{1/3}\), and
\[
                  0<j\asymp H^{4/9}.
\]
The rows therefore have a smaller displacement exponent than [the construction with comparable coordinates](Dec27GERows.md), at the cost of the size imbalance and with no prescribed congruences on \(j\). The size estimates follow on paper from the leading terms. As the displacement is strictly positive and \(o(H)\), these particular \(K\) lie strictly between \((H-1)^2\) and \(H^2\) for large \(H\). A solution from the transfer requires other parameters.

## Pell calculation behind the shift

Here is a limitation of a related approach with three comparable coordinates. Let \(D=(4h^3-1)/3>0\) be nonsquare, \(b,H\ne0\), all rational. Set
\[
 c=(u^3-n)/H,\quad W=hc-u,\quad
 K=Dc^2-4h^2uc+4hu^2-4H/3 .
\]
Then \(3cK=4(W^3+n)-c^3\). Put
\[
\begin{aligned}
 x&=u-b,\qquad 6k=n/b-b^2+2h^2H/D,\qquad R^2=D(x^2-4k),\\
 P&=x^2+3bx+3b^2-2h^2H/D+2k,\qquad A=RP/H .
\end{aligned}
\]
Expanding gives \(K-A^2=Q_2x^2+Q_1x+Q_0\) and
\[
        Q_1-2bQ_2=4kD(2b^3+n)/H^2.
\]
Thus a bounded displacement on a nondegenerate Pell orbit in this family requires \(n=-2b^3\). For a quadratic displacement a rational seed alone does not give the needed integrality and parity conditions. This calculation is on paper.
