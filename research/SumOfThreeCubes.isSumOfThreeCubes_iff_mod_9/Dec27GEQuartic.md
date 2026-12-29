# A quartic pair sum with two real quadratic poles

Let \(n\in\mathbb Q^\times\) be a noncube. A pair sum \(p\) of degree four
with conjugate double poles could have infinitely many integral values by a
Pell recurrence. Its two companions may have additional poles. Here is a
restriction on one natural class of rational parametrizations. The argument
uses exact symbolic computation outside Lean.

Use the equation \(4x^3+p^3+3p\delta^2=4n\) where the other two
coordinates are \((p\pm\delta)/2\). Take
\[
 M=T^3-n,\quad Q=T^2+uT+v,\quad
 p=\lambda M/Q^2,\quad
 x=T+M(AQ+B)/Q^2,\qquad \lambda\ne0 .
\]
Assume \(Q\) is irreducible with two real roots. The condition
\(x=T\bmod M\) aligns the finite zeros of \(p\) with the chosen cube
roots of \(n\) in the parameter \(T\). Impose the quadric equation
\[
 e\delta=(x-Bp/\lambda)^2-b(x-Bp/\lambda)-cp/\lambda-f,
 \qquad e\ne0 .
\]
All coefficients are rational. Suppose \(\delta/p\) has distinct conjugate
values at the two roots of \(Q\). **There is no such identity.** In
particular this rules out this choice of coordinates for a rational sextic
meeting the boundary in three double points, one rational flex and two
conjugate real nonflexes. The different cubic zero field embeddings with
a quadratic term in the cube root, and isolated integral points, remain
outside the result.

## Coefficient calculation

Write \(R=AQ+B,\ W=TQ+AM,\ D=W^2-bQW-cM-fQ^2\).
Comparing the leading terms at infinity gives
\(4(1+A)^3+3\lambda(1+A)^4/e^2=0\).
If \(A=-1\), then \(x,\delta\) are finite at infinity, where \(p=0\).
This makes \(n\) a rational cube. Thus \(\lambda=-4e^2/(3(1+A))\).
Multiplication by \(Q^6\), followed by cancellation of \(M\), gives
\[
 (1+A)(Q^6+3T^2R Q^4+3TM R^2Q^2+M^2R^3)
       +(1+A)\lambda^3 M^2/4-D^2=0 .
\]
The coefficients at \(T^{11}\) and \(T^{10}\) give successively
\[
 b=-(3A+2)u/2,\quad
 f=9A^2u^2/8-3A^2v/2-3AB/2+Au^2-5Av/2-3B/2-v .
\]
Put \(U=T+u/2,\ d=u^2/4-v,\ k=u^2-v\), so \(Q=U^2-d\).
Modulo \(Q\), \(D/M=A^2 M-c\) has square
\((1+A)(B^3+\lambda^3/4)\). Its two values are distinct since
\(D/M=e\lambda\delta/p\). They have opposite signs. Thus \(A\ne0\),
\(c=A^2((3uv-u^3)/2-n)\), and
\[
 (1+A)(B^3+\lambda^3/4)=A^4k^2d,\qquad
 D=M G+Q^2H,
\]
where \(G=AU((A+2)Q+Ak)\) and \(H=T^2-bT-f\).

## Exact elimination

[The verifier](Dec27GEQuarticVerify.py) expands the residual as
\(M^2 Q E_0+Q^2(MY+Q^2J)\), with \(E_0\) constant in \(U\).
As \(Q,M\) are coprime, first \(E_0=0\), then \(Q\mid Y\).
Writing \(P\) for the quotient, one needs \(MP/Q+J=0\).
Use four necessary equations, the two coefficients of the remainder
of \(Y\) modulo \(Q\) and the two coefficients of the quotient of
\(MP\) by \(Q\) plus \(J\).

If \(u=0\), the third equation forces \(3A+4=0\), then the first
forces \(B=0\). But then \(A^4 k^2d=(1+A)\lambda^3/4<0\), impossible.
Otherwise scale \(T,x,p,\delta\) by \(1/u\), replacing \(n\)
by \(n/u^3\), to take \(u=1\). In this normalization \(A=-4/3\)
forces \(B=-4/3\) and \(d=1/4\), contrary to irreducibility.

In the remaining case the third equation determines \(n\) linearly.
Of the three remaining equations the first is quadratic in \(B\)
with nonzero leading coefficient. Reduce the others modulo it.
Take the three pairwise resultants in \(B\), discarding constants and
factors among \(A,A+1,3A+4\). Of the two resulting resultants in
\(d\) involving the last polynomial, the only common rational root
outside the excluded cases is \(A=-8/9\). At this value the three
polynomials in \(d\) have gcd one.
