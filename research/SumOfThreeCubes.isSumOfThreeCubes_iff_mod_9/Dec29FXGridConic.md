# Lines, conics and the integral parameter in the conjugacy model

Use the [grid orbit notation](Dec29FXGridOrbit.md) for a nonzero noncube
integer \(n\). In particular \(F=\mathbb Q(\theta),\ \theta^3=n\),
\(E=\mathbb Q(\omega),\ L=FE,\ i=\omega-\omega^2\) with \(i^2=-3\).
A twist here means any \(q\in E^\times\). It need not be an integral
twist with the size bound for integral grids.

At fixed twist, use the coordinate \(b\in L\) for
\(Y=bU+\bar b\delta U^{-1}\). Put
\[
 h=\delta(\sigma b)(\sigma^2\bar b),\qquad M=\eta Nb .
\]
The variety of hollow conjugates is given by
\(\operatorname{Tr}h=0,\ M+\bar M=1/n\).
Here \(N,\operatorname{Tr}\) are the cubic norm and trace.
Write
\[
 h=(P\theta+Q\theta^2)/n,\qquad M=(1+iR)/(2n).
\]
Since \(Nh=M\bar M\), one has
\[
                     4(P^3+nQ^3)=1+3R^2.                           \tag{1}
\]
Where \(Q\ne0\) the ordered rational triple in the orbit calculation is
\[
               x=(1+R)/(2Q),\quad y=-P/Q,\quad z=(1-R)/(2Q).        \tag{2}
\]
In particular \(Q=1/(x+z)\).

## Lifting polynomial curves

Let \(P,Q,R\in\mathbb Q[t]\) satisfy (1), \(Q\not\equiv0\),
\(\deg R=3e>0\). Then there is a **single twist** and a polynomial
\(b(t)\in L[t]\) of degree \(e\) giving those three polynomials.
For \(e=1\) this gives a line. For \(e=2\) it gives a conic unless
the image lies on a line.

Indeed form \(h,M\) as above. The coprime factors \(M,\bar M\) have
constant nonzero sum, and \(h\mid M\bar M\) over \(L[t]\).
Set \(C=\gcd(h,M)\), monic. Then
\(h=h_* C\bar C,\ M=M_* NC\) with constants \(h_*\in F^\times,\ M_*\in E^\times\).
For the second assertion, take cubic norms in the first and compare
factors, using that every conjugate of \(C\) divides \(M\).
It follows that \(\deg C=e\).

Choose a rational \(t_0\) with \(Q(t_0)\ne0\) and use (2) there.
Take \(q=1/(x+\omega y),\ B=1,\ A=\delta(\theta-z)\).
These give a rational homogeneous grid with that point and scale one,
by the cubic equation. The grid orbit computation therefore supplies
\(b_0\) with the indicated \(h(t_0),M(t_0)\). The polynomial
\[
                 b(t)=b_0\,\sigma^2(C(t)/C(t_0))
\]
has the desired values identically. The denominators in the constant
twist and the matrix data are not controlled by this argument.

## The line criterion

There is an affine rational line on this variety at **some** twist
if and only if
\[
                         n=2X^3+Z^3,\qquad X,Z\in\mathbb Q.          \tag{3}
\]
For necessity write \(b(t)=u(t+\sigma^2s)\) with \(u\ne0,\ s\in L\).
Put \(H=\delta(\sigma u)(\sigma^2\bar u)\), \(J=\eta Nu\).
Then \(h=H(t+s)(t+\bar s)\), \(M=J N(t+s)\).
The leading term gives \(J+\bar J=0,\ \operatorname{Tr}H=0\).
The next two coefficients of \(M+\bar M\) show that
\(\operatorname{Tr}s,S_2(s)\in\mathbb Q\). Translate \(t\) rationally
to make \(\operatorname{Tr}s=0\). Now
\[
        H=U\theta+V\theta^2,\quad s=a\theta+c\theta^2,\quad ac\in\mathbb Q
\]
with \(U,V\in\mathbb Q,\ a,c\in E\), since \(S_2(s)=-3nac\).
The other trace conditions are
\[
 U(c+\bar c)+V(a+\bar a)=0,\qquad U a\bar a+n V c\bar c=0.
\]
If \(a=0\) these force \(c+\bar c=0\), since \(s\ne0\).
Otherwise \(c=r\bar a\) for rational \(r\), so
\(U=-nr^2V\) and \(V(1-nr^3)(a+\bar a)=0\). Thus
\(\bar s=-s\) in either case. At \(t=0\), \(M=JNs\) is real, so
\(R(0)=0\). Here \(Q(0)\ne0\), as \(4P(0)^3=1\) is impossible
rationally. Applying (2) gives (3).

Conversely suppose (3), with \(Z\ne0\). Set
\(c=-1/Z,\ w=cX,\ r=nc^3\), so \(1+r=2w^3\).
The tangent at \((X,Z)\) to the plane cubic in (3) has third point
\[
          X'=-\frac{(1-r)w}{c(2+r)},\qquad Z'=\frac{1+2r}{c(2+r)}.
\]
This follows by direct substitution. Neither denominator nor \(X'\)
vanishes. Start at the grid point for \((X',Z',X')\) as in the lifting
argument and denote its coordinate by \(b_0\).
With \(s=i(\theta-c\theta^2)\) use
\(b(t)=b_0(1+t/\sigma^2s)\).
The sum \(M+\bar M\) stays constant because \(M(0)\) is real,
\(\operatorname{Tr}s=0,\ S_2(s)\) is real and \(Ns\) is purely
imaginary. Also \(h=h(0)(1+t^2/(3(\theta-c\theta^2)^2))\), where
\(h(0)=(\theta^2-Z'\theta)/(2nX')\). Its trace is zero because
\[
 (\theta^2-nc^2\theta)(\theta-c\theta^2)^2
       =n((1+2r)\theta-c(2+r)\theta^2).
\]
If \(Z=0\) simply start at \((X,0,X)\) and take \(s=i\theta^2\).
Then \(h(0)\) is a multiple of \(\theta^2\), and
\(h(0)/\theta^4\) is a multiple of \(\theta\), as required.

[Dec29FXGridLine.lean](Dec29FXGridLine.lean) checks the scalar
real-part implication and the tangent identities.

## A conic passing the local tests for integral output

Take \(n=847=7\cdot11^2\). There is no line at any twist since 2
is not a cube modulo 7. Indeed the 7-adic valuation of \(2X^3+Z^3\)
for nonzero value is a multiple of three, contrary to (3).

Let \(D=4267904256\) and
\[
\begin{aligned}
 p(t)&=49t^4-98t^3-3234t^2-645986t+33854029,\\
 q_0(t)&=343t^4-8624t^3-22638t^2-11070752t+520505095,\\
 r(t)&=2401t^6-418803t^4-39898936t^3+1923290523t^2\\
     &\hspace{18mm}{}+17604840792t-203110373609.
\end{aligned}
\]
The polynomials
\[
             P=154p/D,\qquad Q=-q_0/D,\qquad R=r/(216D)
\]
satisfy (1). Hence the lift gives a genuine affine conic, since
a line is excluded. Its rational output (2) is
\[
 x=-\frac{216D+r}{432q_0},\qquad y=\frac{154p}{q_0},\qquad
 z=-\frac{216D-r}{432q_0}.
\]

For every prime \(\ell\) there is a \(t\in\mathbb Z_\ell\) with
\(x,y,z\in\mathbb Z_\ell\). For \(\ell\ge5\) choose any residue with
\(q_0(t)\ne0\bmod\ell\), possible by degree, since at 7 the polynomial
is the nonzero constant 5 modulo 7. At 2 use \(t=3\) and cancel the
common factor 1024 in the three numerators over \(432q_0\).
At 3 use \(t=2\) and cancel 177147. These are statements about the
output coordinates, without any additional condition on local matrices.

Nevertheless **no rational parameter** gives three integral coordinates.
If \(t\) has a pole of order \(e>0\) at any prime other than 7, then
\(r(t)\) has valuation \(-6e\), whereas \(q_0(t)\) has valuation at
least \(-4e\). Thus \(x-z=-r/(216q_0)\) is not integral there.
At 7 the corresponding valuations are \(4-6e\) and at least \(3-4e\),
still impossible. Consequently \(t\) must be integral.
Writing \(s=t-29\), one has
\[
 q_0(t)=7(7s^2+318s)^2+79884s^2+170100(s-2)^2+212000976 .
\]
Thus \(m=-(x+z)=D/q_0(t)\) satisfies \(0<m<21\).
If \(m\) were an integer, then \(7\mid m\) and
\(5(m/7)\equiv D/7\equiv6\bmod7\), so \(m\equiv28\bmod49\),
a contradiction. This rules out just this conic.
The level has the representation \(847=8^3+(-2)^3+7^3\).

[Dec29FXGrid847.lean](Dec29FXGrid847.lean) checks the homogenized
polynomial identity, the denominator and size contradictions, the
two cancellations and the separate integral point. The lifting and
geometric interpretation are on paper.
