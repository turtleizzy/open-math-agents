# Two exceptional directions in the sextic chart

Use the notation \(n,P,u,a,d,g,h,K,S_0,D_0,Z_0,w,m,X,Y,Z\) of
[the sextic construction](Dec26Sextic.md), in its fixed-\(P=n-u^3\) specialization.
Here \(n\) is nonzero and \(u,w\) are nonzero rationals.
Assume \(n\) cubefree only in §2.
These are results on paper. They do not settle the general three-cubes problem.

## 1. The drop to degree five fails already at 3

Allow \(u=u_0+\lambda h\) while keeping \(g=1+dh\), with rational constants.
The coefficient of \(h^6\) in \(S_0\), a polynomial of degree at most six, is
\[
 (1/4-d^2)\,N_{\mathbb Q(J)/\mathbb Q}
             \left(\lambda^3-n(d+J/2)^3\right),\qquad J^2=-3.
\]
Indeed the coefficients of \(u^6,nu^3,n^2\) are of degrees at most
\(0,3,6\) in \(h\), with leading terms
\[
 1/4-d^2,\quad -2(1/4-d^2)d(d^2-9/4)h^3,\quad
 (1/4-d^2)(d^2+3/4)^3h^6
\]
in the respective degrees. The coefficient of \(J\) in \((d+J/2)^3\)
is \(3(4d^2-1)/8\). Thus the only directions giving degree at most five
are \(d=\pm1/2\).

**Proposition.** Assume \(v_3(n)=1\). For either exceptional \(d\), no rational
\(u,h\) give integral \(Z\) and \(S_0\) a rational cube. In fact with integral
\(X,Y,Z,m\) the congruence \(m\equiv X+Y\bmod9\) is impossible.

The simultaneous replacement \(d,h\mapsto-d,-h\) preserves \(S_0,Z\).
For \(d=1/2,\ H=h+1\), substitution gives
\[
\begin{aligned}
 S_0&=-n(nA+B u^3),\\
 -3u^2 P Z&=n^2 C^2+nD u^3+u^6,\\
 A&=H^5-H^4+3H^3+H^2+2,\qquad B=(H+2)^2-6,\\
 C&=H(H^2-H+2),\qquad D=2H^3+H^2-2H+3 .
\end{aligned}
\]
Write \(k=v_3(u),\ t=v_3(H)\) with \(v_3(0)=+\infty\).
If \(t<0\), then \(v_3(C)=v_3(D)=3t\).
The three terms of the second numerator have minimum valuation
\(2\min(1+3t,3k)\), attained just once as \(1+3t\ne3k\).
This is strictly below \(1+2k+\min(1,3k)\), the denominator valuation.
If \(t\ge0,\ k<0\), the numerator has valuation \(6k<1+5k\).
Therefore \(k,t\ge0\).

For \(k\ge1\), integrality of \(Z\) forces \(3\mid C\), hence \(3\mid H\),
so \(A\) is a unit and \(v_3(S_0)=2\).
For \(k=0\) and \(H\not\equiv1\bmod3\), \(B\) is a unit and \(v_3(S_0)=1\).
For \(k=0\) and \(H\equiv1\bmod3\), we have \(v_3(B)=1,\ 3\mid A\),
so \(v_3(S_0)=2\). This proves the cube assertion.
If the stated congruence held, then \(X^3+Y^3+Z^3\equiv n\bmod9\).
All three would be units of the same sign modulo three, making \(m\)
and \(X+Y\) units. But \(m=Pw^2\) would then force \(k=0,\ v_3(w)=0\),
whereas \(X+Y=S_0/(P^2w)\) has positive valuation.

**Corollary for polynomial lifts.** Let \(u\ne0\) be fixed. Suppose
\(a,g,h\in\mathbb Q[t]\), at least one nonconstant, with
\(h\not\equiv0\), satisfy
\[
                 n(K^2-1)-u^3(g-1)=uha .
\]
If \(v_3(n)=1\) and \(\deg S_0\le5\), then no specialization with
integral \(X,Y,Z,m\) has \(X+Y\equiv m\bmod9\).

Indeed put \(D=\max(\deg g,\deg h)\ge1\). With \(q=g+Jh/2\), expansion gives
\[
 h^2S_0=-(g^2-h^2/4)N(nq^3-u^3)
       +2P\big[nK(g^2-3h^2/4)-u^3g\big]-P^2 .
\]
The norm has degree \(6D\), since \(K\) has degree \(2D\).
The factor \(g^2-h^2/4\) cannot vanish identically, since then the
equation for \(a\) reduces modulo the nonconstant \(h\) to \(P=0\).
If the factor has degree \(2D\), the display gives \(\deg S_0\ge6D\).
Otherwise \(\deg h=D,\ g=\pm h/2+b\) with \(\deg b<D,\ b\ne0\).
Then \(\deg S_0=5D+\deg b\), forcing \(D=1\) and \(b\) constant.
Reduction modulo \(h\) gives \(b=1\) or \(u^3=n(b+1)(b^2+1)\).
The latter is impossible if \(v_3(b)<0\), by valuations. Otherwise
\(v_3(u)\ge1,\ v_3(P)=1\), incompatible with the necessary unit
\(m=Pw^2\). The case \(b=1\) was just excluded by the proposition.

The corollary leaves out the conic \(h\equiv0\), and it requires fixed \(u\).
For example, \(g=-1+h/2,\ u=\lambda h\) gives degree at most five
with leading coefficient \((n+\lambda^3)(n+2\lambda^3)\).
This last direction passes through the other degenerate point at \(h=0\).

## 2. A fourth-degree numerator and a denominator restriction

Consider instead \(g=h/2,\ h\ne0\), and put \(L=n h^4+h u^3-P\).
Direct substitution gives
\[
 S_0=-P(L+2P)/h^2,\quad
 Z=-\frac{L^2+3hu^3P}{3h^2u^2P},\quad
 D_0=\frac{L(2L^2+9hu^3P)}{9h^3u^3}.
\]
Thus the numerator of \(S_0\) in \(h\) at fixed \(u\) has degree four.
The opposite direction \(g=-h/2\) is obtained by changing the sign of \(h\)
and interchanging \(X,Y\).

**Proposition.** Suppose the exact equation \(S_0=(Pw)^3\) holds, and
\(r=X+Y=Pw^2,\ Z\) are integers. There are signed nonzero coprime integers
\(c,e\) with
\[
                 h=1/e,\qquad u=c/e,\qquad \gcd(e,n)=1.
\]
In particular, put \(F=n+c^3,\ \Pi=ne^3-c^3,\ Q=e\Pi\). Then
\[
 \begin{aligned}
 r^3&=(F+Q)^2/Q,\qquad 3c^2Z=4n+c^3-r^3,\\
 Z+c&=-(F-Q)^2/(3c^2Q),\\
 X-Y&=r(F-Q)(2Z-c)/(3c(F+Q)).
 \end{aligned}                                                    \tag{1}
\]
Conversely, given these integer parameters, if \((F+Q)^2/Q\)
is a nonzero integer cube and the displayed \(Z,X-Y\) are integers
with \(X-Y\equiv r\bmod2\), then one gets an integral triple by the
two half sums. A necessary divisibility test on the parameters is
\[
               Q\mid F^2,\qquad \Pi\mid n^2(e^3+1)^2.
\]

For the denominator assertion, at any rational prime write
\(v=v_p,\ k=v(u),\ N=v(n)\in\{0,1,2\},\ j=v(P)\).
The key valuations come from \(Z\) above and
\[
                         r^3=(L+2P)^2/(h^4P).
\]

* If \(v(h)=A>0\) and \(3k\ne N\), then
  \(v(L+2P)=j=\min(3k,N)\le2\), so \(v(r^3)=j-4A<0\).
  Equality \(3k=N\) forces \(k=N=0\). Now if \(j\ne A\), we have
  \(v(L+2P)=\min(j,A)\), again impossible. For \(j=A\),
  integrality of \(r\) forces \(P\equiv-hu^3\bmod p^{A+1}\).
  Hence \(L^2+3hu^3P\equiv h^2u^6\bmod p^{2A+1}\), of valuation \(2A\)
  against denominator valuation at least \(3A\).
* If \(v(h)=0,\ k<0\), integrality of \(r\) forces \(h\equiv1\bmod p\)
  since \(L+2P=(h-1)u^3+n(h^4+1)\). The numerator in \(Z\) then has
  valuation \(6k\), as after division by \(u^6\) it is congruent to
  \((h+1)^2-3h\equiv1\bmod p\). The denominator has valuation at least \(5k\).
* Suppose \(v(h)=-B<0\). If \(3k<N-3B\), then \(k<0,\ j=3k\).
  The term \(hu^3\) dominates \(L\), so the numerator in \(Z\)
  has valuation \(6k-2B<5k-2B\). If \(3k>N-3B\),
  the term \(nh^4\) dominates \(L\), and \(L^2\) dominates the numerator
  since \(j\ge\min(3k,N)>N-3B\). Its valuation \(2N-8B\)
  is strictly less than \(-2B+2k+j\). For \(k\le0\) this follows from
  \(2N-6B<6k\le5k\), and for \(k\ge0\) from \(N-3B<0\).
  Thus necessarily \(3k=N-3B\), giving \(N=0,\ k=-B\).

This proves the denominator restriction. Substituting \(h=1/e,u=c/e\)
gives \(L=(F-Q)/e^4\), whence (1). Conversely take \(w=S_0/(rP^2)\).
Then \(w^2=r/P\) and \(S_0=(Pw)^3\) by \(r^3=S_0^2/P^3\).
The two divisibilities follow from \(r^3\) integral and
\(F+\Pi=n(e^3+1)\).

There is a further test for \(v_3(n)=1\) and integral \(X,Y,Z\).
We have \(3\nmid e\). If \(3\mid c\), then \(F+Q\) and \(Q\) both have
valuation one at three, impossible by (1). So \(F,Q\) are units.
Also \(r\) is a unit by the three-cubes congruence, hence \(e\equiv-1\bmod3\).
In fact
\[
                             X\equiv Y\bmod9.
\]
Indeed \(F-Q=(e+1)[n(1-e)(1+e^2)+c^3]\).
Writing \(b=v_3(e+1)\), we get \(v_3(F-Q)=b,\ v_3(Z+c)=2b-1\)
when \(e\ne-1\). For \(b\ge2\) use \(3\mid 2Z-c\) in (1).
For \(b=1\) we have \((Z+c)/3\equiv-c\bmod3\), hence
\(9\mid2Z-c\) and (1) still gives \(9\mid X-Y\).
When \(e=-1\), \(F=Q\) and \(X=Y\) directly.

The fourth-degree chart thus gives a restricted search for exact solutions.
It does not produce parameters for each level.
