# A split chart with simultaneous denominator control

Let \(n>0,\ n\bmod 9\notin\{4,5\}\), and let \(S\) be any set of \(m\) primes, with no size restriction on the primes. There exist positive rationals satisfying
\[
       x^3+y^3+z^3=n,\qquad
       \min(x,z-x,y-z)>n^{1/3}/5
\]
whose least common denominator \(q\) avoids every prime in \(S\) and satisfies
\[
       q\ll n^{17/3}(1+m)^{O(1)}. \tag{1}
\]
In particular this bound works with any subset of the primes dividing \(n\). It also gives infinitely many pairwise coprime denominators on any fixed level, by excluding those previously used and using the construction at large scale as explained below. The exponent of \(n\) improves the one in [the two-chord estimate](Dec29AGIUniform.md) for arbitrary prime exclusions. Without prime exclusions [the rounded Richmond estimate](rounded_richmond_common_denominator.md) is much smaller. That chart has an unavoidable denominator at three for \(3\parallel n\).

There is a quantitative version for rough denominators. Fix \(0<\eta\le 1/3\) and put \(T=c n^\eta\), where \(c>0\) is a sufficiently small absolute constant. There are effective absolute constants \(\delta,C>0\) such that for \(n\) sufficiently large in terms of \(\eta\) and \(m\le T^\delta\), the displayed chamber contains triples with the following **distinct exact denominators**, all coprime to \(n\) and to every prime in \(S\), and with every prime factor exceeding \(T^\delta\).
\[
\begin{array}{c|c|c}
 &\text{size of }q &\text{number of distinct }q\\ \hline
 9\nmid n & q\asymp n^{17/3}T^9 &\gg_\eta T^2/(\log T)^C\\
 9\mid n & q\asymp n^{8/3} &\gg n^{1/3}/(\log n)^C
\end{array} \tag{2}
\]
Thus the number of prime factors, counted with multiplicity, is bounded in terms of \(\eta\). All constructions are effective. Negating the triple treats negative levels. Neither estimate forces \(q=1\).

The [Lean checks](Dec29AGISplitChart.lean) cover the chart and transfer identities, expansions at three, small-prime certificates and the last polynomial identity for \(9\mid n\). The size estimates and arithmetic arguments below are paper proofs.

## A two-step map for \(9\nmid n\)

For integer parameters \(u,r\) put
\[
\begin{aligned}
 h&=n-u^3-2r^3,& M&=h^2+9nr^3,& D&=3urM,\\
 P&=-27n u^3 r^3,& Q&=2h^3-27nr^3(u^3+2r^3),&
 R&=9nur^2(h+3r^3).
\end{aligned}
\]
The identity
\[
       4nD^3=P(P^2-Q^2)+4R^3
\]
gives a split representation \(n=c_0^3+ab(a+b)\) with \(a=(P+Q)/(2D), b=(P-Q)/(2D), c_0=R/D\). The split surface also occurs in [the rotation transfer](Dec26GCRotate.md). Here we preserve the third coordinate \(c_0\). Put
\[
\begin{aligned}
 H&=3P^2+Q^2,& C_0&=6DH,\\
 X&=9P(P^2-Q^2)+Q(9P^2-Q^2),&
 Y&=9P(P^2-Q^2)-Q(9P^2-Q^2),&
 Z&=6RH .
\end{aligned}
\]
Then \(X^3+Y^3+Z^3=n C_0^3\), so use \((x,y,z)=(X,Y,Z)/C_0\).

Write \(A=n^{1/3}\), let \(0<r/A\) be sufficiently small and let \(\lambda=r/(A-u)\) be sufficiently close to \(2/3\). Uniformly in that range
\[
      h\asymp A^2r,\quad M\asymp A^4r^2,\quad
      D\asymp A^5r^3,\quad H\asymp A^{12}r^6,\quad
      C_0\asymp A^{17}r^9. \tag{3}
\]
Indeed as \(r/A\to0\), the limiting values of \(P/(AD),Q/(AD),R/(AD)\) are respectively
\[
       -\lambda^2,\qquad (2-\lambda^3)/\lambda,\qquad \lambda.
\]
These follow by substituting \(u=A-r/\lambda\) in the formulas. The normalized expressions extend continuously to \(r/A=0\) for \(\lambda\) near \(2/3\). At \(\lambda=2/3\) the limiting triple divided by \(A\) is
\[
        (9613/31158,\ 27323/31158,\ 2/3).
\]
This proves the chamber condition uniformly for \(r\in[T,2T]\), \(T\le c A\), and an interval of \(u\)'s of length \(\gg T\) for each such \(r\).

## Two and three

Require \(r,u\) odd. Then \(M,D\) are odd. If \(n\) is odd then \(P,Q\) are odd, \(v_2(H)=2\) and \(8\mid X,Y\). If \(n\) is even then \(\min(v_2(P),v_2(Q))=1\), since \(h\) is odd. After dividing both by two the new \(H\) is odd or has valuation two. In the latter case both new arguments are odd and again the new \(X,Y\) are divisible by eight. By homogeneity, the triple is always integral at two and \(v_2(C_0)\in\{3,5\}\).

Use the following choices at three.

* If \(n=3k\) with \(3\nmid k\), take \(r\equiv u\equiv k\bmod3\). Then \(9\mid h\), \(v_3(M)=3\), \(v_3(D)=v_3(P)=4\), \(v_3(Q)\ge5\), \(v_3(R)\ge4\).
* If \(n\equiv\pm2\bmod9\), take \(r\equiv n,\ u\equiv-r\bmod3\). Then \(h=3s,\ s\equiv-r\bmod3\), so \(M/9\equiv2\bmod3\). Hence \(v_3(D)=v_3(P)=3\), \(v_3(Q)\ge4\) by \(Q/27=2s^3-nr^3(n-3s)\), and \(v_3(R)\ge3\).
* If \(n\equiv\pm1\bmod9\), take \(3\parallel u\) and \(v_3(n+r^3)=2\). Among the three lifts of \(r\equiv-n\bmod3\) to residues modulo nine, precisely two give this valuation since their cubes are distinct modulo \(27\). Writing \(n=9s-r^3,\ u=3v\), the expansion of \(D/243\) reduces to \(v r^4 s\) modulo three. Also \(v_3(P)=6,\ v_3(Q)\ge6,\ v_3(R)\ge5\). For instance
\[
 Q=2(n+r^3)^2(n-8r^3)+u^3(-6(n-2r^3)^2-27nr^3)
       +6u^6(n-2r^3)-2u^9 .
\]

In each row first divide \(D,P,Q,R\) by \(3^{v_3(D)}\). In the first two rows the new \(P\) is a unit and \(3\mid Q\), so \(v_3(H)=1\) for the new arguments and \(9\mid X,Y\). In the last row write the new \(P,Q\) as \(3p,3q'\) with \(p\) a unit. After removing the factor \(27\) common to all four output coordinates, the denominator becomes \(2D(3p^2+q'^2)\) in terms of the scaled \(D\), and the first two numerators are \(X(p,q'),Y(p,q')\). If \(3\mid q'\) they are divisible by nine, and otherwise the denominator is a unit. Consequently there is no denominator at three and the original \(v_3(C_0)\) belongs to \(\{14,11,18,19\}\).

## Other primes

For \(p\ge5\), if \(r\) is a unit at \(p\), the condition \(p\nmid C_0\) excludes at most 25 classes of \(u\) modulo \(p\). Indeed \(u M H\) has degree 25 and leading coefficient four. At the primes below 29 the following table gives choices ensuring at least one allowed class. Normalize \(\nu=n/r^3,\ b=u/r\bmod p\), so the test becomes \(b M(\nu,b,1) H(P(\nu,b,1),Q(\nu,b,1))\ne0\).

| \(p\) | candidates for \(b\) | coverage |
|---|---|---|
| \(5,11,17,23\) | \(1\) | all \(\nu\) |
| \(13,19\) | \(1,2\) | all \(\nu\) |
| \(7\) | \(1,3\) | \(\nu\ne2\) |

At seven choose \(r\equiv1\) or \(-1\) to avoid \(\nu=2\). The table follows by direct enumeration, checked in Lean. Together with the choices at two and three this imposes only fixed bounded congruences on \(r\) and then on \(u\).

For counting exact denominators we will arrange the following additional conditions for every prime \(p\ge5\).
\[
 \begin{array}{rl}
  p\mid n &\Longrightarrow p\nmid C_0,\\
  p\mid r &\Longrightarrow p\nmid u(n-u^3),\\
  p\mid u &\Longrightarrow p\nmid 2(n+r^3)^2(n-8r^3).
 \end{array} \tag{4}
\]
Under these conditions the exact denominator is \(C_0\) stripped of its two- and three-parts. Indeed if \(p\mid r\) or \(p\mid u\), then \(P\equiv0\) and \(Q\not\equiv0\), so \(X\) is a unit. If \(p\nmid nur\) but \(p\mid H\) then \(P\) is a unit and \(X+Y\equiv72P^3\ne0\). Finally if \(p\nmid nurH\) and \(p\mid M\), then \(p\nmid R\). Otherwise \(h\equiv-3r^3\) and \(0\equiv M\equiv9r^3(n+r^3)\), forcing \(u^3\equiv n+r^3\equiv0\). This proves the assertion. In particular the full prime-to-six part of \(r\) divides the exact denominator.

## Selection of parameters

We use the elementary sieve in [the previous note](Dec29AGIUniform.md#an-elementary-sieve) with 25 forbidden classes at primes at least 29 in place of 18 at primes at least 19. The same proof applies with \(25/29\) in place of \(18/19\). Thus a fixed bounded congruence and exclusions at \(\le T^{2\delta}\) further primes, each allowing all but at most 25 classes, leave \(\gg T/(\log T)^C\) choices in any interval of length \(\asymp T\), for a sufficiently small effective \(\delta>0\). The further primes must be at least 29 and prime to the bounded modulus.

For (1), take \(T=T_0(1+m)^{1/\delta}\) for a large absolute \(T_0\). When \(T\le c A\), choose \(r\) avoiding zero modulo every prime in \(S\) above 23, using the fixed congruences already described at smaller primes. Then choose \(u\) excluding the roots of \(u M H\) at the same primes. Equations (3) and the local checks prove (1). When \(T>c A\), choose an integer \(a\asymp T\), \(a\ge T/c\), avoiding two, three and every prime in \(S\), by the same sieve. Apply this construction to \(n a^3\), still admissible, and divide the output triple by \(a\). The cost in denominator is at most an extra \(a^{18}\), absorbed in (1). To obtain arbitrarily large denominators for a fixed \(n\) one can instead apply (2) at \(n a^3\) with \(a\) arbitrarily large and coprime to six and \(S\). Division by \(a\) cannot decrease the exact denominator.

For (2) enlarge the exclusions to include all primes \(\le T^\delta\) and all primes dividing \(n\). In addition to these exclusions for \(r,u\), for each selected \(r\) impose (4) by forbidding \(u\equiv0\) or \(u^3\equiv n\) at primes dividing \(r\), and \(u\equiv0\) at primes dividing \(2(n+r^3)^2(n-8r^3)\). The latter integer is nonzero since \(r/A\) is small. The extra exclusions at primes dividing \(r\) concern primes outside the preceding tests. At all other primes the added zero class is already forbidden if a test is present. Only \(O(\log n)\) primes have been added beyond \(S\) and those below \(T^\delta\). The sieve therefore gives \(\gg T^2/(\log T)^C\) pairs after adjusting \(C\). Now (3), (4) and the valuations at two and three show that every exact denominator has the asserted size and prime factors. Each denominator has \(O_\eta(1)\) divisors since it is polynomially bounded and its prime factors exceed \(T^\delta\). In particular there are only \(O_\eta(1)\) choices for \(r\), which divides it. For fixed \(r,q\) there are boundedly many choices for \(C_0\), and for each choice the equation in \(u\) has degree 25. This proves the first row of (2).

## The case \(9\mid n\)

Write \(t=n/9\) and \(w=t/r^3\), and use
\[
      (x,z,y)=\frac{r}{w^2-w+1}
      (3w-1-w^3,\ 3w(1-w),\ w^3+1).
\]
The sum of cubes is \(9r^3w=n\). At \(r/A=(2/9)^{1/3}\) the normalized ordered triple equals \((2/9)^{1/3}(1/2,1,3/2)\), so a fixed interval of \(r\) of length \(\asymp A\) suffices for the chamber. A common denominator is \(r^2G\), where \(G=t^2-tr^3+r^6\). Choose \(r\) odd and a unit modulo three such that \(w\bmod3\in\{0,1\}\), ensuring \(G\) is prime to six. For each \(p\ge5\) one can avoid \(p\mid rG\) by a test of degree seven. For the small primes try \(r\equiv1,-1\), which cannot both fail since then \(2t\equiv0\) and \(G\equiv1\).

The previous sieve and scaling now prove (1), with exponent \(8/3\) in place of \(17/3\). For (2) impose exclusions at \(S\), all primes dividing \(n\) and those below \(T^\delta\). If \(p\mid r\) then the first numerator \(3tr^6-r^9-t^3\) is a unit modulo \(p\). If \(p\mid G\), then \(p\nmid tr\) and \(3tr^3(r^3-t)\) is a unit. Thus \(r^2G\asymp n^{8/3}\) is exact, and the polynomial of degree eight gives at most eight choices of \(r\) per denominator. This proves the second row.
