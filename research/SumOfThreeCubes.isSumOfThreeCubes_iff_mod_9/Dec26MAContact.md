# A rational moving divisor and one explicit denominator cancellation family

Let \(x^3+y^3+a^3=n\) be a rational point, \(s=x+y\ne0,\ w=x-y,\ r=w/s,\ P=n-a^3\). We use \(h,R,T,E,G\) from [the Pell chart](Dec26MANormPell.md), writing \(j=n-ab^2,\ Y=j^2-4bn(a-b)^2\). Put \(F=x+\omega y\) and \(J=1+2\omega\).

## Making the trace equation have a further root

Take any rational \(b,t\) satisfying
\[
        2(r^2+1)t^2-3j(r^2+3)t+12(n-b^3)(n-a^2b)=0.                      \tag{1}
\]
Such parameters exist whenever \(a\ne0\), since \(b=n/a^2,\ t=0\) works. The discriminant in \(t\) is
\[
        3(3r^2+1)(r^2-5)j^2+96(r^2+1)nb(a-b)^2.
\]
Set
\[
 \begin{split}
 p&=rt,\quad q=3j-t,\quad
 U=9G(q+rp)+(p^2+3q^2)^2,\quad
 V=-9Yp+27rYq-9rG-4p(p^2+3q^2),\\
 W&=U^2-3EV^2,\quad K=U^2-9YV^2,\quad
 M=UK+3J(j U^2V-GV^3),\quad L=U+(p+Jq)V.
 \end{split}
\]
For \(WL\ne0\), a second rational point, possibly coincident with the first, is
\[
      X+\omega Y'=\frac{FM}{WL},\qquad Z=b+\frac{hK}{W}.                 \tag{2}
\]
Indeed \(P N(M)=nW^3-(bW+hK)^3\), where \(N\) is the Eisenstein norm. The trace equation is \(\ell(FM\bar L)=sN(L)^2\), with \(\ell(X+\omega Y')=X+Y'\). Before substituting \(U,V\), the difference of these two sides divided by \(s\) is a binary quartic. Its \(U^4\) coefficient is zero, its \(U^3V\) coefficient is \(-3(p+rq-3rj)=0\), and its \(U^2V^2\) coefficient is \(-3\) times the left side of (1). The two remaining coefficients give \(V,-U\) as displayed. Thus the trace equation holds, proving (2). These calculations use \(Y+3j^2=4R(n-a^2 b)\). In particular on (1) we have
\[
                      3Y=-(q-t)(q-r^2 t).
\]
The algebra through the homogeneous sum of cubes is checked in [Dec26MAContact.lean](Dec26MAContact.lean). The rational output has sum \(sN(L)/W\), which does not by itself establish integrality.

## The point at \(b=n/a^2,\ t=0\)

With \(a\ne0\), use the integer-coefficient forms
\[
 \begin{aligned}
 D&=3ns^2+(5n-4a^3)w^2,\\
 S&=3ns(s^2+3w^2),\\
 B&=w\{9a^3ns^2+(11a^3n-8a^6-8n^2)w^2\},\\
 C&=n\{3a^3s^2+(5a^3-4n)w^2\}.
 \end{aligned}
\]
Then
\[
      s'=X+Y'=S/D,\qquad w'=X-Y'=B/(3a^3D),\qquad Z=C/(a^2D).          \tag{3}
\]
These follow from (2) by taking \(U/V=-3j/r\) on the open where these ratios are defined. Independently [Trip.level](Dec26MATrip.lean) proves the identity for (3), which only requires \(aD\ne0\).

There is a geometric check. In the plane with coordinates \((s',w',Z)\) cut out by
\[
                         a^2 Z+(P/s)s'=n,
\]
the involution exchanging \(X,Y'\) fixes the flex at infinity. The tangent at the input keeps \(w'/s'=r\). Besides the double root \(s'=s\), it has root \(s'=-(a^3+n)s/(2a^3-n)\). Join the input to the reflection of that tangent residual under \(w'\mapsto-w'\). The slope of this chord in the \((s',w')\) plane is \(r(a^3-2n)/(3a^3)\). Its further intersection is (3). On smooth planes this is tripling up to sign. The plane identity and the slope are also verified algebraically.

## A primitive integral output from a pair of denominator two

For any odd integer \(k\), set
\[
 \begin{aligned}
 N&=3(81k^2+8),\qquad d=10935k^4+2088k^2+128,\\
 s_1&=4(81k^2+8)(243k^2+16),\\
 w_1&=-9k(177147k^6+26973k^4-168k^2-128),\\
 z_1&=-(81k^2+8)(6561k^4+378k^2-32).
 \end{aligned}
\]
At the level \(N d^3\) the source is \(((4+9k)d/2,(4-9k)d/2,2d)\), with the first two entries strictly half-integral. Formula (3) gives
\[
         ((s_1+w_1)/2,(s_1-w_1)/2,z_1).
\]
This is integral by parity. [Trip.input, specialization, output and represented](Dec26MATrip.lean) verify the displayed identities at scale one and after multiplying through by \(d\), and the integral representation for all \(k\). Both \(d\) and \(N/3\) are units at three. The level has valuation one at three.

For primitivity, \(z_1\) is odd and \(s_1\) is a unit at three. Any other common prime divides \(s_1,w_1\), and cannot divide \(k\). Write \(v=k^2,\ H=177147v^3+26973v^2-168v-128\). The remainders of \(H\) at \(81v+8=0\) and \(243v+16=0\) are \(-512/27,-4096/81\), respectively. This excludes every such prime. Thus the outputs are primitive even though the levels have a large cube factor.

For example \(k=1\) gives \((-871106,963310,-614723)\) at \(607278065080917\). This family cancels a fixed initial denominator after choosing a scale. It does not remove the dependence of that scale on the level.

## A bound when the third input is integral

Suppose \(n>0,\ a\in\mathbb Z,\ P>0,\ n+a^3<0\), and that the output (3) is integral. The pair \(x,y\) can have arbitrary rational denominators. Assume \(w\ne0\) and write \(w=g/k\) in lowest terms. Then
\[
                              |a|^3<24 n^5.                         \tag{4}
\]
To prove it, put \(\lambda=s'/s\). Since \(D=3n(s^2+3w^2)-4(a^3+n)w^2\), one has \(0<\lambda<1\). The integer \(T=a^2(Z-a)=P(1-\lambda)\) is strictly between 0 and \(P\). From (3),
\[
  3nk^2T=-(a^3+n)s'g^2,\qquad
  3a^3P(g-kw')=(a^3-2n)gT.
\]
Hence \(g^2\mid3nT\). The integer \(J_1=-gT-3a^3(g-kw')\) satisfies \(P J_1=ngT\) and \(a^3\mid2nJ_1\). Consequently
\[
 a^6\le4n^2J_1^2<4n^4 g^2\le12n^5T<24n^5|a|^3.
\]
[Dec26MATripBound.lean](Dec26MATripBound.lean) verifies the two cleared identities and this bound. For fixed \(a,n\) in this range the first divisibility bounds \(g\), and \(k^2\mid(a^3+n)s'\), where \(0<s'<s\le(4P)^{1/3}\). Thus only finitely many rational input pairs can work. The latter divisibility, like the primitivity check above, is a paper inference. Other signs, rational third inputs and the varying solutions of (1) are outside this bound.
