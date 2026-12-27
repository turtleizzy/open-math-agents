# A quartic square error divisible by all powers of a prescribed modulus

Let \(n\) be any signed integer, \(M>1\), subject only to
\[
 3\mid M\quad\Longrightarrow\quad n\bmod9\in\{1,2,3,6,7,8\}.
\]
In particular an admissible multiple of nine can use every \(M\) coprime to three. Choose either sign. There exist fixed integer polynomials \(x,c,A,J\) of degrees \(7,3,9,4\) such that for **every** \(k\ge0\) there is an integer \(M^k\le u<13M^k\) with the following properties. At \(u\), \(J=12j\) for an integer \(j\) divisible by \(M^k\). We have
\[
 \begin{split}
 K&=A^2-4j,\qquad K\equiv c^2\bmod4,\qquad 3cK=4(n-x^3)-c^3,\\
 y&=(c+A)/2\in\mathbb Z,\qquad z=(c-A)/2\in\mathbb Z,\qquad
 x^3+y^3+z^3=n+3cj .
 \end{split}
\]
Writing \(H=|A|\), for large \(k\) the sign of \(j\) is the chosen sign and
\[
     H\asymp M^{9k},\qquad c\asymp H^{1/3},\qquad
     |x|\asymp H^{7/9},\qquad |j|\asymp H^{4/9}.
\]
All implicit constants can depend on the fixed family. The [simultaneous lifting theorem](Dec27MarkedTower.lean) and the [leading terms](Dec27MarkedLimits.lean) are proved in Lean. The displayed estimates follow from these limits on paper. The sign and the modulus may be prescribed together. The family also has a positive integer parameter \(g\) coprime to \(12M\) that can be chosen in \((Lp,Up)\) for every sufficiently large integer \(p\), for any fixed \(0<L<U\).

For a [row](Dec27GERows.lean), \(K\) a square would give an exact solution. In particular \(|j|<M^k\) would suffice by [divisibility](Dec27MarkedRows.lean). In these particular sequences \(|j|/M^k\asymp H^{1/3}\), and \(0<4|j|<2H-1\) eventually puts \(K\) strictly between consecutive squares. These are approximations to the square test. They do not establish existence of an exact solution.

## The quartic

Extend the [split cubic shift](Dec27IDSplit.md). Fix \(g,b,l,d\) with \(n=b^3+gl\), and let \(P=b^2+3gd\). For any \(u\) put
\[
 \begin{aligned}
 t&=b-3gu,& a&=d+u(t+b),& c&=l+3u(t^2+tb+b^2),\\
 R&=l-3bd+3uP,& x&=t-3a^2c,& A&=6a^3c-3at.
 \end{aligned}
\]
Then \(n=t^3+gc,\ P=t^2+3ga,\ R=c-3at\), and
\[
 J=R(2c-R)-4g=c^2-9a^2t^2-4g.
\]
The [row identity](Dec27MarkedRows.lean) follows whenever \(12\mid J\), since \(c\equiv A\bmod2\) then follows from the same identity. The leading coefficients of \(x,c,A,J\), in that order, are
\[
               -729g^4,\quad 27g^2,\quad -4374g^5,\quad162g^2 P.
\]

## One family for arbitrarily high precision

Set \(B=288\cdot6^4=2^9 3^6\), let \(h=B\) if \(3\mid M\) and \(h=2^9\) otherwise, and take \(m=12h^2 M\). First solve
\[
 n\equiv t^3+g_0 c,\qquad c^2\equiv4g_0+9a^2t^2,\qquad st\equiv6\pmod m,
 \qquad (m,g_0)=1 .
\]
At primes \(p\ge5\), choose \(t,U,V\) nonzero modulo \(p\) with \(t^3+UV(U+V)=n\) in the field. The [finite-field proof](Dec27MarkedField.lean) uses \(U=X^2/Y,V=Y^2/X\) to turn \(UV(U+V)\) into \(X^3+Y^3\) at the larger primes. Lift \(t\) and take \(g_0=UV,c=U+V,3at\equiv U-V\). At two use \(t=1\) for odd \(n\), \(t=2\) otherwise, \(U=1\), and lift \(V(V+1)=n-t^3\) with \(V\) odd. At powers of three above three, choose \(t\in\{-1,1,3\}\) and \(U=\pm1\) modulo nine such that \(n\equiv t^3+2U^3\). Lift \(U\) with \(V=U,a=0\). For modulus three itself take \(t=n-2,U=V=1\). See the [prime powers](Dec27MarkedLocal.lean) and [CRT](Dec27MarkedCRT.lean).

By the [root interval theorem](Dec27DicksonWindow.lean), choose a positive \(g\equiv g_0\bmod m\) admitting a cube root of \(n\) modulo \(g\). Impose that root and \(b\equiv t\bmod m\) simultaneously. Then \(l=(n-b^3)/g\) is integral and \(l\equiv c\bmod m\).
We may take \(d\equiv\pm a\) separately at each prime power dividing \(m\). Write
\[
 F(d)=J'(0)=18b(lb-2db^2+3gd^2).
\]
At each prime power choose the sign so that \(F(-d)\) is a multiple of \(F(d)\) in the residue ring. This is possible since the ideals of that ring are linearly ordered. For \(\Delta=F(-d)-F(d)=72db^3\),
\[
 4lb^2 F(d)-\big(l(3gd-2b^2)+9db^3\big)\Delta
  =72b^4(l^2-9d^2 b^2)\equiv288gb^4\bmod m .
\]
Multiplication by \(s^4/g\) in the residue ring gives [a multiple of the derivative equal to \(B\)](Dec27MarkedSigns.lean). Changing \(d\) by multiples of \(m\) [prescribes the sign of \(P\)](Dec27MarkedSeed.lean).

Since \(B/h\) is a unit modulo \(M\), there is \(w\) with \(wJ'(0)\equiv h\bmod hM\). Also \(12h^2M\mid J(0)\). If \(12hM\mid u\) and \(J(u)=12h^2 M^i v\) with \(i\ge1\), replace \(u\) by \(u-12h M^i v w\). Taylor expansion gives divisibility by \(12h^2 M^{i+1}\). Finally reducing modulo \(12M^k\) gives an argument in the desired interval. See the [singular lifting proof](Dec27MarkedTaylor.lean).
