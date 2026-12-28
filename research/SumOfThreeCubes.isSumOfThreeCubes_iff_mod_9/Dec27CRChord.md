# A line with two large coprime denominators and a primitive third point

For every modulus \(M>0\) and every \(n\not\equiv\pm4\bmod9\), there are
arbitrarily large positive levels \(N\equiv n\bmod M\) supporting a line with
these properties.

* Its three distinct intersections with \(F(X)=N\), \(F(X)=\sum X_i^3\),
  are rational and one is a primitive integral point.
* The other two points have relatively prime least positive denominators.
  Each denominator is greater than \(N/C\) for a single \(C>0\) fixed
  before the height threshold and depending on \(n,M\).

The line and denominator certificates are checked in
[Dec27CRChordLarge.lean](Dec27CRChordLarge.lean), theorem
\(\mathrm{ThreeCubesResearch.CubicReturn.Chord.every\_class}\), with
[Dec27CRChordGrowth.lean](Dec27CRChordGrowth.lean) proving a full progression
of parameters. The theorem gives consecutive unreduced clearing factors
\(R,R-1\). A least positive clearing denominator divides every clearing
factor by the division algorithm. Two identical points would therefore
be integral, ruled out by the strict lower bound and \(N>C\).
The moving level is essential to the proof.

## Three intersections

For rational vectors \(U,V\), put
\[
 [X^2,Y]=\sum X_i^2Y_i,\qquad
 W=F(U),\quad R=F(V),\quad [U^2,V]=[V^2,U]=m,\quad n'=W+R-3m.
\]
This condition also says \(F(U+\omega V)=n'\) for a primitive cube root
of unity \(\omega\). The binary form on the span is
\(F(AU+BV)=WA^3+RB^3+3mAB(A+B)\). If \(WR(W-R)n'\ne0\),
then \(WA+RB=n'\) cuts out three intersections, with multiplicity,
\[
 P=U+(1-3m/R)V,\qquad Q=V+(1-3m/W)U,\qquad
 H=\frac{(n'+R)U-(n'+W)V}{W-R}.
\]
Substitution verifies each expression and the direction \(WV-RU\)
has cubic value \(n'WR(W-R)\).

Use \(U=(u,-u,1)\), \(W=1\), \(V=(X,Y,c)\) integral with
\[
 s=X+Y,\quad c=1+ush,\quad d=X-Y=u-hc,\quad m=u^2s+c.
\]
The parity condition is \(2\mid s+d\). Then
\(us(d-u)=c-c^2\), so both mixed terms have the required value.
Also \(\gcd(s,c+1-3m)=1\), proving primitivity of \(Q\).
The parameter on \(n'U+B(V-RU)\) is \(1\) at \(Q\),
\((R-3m)/R\) at \(P\), and \((n'+1)/(R-1)\) at \(H\).
The homogeneous factorization and rational evaluation are proved in
[Dec27CRChordBase.lean](Dec27CRChordBase.lean) and
[Dec27CRChordLine.lean](Dec27CRChordLine.lean).

## Denominators

Suppose \(s\ne0,\ u\ge2,\ \gcd(1-u^6,m)=1\).
Since \(m=1+us(u+h)\),
\(d=(u-h)m-u^3s\) and \(c=m-u^2s\), one has
\(4R=s^3+3sd^2+4c^3\equiv s^3(1-u^6)\pmod m\).
Hence \(\gcd(R,m)=1\).
The first two coordinates of \(V-RU\) sum to \(s\) and the third
is \(c-R\equiv 1+ush\pmod R\). Thus \(t\) clears \(P\) exactly when
\(R\mid 3t\). If \(t\) clears \(H\), summing the first two coordinates and
using \(n'+1=(R-1)-3us(h+u)\) gives
\[
 R-1\mid 3us^2(h+u)t.
\]
At \(h=-u\), \(4(R-1)=s^3(1-u^6)\). Reducing the polynomial identity
modulo \(h+u\) therefore yields
\(R-1\mid 3us^5(1-u^6)t\).
See [Dec27CRChordClear.lean](Dec27CRChordClear.lean).

## Local choices and growth

Choose \(e=\pm1\) with \(en+1\equiv0,\pm1,\pm2\bmod9\). At each
prime except seven take \(u=0,\ s=X+Y,\ h=Y-X\), giving \(m=1\)
and \(n'=X^3+Y^3-1\). The local binary sum theorem
[Dec28CubeLocal.lean](Dec28CubeLocal.lean) applies after replacing the
right side \(en+1\) by an integer congruent to it at the desired prime
power and modulo nine, and congruent to one modulo seven.

At seven take \(u=1\). For the seven residues \(en=0,\ldots,6\), the
respective \((s,h)\) choices
\[
 (1,2),\ (1,1),\ (2,3),\ (6,1),\ (1,0),\ (5,0),\ (1,6)
\]
have \(m\ne0\bmod7\) and nonzero derivative in \(h\) of
\(4n'=s^3+3sd^2+4c^3+4-12m\). Lift in \(h\). See
[Dec27CRChordSeven.lean](Dec27CRChordSeven.lean) and
[Dec27CRChordLocal.lean](Dec27CRChordLocal.lean).

Combine these choices modulo prime powers covering \(4M\), preserving the
parity at two. Fix \(s,u\) with \(es>0,\ u\ge2\) and impose \(h\equiv-u\)
at all additional primes dividing \(1-u^6\), giving \(m\equiv1\) there.
[Dec27CRChordPatch.lean](Dec27CRChordPatch.lean) proves this step.
On the resulting progression as \(h\) increases, \(4n'\) is quartic
with leading coefficient \(3s^3u^2\), and \(em\) grows linearly.
Thus \(N=en'\) is arbitrarily large, \(N\equiv n\bmod M\),
and \(N<|R|,\ N<|R-1|\). Multiply all coordinates by \(e\), and
take \(C=3+|3us^5(1-u^6)|\).

## Inverse restrictions at an exact level

Now \(T=(x,y,z)\) is the **output** \(Q\). Write \(s=x+y,\ \delta=x-y\).
For \(U=(u,-u,1)\), rational \(V,m\) with both mixed terms equal to \(m\)
and \(T=V+(1-3m)U\) exist exactly when
\[
 3(su^2+z)^2-4s\delta u+1-4z^2=0.
\]
Indeed \(m=(1-su^2-z)/2\), and the other mixed term yields this
quartic. This equivalence is [Dec27CRChordInverse.lean](Dec27CRChordInverse.lean).

Take integral \(T\), rational \(u=a/b\) in lowest terms, \(b\ne0\).
Then \(b^2\mid s\). To see this let \(g=\gcd(s,b^2),\ s=gL,\ b^2=g r\).
The quartic, after multiplying by \(b^4/g^2\), gives
\[
 3(La^2+zr)^2=4L\delta a b r+(4z^2-1)r^2.
\]
The bracket on the left is prime to \(r\), so \(r\mid3\). Consequently
\(r\mid b\), whence \(r^2\mid3\) and \(r=1\).
Writing \(s=l b^2\) gives
\[
 z^2-1=l a(3l a^3+6az-4b\delta).
\]
In particular \(l\mid n^2-1\) at \(n=F(T)\), since \(n\equiv z^3\equiv z\bmod l\).
See [Dec27CRChordRoot.lean](Dec27CRChordRoot.lean) and
[Dec27CRChordLimit.lean](Dec27CRChordLimit.lean).
For \(z^2\ne1\) the numerator satisfies \(|l a|\le |z^2-1|\).

If \(V\) is integral then \(1-3m=z-V_3\) is integral, and
\((1-3m)a/b=x-V_1\) is integral as well. Thus
\(2b\mid3l a^2+3z-1\). Substitution in the quartic implies
\(b\mid3z^2-1\), so \(b\mid27n^2-1\). In particular
\[
 x+y\mid (n^2-1)(27n^2-1)^2 .
\]
This is [Dec27CRChordInteger.lean](Dec27CRChordInteger.lean).
For \(n\ne\pm1\) there are only finitely many possible pair sums.
Even with rational \(V\), the inverse quartic has no rational root for
any ordering of \((2,2,5)\), at level \(141\). This last fact is checked
in [Dec27CRChordStop.lean](Dec27CRChordStop.lean).
It concerns a specific triple, without excluding other representations
of the same level. The general existence question remains open here.
