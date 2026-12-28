# A cube divisor before two short lifts

For a nonzero signed level \(n\not\equiv\pm4\bmod9\), fix **any**
prime \(p>\max(126,|n|)\) with \(p\equiv2\bmod3\).
There are arbitrarily large positive \(d\), with integers \(x,r,k\), such that
\[
 n=x^3+d^3r,\quad nx<0,\quad (d,42n)=1,\quad
 d\equiv1,\quad r\not\equiv0\pmod p.
\]
Here \(r\) is a sum of two integral cubes over every \(\mathbb Z_\ell\).
Write \(M=d^3p^{5k}\), where \(k>0\). Then
\[
 d^{823}\le M^{171}\le p^{855}d^{823}.
\]
For **every** pair of integer centers \(u,v\) there are \(y,z,t\) with
\[
 d\mid y,\qquad d\mid z,\qquad
 n=x^3+y^3+z^3+Mt,\qquad p\nmid t,
\]
\[
 \max(|x|,|y-u|,|z-v|)^{823}\le C_{n,p}M^{357}.
\]
The same \(M,x,d,r,k\) work simultaneously at every center. See
[fixed_prime](Dec27IDGrid.lean), whose type includes the condition
on the binary residual through the structure Large.

## Construction

Start with the [two-stage lift](Dec28CubeFamily.md). Its progression
modulo \(126\) allows imposing \(p\mid m\). The explicit formulas give
\(p\mid x\), \(d\equiv1\) and \(r\equiv n\bmod p\), and
\(|x|^{57}\le B_nd^{119}\) with \(B_n\ge1\).
Choose a positive \(k\) just after the crossing
\[
 d^{62}\le P^{171}\le p^{171}d^{62},\qquad P=p^k.
\]
Consequently \(|x|\le B_ndP^3\). The two
[greedy unit lifts](Dec27CRGreedyLift.lean) applied to \(r\), then
to the first quotient, give
\[
 r=a^3+P^3l,\qquad l=b^3+P^2t,\qquad p\nmid lt,
 \qquad |da-u|,|dPb-v|\le dP^3.
\]
Set \(y=da,\ z=dPb\). The [selection and lifts](Dec27IDGridLift.lean)
preserve the large divisor of the first difference. The
[power comparisons](Dec27IDGridBounds.lean) use
\[
 M^{171}=d^{513}(P^{171})^5,\qquad
 (dP^3)^{823}=(P^{171})^4 d^{823}P^{1785}
 \le p^{684}M^{357}.
\]
Thus \(C_{n,p}=B_n^{823}p^{684}\) works.

These are congruences. Requiring the final quotient to be a unit was
a choice in the two lifting steps, so the displayed witnesses themselves
cannot give a zero quotient. At zero centers their size bound permits
\(|t|=O_{n,p}(M^{248/823})\). An exact representation would follow
from an integral binary representation of \(a^3r\) for some \(a\mid d\).
No such global binary representation is obtained here.
