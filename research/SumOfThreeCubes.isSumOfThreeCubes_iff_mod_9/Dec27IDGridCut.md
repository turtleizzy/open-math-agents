# A rank-two grid and its associated plane

Use the [grid notation](Dec26Grid.md) with scale one. For a noncube
integer \(n\), consider only grids of the form
\[
 U=r\theta+t\theta^2,\quad \gcd(r,t)=1,\qquad
 A=a+sU,\quad B=b+cU
\]
where \(a,s\) are integers and \(b,c\) are Eisenstein integers. This
assumes a common rational direction for the two nonconstant columns.
It need not hold for all short grids. In particular, the results below
are not restrictions on the set of all three-cube representations.

Write \(B_0=b\bar b,C=c\bar c,T=b\bar c+\bar b c\), and
\(b\bar c-\bar b c=\Delta(1+2\omega)\). Thus
\(4B_0 C=T^2+3\Delta^2\). Put \(\mu=nrt,\ \nu=nr^3+n^2t^3\) so that
\(U^3=3\mu U+\nu\). On comparing coefficients in
\(A B\bar B=\delta(\theta-z)\) one gets
\[
 u=a C+s T,\quad v=a T+s B_0+3\mu s C,\quad
 u=\frac{t\delta}{nt^3-r^3},\quad v=\frac{-r^2\delta}{nt^3-r^3}.
\]
Indeed \(U^2=2nrt+nt^2\theta+r^2\theta^2\), so the constant
equation reads
\[
 a B_0+\nu s C+2nrt\,u=-\delta z.
\]
The two integrality conditions on \(u,v\) imply
\(nt^3-r^3\mid\delta\). The discriminant identity is
\[
 3s^2\Delta^2=3a^2C^2-2au C-u^2+4vs C-12\mu s^2 C^2 .
\]

## A pure direction

With \(U=\theta\), one has \(u=0,\ v=\delta\). If \(s\ne0\),
\[
 3a(\Delta^2-T^2)=-4\delta T,\qquad
 (3aT-2\delta-3a\Delta)(3aT-2\delta+3a\Delta)=4\delta^2 .
\]
This gives
\[
 3|a T|\le4\delta^2+2\delta,\qquad
 3|s B_0|\le4\delta^2+\delta.
\]
In particular, \(a\ne0,\ C\ne0\) imply bounds on every coefficient at
a fixed twist. Indeed \(a C=-s T\ne0\) and \(B_0\ne0\) since
\(T\ne0\). At \(\delta=1\), necessarily \(a C=0\), since
\(3\mid T,\ |aT|\le2\). The discriminant, both bounds, and this unit
conclusion are proved over the integers in
[Dec27IDGridCut.lean](Dec27IDGridCut.lean).

For \(U=\theta^2\), \(u=\delta/n,\ v=0\) so \(n\mid\delta\).
The same formulas with \(a,s\) exchanged, \(B_0,C\) exchanged and
\(\delta\) replaced by \(\delta/n\) in the signed identities, or by
\(|\delta/n|\) in the bounds, follow.

## The extra plane imposed by the pure direction

In the first case, \(C\ne0\) forces \(s\ne0\). Put
\[
 b/c=P+\omega Q,\qquad H=2P-Q=-a/s.
\]
The equations give \(4\delta/(s C)=3(Q^2-H^2)\) and
\(z=H-(n-H^3)s C/\delta\). Hence
\[
 4n=H^3+3H Q^2+3z(H^2-Q^2).
\]
Equivalently, with \(U_1=(H+Q)/2,\ U_2=(H-Q)/2\),
\[
 n=U_1^3+U_2^3+3z U_1 U_2.
\]
Even with an unrestricted twist, this is a second cubic condition.
For \(n\equiv\pm3\bmod 9\) and \(x^3+y^3+z^3=n\), it cannot hold
with both \(U_1,U_2\) integral at three. In fact the two must sum
to zero modulo three, and \(z\equiv n/3\not\equiv0\bmod3\). The
display would give \(1\equiv -U_1^2\bmod3\).

There is an exact rational plane description of the second cubic.
Write \(\psi=x+\omega y,\ \eta=U_1+z+\omega(U_2+z)\). Then
\[
 (\ell\eta-3z)Q(\eta)=n-z^3=\ell(\psi)Q(\psi).
\]
For \(\rho=\eta/\psi=p+\omega q,\ R=Q(\rho)\) this becomes
\[
 (p+q-1/R)x+(p-2q-1/R)y=3z.
\]
Conversely, a nonzero rational Eisenstein \(\rho\) satisfying this
plane equation gives rational \(U_1,U_2\) by the same formula.
This last calculation only concerns the extra cubic. It does not
supply integral grid coefficients.
