# A large cube divisor after fixing two coordinates

For any nonzero signed integer \(n\), there are arbitrarily large
positive \(L\) coprime to \(42n\) and integers \(x,y,R\) such that
\[
 n=x^3+y^3+L^3R,\quad nx,ny<0,\quad
 \max(|x|,|y|)^{207}\le C_n L^{238}.
\]
This is [paired](Dec27IDGridPair.lean). In particular \(R=O_n(L^{31/69})\).
The construction works even at levels excluded modulo nine. It does
not assert that \(R\) is locally a cube at every prime.

For any fixed prime \(p>\max(126,|n|)\) with \(p\equiv2\bmod3\), one
can take \(L\equiv1,\ R\equiv n\bmod p\). One can also take an exponent
\(k>0\), writing \(M=L^3p^k\), for which
\[
 L^{652}\le M^{207}\le p^{207}L^{652}.
\]
With the same \(x,y,M\), for **every** integer center \(a\) there are
integers \(z,t\) such that
\[
 n=x^3+y^3+z^3+Mt,\quad L\mid z,\quad p\nmid t,\qquad
 \max(|x|,|y|,|z-a|)^{326}\le C_{n,p} M^{119}.
\]
See [fixed_prime](Dec27IDGridThird.lean), in namespace
ThreeCubesResearch.CubeFactor.Grid.Pair.

## The quartic identity

Put \(nd=n-243T^3\), \(x=T(3+5d)\), \(y=T(6+d)\). Then
\[
 (3+5d)^3+(6+d)^3=243(1+d+d^2)+126d^3,
\]
and hence \(n=x^3+y^3+d^3(n-126T^3)\).

To find such an identity take \(X+dA,Y+dB\) and ask that
\[
 X^3+Y^3=3(X^2 A+Y^2 B)=3(XA^2+YB^2).
\]
Eliminating the common right hand value gives
\(9XY(AY-BX)^2=2(X^3+Y^3)^2\).
For instance take \(Y=2h^2X\),
\(A=(1+4h^3)X/3,\ B=(2h^2-1/h)X/3\). These satisfy both equations.
The identity uses \(h=1,\ X=3T\).

## Two nested divisors

Apply the [two-stage Newton family](Dec28CubeFamily.md) to \(N=126^2n\)
with the [prime selection](Dec27IDGridLift.lean) giving \(X^3+D^3r=N\),
\(NX<0\), \(N\mid3X\), \((D,42N)=1\), \(D\equiv1,\ r\equiv N\bmod p\).
Then \(X=126T\) with \(42n\mid T\). Dividing the identity gives
\[
 r=126^2R,\qquad n=126T^3+D^3R,\qquad
 T\equiv0,\quad R\equiv n\bmod p.
\]
The [input theorem](Dec27IDGridInput.lean) also gives
\(|T|^{57}\le B_N D^{119}\) with \(B_N\) the Newton constant. Now
\(d=1-243T^3/n\) is positive, coprime to \(42n\), and \(1\bmod p\).
Use \(L=dD\). For the [height estimate](Dec27IDGridHeight.lean), write
\[
 (8|T| d)^{207}=8^{207}(|T|^3)^{31} (|T|^{57})^2 d^{207}
 \le 8^{207}|n|^{31}B_N^2 (dD)^{238}.
\]
The bound on \(R\) follows from \(3\cdot238-3\cdot207=93\).

## One final lift

With \(P=p^k\), take \(k>0\) satisfying
\(L^{31}\le P^{207}\le p^{207}L^{31}\).
A [single unit lift](Dec27CRGreedyLift.lean) gives
\(R=b^3+Pt,\ p\nmid t,\ |Lb-a|\le LP\). Take \(z=Lb\).
The [power comparisons](Dec27IDGridPower.lean) give
\[
 (LP)^{326}=P^{207}L^{326}P^{119}\le p^{207}M^{119}.
\]
This yields the translated assertion with \(C_{n,p}=C_n^{326}p^{207}\).

The exact quotient at the prime is a unit by construction.
In fact for \(3\mid n,\ 9\nmid n\) the displayed quartic family has
\(n-126T^3\equiv\pm3\bmod9\), so \(R\) cannot be a rational cube.
The divisibility and size bounds leave the integral three-cubes problem open.
