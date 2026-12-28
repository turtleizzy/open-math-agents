# A large cube divisor and a binary residual

Fix a nonzero signed integer $n\not\equiv\pm4\bmod9$. For arbitrarily
large positive integers $d$ one can find integers $x,r$ satisfying
\[
 n=x^3+d^3r,\qquad nx<0,\qquad (d,42n)=1,
 \qquad |x|^{57}\le C_n d^{119}
\]
such that $r$ is the sum of two cubes over $\mathbb Z_p$ for every prime
$p$. One may take $C_n=(27|n|)^{19}(10000^6\cdot729^5)^7$.

The [Lean theorem](Dec28CubeFamily.lean) gives a polynomial construction
on an entire arithmetic progression. A rational representation of $r$
by two cubes with common denominator dividing $d$ would suffice. Indeed,
if $a\mid d$ and $y^3+z^3=a^3 r$, take $x,(d/a)y,(d/a)z$. The
construction provides local representations and leaves this global
step open. The polynomial progression is a sufficient family. There is
no claim that every solution comes from it.

## Two steps of lifting

Use
\[
 P(T)=2T^2-7T+14,\qquad H(T)=8T^4-60T^3+258T^2-557T+729.
\]
The first lift is the [identity](Dec28CubeJet.lean)
\[
              729-TP(T)^3=(1-T)^3H(T).
\]
Here $P(T)/9$ agrees with $T^{-1/3}$ through second order at $T=1$.
A single lift starting from $T=t^3/n$ would yield a degree seven
coordinate and a degree three divisor. Lifting once more at the roots of $H$
increases the ratio of the divisor degree to the coordinate degree
from $3/7$ to $57/119$.

Put $q=14112$, $A=q^3 u$, $J=H(A)/729$, and
\[
\begin{aligned}
 V&=-336(A-1)P(A),\\
 W&=-9220A^3+54732A^2-159159A+193405,\\
 G&=q+VJ+WJ^2,\qquad T=uG^3,\qquad d=(1-T)J.
\end{aligned}
\]
All are integer polynomials in $u$. To see why these coefficients work,
put $b=3uq^2V$, $c=3uq(V^2+qW)$. Then
$T\equiv A+bJ+cJ^2\bmod J^3$. The key polynomial divisibility is
\[
 J^2\mid729+H'(A)b+
  \left(H'(A)c+\tfrac12 H''(A)b^2\right)J .
\]
In fact the quotient is
\[
 729+243\cdot1792336896\,u
 (704A^5-3936A^4+7896A^3-45560A^2+159186A-145377).
\]
Taylor expansion proves $J^3\mid H(T)$. Combining with the first lift
gives $d^3\mid729-TP(T)^3$. [Checked substitution](Dec28CubePoly.lean)

Now take $m>0$, $3\mid nm$, $v=nm/3$, and set
\[
 u=27n^2m^3,\qquad x=vG P(T).
\]
As $nT=(9vG)^3$, we have $729(n-x^3)=n(729-TP(T)^3)$.
Also $d\equiv1\bmod u$. This proves the
[integer divisibility](Dec28CubeLift.lean) since $9\mid u$.

## Uniform estimates and local pairs

For $u\ge1$, $A\ge10$, $J\ge u$, $A^4\le729J$ and
$1\le-G\le10000 A^3J^2$.
Consequently $-T\ge1$, $d>u$ and
\[
 T^2\le 10000^6 A^{20}J^{12}\le (10000^6\cdot729^5)J^{17}.
\]
Since $0<P(T)\le27T^2$, the identity for $x^3$ gives
$|x|^3\le27|n|(-T)^7$. Raising this to the nineteenth power leaves
$(-T)^{133}=(-T)^{119}(T^2)^7$. The preceding estimate and
$(-T)J<d$ give the asserted bound.
[Coefficient bounds](Dec28CubeBounds.lean) · [Comparison](Dec28CubeSize.lean) ·
[Height theorem](Dec28CubeHeight.lean)

The local choices amount to $r\equiv0,\pm1,\pm2\bmod9$ and
$r\not\equiv\pm3\bmod7$. For example at nine take $m\equiv2$ if
$n\equiv\pm3$, otherwise $m\equiv0$. At seven take $m\equiv2$ if
$n\equiv\pm3$, otherwise $m\equiv0$. In these instructions each
congruence is at the indicated modulus. Use even $m$. The resulting
$d$ is prime to $42n$, and the two factors of $d$ are coprime too.
For the last observation, $T\equiv A\bmod J$ and $H(1)=378$, whose
only prime factors are $2,3,7$.

Lean uses [finite choices](Dec28CubeResidue.lean) at nine and seven,
[checks the residues](Dec28CubeSmall.lean) and [combines the choices](Dec28CubeChoose.lean)
modulo 126. The [local argument](Dec28CubeLocal.lean) lifts a unit
cube after subtracting a cube at three. At all other primes it lifts
a smooth binary representation. The real equation is automatic.
