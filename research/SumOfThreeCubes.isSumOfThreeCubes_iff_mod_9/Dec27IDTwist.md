# A two-parameter sextic section and a bound for avoiding prescribed primes

For every integer $n\not\equiv 4,5\bmod 9$ and positive integer $m$, there are integers $x,y,z,d$ with
\[
\begin{gathered}
 x^3+y^3+z^3=n d^3,\qquad d>0,\qquad \gcd(d,6m)=1,\\
 d\le 9(|n|+1)^4(108m)^{15},\qquad
 \max(|x|,|y|,|z|)\le 34(|n|+1)^6(108m)^{18}.
\end{gathered}
\]
[The Lean theorem](Dec27IDAvoid.lean) is ThreeCubesResearch.ID.Sextic.Scale.bounded. The bounds hold simultaneously. The denominator may have prime divisors outside $6m$, so the integral three-cubes question remains open.

## The polynomial formula

Write
\[
\begin{aligned}
 M&=(v+1)^3+3vh-2,\qquad H=h^2+h+1,\\
 R&=hH-v((v+1)^2+2h),\\
 E&=(vh+v+1)R+3vH,\\
 Q&=vh^3+2vh^2-3h^2-4hv^2-3hv-3h-v^4-4v^3-6v^2-3,\\
 L&=-h^2v-h^2-hv^2+3hv-2h+2v^3+4v^2+2v-3,\\
 P&=QR+3vL.
\end{aligned}
\]
The [checked identities](Dec27IDSextic.lean) are
\[
 E^3=M^2R^3+v(P^2-9vMP+27v^2M^2),\qquad
 P^3+(9vM-P)^3+(3MR)^3=M(3E)^3.
\]
For each $v\ne 0$, substitute $h=(M+2-(v+1)^3)/(3v)$. The numerator degrees in $M$ are $6,6,4$ and the denominator degree is $4$. The first two numerators sum to $9vM$. This goes beyond the [degree-three barrier](Dec27IDSection.md). For example, $v=-2$ at $M=3$ gives $(1,1,1)$. At $v=-1,-1,-5,1$ the respective levels $1,-2,-6,12$ give rational points of denominators $2,1,43,5$.

## How the identity was found

First take a general level $N$ and parameters $p,\ell,r,\kappa$. Let
\[
 d_0=r^2+\ell N,\quad S=\frac{N(r+\ell^2)}{d_0},\quad
 t=\frac{N-\ell r}{d_0},\quad
 u=\frac{3\kappa p^2N}{d_0},\quad B=\frac{\ell S-r}{3p},\quad
 C=\frac{\ell S+r-Nt}{3\kappa p}.
\]
For nonzero denominators these give $3uBC=S^3-N$ and
$3\kappa u C^2=N^2t^3-3NSt+S^3+N$. In particular the latter quantity is the norm of $S+\gamma+t\gamma^2$ in $\mathbb Q[\gamma]$ for $\gamma^3=N$. The remaining linear relation $u+B+C=2S$ is equivalent to
\[
 N(9\kappa^2p^3-6\kappa p(r+\ell^2)+(1+\kappa)\ell^3+3\ell r-N)
 +(1-\kappa)r^3=0.
\]
Then $(S-B,S-C,S-u)$ solves the equation at level $N$. [Twisted pair calculation](Dec27IDTwist.lean)

Now put $\kappa=1-N$, $\ell=q+2p$. The expression on the left is exactly
\[
 \operatorname{Norm}(q+2Np+r\gamma-\gamma^2)-(1-N)^2\operatorname{Norm}(q-p\gamma).
\]
Choose $A=A_0+A_1\gamma+A_2\gamma^2$ of norm $(1-N)^2$ and impose
$A(q-p\gamma)=q+2Np+r\gamma-\gamma^2$. This is linear in $p,q,r$. Its solution, when the determinant is nonzero, is
\[
 J_0=(1-A_0)A_1+NA_2(2+A_2),\qquad
 p=(1-A_0)/J_0,\qquad q=-N(2+A_2)/J_0,\qquad r=A_1 q-A_0 p .
\]
For a primitive cube root $\omega$, let $\sigma$ send $\gamma$ to $\omega\gamma$ and fix $\omega$. If an overbar fixes $\gamma$ and conjugates $\omega$, use
\[
 A=(1+\gamma+\gamma^2)\frac{U\bar U}{\sigma(U)\overline{\sigma(U)}} .
\]
The ratio has norm one because $\sigma$ permutes the embeddings over $\mathbb Q(\omega)$. [Coefficient proof, valid also for reducible cubic algebras](Dec27IDTwistNorm.lean)

Here is the specialization leading to the sextic. Let $a=v-1$, $W^3=M$, $\gamma=W/a$, $N=M/a^3$. Take
\[
 U=1+\frac{1-v\omega}{v^2+v+1}W,\qquad
 \frac{U\bar U}{\sigma(U)\overline{\sigma(U)}}=
 \frac{v^2+v+1+(v+2)W+W^2}{v^2+v+1+(v-1)W+W^2}.
\]
In the larger family $U=1+\lambda\gamma$, the condition
$\lambda\bar\lambda=\omega\lambda+\omega^2\bar\lambda$ removes the leading term of the numerator of $p$ in $N$. The chosen $\lambda$ parametrizes that conic. Substituting $M=(v+1)^3+3vh-2$ and simplifying gives
\[
 \begin{aligned}
 J &= h^2+ah+a^2-1,\\
 G &= J+3(h+2v),\\
 T &= (v+2)J+3((2v+1)h+v(v+2)),\\
 p &= -a/J,\qquad \ell=-G/J,\qquad r=-T/(aJ),\\
 \kappa&=-3v(h+2v)/a^3,\qquad d_0=-3(h+2v)E/(a^3J^2).
 \end{aligned}
\]
In particular $a T^2-MGJ=-3(h+2v)E$. Multiplying the three rational coordinates at level $N$ by $a$ gives $(P,9vM-P,3MR)/(3E)$. This derivation works on a nonempty open set. The final polynomial identities were verified separately, so they also cover the exceptional parameters, including $v=1$.

## Simultaneous denominator control

First remove from $m$ all prime factors 2 and 3. Call the remaining positive divisor $m'$. Write $N=sn b^3$ with $s=\pm1$ and $b$ either $1$ or $1+54m'$. Both choices give $b\equiv 1\bmod 27$ and $\gcd(6m',b)=1$. Choose $s$ so that $N\bmod 27$ occurs in the following table. For odd $n$ choose $b$ so $N\equiv 3\bmod 4$. Set $e=1$ for even $n$ and $e=2$ for odd $n$.

| $N\bmod27$ | $v\bmod27$ | $\rho$ |
|---|---|---|
| $1,7,16,19,25$ | $-1$ | $3$ |
| $10$ | $2$ | $3$ |
| $0,3,18$ | $-2$ | $9$ |
| $12$ | $1$ | $9$ |
| $21$ | $4$ | $9$ |

At primes away from six use the polynomial
\[
 f(v,N)=81v^3 E\big(v,(N+2-(v+1)^3)/(3v)\big).
\]
The three values $f(1,N),f(-2,N),f(-1,N)$ have an integer polynomial linear combination equal to $2$. Thus for each prime dividing $m'$ one of $1,-2,-1$ is a unit keeping $f(v,N)$ a unit. [Explicit Bézout identity and CRT choice](Dec27IDAxis.lean)

Take all those residue conditions together with the table and $v\equiv e\bmod4$. CRT gives $0<v<108m'$. Set $w=v/e$ and $k=(N+2-(v+1)^3)/(3e)$. These are integers. The parameter $w$ is odd and prime to three, and $k$ is even when $e=1$, odd when $e=2$. Specialize the section at $h=k/w$, giving $M=N$. Multiplying all four projective coordinates by $w^5$ gives integers $P',B',C',F'$. In particular
\[
 R'=w^3R,\quad E'=w^3 E,\quad F'=3 w^2 E',\quad f(v,N)=81e^3 E'.
\]
This implies $\gcd(F',m')=1$. The parity choices ensure $F'$ is odd. For each table row, checking the three possible values of $h$ modulo 27 gives $3\rho\mid P',B',C',F'$ and $9\rho\nmid F'$. [Integral formulas](Dec27IDScale.lean) · [Table and lift](Dec27IDSeed.lean) · [Parity and CRT](Dec27IDParity.lean)

For $T_0=108m'$ and $K=(|n|+1)T_0^3$ one has $|k|,|N|\le K$, $|R'|\le 6K^3$, $|E'|\le27K^4$. The square identity gives the same upper bound $300K^6$ on $|P'|$ and $|B'|$. For instance
\[
 e\big((P')^2+3(P'-6vNw^5)^2\big)
   =4\big((E')^3-N^2(R')^3\big).
\]
Also $|C'|\le 18 K^6$ and $|b F'|\le 81T_0^3K^4$. Divide all four coordinates by $3\rho\ge9$, multiply the last one by $sb$ and choose the overall sign making the denominator positive. This proves the stated bounds. [Height estimates](Dec27IDHeight.lean) · [Simultaneous parameters](Dec27IDChoice.lean) · [Final theorem](Dec27IDAvoid.lean)
