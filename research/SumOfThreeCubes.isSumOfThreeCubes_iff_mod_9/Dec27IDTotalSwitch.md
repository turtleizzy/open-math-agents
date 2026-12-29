# Exact division of the denominator on planes with fixed coordinate sum under transfer

For every integer $d\ge2$ there is an explicit rational plane through the affine origin and an integer linear transformation on it with the following property. On **every** rational triple $P$ on that plane of **integer** cube sum, the image $Q$ has the same cube sum, the same coordinate sum, and
\[
                   D(Q)=D(P)/\gcd(d,D(P))
\]
for the least positive common denominator. The plane's binary cubic has no rational projective zero. Consequently this is outside the hypothesis of the [earlier last-three obstruction for split planes](Dec26DescentThreeSwitch.md).

For each nonzero integer $n\not\equiv\pm4\bmod9$ one can choose such $d$ with the following properties.

* At **each** finite prime there is a local input of level $n$ where the denominator exponents of $P,Q$ are exactly $v_p(d),0$. The equation is soluble at the real place too.
* For any $M\ge1$ there are $\gg_{n,d,M} X^{2/3}/(\log X)^C$ distinct primes $p\le X$, $p\equiv1\bmod M$, for which level **$np$** has an actual rational input with $D(P)=d$ and integral output. Here $C$ is some constant.
* One can take $d=2^h3^k R\ell$ with $R$ any prescribed positive integer coprime to $2310n$ and a single auxiliary prime $\ell$ chosen outside any finite set. If $4\nmid n$ take any $h\ge1$, otherwise take $h=0$. If $9\nmid n$ take any $k\ge1$, otherwise take $k=0$. In particular at $n\equiv 2\bmod4$ and $n\equiv \pm3\bmod9$, the map can clear arbitrary prescribed positive powers of both small primes together.

The denominator law, parametrization and rational boundary test are proved in Lean. The local and prime-values arguments are on paper, with small-prime calculations in Lean. This does not give a global input on each prescribed level $n$.

## Denominator from any two pair sums

Write $S=x+y+z,\ u=y+z,\ v=x+z,\ w=x+y$. The cube sum is
\[
           S^3-3uvw=S^3-6uvS+3uv(u+v).
\]
If it is an integer and $m\ge1$ clears $u,v$, then $mS$ is a rational root of a monic integer cubic, hence integral. Thus $D(P)=\operatorname{lcm}(\operatorname{den}u,\operatorname{den}v)$. This works with **any** two of the three. The [Lean proof](Dec27IDTotalDen.lean) uses the monic-root argument from [MonicLineCubicFields](MonicLineCubicFields.lean) and the common denominator definition from [RyleySquareDenominator](RyleySquareDenominator.lean).

Preserve $S$ and replace $u,v$ by $du,-dv$. Then $Q=(a,b,c)$ is
\[
                (S-d(y+z),\ S+d(x+z),\ d(y-x)-S).
\]
Preserving the product $uvw$ holds on the plane
\[
                d^2(2S-d(y-x))=-(x+y).
\]
Indeed $w'=2S-d(y-x)=-w/d^2$. The image plane is $2dS=b-a-d^3(a+b)$ and the inverse uses $1/d$. The denominator formula now follows directly by clearing the two new pair sums. In particular an input whose denominator divides $d$ gives an integral triple of precisely its own level. [Transfer and inverse in Lean](Dec27IDTotalSwitch.lean)

## A binary cubic with no rational boundary

The following parameters give the two points:
\[
\begin{aligned}
 P&=(d^2t-(s+t)/d,\ d^2t+(s+t)/d,\ s-2d^2t),\\
 Q&=((d^3-1)t-ds,\ ds-(d^3+1)t,\ s+2t).
\end{aligned}
\]
They both have coordinate sum $s$ and cube sum
\[
 F_d(s,t)=s^3-6(d^2-1)s^2t+12(d^4+1)st^2-6(d^6-1)t^3.
\]
If this is zero over the rationals, Fermat's theorem for exponent three forces $s=0$, and then $t=0$. Thus the binary cubic is irreducible. Its depressed form after shifting $s$ by $2(d^2-1)t$ is
\[
             s^3+24d^2st^2+2(d^6+12d^4-12d^2-1)t^3 .
\]
[Lean identities and boundary exclusion](Dec27IDTotalBinary.lean)

Use the primitive integral binary cubic
\[
 H(s,r)=F_d(s,\kappa r),\qquad
 \kappa=1\ \text{for even }d,\qquad \kappa=1/2\ \text{for odd }d .
\]
For odd $d$, $8\mid d^6-1$. In both cases integral $s,r$ give integral $Q$. For $p\mid d$, the complement $b+c$ is congruent to $s+t\bmod p$, where $t=\kappa r$ is $p$-integral. Making it a unit at these primes ensures $D(P)=d$, since $b+c=d(y+z)$ and $a+c=-d(x+z)$. [Lean exactness test](Dec27IDTotalExact.lean)

## Choice of $d$ and local inputs

With $h,k,R$ as above, choose $d=2^h3^kR\ell$ satisfying
\[
\begin{array}{ll}
 d\equiv 1\bmod8 &\text{if }4\mid n,\\
 d\equiv 1\bmod3 &\text{if }9\mid n,\\
 d\equiv 3\bmod7,\\
 d\equiv 1\bmod p &\text{for }p=5,11\text{ and every prime }p\ge13\text{ dividing }n .
\end{array}
\]
The congruences on $\ell$ are invertible, so CRT and Dirichlet's theorem suffice. The following checks solve $H(s,r)=n$ in $\mathbb Z_p$ and impose the unit condition at every $p\mid d$. At the real place set $t=0$.

**At two.** If $d$ is even and $n$ odd, use $t=0$ and a unit cube root of $n$. If $d$ is even and $n\equiv2\bmod4$, use $s=0$ and a unit cube root of $n/(-6(d^6-1))$ for $t$. Both cases give $s+t$ odd. When $4\mid n$ take $t=1/2,\ s=2j$. The equation divided by four has left side
\[
             2j^3-3(d^2-1)j^2+\tfrac32(d^4+1)j-3(d^6-1)/16.
\]
All coefficients are 2-integral, the quadratic coefficient is even and the linear coefficient odd. A simple root modulo two therefore lifts for each $n/4$.

**At three.** The parameter $t$ ranges over $\mathbb Z_3$. If $3\mid d$ and $3\nmid n$, use $(1,0),(1,1)$ and their negatives. The first two values are $1,7\bmod9$ and the sums $s+t$ are units. Scale by a unit cube root of $n/F_d(s,t)$ for the matching value. A 3-adic unit congruent to one modulo nine is a cube since $(1+3x)^3=1+9(x+3x^2+3x^3)$ and the parenthesis has derivative one modulo three.

For $3\parallel n$ take $s=3j$ and $t=\pm1$. We have
\[
                 F_d(3j,t)\equiv 9jt^2+6t^3\bmod27 .
\]
Choose the sign modulo nine and then $j$ modulo three to match $n$ modulo 27. The same unit scaling works and $s+t$ is a unit. If $9\mid n$, use $s=3j,\ t=1,\ d\equiv1\bmod3$. The cubic in $j$ given by $F_d(3j,1)/9$ has integral coefficients and reduces to $2j\bmod3$ with derivative two, so there is a simple lift for $n/9$.

**At five, seven and eleven.** For $p=5,11$, the form modulo $p$ is $s^3+24st^2$. Use $t=0$ and the unique cube root for $n$ a unit, or $(s,t)=(0,1)$ otherwise. In each case the derivative in $s$ is nonzero. For seven the check with $d\equiv3$ works in every class, with the same derivative nonvanishing. [Small-prime calculations in Lean](Dec27IDTotalSmall.lean)

**At $p\ge13$.** If $p\mid n$, use $d\equiv1$ and the same simple root $(0,1)$. Otherwise $n$ is a unit. The binary form has no triple root since its depressed linear coefficient is $24d^2$, and if this vanishes the depressed constant is $-2$. In the double-root case it is a product of the square of one rational linear factor and another independent rational linear factor up to a nonzero scalar. It takes any unit value by using those factors as coordinates. In this case $p\nmid d$ since $s^3-2t^3$ is separable. When the form is separable, the smooth genus-one curve $F_d(s,t)=nZ^3$ has at least $p+1-2\sqrt p>6$ points by the [Hasse–Weil bound](https://george-mitchell.github.io/documents/Weil_Conjectures_For_Curves.pdf#page=1). Omit the at most three points each on $Z=0$ and $s+t=0$. In every case an affine solution at a unit value has some nonzero partial derivative by Euler's identity, so the solution lifts.

## Prime cofactors in a prescribed progression

Choose $L>0$ divisible by $|n|^2Md$. Take a residue pair $(s_0,r_0)$ modulo $L$ from the above local solutions by CRT. Then $H(s_0,r_0)\equiv n\bmod L$ and $b+c$ is a unit modulo every prime of $d$ throughout this residue pair. For every $p\mid L$, the chosen divisibility ensures $p\mid L/|n|$. On this lattice $H/n$ is an integer polynomial. For $p\mid L$ its values are $1\bmod p$. For $p\nmid L$ the pair $(1,0)$ modulo $p$ ensures a unit value. Hence the polynomial is primitive and has no fixed prime divisor.

Apply [Heath-Brown and Moroz, Theorems 1 and 2](https://doi.org/10.1112/S0024611503014497) to the primitive normalized translation of this irreducible integral binary cubic. To orient the shrinking square use $s=s_0+\operatorname{sgn}(n)Lx,\ r=r_0+L(y-x)$. This is a unimodular change in the two variables and the leading value of $H/n$ on the diagonal is $L^3/|n|>0$. The estimate in Theorem 2 gives the stated number of distinct positive primes up to $X$ on choosing the side parameter a sufficiently small fixed multiple of $X^{1/3}$. The congruence $H/n\equiv1\bmod M$ and the exact-denominator conditions hold for every such prime. The analytic theorem is used here as an external input. The project has [partial formal work on that theorem](hbm_translated_formal_progress.md).
