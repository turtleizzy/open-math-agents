# Cubic numerators and a quadratic denominator

**Claim.** Suppose $X,Y,Z,D\in\mathbb Q[T]$ with $D\ne0$ satisfy
$$
                   X^3+Y^3+Z^3=T D^3
$$
and all three numerators have degree at most three. At any integer $n$ with $D(n)\ne0$ for which $X(n)/D(n),Y(n)/D(n),Z(n)/D(n)$ are integral, one has
$$
                           n\equiv0,\pm1\bmod9 .
$$
In particular this whole degree range misses all four admissible classes $\pm2,\pm3\bmod9$. The claim concerns sections, allowing a different section for each requested $n$. It does not exclude integral triples obtained by other means.

The classification of the sections below is on paper. Lean checks the resulting formulas, including an auxiliary cubic satisfied by every output, and the local obstruction for rational roots of that cubic.

## The two endpoints

Remove any common factor of $X,Y,Z$. Its cube divides $TD^3$, so it divides $D$. Scale to make $D$ monic. Set $m=\max(\deg X,\deg Y,\deg Z)$ and $e=\deg D$. Then $e<m\le3$. Both the constant vector and the degree-$m$ vector are nonzero rational Fermat vectors. Hence each is $(a,-a,0)$ up to permutation, with $a\ne0$.

The vanishing coordinate is the same at the two ends. Here is a version of the [endpoint argument](polynomial_flex_alignment.md) allowing the denominator. Each of the three pair norms, for instance $H=X^2-XY+Y^2$, has degree $2m$ and nonzero constant. At most one of these norms has a common factor with $D$. Indeed at a common zero of $H,D$ one has $Z=0$, and $X,Y$ are nonzero with ratio a nonreal sixth root of unity. This requires $D$ to be an irreducible quadratic, and the two other norms are both nonzero at the same zero.

For either of the two coprime norms, $T$ is a cube modulo that norm, for example $T=(Z/D)^3\bmod H$. Taking the algebra norm gives $H(0)/\operatorname{lc}(H)$ a rational cube. If different coordinates vanished at the ends, the three constant-to-leading ratios would be a single nonzero factor times $3,1,1/3$ in some order. No two of these ratios have cube quotient. This proves the alignment.

## Coefficient elimination

After permuting, the pair $X,Y$ cancels at both ends and $Z$ vanishes there. Put $U=X+Y$. It is nonzero because $T$ is not a cube in $\mathbb Q(T)$. Now $1\le\deg U<m$, and
$$
                     4TD^3=U^3+3U(X-Y)^2+4Z^3.
$$
For $m=2$, the middle term has degree five and cannot cancel. Thus $m=3$, and degree comparison gives $e=2$ and $\deg U=1$. Write
$$
 U=\lambda T,\qquad Z=T(aT+b),\qquad X-Y=L C,
$$
with $C$ monic cubic. Leading terms give $3\lambda L^2=4$. We have
$$
             C^2-D^3+T^2\left((aT+b)^3+\frac{16}{27L^6}\right)=0. \tag{1}
$$
Here $C(0)\ne0$, and $C(0)^2=D(0)^3$. Put $h=C(0)/D(0)$. The coefficients in degrees five and one give
$$
 D=T^2+B T+h^2,\qquad
 C=T^3+\tfrac12(3B-a^3)T^2+\tfrac32 h B T+h^3.
$$
If $a=0$, the degree-four coefficient forces $B=2h$, and the degree-two coefficient forces $b^3=-16/(27L^6)$, impossible by the valuation at two.

Otherwise put $h=a^3 v,\ B=a^3(u+2v)$. Degree four now gives
$$
                 b=a^4(3u^2+6u+12v-1)/12.
$$
Degree three in (1) is
$$
                 a^9(3u-1)(3u^3-3u^2+9u+24v-1)/48.
$$
In the branch $3u=1$, degree two is $a^{12}(27v+2)^2/2916+16/(27L^6)$, strictly positive. Otherwise
$$
 v=-(3u^3-3u^2+9u-1)/24,\qquad
 0=-a^{12}(3u-1)^6/6912+16/(27L^6).
$$
Swapping $X,Y$ as needed, take $L=4/(a^2(3u-1))$.

## Two parameters

Set $p=a(3u-1)/6,\ q=a/3$, both nonzero. Then
$$
 h=-p^3-6pq^2-2q^3,\quad
 D=(T+h)^2+9q^2(2p+q)T,\quad
 U=27p^2q^2 T,\quad b=-3q(p^3-3p^2q-6pq^2-q^3).
$$
Specialize to $T=n$ and define $r$ by $3qr=n+h$. Write $l=2p+q,\ d=r^2+ln,\ t=(n-lr)/d$, so $D(n)=9q^2d$. The three rational outputs $x,y,z$ satisfy
$$
 \begin{aligned}
   n&=p^3+6pq^2+2q^3+3qr,\\
   x+y&=3p^2 n/d,\qquad z=(r+p^2+4pq+q^2)n/d,\\
   x-y&=\frac{2r^3+(6p+3q)nr-n^2}{3pd}.
 \end{aligned} \tag{2}
$$
These formulas follow by direct substitution. Conversely, (2) supplies a rational triple of the requested level whenever $p d\ne0$, even allowing $q=0$.

**An extra equation.** Put $S=x+y+z,\ s=x+y,\ c=x+z$. Then
$$
                    n^2t^3-3nSt+S^3+n=3s c^2. \tag{3}
$$
Indeed $S=l+rt,\ rS=n(1-lt)$ and $3pc=lS+r-nt$. Thus
$$
 sc=p(S-nt^2),\qquad
 l(S-nt^2)=S^2-nt,\qquad
 r(S-nt^2)=n(1-St).
$$
Multiplying $3pc$ by $S-nt^2$ yields (3). Lean checks [the formulas and the cubic](Dec27IDSection.lean) in the lemmas Trace.explicit, Row.solves and Row.norm.

## The obstruction

At an integral output, $w=nt$ is a rational root of the monic integral polynomial
$$
                 W^3-3nSW+n(S^3+n-3sc^2),
$$
hence an integer. Since $S\equiv n\bmod3$, one has $w\equiv n^2\bmod3$. Write $w=n^2+3k$. Then
$$
 n(n^5-3n^2 S+S^3+n-3sc^2)
       =9k(nS-n^4-3kn^2-3k^2).
$$
When $9\nmid n$, the parenthesis on the left vanishes modulo nine, since $3\mid n$ gives one additional factor of three on the right.

For $n\equiv2\epsilon\bmod9$, $\epsilon=\pm1$, the coordinates are $\epsilon,\epsilon,0$ modulo three up to permutation. Thus $s,c$ are units modulo three. But $S^3\equiv n^3\bmod9$, and $n^5-3n^2 S+S^3+n\equiv n(n^2-1)^2\equiv0\bmod9$, a contradiction.

For $n\equiv3\epsilon\bmod9$, all three coordinates are $\epsilon\bmod3$. Hence $3sc^2\equiv-3\epsilon\bmod9$ while $n^5-3n^2 S+S^3+n\equiv3\epsilon\bmod9$, again a contradiction. Lean uses a [finite table modulo nine](Dec27IDTrace.lean) and verifies the implication for any rational root in (3).

The classification up to (2) and the deduction of the opening claim from it are paper arguments. Neither the obstruction nor the chart is a general nonexistence theorem for the original problem.
