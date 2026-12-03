# Small denominators on the integer-total planes of one fixed level

For **every fixed integer noncube** $n$, let $C_n(H,D)$ count integer totals $|S|\le H$ for which there is an affine rational triple with coordinate sum $S$, cube sum $n$ and reduced common denominator at most $D$. For $H$ sufficiently large depending on $n$ and $1\le D\le H^{1/40}$,
$$
 C_n(H,D)\ll_{n,\epsilon}H^{18/19+\epsilon}D^{40/19}.
$$
Consequently in every fixed progression of totals, for every $\eta<1/40$, all but a density-zero set of totals have **no** affine rational point of denominator at most $|S|^\eta$. This includes the progressions on which every total is integrally soluble at every prime. It applies equally to any positive-lower-density subset of totals that an independent rank argument might supply. The assertion concerns each fixed level separately. [Everywhere locally integral progressions](total_sum_local_progression.md)

## Bounded coordinates

For a single denominator $d\le D$, clear it, write $N=d^3n$, and put $M=dH$. The resulting integer triple $(x,y,z)$ has coordinate sum $s$ with $|s|\le M$. Counting all triples even without denominator primitivity or $d\mid s$ gives an upper bound. Set $B=H^{20/19}d^{17/19}$. Heath-Brown's Theorem 1 bounds the contribution from maximum absolute coordinate at most $B$ by
$$
 \ll_\epsilon B^{9/10+\epsilon}|N|^{1/10}
 \ll_{n,\epsilon}H^{18/19+O(\epsilon)}d^{21/19}.
$$
One can reverse all signs when $N<0$. Its range $|N|\ll B^{3/13}$ holds uniformly here since $d\le H^{1/40}$. Its exceptional solutions, in which one signed cube is $N$, are absent since $n$ is a noncube. [Heath-Brown, Sums and Differences of Three $k$-th Powers, Theorem 1](https://arxiv.org/pdf/0806.4330#page=2)

## An unbounded coordinate and the larger sieve

Put $R=\max(|x|,|y|,|z|)>B$. We have $B/M\ge H^{1/19-2/(19\cdot40)}\to\infty$. The three pair sums are $s-x,s-y,s-z$. Their product is $(s^3-N)/3$ and their sum is $2s$. One of them has absolute value at least $R-M$, so at least one of the other two has absolute value at least $(R-3M)/2$. Relabel to put $a=x+y$ for the remaining pair. Since $N$ is a noncube, $a\ne0$. It satisfies
$$
 0< |a| \le A\ll_n M^3/B^2,\qquad |z|=|s-a|\ll_n M.
$$
Here $M^3$ absorbs $|N|$ for large $H$. The two large coordinates may have either sign.

Fix $a$. We must have $z^3\equiv N\pmod{|a|}$. In each root class write $z=r+|a|t$ with $t$ in an interval of length $T\asymp_n M/|a|$. We may enlarge the interval to ensure this length is at least two. The exact identity
$$
 (3a(x-y))^2=3a(4N-4z^3-a^3)
$$
requires the right side to be square. For each prime $l\nmid6a$, the right side is a degree-three polynomial in $t$ with nonzero leading coefficient. If it is separable the quadratic-character sum is $O(\sqrt l)$ by Hasse's bound on its elliptic double cover. In the only repeated-root case $4N=a^3\bmod l$, the polynomial is a nonzero constant times the cube of a linear factor and its complete quadratic-character sum is zero. Including the at most three vanishing residues, at most $l/2+O(\sqrt l)$ classes can work, uniformly in $a,N,r$. In particular this sieve needs no restriction on the size of a discriminant and also applies when $4N=a^3$ as integers.

Gallagher's larger sieve now leaves $O_{n,\epsilon}(T^{1/2+\epsilon})$ possible integers $t$ in this interval. For details set $Q=T^{1/2+\epsilon}$ and let $\nu(l)$ denote the number of allowed classes. The denominator of the sieve bound is
$$
 \sum_{l\le Q,\,l\nmid6a}\frac{\log l}{\nu(l)}-\log T
 \ge 2\log Q-\log T-O(\log\log H).
$$
Indeed the $O(\sqrt l)$ error costs a convergent sum, and $\sum_{l\mid 6a}(\log l)/l\ll\log\log H$ for $|a|\le H^{O(1)}$. To verify the latter, split at $\log(6|a|+2)$ and use Mertens below it and $\sum_{l\mid6a}\log l\le\log(6|a|)$ above it. Further $T\gg_n (B/M)^2\gg H^{c}$ for a fixed $c>0$ throughout the stated range. The denominator is thus positive and $\gg_\epsilon\log T$ for large $H$. The numerator is $O(Q)$ by Chebyshev. Each surviving $z$ permits at most two ordered choices for $(x,y)$ by the quadratic with fixed sum $a$. [Gallagher, A larger sieve, Theorem 1](https://doi.org/10.4064/aa-18-1-77-81)

The number of root classes $r$ is at most $3^{\omega(|a|)}\gcd(|a|,|N|)^{2/3}$. For $l^k\mid N$ the number modulo $l^k$ is $l^{\lfloor2k/3\rfloor}$. Otherwise put $v_l(N)=v<k$. A root requires $v=3e$. After dividing the coordinate by $l^e$, each root of the unit cube equation modulo $l^{k-3e}$ has $l^{2e}$ lifts to the original variable. The kernel of cubing on units modulo any prime power has at most three elements, including at 2 and 3. CRT gives the asserted bound.

For $0<u=1/2+\epsilon<1$, divisor expansion and the harmonic power sum give
$$
 \sum_{a\le A}a^{-u}\gcd(a,|N|)^{2/3}
 \le \sum_{g\mid N}g^{2/3-u}\sum_{b\le A/g}b^{-u}
 \ll_u A^{1-u}\sum_{g\mid N}g^{-1/3}\le O_u(A^{1-u}\tau(|N|)).
$$
Absorb the divisor function and $3^{\omega(|a|)}$ into $H^{O(\epsilon)}$ uniformly in $d$. Including signs and coordinate choices, the entire tail is bounded by
$$
 H^{O(\epsilon)}(MA)^{1/2}\ll_n H^{O(\epsilon)}M^2/B
 = H^{18/19+O(\epsilon)}d^{21/19}.
$$
Summing over $d\le D$ and rescaling $\epsilon$ proves the result.

## What a Selmer average would need to distinguish

The marked-three-torsion model of the sum plane is
$$
 Y^2+2SXY+KY=X^3,\qquad K=(S^3-n)/3 .
$$
Bhargava and Ho's average two-Selmer bound varies both coefficients in a box. At fixed $n$ these coefficients lie on one prescribed one-dimensional graph. The quadratic-twist Selmer theorem of Bhargava, Klagsbrun, Lemke Oliver and Shnidman varies twists at constant $j$; $j$ is nonconstant in this fixed-$n$ pencil. The marked-isogeny Selmer *imbalance* does have an unconditional normal order on the fixed-$n$ graph, compatible with growing Tate–Shafarevich groups. Even an independent positive-density theorem about actual rank on that graph would still have to locate suitably integral points on a sparse subset of its totals. The bound above permits the existence of such exceptional totals and gives no conclusion about which individual ones succeed. [Bhargava–Ho, Theorem 1.1(f)](https://arxiv.org/pdf/2207.03309#page=2) · [Three-isogeny Selmer groups in quadratic twists, Theorem 2.1](https://lemkeoliver.github.io/papers/19-3IsogenySelmer.pdf#page=3) · [Pointwise isogeny-Selmer imbalance](total_isogeny_selmer_ratio.md)
