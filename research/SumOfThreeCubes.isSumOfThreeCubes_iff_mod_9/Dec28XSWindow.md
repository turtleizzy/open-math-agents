# A finite criterion and its sharpness on centered odd triples

Let $F(x,y,z)=x^3+y^3+z^3$. Write $T_j$ for a signed integer triple at level $j$, with $T_{j+1}\equiv T_j\pmod{2^j}$ and $\|T_j\|_\infty<2^j$. The following two statements are proved in Lean, under namespace ThreeCubesResearch.XS.

1. [Exchange.window](Dec28XSWindow.lean) assumes $J\ge2$, $|n|<2^{3J}$, and $2\|T_j\|_\infty<2^j$ on $J\le j\le 2J$. Assume the entries of $T_J$ are odd and pairwise distinct. Then
   $$
        \big(\forall j\in[J,2J]\quad 2^{j+J+1}\mid F(T_j)-n\big)
        \quad\Longrightarrow\quad F(T_J)=n.
   $$
2. [Branch.near](Dec28XSNear.lean) applies to **every odd signed $n$**, even those excluded modulo nine. For every $m\ge8$, put
   $$
        J=2m^2+2m+2,\qquad R=2m^2-2m+1=J-4m-1 .
   $$
   A single coherent sequence exists such that at every $j\ge J$ all three entries are odd, strictly centered, pairwise distinct in absolute value, and
   $$
         2^{j+R}\mid F(T_j)-n,\qquad nF(T_j)<0 .
   $$

Thus on this branch, replacing the surplus $J+1$ by any fixed fraction $cJ$ with $c<1$ cannot force recovery, even over the entire infinite tail. The additive gap between the two proved surplus bounds at these starting levels is $4m+2=O(\sqrt J)$. The quantifier obstruction of [exact recovery](Dec28XSRecovery.md) persists under all these added conditions. Each choice of $m$ can change the sequence.

## Why the finite window forces equality

Each update is $2^j(a,b,c)$ with $a,b,c\in\{-1,0,1\}$ by strict centering. The congruences at two successive depths imply
$$
      4\mid 3(ax_j^2+by_j^2+cz_j^2).
$$
Odd squares are $1\bmod4$, hence $a+b+c=0$. An active update must transfer $2^j$ between two coordinates. For such a transfer between $x$ and $y$, the change in $F$ is
$$
        3a\,2^j(x+y)(x-y+2^ja).
$$
Its divisibility implies $2^{J+1}\mid x^2-y^2$ since $x+y$ is even. One of $x+y,x-y$ has valuation exactly one and the other is divisible by $2^J$. At the initial level strict centering therefore gives $x_J=\pm y_J$. Distinctness excludes equality. The only possible active pair consists of the two initially opposite entries, whose contributions still cancel after any transfers. Thus $F(T_j)$ is constant. The last congruence and the size bound give equality. The [single update lemma](Dec28XSExchange.lean) and [stationarity lemma](Dec28XSWindow.lean) are independent of the final size argument.

## Building the opposite-sign sequences

By simultaneous negation take $n<0$. Set
$$
     L=2m+2,\qquad q=2^L,\qquad s=2^{R-1},\qquad b=s/2 .
$$
We have $2^J=4q^m$, $q^m=2^{4m}s$, and $q^m\mid q^2s$. Choose a unit cube root modulo $8s$ to obtain $0\le z<8s$ and an integer $u\equiv3\bmod8$ such that
$$
                n=2b^3+su+z^3.
$$
The root exists since $n-2b^3-3s$ is odd. For $i\ge0$ put
$$
 \begin{aligned}
    z_i &= z+2qsi,\\
    u_i &= u-6z^2qi-12zq^2si^2-8q^3s^2i^3.
 \end{aligned}
$$
Then $n=2b^3+su_i+z_i^3$ and $u_i\equiv3\bmod8$. For each $i$ the [branch lemma](Dec28XSBranch.lean) builds coherent centered integers $d_i(j)$ with
$$
    2|d_i(j)|\le2^j,\qquad
    d_i(j)\equiv1\bmod4,\qquad
    3d_i(j)^2\equiv u_i\bmod 2^{j+1}\qquad (j\ge2).
$$
It uses the elementary scalar lifting lemma on $3(1+4t)^2-u_i$ and uniqueness modulo $2^j$ on the chosen branch.

Take $d(i)=d_i(J-1)$. Divisibility of the higher terms in $u_i$ and cancellation of $3$ give
$$
         d(i+1)^2-d(i)^2\equiv -2qz^2\bmod4q^m.
$$
The [progression proof](Dec28XSProgression.lean) applies the difference lemma below to show $|\Delta^m d(0)|\ge q^m$. Since $2^m\ge8m+9$, one has
$$
       2^m(9s+2qsm)\le q^m.
$$
The triangle inequality for iterated differences gives some $i\le m$ with $|d_i(J-1)|\ge9s+2qsm>b+z_i$.

Fix this $i$ and write $t_j=d_i(j)$. For $j\ge J$, both $0$ and $\pm 2^{j-1}$ are multiples of $2^{J-1}$. Centering at $J-1$ and coherence show
$$
      b+z_i<|t_{J-1}|\le\min(|t_j|,2^{j-1}-|t_j|).
$$
Therefore $T_j=(b+t_j,b-t_j,z_i)$ has all the required geometric properties. The sum $2b^3+3s t_j^2+z_i^3$ is positive and agrees with $n$ to $j+R$ digits. See [Branch.tower](Dec28XSFar.lean). Earlier levels are filled by coherent residues.

## Sharp valuations of square-root differences

For $q=2^L$, $L\ge2$, suppose the integer function $d$ on the nonnegative integers is $1\bmod4$ and
$$
          \Delta(d^2)\equiv 2qB\bmod4q^m,\qquad B\text{ odd}.
$$
Then $\Delta^k d(i)$ is an odd multiple of $q^k$ for $0\le k\le m$ and every $i$. This is [Differences.square_differences](Dec28XSDifferences.lean).

The case $k=1$ follows by factoring the difference of squares. For induction from $k$ to $k+1$, with $k\ge1$, put $f=\Delta d$ and $g(i)=d(i+1)+d(i)$. In
$$
       \Delta^k(fg)(i) = \Delta^k f(i)g(i+k) + H(i)
$$
the remainder contains $2^k-1$ terms by the binary product rule. Every term uses a difference of $f$ of order $a<k$ and a difference of $g$ of order $k-a$, evaluated at appropriate shifts. These have factors $q^{a+1}$ and $2q^{k-a}$, respectively. For the second factor the extra $2$ comes from adding two odd multiples of the same power. The left hand side is divisible by $4q^m$, while $g(i+k)\equiv2\bmod4$. Thus $q^{k+1}\mid\Delta^{k+1}d(i)$ for all $i$.

Now consecutive normalized values of $\Delta^j d/q^j$ agree modulo four for all $j\le k$, since the next difference contributes a factor of $q$. Each factor above is therefore an odd multiple of its indicated divisor. Since $2^k-1$ is odd, $H(i)$ is an odd multiple of $2q^{k+1}$. This proves sharpness at $k+1$. The [weighted product rule](Dec28XSWeights.lean) uses the same recursion in both passes and does not need binomial coefficients.

A limitation on replacing the consecutive differences by other sharp integer stencils follows on paper. If $P(X)=(X-1)^kQ(X)$ has integer coefficients and $Q(1)$ is odd, then $Q(-1)$ is also odd. Consequently the sum of absolute coefficients of $P$ is at least $|P(-1)|\ge2^k$. The triangle inequality loss for consecutive differences is minimal under these hypotheses.

All named Lean results compiled with the pinned toolchain. The displayed axiom lists contain only propext, Classical.choice and Quot.sound. No construction in this note satisfies a surplus tending to infinity on a single sequence, nor does the finite criterion cover all signed solutions.
