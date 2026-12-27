# Approximating the trace equation with both multipliers equal to one

For a signed integer $n\ne 0$, use the order $K=\mathbb Z[\theta]=\mathbb Z[T]/(T^3-n)$, writing
$$
 N(a+b\theta+c\theta^2)=a^3+nb^3+n^2c^3-3nabc.
$$
This convention also works if $n$ is a cube.

**Theorem, checked in Lean.** Suppose $n\bmod 9\notin\{4,5\}$. For every nonzero integer $m$, consider
$$
 \begin{aligned}
 A B C &= S-\theta,\qquad A,B,C\in K,\quad S\in\mathbb Z,\\
 \gcd(3m,NA)&=\gcd(3m,NB)=1,\\
 E&=3NA+3NB+NC-6S,\qquad 3m\mid E .
 \end{aligned}                                                     \tag{1}
$$
Given any real $X,Y,Z$ with $XYZ=1$, and any open neighborhood of this triple, there are solutions of (1) at arbitrarily large $|S|$ with
$$
                         (NA/S,NB/S,NC/S)
$$
in that neighborhood. In particular $E/S$ can be placed in any open interval. See [approximate and window](Dec27UnscaledWindow.lean). The real variables need not have the same signs.

This fixes **both** of the multipliers in [the finite list criterion](Dec27Tri.md) at one for the approximation. It also removes the denominator from the product and uses a single integer parameter after the auxiliary choices. The norm weights are fixed as $3,3,1$. No assumption on the class number or the index of the order is required.

## Exact strength

Writing $x=NA$ and $y=NB$ gives
$$
               (S-x)^3+(S-y)^3+(x+y-S)^3=n+xyE .                    \tag{2}
$$
If $|E|<|3m|$, (1) gives $E=0$, so (2) is an integral solution to the original problem. We have only proved $0<D|E|<|S|$ for arbitrarily prescribed $D>0$ and $m$, at unbounded totals. The implication to a solution from this relative statement remains the full problem.

[The Lean comparison](Dec27UnscaledExact.lean) verifies (2), the strict absolute test, and the equivalence of the relative statement for nonzero $n$ to admissibility. It also proves the equivalence of the original signed theorem to the assertion that the relative statement implies an integer representation. The implication in this last assertion is open. At $n=0$ the zero triple suffices. An actual solution at other levels need not have a demonstrated lift with both multipliers one.

## A choice of the total at 3

Let $M=3m$. We want an integral $S$ and two binary norms $x=a^3+nb^3,\ y=e^3+nf^3$, both units modulo $M$, such that
$$
                     V(S,x,y)=S^3-6xyS+3xy(x+y)\equiv n\pmod M .     \tag{3}
$$
Take $S\equiv n$ away from 3. For $p\ge11$ the [smooth plane theorem](TotalSumGoodPlaces.lean) gives an ordinary solution modulo $p$. If $n^3\ne n\bmod p$ all three pair sums are units. Interchange the first two if needed so that $2x+y-2n\ne0$. The [binary cubic theorem](BinaryCubicSurjectivity.lean) represents both by the indicated norm. For $n^3=n$ one can take $x=y=n$ at nonzero $n\bmod p$, or $x=1,y=-1$ at zero. The primes 2, 5, 7 admit the same smooth scaling direction by enumeration. Scaling the first norm by a cube lifts (3). [Finite fields](Dec27UnscaledTame.lean) · [Powers](Dec27UnscaledPower.lean)

At 3, choose signs $x,y=\pm1$ and $S_*$ with $V(S_*,x,y)\equiv n\bmod9$ and $3\nmid S_*^2-2xy$. This is possible in all seven admissible classes. Lift in $S_*+3z$ after dividing by 9. If $9\mid n$ take $x=-y=1$. We can write the lifted $S$ modulo any required power of 3 as $qw$ where
$$
 d=\begin{cases}3&9\mid n,\\1&9\nmid n,\end{cases}
 \qquad q=n/d,\qquad c=q^2/d.
$$
For the first case $V(S,1,-1)=S(S^2+6)$, with $3\mid S$ and $(S^2+6)/3$ a unit at 3. This is where the division by 3 in $q$ matters. [Wild lift](Dec27UnscaledWild.lean) · [Scale](Dec27UnscaledScale.lean)

## A sextic progression

For an auxiliary integer $l$ set
$$
 \rho=cl^3,\quad P=1+8\rho,\quad L=4l(\rho-1),\quad K_0=qL,\quad
 R(t)=K_0^2t^2-P,\quad P S(t)=q(dt^2R(t)^2-L).
$$
At 3, $3\mid q(w-d)$ and $l=w-d\bmod3$ gives
$P w\equiv d R(1)^2-L\bmod3$. The right side minus the left has derivative $4\bmod3$ in $l$. Hence lift $l$ with $t=1$. At the other primes of $M$ take $l=0,t=1$ to the required precision. Choose $l\ne0$ so $P,K_0\ne0$. We have $(P,M)=1$. Also $3dt\equiv8ql^2\bmod P$ gives $9dt^2\equiv-8l$, $4R(t)\equiv9$, and $P\mid dt^2R(t)^2-L$. Combining these prescriptions gives a progression $t\equiv t_0\bmod G$ with fixed $a,b,e,f$ in (3). [Interpolation](Dec27UnscaledFit.lean) · [CRT](Dec27UnscaledSeed.lean) · [Division](Dec27UnscaledProgression.lean) · [Chart](Dec27UnscaledChart.lean)

Let $h=nK_0,\ U=-n+2(ql)^2\theta+2ql\theta^2$ and put
$$
   F(t)=nR(t)-K_0\theta^2,\qquad B(t)=ht^2+Ut+\theta^2 .
$$
We use $B$ here for the order element. In the Lean files the corresponding names are `side` and `B` for the element and its norm respectively. Now $q^3=nc$ gives $U^2=n^2P+h\theta^2$, so
$$
                  F(t)B(t)B(-t)=n^2P(S(t)-\theta).                 \tag{4}
$$
If $z^3\equiv n\bmod r,\ (r,nh)=1$, then $ht\equiv U(z)\bmod r$ makes $F(t)$ vanish at $\theta=z$ modulo $r$. [Order identities](Dec27UnscaledOrder.lean)

## Choosing primitive factors

Start with $v\equiv t_0\bmod G$ with $NB(v)NB(-v)\ne0$. Choose two elements $D_1,D_2$ of the form $r+s\theta$, with norms $x_1,x_2$ reducing to the prescribed $x,y$ of (3). Require each norm coprime to its $s$, the other norm and
$$
                       G M n P h\, NB(v)NB(-v).
$$
Since $x_i=r^3+ns^3$, each factor vanishes at $z=-r/s\bmod x_i$, with $z^3\equiv n$. Combine the roots by CRT modulo $x_1x_2$.

Choose $t$ congruent to $v$ modulo the product of $G,n^2P,M NB(v),M NB(-v)$ and impose $ht\equiv U(z)\bmod x_1x_2$. Then set
$$
 A=D_1\frac{B(t)}{B(v)}, \qquad B'=D_2\frac{B(-t)}{B(-v)},\qquad
 C=\frac{F(t)B(v)B(-v)}{n^2P D_1D_2}.
$$
The side quotients are integral and congruent to one modulo $M$ by the adjugate formula. The numerator for $C$ is divisible by $n^2P$ by (4) at $v$. After this division it still vanishes at $z\bmod x_1x_2$. Consequently $D_1D_2$ divides it in the order. Indeed for an element $D$ of nonzero norm $r$, if $z^3\equiv n$ and $D(z)\equiv0\bmod r$, then $r$ divides every coefficient of $(\theta-z)D^\#$ by the [adjugate lemma](Dec26GridCubic.lean). Apply this to the difference between an element and its evaluation at $z$. These arguments work also in the reducible algebra. Thus $A B' C=S(t)-\theta$ exactly. The two norms hold their prescribed classes and (3) now gives $M\mid E$ by (2).

[Division](Dec27UnscaledDivide.lean) · [Root assignment](Dec27UnscaledRoot.lean) · [Exchange](Dec27UnscaledSwap.lean) · [Simultaneous progression](Dec27UnscaledRow.lean)

## Independent control of the real limits

For large $t$ on the final progression, the first two normalized norms tend to
$$
  \frac{P h^3}{n K_0^4}
          \left(\frac{x_1}{NB(v)},\frac{x_2}{NB(-v)}\right).        \tag{5}
$$
To tune (5) choose $v=v_0+j i$, $j\ne0$, with $v_0$ as in the preceding construction. We can take
$$
           D_k=r_k+e_k i+w_k i^2+s_k\theta,\quad k=1,2
$$
for arbitrary leading coefficients $w_1,w_2\in\mathbb Z$. First choose $r_k,s_k$ by CRT to handle $i=0$, with $s_k\ne0$. At each stage let $g(i)$ be the product of all factors that $ND_k$ must avoid, including $s_k$ and, at the second stage, $ND_1$. Since $g(0)\ne0$, for each complex root of $g$ there are at most three forbidden values of $e_k$. An integral $e_k$ outside this finite set ensures a nonzero resultant bound on common divisors. Restrict $i$ to multiples of the bound. Any common prime now gives a common prime at zero, which the choice there rules out. We also take $i$ divisible by $G,M$ and twice the nonzero initial avoidance product to keep the progressions and nonvanishing.

As $i$ grows, the two coordinates in (5) approach
$$
                      \frac{P}{n K_0^4}
                       \left((w_1/j^2)^3,(w_2/j^2)^3\right).
$$
Every pair of rationals has a common square denominator. Density and real cube roots give the desired choices, after which $i$ can be fixed. The exact product controls the third normalized norm since $n/S^3\to0$.

[Resultant](Dec27UnscaledAvoid.lean) · [Primitive constants](Dec27UnscaledSelect.lean) · [Two exchanges](Dec27UnscaledSupply.lean) · [Density](Dec27UnscaledDense.lean) · [Leading terms](Dec27UnscaledLead.lean) · [Choice of ratios](Dec27UnscaledPick.lean) · [Limits](Dec27UnscaledLimit.lean) · [Realization](Dec27UnscaledRealize.lean)

**Counting corollary on paper.** For each fixed set of data in the theorem there are $\gg H^{1/6}$ distinct totals with $H\le |S|\le 2H$ for all sufficiently large $H$. The final progression is fixed and the absolute value of $S(t)$ is asymptotic to $|n K_0^4/P|t^6$. Take a closed interval of positive length inside the set of positive $r$ with $1<|n K_0^4/P|r^6<2$. The corresponding interval of $t=rH^{1/6}$ contains $\gg H^{1/6}$ parameters in the progression, with at most six per total. This count is for a fixed open neighborhood. It yields no uniform estimate as the neighborhood shrinks.
