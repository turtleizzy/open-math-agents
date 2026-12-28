# Integral quotients in a prescribed real direction

Write $Q(X,Z)=X^2-XZ+Z^2$ and $E=X+Z-d$. Take any nonzero integer
$n\not\equiv4,5\pmod 9$. There is a sign $s=\pm1$, depending only on $n$,
with the following property.

Fix a positive integer $M$ and a real pair $(\xi,\zeta)$ with
$\xi^3+\zeta^3=1$. Choose either sign $\sigma=\pm1$ and any
$0<\lambda<1/72$. In every sufficiently large shell $R\le Y\le2R$
there are at least $R^{1/144-o(1)}$ **distinct** integral $Y$
admitting integers $X,Z,d$ such that
\[
\begin{aligned}
 Y^3-sn&=dQ(X,Z), \qquad d>0,\qquad M\mid E,\\
 (X/Y,Z/Y)&=(1+\sigma R^{-\lambda})(\xi,\zeta)+o(R^{-\lambda}),\\
 d/Y&=1/Q(\xi,\zeta)+O(R^{-\lambda}),\\
 E/d&=(3\sigma+o(1))R^{-\lambda}.
\end{aligned}
\]
In particular one may prescribe a direction with all three limiting
coordinates nonzero. For instance take $\xi=\zeta=2^{-1/3}$.
This strengthens [the marked approximation](Dec28Marked.md) in a
different direction from requiring $Y/d$ to diverge. The error is
nonzero and increases in absolute value. The error in the actual
sum of cubes is $-E Q(X,Z)$, which also increases in absolute value.

The [integral realization](Dec28FractionPrescribe.lean), the
[short-interval sieve](Dec28SiftHit.lean) and the
[bound on its loss](Dec28SiftLoss.lean) are proved in Lean.
The real estimates, counting argument and conclusion above are on paper.

## Fixing the data

Replace $n$ by $sn$ and call this signed level $n$ below.
Use [orientation](Dec27TransferAll.lean) and
[enlargement](Dec27TransferGood.lean) to obtain the hypotheses
of [anchor](Dec28FractionAnchor.lean) at a fixed multiple $m$ of $M$.
We have fixed integral data $k,C,D,t_0,U,H$ with $C,D,k^3-n>0$,
$H$ a nonzero Eisenstein integer, and $A=C^3+nD^3\ne0$.
Use $\omega^2+\omega+1=0$, $\operatorname{Im}\omega>0$,
$J=1+2\omega$ and $N(z)=z\bar z$. The integral functions we need from
[the cubic composition](Dec28Balance.md) are
\[
 V(u)=\operatorname{single}(n,C,D,u,U),\qquad
 F(u)=C+3u^2(2C^3-nD^3+3C^2A^2u^2)^2.
\]
The [single substitution](Dec28SinglePair.lean) gives
$A^2 V(u)=\psi(n,C,D,Au,U)$. Hence, by the polynomial formula
for $\psi$ or its [leading coefficient](Dec28BalanceTop.lean),
\[
 V(u)=v u^6+O(|u|^5),\quad v=27C^3A^4>0,\qquad
 F(u)=Cv u^6+O(u^4).
\]

## The exact arithmetic statement used here

Let $K=|210nCDA\cdot4m\cdot N(H)|>0$. For $i,b$ multiples of $K$
with $b\ne0$ put $\beta=V(i)$, $B=N(\beta)$.
Since $\beta\equiv1\bmod K$, we have $B>0$.
For **every** integer $l$ there is an integer $x$ with
\[
       l\le x\le l+28^{\nu(|Bb|)}
\]
where $\nu$ counts distinct prime factors. Put
\[
  a=1+Kx,\qquad \gamma=H(a^3+3nJb^3),\qquad
  P=4mB(k^3-n)N(\gamma).
\]
There is a residue class modulo $P$ such that every $u$ in the
class gives integers $X,Z,Y,d$ with
\[
 DY=F(u),\quad \beta(X+\omega Z)=\gamma V(u),\quad
 Y^3-n=dQ(X,Z),\qquad X+Z\equiv d\pmod m .
\]
Here $P>0$, since $N(\gamma)=N(H)(a^6+27n^2 b^6)$.

This is [Anchor.prescribe](Dec28FractionPrescribe.lean).
It combines four congruences on $u$. One keeps the initial mark,
one makes the base integral, one allows moving $N(\gamma)$ from
the cofactor to the norm, and $u\equiv i\bmod B$ ensures
$\beta\mid V(u)$ in the Eisenstein ring.
See [the progression](Dec28FractionPath.lean) and
[the division step](Dec28FractionDivide.lean).

To see why the interval is short, every prime of $|Bb|$ outside
$K$ forbids at most [six classes](Dec28SiftSix.lean) of $x$.
Counting survivors in an interval of length $L$ gives main term at
least $L/4^\nu$ with absolute error at most $7^\nu$ by
[successive subtraction](Dec28SiftError.lean).
Thus $28^\nu+1$ consecutive integers suffice. For every fixed positive
integer $q$, [omega_bound](Dec28SiftLoss.lean) gives
$(28^{\nu(N)})^q\le (28^q)^{28^q}N$ for $N>0$.
In particular the loss is $R^{o(1)}$ whenever $N\le R^{O(1)}$.

## Choosing the direction and height

Fix $I=R^{1/144}$. Take any $i\in[c I,2c I]$ divisible by $K$, where
the constant $c>0$ will be chosen small. Prescribe the complex multiplier
\[
     T=(C/D)(1+\sigma R^{-\lambda})(\xi+\omega\zeta).
\]
Write $\beta T/H=a_*^3+3nJ b_*^3$ with real $a_*,b_*$.
This is possible since $1,3nJ$ form a real basis and the real cube
is onto. Both parameters are $O(i^2)$. Choose $b$ a nonzero multiple
of $K$ within $K$ of $b_*$ and $l=\lfloor(a_*-1)/K\rfloor$.
The arithmetic statement applies since $B\asymp i^{12}$.
Its choice of $x$ gives $a=a_*+O(i^{o(1)})$, so
\[
 \gamma=\beta T+O(i^{4+o(1)}),\qquad
 \gamma/\beta=T+O(i^{-2+o(1)})=T+o(R^{-\lambda}).
\]
All constants in the upper bounds $N(\gamma)\ll i^{12}$ and
$P\ll i^{24}$ can be taken independent of $c$ for sufficiently
large $R$ at fixed $c$.

Take $u$ in the specified class with
\[
 (5D R/(4Cv))^{1/6}\le u\le(7D R/(4Cv))^{1/6}.
\]
The interval has length a fixed positive multiple of $R^{1/6}$.
We can choose $c$ so small that the upper bound on $P$ is less
than this length for large $R$. It follows that $R\le Y\le2R$
and $V(u)/Y=D/C+O(R^{-1/6})$. This proves the claimed coordinate
estimate, since the two Eisenstein coordinates are continuous
real-linear functions. The equation for the norm now gives the estimate
for $d/Y$. Finally
\[
 \frac{E}{d}=\frac{(X/Y)^3+(Z/Y)^3}{1-n/Y^3}-1
             =(3\sigma+o(1))R^{-\lambda}.
\]

For a fixed $Y$ there are at most six values of $u$.
For each, $B$ divides $N(V(u))$, a positive integer of size $O(R^2)$.
It has $R^{o(1)}$ divisors. Indeed, for fixed $\epsilon>0$ each prime
power $p^h$ contributes $h+1\le p^{h\epsilon}$ when $p^\epsilon\ge2$,
and for each of the finitely many smaller primes the ratio is bounded.
The polynomial $N(V(i))$ has degree twelve, giving at most twelve choices
of $i$ per divisor. This proves the count by division into fibers.
