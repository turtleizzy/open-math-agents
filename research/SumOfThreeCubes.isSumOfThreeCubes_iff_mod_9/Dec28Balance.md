# A balanced divisor of a cubic residual

Write $Q(X,Z)=X^2-XZ+Z^2$ and let $n$ be an integer.
We construct a positive $Y$, a moving divisor $d$, and integers
$X,Z$ with
\[
    Y^3-n=dQ(X,Z).
\]
The goal would be $d=X+Z$. The construction applies at a suitable
sign of **every nonzero level**, so this last condition cannot be
automatic. Its feature is that the divisor can grow at the same
rate as $Y$ and both coordinates of the norm representation have
explicit leading terms.

## The cubic composition

In the order $\theta^3=n$ use $N$ for the cubic norm. The formulas
work whether or not this order is a domain. Write $J=1+2\omega$,
$\omega^2+\omega+1=0$, so $J^2=-3$. Use the bar for conjugation
fixing $\theta$ and $|\cdot|^2$ for the Eisenstein norm.

Start with positive coprime integers $C,D$ such that
\[
 U^2=C-D\theta,\quad A=C^3+nD^3\ne0,\qquad W=C^3-nD^3>0,
 \qquad D\mid C+3z^2
\]
for some integral $U$ in the cubic order and $z\in\mathbb Z$.
Note $W=N(U)^2$. For an integer parameter $r$ set
\[
 B=2C^3-nD^3+3C^2r^2,\qquad Y=\frac{C+3(rB/A)^2}{D}.
\]
Thus a cubic is substituted into a quadratic. Define
\[
\begin{aligned}
 G &= 3C^2r^2+(C+D\theta)^2(C-D\theta),\\
 P &= C^2-CD\theta+D^2\theta^2+3Cr^2+Jr(C+D\theta)U,\\
 g &= N(G)/(D^3 A^2),\qquad V=N(P)/A^2.
\end{aligned}
\]

The product identity is
\[
 G P\bar P=A^2(C-D\theta)+3r^2 B^2 = A^2 D(Y-\theta).
\]
Taking cubic norms yields
$Y^3-n=g |V|^2$. [Lean identity](Dec28BalanceProduct.lean)

Here $Y,g,V$ are all integral if $A^2\mid r$ and
$D\mid C+3r^2$. Indeed $B\equiv A\bmod D$,
$G$ has all three coefficients divisible by $D$, and at zero the
numerators $N(G),N(P)$ have values $A^2W,A^2$. The congruences
combine because $\gcd(D,A)=1$.
[Divisibilities](Dec28BalanceDivide.lean) ·
[Selection](Dec28BalanceSelect.lean) ·
[Cancellation](Dec28BalanceRow.lean)

Take an Eisenstein integer $T$ with $m=|T|^2>0$ and $m\mid g$.
Then $d=g/m$ and $X+\omega Z=TV$ give the asserted equation.
For instance if $W=mw$, choose any positive $M$ coprime to $D$
and take $r$ divisible by $A^2mM$, with $r\equiv z\bmod D$.
Then $DY\equiv C$, $D^3 d\equiv w$ and $V\equiv1\bmod M$.
These choices give an entire arithmetic progression in $r$.
[Lean proof](Dec28BalanceProgress.lean)

## A second way to transfer a norm

With the same $C,D,U$, there is also a progression giving any $T$
with $m=|T|^2>0$, $\gcd(m,ACD)=1$, and
\[
  z_0^3\equiv n,\qquad j^2\equiv-3\pmod m,\qquad \gcd(j,m)=1.
\]
In fact impose
$j C r\equiv (C+D z_0) U(z_0)\bmod m$.
Squaring gives $G(z_0)\equiv0\bmod m$, hence $m\mid N(G)$ and
$m\mid g$. We can combine this with $r\equiv z\bmod D$ and
$A^2\mid r$. [Local lift](Dec28BalanceLift.lean) ·
[Progression with the new factor](Dec28BalancePath.lean)

## Leading coefficients

For $r=a i+b$, $a>0$, divide each coordinate by $i^6$ and take
the limit as $i\to\infty$. In the order $Y,d,X+\omega Z$, the limits are
\[
 \frac{27a^6 C^3}{A^2 D^3 m}
       \left(D^2 m C,\ C^3,\ D^3mT\right).
\]
The [Lean statement](Dec28BalanceMeasured.lean) scales by the
common denominator before taking the limit. In particular, with
$q=C/D$ we have
\[
 \frac{d}{Y}\longrightarrow\frac{q^2}{m},\qquad
 \frac{X+\omega Z}{Y}\longrightarrow\frac{T}{q},\qquad
 \frac{X+Z}{d}\longrightarrow\frac{m(T_{\rm re}+T_{\rm im})}{q^3}.
\]

## Starting at any signed level

Allow replacing the level by its negative, as the resulting triple
can then be negated. Choose $k>80(|n|+2)$ with $B_0=k^3-n$ having
only prime factors congruent to one modulo three and $\gcd(k,n)=1$.
This uses the [wholly split theorem](Dec27CRWhole.md) at nonzero $n$.
Put $e=1$ for odd $k$ and $e=2$ for even $k$. Then
\[
 C=(k^4+8nk)/e^2,\quad D=4B_0/e^2,\quad
 U=(-k^2+2k\theta+2\theta^2)/e.
\]
These are integral and $C>(|n|+2)D>0$. Direct multiplication gives
$U^2=C-D\theta$. Modulo $B_0$ we have $e^2 C\equiv 9k^4$, a unit.
Choose $j$ with $j^2\equiv-3\bmod B_0$ and take $z\equiv jk^2/e$
there. For odd $k$ also take $z\equiv k^2\bmod4$. This ensures
$D\mid C+3z^2$.
[Bounds](Dec28BalanceSeed.lean) · [Coprimality and root](Dec28BalancePrepare.lean)
· [Sign selection](Dec28BalanceStart.lean)

The [Lean theorem balanced](Dec28BalanceAll.lean) takes
$T=N(U)(1+\omega)$ as a first choice, so $m=W>C^2$. It gives
sequences with all four entries $Y,d,X,Z$ of order $i^6$. The same
theorem also allows the second way of choosing $T$ above. Matching
the new sum $X+Z$ exactly to $d$ remains open. In particular a
limiting ratio, however accurate, does not imply exact equality.
