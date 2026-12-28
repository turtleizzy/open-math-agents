# Large multipliers in the single-denominator construction

Use the [balanced rows](Dec28BalanceRow.lean) with a normalized seed from
[the marked construction](Dec28MarkedSeed.lean). More explicitly, for a
fixed integer $n$ with $|n|>1$ take $k>80(|n|+2)$ with $k^3-n$ coprime
to $k$ and supported on primes congruent to one modulo three. Write
$\theta^3=n$, $\omega^2+\omega+1=0$, $J=1+2\omega$ and $\ell(x+y\omega)=x+y$.
Let $N$ denote the cubic norm fixing $\omega$. Define
\[
 C=k(k^3+8n),\quad D=4(k^3-n),\quad U=-k^2+2k\theta+2\theta^2,\quad
 A=C^3+nD^3,\quad W=C^3-nD^3.
\]
Put $e=1$ for even $n$, $e=4$ for odd $n$.
The normalized quantities are $C/e,D/e,U/\sqrt e,A/e^3$.
Assume integral normalized inner parameter $r_0$ with $A/e^3\mid r_0$.

**Finiteness theorem on paper.** For this fixed $n$ there are at most finitely many
exact rows, with no upper bound imposed on the norm of the integral
Eisenstein multiplier $T$. This is a restriction on a method. It does
not imply finiteness of arbitrary integral triples.

The [previous estimate](Dec27CREstimate.md) already rules out every
such row when $D^3|T|^2\le2C^3$. Here the important case is arbitrarily
close to the line $\ell(T)=0$ at very large norm. The preliminary
integer estimates below have Lean proofs. The asymptotic argument is
separate.

## Necessary integer estimates

The normalized base equation reads
$A_0^2(D_0Y-C_0)=3(r_0 B_0)^2$, using subscripts for normalized values.
It implies $D_0Y-C_0=3j^2$ with $j$ integral, even without $A_0\mid r_0$.
Indeed $A_0\mid 3r_0 B_0$ by taking squares and the quotient is itself
divisible by three. Multiplying the resulting congruence by $e$ gives
$Y\equiv k\bmod3$, since $D$ is a unit there. Thus $3\nmid Y^3-n$.
As $|T|^2\mid Y^3-n$ we get $3\nmid\ell(T)$.
[Lean proof](Dec28SkewThree.lean)

Put $s=\ell(T)$, $z=T_{\rm re}-T_{\rm im}$,
$m=|T|^2=(s^2+3z^2)/4$. Exact closure means $d=\ell(TV)$.
The [trace estimate](Dec27CREstimateGap.lean) with
$K=|T_{\rm re}|+|T_{\rm im}|$ and $K^2\le4m$ gives
\[
               s^2r_0^2\le 78400(C/e)^2m.
\]
Here $D^3 m>2C^3$ gives $2|C^3-D^3ms|\ge D^3m|s|$.
[Lean bound](Dec28SkewBound.lean) · [Application](Dec28SkewInner.lean)

## Raw coordinates

Take $r=\sqrt e\,r_0=At$, so $32t$ is integral. We can assume
$U$ has the displayed sign throughout. Set
\[
 G=(C+D\theta)^2(C-D\theta)+3C^2r^2,\quad
 P=C^2-CD\theta+D^2\theta^2+3Cr^2+Jr(C+D\theta)U.
\]
Under the change of scale $G$ and $P$ gain factors $e^3$ and $e^2$,
respectively. Thus
\[
 g=\frac{N(G)}{A^2D^3}=md,\qquad V=\frac{N(P)}{A^2},\qquad
 d=\ell(TV),\qquad Y^3-n=d|TV|^2.
\]
We need only $k^3-n\mid C+3r^2$. Modulo $D^3$,
$N(G)\equiv C^6(C+3r^2)^3$, so that $k^3-n$ divides $C+3r^2$ by
coprimality. This odd part alone will suffice.

Consider any sequence of exact rows with $k\to\infty$. Constants in
the estimates may depend on $n$. First $|t|\gg_n k^{3/2}$. Indeed
putting $u=e^{5/2}t\in\mathbb Z$, reduction of $C$ and $A$ modulo
$k^3-n$ gives
\[
 k^3-n \ \mid\ 3 k n e^5 + (729n^4)^2u^2.
\]
The divisor is prime to three. If the expression vanished, $n$ would
divide $ke^5$ after division by $3n$. This contradicts $|n|>1$,
$\gcd(k,n)=1$ and $\gcd(e,n)=1$. [The recovered denominator](Dec28SkewRoot.lean) and
[the resulting congruence](Dec28SkewLower.lean) give the explicit
[Lean estimate](Dec28SkewGrowth.lean)
\[
                    k^3\le 2(729n^4 u)^2.
\]
This proves the lower bound.

## Two successive cancellations

Write $R=r^2$, and put
\[
 \begin{aligned}
 N(G)&=G_3 R^3+G_2 R^2+\cdots,&
 N(P)&=E(R)+Jr I(R),\\
 E(R)&=\sum_{j=0}^3 E_j R^j,& I(R)&=\sum_{j=0}^2 I_j R^j.
 \end{aligned}
\]
Here $G_3=27C^6$, $G_2=27C^4W$. Set
\[
 H=\frac{3r I(R)}{A^2},\qquad \lambda=-\frac{E(R)}{3r I(R)}.
\]
The two exact equations become
\[
             d=H(z-\lambda s),\qquad (s^2+3z^2)d=4g.                \tag{1}
\]
The following expansions are uniform in the region $|t|\gg_n k^{3/2}$.
Put $A_1=k^6+8n^2$, $A_2=k^6+88nk^3-8n^2$, so $A=A_1 A_2$,
and put $h=k^6+22k^3 n+4n^2$. Then
\[
\begin{aligned}
 g&=g_0 t^6(1+\gamma/t^2+O(k^{-40}/t^4)),&
 g_0&=27 C^6 A^4/D^3,\quad \gamma=W/(C^2 A^2),\\
 H&=H_0 t^5(1+O(k^{-20}/t^2)),&
 H_0&=-81 C^2 A_1 A^3,\\
 \lambda&=pt+q/t+c/t^3+f/t^5+O(k^{-70}/|t|^7),\\
 p&=C A_2/3,& q&=-F/L,\\
 F&=(5k^3+4n)(k^6-44k^3 n+16n^2),&
 L&=27k A_1^2 A_2,\\
 c&=\frac{16(k^3-n)^2 h}{243k^3(k^3+8n)A_1^4 A_2^2},&
 f&=-\frac{E_0+3(q A) I_0+3(c A^3)I_1}{3 I_2 A^5}.
\end{aligned}                                                       \tag{2}
\]
For verification, expand the cubic norm by
$N(x+y\theta+z\theta^2)=x^3+ny^3+n^2z^3-3nxyz$.
In decreasing degree the sizes of $G_j$ are at most constant multiples
of $k^{24},k^{28},k^{32},k^{36}$, those of $E_j$ of
$k^{12},k^{16},k^{20},k^{24}$ and those of $I_j$ of
$k^{14},k^{18},k^{22}$. The leading terms have these orders.
After dividing out the leading term the expansion parameter is
$k^4/R\asymp k^{-20}/t^2$. Equating coefficients in
$E+3r I\lambda=0$ gives (2). In particular
$g_0\asymp k^{63}$, $|H_0|\asymp k^{50}$, $p\asymp k^{10}$,
$|q|\asymp k^{-10}$, $c\asymp k^{-30}$, $f=O(k^{-50})$.

The integer estimate above gives $m\gg k^{16}t^2s^2$, hence first
$d\ll k^{47}t^4/s^2$. Thus $z=\lambda s+O(k^{-3}/(|t|s^2))$,
so $|z|\asymp k^{10}|st|$. Reusing (1) improves the estimate to
\[
                 d\asymp k^{43}t^4/s^2.                            \tag{3}
\]
Write $z'=z-pts$. This has bounded denominator. If it vanishes, (1)
gives
\[
 s^3=\frac{-4g_0}{3p^2H_0q}+O(k^{-17}/t^2)
     =-\frac{27 k^3}{80}-\frac{8397n}{400}
        -\frac{958581 n^2}{1000 k^3}+O_n(k^{-6}).
\]
This is impossible since the difference from the first two terms
has bounded denominator, tends to zero and is nonzero.

Thus $|z'|\gg1$. Since
$z'=O(k^{-10}|s|/|t|+k^{-7}/(|t|s^2))$, we have $|s|\gg k^{10}|t|$.
Introduce the second cancellation
\[
         w=L t z'+F s=27 k A_1 r z+(F-9k C r^2)s.
\]
In particular $w$ is an integer. By (1) and (2),
\[
 w=\frac{Lc s}{t^2}
 \left(1+\frac{f}{ct^2}+O(k^{-40}/t^4)\right)+\frac{L t d}{H}.
\]
The last summand relative to $Lc s/t^2$ is $O(k^{-20}d/(t^2 |s|))$,
hence $O(k^{-7}/|t|)$ by (3) and the lower bound on $|s|$. Therefore
$w\ne0$, $|s|\asymp k^{11}t^2 |w|$ and $d\asymp k^{21}/w^2$.
The relative bound improves to
\[
 \frac{w t^2}{Lc s}
      =1+\frac{f}{ct^2}
          +O\left(\frac{k^{-40}}{t^4}+\frac{k^{-10}}{|w|^3 t^4}\right).
                                                                    \tag{4}
\]

## The size forced by integer spacing

Put $x=n/k^3$ and
\[
 Z=\frac{q}{Lc}
   =-\frac{k(1+8x)(5+4x)(1-44x+16x^2)}{48(1-x)^2(1+22x+4x^2)} .
\]
By $z'=q s/t+w/(L t)$ and (4),
\[
 \frac{z'}{wt}=Z+O\left(\frac{k^{-19}}{t^2}
                           +\frac{k^{-9}}{|w|^3t^4}\right)
             =Z+o(k^{-14}).
\]
Here the lower bound for $|t|$ is important. Take the polynomials
\[
 \begin{aligned}
 B(x)&=13063+258778x-581081x^2,\\
 A_*(x)&=(-65315+2311498x+23500000x^2)/48 .
 \end{aligned}
\]
Direct multiplication gives
\[
 B(x)\frac{Z}{k}-A_*(x)
   =\frac{729x^5(11632x-50287)}{2(1-x)^2(1+22x+4x^2)} .
\]
Since $n\ne0$, the right side has size comparable to $k^{-15}$.
It follows that
\[
         |k^6 B(x) z'- k^7 A_*(x) wt|\asymp_n |wt|/k^8.
\]
The left side is nonzero and has bounded denominator. This proves
$|wt|\gg_n k^8$.

Now $k^{-10}/(|w|^3 t^4)=O_n(k^{-26}/t^2)$ by $|w|\ge1$.
Using (4) and expanding $1+3(z/s)^2$ in (1) gives
\[
 \begin{aligned}
 d w^2&=P_0+\frac{P_1}{t^2}+o(k/t^2),\\
 P_0&=\frac{4g_0}{3p^2}(Lc)^2
    =16(k^3-n)(k^3+8n)^2h^2,\\
 P_1&=P_0\left(\gamma+\frac{2f}{c}-\frac{2q}{p}-\frac{1}{3p^2}\right)
    =\frac{-16k(k^3-n)(k^3+8n)h}{A_1 A_2}.
 \end{aligned}
\]
Indeed $d/(Hs)=O(k^{-40}/(|w|^3 |t|^7))$,
so the extra term $d/H$ in $z$ has no effect on $P_1$.
In particular $P_1\sim-16k$. The integer $d w^2-P_0$ is now strictly
negative and tends to zero. This contradiction rules out unbounded $k$.

## Fixed seed

For a fixed $k$ the preceding Padé estimate in $k$ is unavailable.
Instead use (1) as $|t|\to\infty$. The coefficients $p,q,c,H_0,g_0$
are all nonzero for the stated range of $k$. The same trace estimate
first gives $d=O(t^4/s^2)$ and $z'=O(|s|/|t|)$.

If $z'=0$ infinitely often then $s$ is bounded and may be fixed
on a subsequence. Substituting $z=pts$ in the polynomial equation
$4g=(s^2+3z^2)d$ with $d=\ell(TV)$ gives an identity in $t$.
At $t=0$ this implies $4W=D^3s^3$. This is impossible by reduction
modulo $k^3-n$, which is greater than one and coprime to $2C$.

Otherwise $|s|\gg |t|$ by bounded denominators. Equation (4) with
constants depending on $k$ follows as before. In particular
$w\ne0$, $|s|\asymp t^2 |w|$, $d\asymp 1/w^2$.
The expansion of $d w^2$ now gives
$P_0+P_1/t^2+O_k(t^{-4})$ with $P_1\ne0$, again impossible.
For bounded $k,t$ there are only finitely many choices, since $md=g$
is fixed and nonzero. Nonvanishing follows already from
$Y^3-n=d|TV|^2$ and $3\nmid Y^3-n$.

This leaves open other rows, including rational rotations and
parameters outside the single-denominator lattice. No nonexistence
conclusion about a level follows from this argument.
