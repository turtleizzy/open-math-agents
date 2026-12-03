# One integer coordinate for all local chord equations

For each integer $n\equiv3,6\pmod9$ and each bound $B$, there is a prime $q>B$ and a single integer $m$ for which

\[
 m^3+(2u+mk)(u-mk)(u+2mk)=n
\]

has a solution in $u,k$ over the real numbers and over every ring of $p$-adic integers. Write $\sigma=1$ if $n\equiv3\pmod9$ and $\sigma=-1$ otherwise. For odd $n$ one can take $m=-\sigma q$ with $v_2(q^3+\sigma n)=3$. For even $n$ one can take $m=2\sigma q$. In both cases $q>\max(7,|n|)$ and $q\equiv2\pmod3$. The parameters $u,k$ may depend on the place. The combined statement, including the choice of arbitrarily large primes, is a Lean theorem. [Everywhere-local theorem](MixedResolventEverywhere.lean) · [Prime progression](MixedResolventPrimeCoordinates.lean)

If $m,u,k$ are ordinary integers, put $r=2u+mk$. The actual integer endpoint on the original surface is

\[
 (u-mk+3rk^3,\quad u+2mk-3rk^3,\quad m-3rk^2).
\]

Its cube sum is the polynomial on the left. Thus local solvability of the auxiliary equation gives an original local triple by the very same formula used for an integral endpoint. [Identity and good-prime proof](MixedResolventGoodPlaces.lean)

## Conditions on the chosen coordinate

At three, for $n\equiv3,6\pmod9$, a prescribed $m$ works exactly when $m\equiv\sigma\pmod3$. In that case $k=0$ suffices. At two, odd $m,n$ allow $k=1$, and when $n$ is even, $m=2t$ with $t$ odd permits $u=1$. For unrestricted $m$ the complete nonzero three-adic image consists of $27^j c$ with $j\ge0$ and $c\bmod9\in\{1,2,3,6,7,8\}$. [Two-adic and three-adic proofs](MixedResolventSmallPlaces.lean)

For $p\ge5$ with $m$ a unit, the substitution

\[
 u=(x-y)/3,\qquad k=(x+2y)/(3m)
\]

identifies the three-factor product with $xy(-x-y)$. Every residual $D=n-m^3$ occurs at $p=5$ and at every $p\ge11$. At seven it occurs exactly when $D\not\equiv\pm3\pmod7$. When $p\mid m$ and $p\nmid n$, the exact criterion is that $2r^3\equiv n\pmod p$ for some $r$. Necessity follows by reduction. Sufficiency follows from a simple Hensel lift with $k=0$. Cubing permutes the field at $p\equiv2\pmod3$. [Good-prime proofs](MixedResolventGoodPlaces.lean)

The choice of one prime class modulo 336 sets the parity, the sign at three, and a permitted nonzero residual at seven. Among primes at least five the only divisor of $m$ is $q$, where the inert-prime criterion applies. At the real place take $k=0$ and $u^3=(n-m^3)/2$. A fresh pinned build of these modules together with the angular-bound module checked 491 declarations in 23 modules. Every axiom dependency lay in the permitted set.

The density estimate on the integer-slope image and the Brauer calculations give additional global information. In particular, the displayed exact dyadic choice for odd $n$ can obstruct an integral endpoint on that fixed coordinate despite its integral local solutions at all primes. [Size of the integral image](mixed_terminal_global_density.md) · [Reciprocity at a fixed coordinate](mixed_resolvent_fixed_brauer.md)
