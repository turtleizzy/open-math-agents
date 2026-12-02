# How large can a direction in the denominator-three descent be?

Let $P/3$ be a reduced point on $x^3+y^3+z^3=n$. Write $F(V)=\sum_i V_i^3$, $A=\sum_i P_i^2 V_i$ and $B=\sum_i P_i V_i^2$. On an aligned direction the integral coefficients of the residual quadratic are $\ell=F(V)/9$, $m=B/3$, and $b=A/3$. Coordinates can be ordered as in the prime-direction test. We study the square condition $m^2-4\ell b=S^2$. The bounds below apply to the original input $P$. [Denominator-three test and normalization](ramified_prime_direction_square.md)

## A necessary size and an actual residual denominator

Put $H=\max_i|V_i|$, $C=\max_i|P_i|$. If $A F(V)\ne0$, a prime power $p^j$ divides $F(V)$, $p\nmid6B$, and $9B^2-12AF(V)$ is a square, then
$$
 p^j\le23 C H^2.
$$
Indeed $(3B-S')(3B+S')=12AF(V)$ for the square root $S'$ in this normalization. At most one factor is divisible by $p$, both are nonzero, and $|S'|\le14 C H^2$ follows by bounding the polars. Thus on $F(V)=9p^3$ any box $H\le Kp$ forces $p\le23 C K^2$. [Kernel-checked height estimate](RamifiedDirectionHeight.lean)

The split test also gives a quantitative conclusion for composite $\ell$. Write $r+s=m, rs=\ell b$ with $|s|\le |r|$, using the two integral halves of $m\pm S$. The root $-r/\ell=-b/s$ can be written with denominator $d=\gcd(\ell,s)>0$ when $\ell b\ne0$. Bézout gives this even when the fractions displayed have extra common factors. Clearing this denominator in the aligned quadratic and dividing by three gives an integer triple for $nd^3$, with
$$
 d\mid \ell,\qquad |m|d\le 2|\ell b|.
$$
In particular $\gcd(\ell,s)=1$ suffices for an integral point on $n$. [Kernel-checked composite result](RamifiedCompositeDirection.lean)

## Integer boxes near a real cubic zero

Let $G(U,W)$ be a fixed integral binary cubic with a simple real irrational zero $(1,\alpha)$. Take reduced Dirichlet approximants $a/Q$ with $Q\to\infty$ and $|Q(a-\alpha Q)|\le1$. Choose $0\le s<Q$ and $as-Qr=1$. Write $e=Q(a-\alpha Q)$, $f=Q(r-\alpha s)=(s/Q)e-1$. Hence $|e|\le1, |f|\le2, |e|+|f|\ge1$. For a scale $T\ge1$, start with $T\le i,j<2T$. Add $15T$ to $i$ if $|e|\ge1/2$, and otherwise add it to $j$. For the resulting $I,J$,
$$
 4T\le |Ie+Jf|\le38T,\qquad
 (W,U)=(Ia+Jr,IQ+Js).
$$
The bounds hold on the whole translated square. Therefore $U\asymp TQ$, $|W-\alpha U|\asymp T/Q$, and $|G(U,W)|\asymp T^3Q$ once $Q$ is large. The last estimate uses the simple root and $W/U-\alpha=O(Q^{-2})$. [Integer basis and uniform square bounds in Lean](CuspApproximationBasis.lean)

A fixed congruence class $(U,W)\equiv(U_0,W_0)\bmod M$ determines exactly one class of $(I,J)\bmod M$ because the matrix is unimodular. For fixed $M$, take $T=M$ to meet any such class. If $G(U_0,W_0)$ is a unit modulo $M$, dividing $I,J$ by their gcd preserves this unit property. The gcd is also the gcd of $U,W$ and is bounded by $17M$. After division one obtains primitive pairs with $U\asymp_M |G(U,W)|\to\infty$ and with all prime divisors of $M$ excluded from $G$. The original residues before division matter only through their unit property in this assertion.

There is a growing cutoff as well. For each fixed $\theta>0$ take $T=\lfloor Q^\theta\rfloor$. Assume $G$ has no fixed prime divisor, has at most three projective roots at every sufficiently large prime, and $G(U_0,W_0)$ is a unit modulo $M$. For the two cubics below, all three hypotheses hold. Then for some absolute $\delta>0$, the translated square has
$$
 \gg_{G,M} T^2/(\log T)^3
$$
primitive pairs in the prescribed residue class for which every prime divisor of $G(U,W)$ exceeds $T^\delta$. In particular $\Omega(|G(U,W)|)\le (3+1/\theta)/\delta+O(1)$, counting multiplicities.

Here are the uniformity details. At $p\nmid M$ the changed lattice has exactly the original number $\rho(p)$ of zeros modulo $p$. At $p\mid M$ there are no hits. At large $p$, $\rho(p)\le3p$, so the local weights satisfy the dimension-three sieve condition by the ordinary Mertens product bounds. For squarefree $d$ prime to $M$, count the $\rho(d)$ residue pairs by CRT in the two intervals, after restricting to the fixed progression. This gives main term $(T/M)^2\rho(d)/d^2$ and error $O_M(\rho(d)(T/d+1))$. The error summed through $T^{1/2}$ is $O_{M,\varepsilon}(T^{3/2+\varepsilon})$ because $\rho(d)\le O_G(3^{\omega(d)}d)$. The fundamental lemma of the lower-bound sieve gives the stated lower bound with a fixed sufficiently small $\delta$. All constants work uniformly for the integral changes of basis used here. Every common prime factor of $I,J$ on a surviving pair exceeds $T^\delta$, because its cube divides $G$. Removing common factors costs $O(T^{2-\delta}+T\log T)$, by summing $(T/h+1)^2$ for integers $T^\delta<h\le17T$. This counting argument is a paper proof. [Fundamental lemma, Lemma 6.1](https://arxiv.org/pdf/1602.03140) · [Related fixed-square Lean sieve](SquarefreeSieveFiniteBound.lean)

## Two applications to the descent

On $X_9$ take $D=u^3-63v^3$ and
$$
 V=(-54uv^2, D+216v^3, 2D-54v^3).
$$
Then $F(V)=9D^3$. For coprime $u,v$ with $(D,216)=1$, one numerator is coprime to $D$, so the point $V/D$ has exact denominator $|D|$. Applying the boxes to $U=v,W=u,\alpha=\sqrt[3]{63}$ gives $H\asymp T^3Q^3$, $|D|\asymp T^3Q$. The fixed cutoff construction gives $H\asymp_M |D|^3$. With $T=\lfloor Q^\theta\rfloor$, the growing cutoff gives
$$
 H\asymp |D|^{(3+3\theta)/(1+3\theta)} .
$$
Every exponent strictly between $3/2$ and $3$ occurs. The integers $D$ can have several prime factors. The restrictions on rational splitting on this fixed $X_9$ chart remain in force. [Exact denominator and coordinate height in Lean](CuspNineDenominator.lean) · [Original tangent identity](TangentForwardExample.lean)

For an admissible source $P=(a,-a+9b_0,3c)$ use the variable plane directions
$$
 V=(U,-U+3W,3kU),\qquad F(V)=9G_k(U,W),
 \qquad G_k=3k^3U^3+U^2W-3UW^2+3W^3 .
$$
The paper construction by mixed secants supplies a positive integer $k$ and a primitive open 3-adic parameter class on which $\ell=G_k$ is a unit and the residual discriminant is a nonzero square over $\mathbb Q_3$. A positive representative $k$ of the same prescribed 3-adic residue is available. For $k>0$, $1+27k^3$ lies strictly between consecutive integer cubes. Thus $G_k$ is irreducible with a simple real zero at $\alpha=(1-\sqrt[3]{1+27k^3})/3$ in the variable $W/U$. The cube identity gives the irreducibility directly. [Local construction and its hypotheses](ramified_prime_direction_square.md)

Take $M$ to be a sufficiently large fixed power of three specifying that open class. The boxes give primitive candidate directions with
$$
 H\asymp TQ,\qquad |\ell|\asymp T^3Q,\qquad
 H\asymp|\ell|^{(1+\theta)/(1+3\theta)}.
$$
If $0<\theta<1$, this exceeds the exponent $1/2$ in the necessary prime-height test. At the limiting real direction $V/U=(1,w,3k)$, $w^3=-(1+27k^3)$. The limiting values of $3m/U^2$ and $3b/U$ are nonzero because $w^2,w$ are irrational and the second old coordinate is nonzero. Consequently $|m|\asymp_{P,k} H^2$, $|b|\asymp_{P,k}H$, and $\ell b/m^2=O_{P,k}(Q^{-2})$. This gives a positive real discriminant. The irreducible cubic $G_k$ and the quadratic polar $m$ have no common projective zero over an algebraic closure of $\mathbb Q$, since every root of the cubic over $\mathbb Q$ has degree three and the quadratic is nonzero. Outside the finite set of primes dividing their resultant, every primitive zero of $G_kmod p$ has $m$ a unit. Eventually every $p\mid\ell$ is odd and outside that set. Then $m^2-4\ell b\equiv m^2\not\equiv0\bmod p$ and Hensel's lemma gives a square over $\mathbb Q_p$. The same directions simultaneously satisfy the real test, the specified test at three, and the tests at every prime of the leading coefficient. If one of them is globally split, the composite result gives an actual denominator $d\mid\ell, d\ll_{P,k}T^2$. Its prime divisors all exceed $T^\delta$.

The same estimates apply on the chart used to prescribe any finite set of places. Fix the source and that set. Use the local construction to choose integers $a_0,b_0,c_0$ and $\varepsilon\in\{1,2\}$ with direction $(a_0U,b_0U+3\varepsilon W,3c_0 U)$. The normalized leading coefficient is $G=F(V)/(9\varepsilon)$. If $\varepsilon=2$, the two normalized polars are $m/2,b/2$ on the chosen parameter class. The real root now has $(b_0+3\varepsilon W/U)^3=-(a_0^3+(3c_0)^3)$ and is simple. The nonzero second source coordinate again proves that both limiting polars are nonzero. Irreducibility and projective primitivity give the same resultant argument at the primes of $G$. The class at the finite places has $G$ a unit there. On the homogeneous chart its value at $(0,1)$ is $3\varepsilon^2$, and the class at $(1,0)$ handles 2 and 3 whenever the first value is a nonunit. Thus the lower sieve in the moving boxes applies to $G$ with the prescribed local data.

This gives the same high-coordinate bounded-factor candidates for every denominator-three source admissible at three. Their discriminants split at the prescribed finite places, at infinity, and at every prime factor of $G$. When $\varepsilon=2$ and the original discriminant is an integer square, divide its square root by two. Applying the factor and common-denominator arguments to the divided quadratic gives $d\mid G$ and $d\ll_{P,a_0,b_0,c_0}T^2$. The cleared root also solves the original quadratic. If $G$ is prime, a rational square gives an integer point for the original $n$. The prime theorem gives genuine primes in fixed real sectors, and the moving boxes above give bounded-factor values in the shrinking sectors. The simultaneous existence of a globally split prime in the required size range remains open. [Content and parity tests in Lean](RamifiedParityContent.lean) · [Local chart and its arithmetic](ramified_prime_direction_square.md)

## Why the plane must be allowed to change

For fixed $P,k$, a global square lifts the slope $W/U$ to the double cover cut out by the residual quartic. This is birational to the original plane section through $P$, by projection from $P$. If the plane cubic is smooth it has genus one. Above $W/U=\alpha$ the quartic is a nonzero square, so its real points above $\alpha$ are unramified algebraic points. Our slopes approach $\alpha$ at distance $\asymp Q^{-2}$, a negative power of their multiplicative height for every fixed $\theta$. On an elliptic curve only finitely many rational points approximate a fixed algebraic point this closely. One proof divides the Mordell–Weil group by multiplication by a large integer, uses its finitely many cosets, and applies Roth's theorem to a local separating rational function near a division point. Multiplication by $m$ is unramified and scales canonical height by $m^2$, making the approximation exponent exceed Roth's bound. Thus every fixed smooth plane has only finitely many globally split slopes in these boxes. A proof establishing at least one split direction for every input may vary the plane or use a different construction. [Roth's theorem](https://doi.org/10.1112/S0025579300000644) · [Diophantine approximation on abelian varieties](https://annals.math.princeton.edu/1991/133-3/p04)
