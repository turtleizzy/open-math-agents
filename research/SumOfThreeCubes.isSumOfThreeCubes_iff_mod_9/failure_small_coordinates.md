# Two upper bounds on witnessed cancellation primes

Fix a noncube integer $n$. For a prime $p$, take a positive integer $q$ coprime to $p$, with all prime factors below $p$, for which $nq^3$ is unrepresented and
\[
 X^3+Y^3+Z^3=nD^3,\qquad D=pq.
\]
The exact common denominator of the rational point $(X,Y,Z)/D$ contains $p$. Otherwise all three raw numerators would be divisible by $p$ and division would represent $nq^3$. In particular $p$ is the unique largest prime divisor of the exact denominator and is determined by the rational point. The bounds below allow any coordinate permutation. They apply to two subsets of the recorded failures in the positive-density theorem. The estimates use published analytic theorems. The cubic identities and the finite-field permutation used in the proof have separate Lean checks. [Fixed-target density theorem](BoundedDensityCubeCancellation.lean) · [Formal identities](FailureCoordinateFibers.lean)

## A reduced rational coordinate of small height

Suppose $q\le p^A$ for fixed $A$, and write $Z/D=a/b$ in lowest terms, $b>0$. Fix $C$ and a set of possible pairs $(a,b)$ at $p\in[P,2P]$ all satisfying $\max(|a|,b)\le P^C$. If there are $M$ such pairs, their combined contribution is at most
\[
 M\exp\!\left(O_{n,A,C}\!\left(\frac{\log P}{\log\log P}\right)\right)
\]
primes. Thus a coordinate of multiplicative height at most $p^{1/2-\delta}$ contributes at most $P^{1-2\delta+o(1)}$ primes per dyadic interval, and their reciprocal sum converges. This also gives convergence at the height cutoff $p^{1/2}\exp(-K\log p/\log\log p)$ for a sufficiently large constant $K=K_{n,A}$. Rectangular ranges with $|a|\le P^u$, $1\le b\le P^v$ and $u+v<1$ have convergent reciprocal sum as well.

Indeed let $m=nb^3-a^3\ne0$, $u=bX/D$, $v=bY/D$. Then $u^3+v^3=m$ and $u+v\ne0$. The map
\[
 (u,v)\longmapsto\left(\frac{12m}{u+v},\frac{36m(u-v)}{u+v}\right)
\]
is injective and lands on $E_m:y^2=x^3-432m^2$. The rational number $x=12mD/[b(X+Y)]$ has multiplicative height at most the larger absolute value of the displayed numerator and denominator. The elementary inequality $|X+Y|^3\le4|X^3+Y^3|$ bounds $|X+Y|\ll_n (1+|a/b|)D$. This gives $H(x)\le P^{O_{n,A,C}(1)}$ and the same bound for the height of the curve equation. The point $(0,12m\sqrt{-3})$ on $E_m$ has exact order three over the fixed field $\mathbb Q(\sqrt{-3})$, since its horizontal tangent meets the smooth curve to order three. Corollary 1.3 of Dujella applies uniformly over this field. Choosing its height bound to be a sufficiently large fixed power of $P$ covers its hypothesis on the height of the curve equation. Sum its estimate over the $M$ possible coordinates and recover $p$ from the point. [Dujella, Corollary 1.3](https://arxiv.org/abs/2312.03655)

## A small raw numerator, including a numerator prime to the denominator

Let $\beta,\kappa\ge0$ satisfy $18\beta+22\kappa<1$. The primes $p$ with $q\ll p^\beta$ and some upper integer representation with $|Z|\ll p^\kappa$ have convergent reciprocal sum. Both bounds allow fixed multiplicative constants. In particular this permits $q$ and $|Z|$ both of order $p^{1/50}$, regardless of the sizes of $X$ and $Y$. For bounded $q,Z$ the count is $O_{n,\epsilon}(P^{18/19+\epsilon})$ in $[P,2P]$, with the implied constant also depending on the bounds. For $Z=0$ use the preceding result with the single reduced coordinate $0$.

For nonzero $Z$, put $T\asymp P^{1+\beta}$ as an upper bound for $D$. Choose
\[
 2\beta+\kappa < \eta < (1-13\kappa)/9.
\]
For $|X|,|Y|\le B=P^{1+\eta}$ the ternary form $F(D,X,Y)=nD^3-X^3-Y^3$ is fixed and nonsingular and $F(D,X,Y)=Z^3$. Change the signs of all variables for a negative level. Heath-Brown's Theorem 1 for $N=|Z|^3\ll B^{3/13}$ bounds the number on each level by $O_{n,\epsilon}(B^{9/10+\epsilon}|Z|^{3/10})$ outside degree-one polynomial families. There are no rational lines here. On the projective closure a line would give a relation among the cubes of four binary linear forms with coefficients $n,-1,-1,-Z^3$. At most four distinct projective binary linear forms have linearly independent cubes by the Vandermonde determinant. The four restrictions must therefore form two proportional pairs, since a line has two independent coordinates. The pair containing the coordinate of coefficient $n$ forces $n$ to be a rational cube. Summation over $Z$ costs at most
\[
 P^{(9/10)(1+\eta)+(13/10)\kappa+o(1)}.
\]
[Heath-Brown, Theorem 1](https://arxiv.org/abs/0806.4330)

For $\max(|X|,|Y|)>B$, let $d=X+Y$. It is nonzero since $n$ is a noncube, and $|d|\ll_n T^3/B^2=:H$. This follows from $3|d|\max(|X|,|Y|)^2\le4|X^3+Y^3|$. For fixed $Z,d$ one has
\[
 nD^3\equiv Z^3\pmod{|d|},\qquad
 (3d(X-Y))^2=3d(4nD^3-4Z^3-d^3).
\]
Write $e=|d|$ and $M=|nZ|$. The first condition has at most
\[
 O_n\!\left(3^{\omega(e)}\gcd(e,M^3)^{2/3}\right)
\]
residue classes modulo $e$. Multiplication by $n$ maps its solutions to $w^3\equiv n^2Z^3\pmod e$ with fibers of size at most $|n|$. At a prime power $l^k\mid\mid e$ set $h=v_l(n^2Z^3)\le 3v_l(M)$. If $k\le h$ there are $l^{k-\lceil k/3\rceil}$ possible $w$. For $h<k$ a solution requires $3\mid h$. Divide by $l^h$, use the at most three cube roots of a unit modulo a prime power, and restore the $l^{2h/3}$ lifts.

In each permitted class write $D=r+ej$. The interval for $j$ has length at most $L=\lceil T/e\rceil$. For a prime $s\equiv2\pmod3$ with $s\nmid 6nde$, the cubic $3d(4n(r+ej)^3-4Z^3-d^3)$ is a permutation modulo $s$. Therefore its square condition occupies only $(s+1)/2$ classes. Take the primes of this kind up to $Q=\lfloor\sqrt L\rfloor$. There are $\gg Q/\log Q$ by the prime number theorem in the progression $2\pmod3$, uniformly here since only $O_n(\log P)$ primes divide $6nde$, and $L\gg P^{2(\eta-\beta)}$. Equivalently one may use all sufficiently large primes away from the discriminant and Hasse's bound for a cubic with three distinct geometric roots. The additive large sieve bounds the number of surviving $j$ by $O(\sqrt L\log P)$. To see this last deduction explicitly, if there are $J$ surviving indices, Parseval and Cauchy–Schwarz at each $s$ give a contribution at least $(2s/(s+1)-1)J^2$ from the nonzero additive characters. The fractions with prime denominators $s\le Q$ are $Q^{-2}$-separated, so the sum of all such contributions is $O((L+Q^2)J)$. [Montgomery and Vaughan, additive large sieve](https://doi.org/10.1112/S0025579300004708)

For each nonzero $Z$ the cost of the residue multiplicities can be summed before counting other coordinates. In fact
\[
 \sum_{e\le H}\frac{\gcd(e,M^3)^{2/3}}{\sqrt e}
 \le \sum_{g\mid M^3}g^{2/3}\sum_{e\le H,\;g\mid e}e^{-1/2}
 \ll \sqrt H\sum_{g\mid M^3}g^{-1/3}
 \ll_\epsilon \sqrt H\,M^\epsilon .
\]
The bound $3^{\omega(e)}\ll_\epsilon e^\epsilon$ absorbs the other factor. Each $D$ determines its largest prime $p$, and this count already allows all $D\le T$. The whole cusp contributes at most
\[
 P^{\kappa+o(1)}\sqrt{TH}
 = P^{1+2\beta-\eta+\kappa+o(1)}.
\]
Both exponents are strictly below one by the choice of $\eta$. Summing dyadic reciprocal masses proves convergence. For bounded $q,Z$ choose $\eta=1/19$.

Positive lower harmonic density is unchanged by deleting these convergent-reciprocal subsets. A proof that the remaining witnesses have sufficiently small harmonic mass is still missing. The primary point-counting and determinant theorems used for the two upper bounds have not been replayed in Lean here.

## Ratios of two numerators and the coordinate sum

The same bound per prescribed ratio holds for any of the six ratios of pairs in $[X:Y:Z:D]$, with reciprocal ratios identified. For a fixed $A,C$ and any $M$ possible values of height at most $P^C$, at most $M\exp(O_{n,A,C}(\log P/\log\log P))$ failure primes in $[P,2P]$ have a witness with $q\le p^A$ exhibiting one of these ratios. Consequently the primes for which even one ratio has height at most $p^{1/2-\delta}$ have a convergent reciprocal sum. A zero coordinate was covered above and includes projective ratio infinity. Two zero numerators are impossible for $n$ a noncube.

Pass to the primitive projective vector and keep the notation $X,Y,Z,D$ for its coordinates. The positive $D$ still has unique largest prime $p$ and satisfies $D\le (2P)^{1+A}$. For $X/Y=a/b$ in lowest terms write $X=ak,Y=bk$. Put $C_0=a^3+b^3$. Since $n$ is a noncube we have $C_0\ne0$, and
\[
 C_0k^3+Z^3=nD^3,\qquad \gcd(k,Z,D)=1.
\]
Assume the three numerators nonzero. Write $(c_i)=(C_0,1,-n)$, $(t_i)=(k,Z,D)$, and $v_i=c_it_i^3/(kZD)$. The sum of the $v_i$ is zero and their product is $K=-C_0n$. Their cubic discriminant gives
\[
 x_E=-4\sum_{i<j}v_iv_j,\quad y_E=4(v_1-v_2)(v_2-v_3)(v_3-v_1),
 \qquad y_E^2=x_E^3-432K^2.
\]
The three $v_i$ are the roots of $T^3-(x_E/4)T-K$. Each possible ordering determines $k/D$ and $Z/D$ since $v_i/v_3=(c_i/c_3)(t_i/D)^3$ and rational cubing is injective. Thus there are at most six projective points over each $x_E$. When $|k|\le P^{J}$ with $J$ fixed, the equation bounds $|Z|$ polynomially as well. The heights of both $x_E$ and the displayed Mordell equation are bounded by fixed powers of $P$. The point $(0,12K\sqrt{-3})$ supplies the required three-torsion over a fixed quadratic field. Dujella's bound applies just as for a prescribed coordinate. [Formal identities](FailureProjectiveRatios.lean) · [Dujella, Corollary 1.3](https://arxiv.org/abs/2312.03655)

For the remaining $k$, put $\alpha=\sqrt[3]{C_0}$ and $r=-Z/k$. Factoring the difference of cubes and using $4(\alpha^2+\alpha r+r^2)\ge3\alpha^2$ gives
\[
 |\alpha-r|\le \frac{4|n|D^3}{3|\alpha|^2|k|^3}\ll_{n,A} P^{3(A+1)}|k|^{-3}.
\]
As $|\alpha|\ge1$ and $|\alpha|\ll P^C$, for $J$ large one has $H(r)\ll P^C|k|$. Also $g=\gcd(k,Z)$ satisfies $g^3\mid n$ by the equation and projective primitivity, giving $H(r)\ge |k|/|n|^{1/3}$. Take $J$ sufficiently large in terms of $n,A,C$. Then $|\alpha-r|\le H(r)^{-9/4}$ and $H(r)>\max(H(\alpha),2)$. If $\alpha$ is irrational it has degree three, and Evertse's quantitative Roth bound with exponent $2+1/4$ leaves an absolute bounded number of such rationals per $C_0$. If $\alpha$ is rational it is an integer, and the nonzero difference has absolute value at least $1/|k|$, excluding this range. In both cases $r$ determines $D/k$ by the diagonal equation, so it determines the rational point and its largest denominator prime. This proves the claimed bound with constants uniform over the menu. [Evertse, Theorem 1.1](https://arxiv.org/pdf/1008.2268)

The bound also holds for $M$ choices of the normalized sum $s=(X+Y+Z)/D$ of height at most $P^C$. For $s=a/b$, let $(u,v,w)=(a-bX/D,a-bY/D,a-bZ/D)$. Their sum is $S=2a$ and product $h=(a^3-nb^3)/3$. This product is nonzero and $S^3-27h=9nb^3-a^3\ne0$ for a failure, since $9n$ being a rational cube would make $n=3k^3$ for an integer $k$, represented by $(k,k,k)$. Each of $Du,Dv,Dw$ is a nonzero integer, and their product is $D^3h$. Each has absolute value at most $|D^3h|$. Thus their heights are polynomial in $P$, regardless of the original numerator heights. The point $(x_0,y_0)=(-h/u,hv/u)$ on $y_0^2+Sx_0y_0+hy_0=x_0^3$ recovers the triple via $u=-h/x_0$, $v=-y_0/x_0$, $w=x_0^2/y_0$. The smooth fiber has $(0,0)$ of order three by the horizontal tangent. Completing the square with $x=4\cdot 3^2x_0$, $y=8\cdot3^3(y_0+(Sx_0+h)/2)$ gives a monic integral Weierstrass equation with coefficient heights polynomial in $P$. Specifically $y^2=x^3+9S^2x^2+648Shx+11664h^2$. Apply Dujella over $\mathbb Q$. This also allows any integral sums in $|s|\le p^{1-\delta}$ with convergent reciprocal mass; the number of possible sum levels per dyadic interval is $O(P^{1-\delta})$. [Sum-plane equations](SumPlaneComposition.lean) · [Dujella, Corollary 1.3](https://arxiv.org/abs/2312.03655)
