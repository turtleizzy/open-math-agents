# Height barriers for integral sums of three cubes

Write $F(x,y,z)=x^3+y^3+z^3$. There is an absolute constant $C>0$ such that, in **each** admissible class modulo nine, at least
$$
 X\exp[-C(\log\log X)^3]
$$
positive cube-free targets $X/2<n\le X$ have the following property for all sufficiently large $X$. Every integer triple representing $n$ satisfies
$$
 \min(|x|,|y|,|z|)>X^{3/5}\exp[-C(\log\log X)^3].
$$
In the six admissible classes other than zero these targets can be taken squarefree. In particular, for every fixed $\theta<3/5$, there are $X^{1-o(1)}$ admissible targets of size $X$ whose every possible representation requires **all three** coordinates to exceed $n^\theta$. This is a necessary condition on a solution. Existence of such a solution on these targets remains open. The density and height assertions are paper arguments. The midpoint polynomial identities and their real inequality have separate Lean proofs. [Certified ruling identities](SplitRulingFlexBarrier.lean)

Diaconu's obstruction for bounded dilates $n^{1/3}\Omega$ is recorded by Wang. The argument here uses divisibility of the target at positive-trace primes, estimates the actual real volume, and counts the unbounded region where two coordinates can be arbitrarily large. Sawin independently used noncubic unit residues in a bounded box and suggested also imposing the level inequality in that count. These antecedents concern the size of the largest coordinate. [Wang, Remark 2.1.4](https://wangyangvictor.github.io/thesis_plain.pdf#page=15) · [Sawin's counting argument](https://mathoverflow.net/a/382852)

## Suppression at primes dividing the target

Let $E$ be the projective Fermat cubic $F=0$. This elliptic curve has complex multiplication by the Eisenstein integers. For a good prime $p$, write $a_p=p+1-\#E(\mathbb F_p)$. The CM equidistribution theorem gives $\gg y/\log y$ primes $y/2<p\le y$ with $a_p\ge\sqrt p$, since the trace interval has positive measure on the split component. Inert primes have zero trace. Let $Q$ be the product of these primes and let $m=27Q^2$. For $y$ large, $Q$ is coprime to six. Chebyshev's estimate gives $m\le e^{C_0y}$ for an absolute $C_0$. [CM equidistribution and its proof](https://math.mit.edu/~drew/conm14904.pdf#page=20)

For the desired class modulo nine choose $h$ modulo 27 in that class with $v_3(h)\le2$. Choose $r\bmod m$ by
$$
 r\equiv h\bmod 27,\qquad r\equiv Q\bmod Q^2 .
$$
For $p\mid Q$, the number of nonzero affine solutions of $F=0\bmod p$ is $(p-1)\#E(\mathbb F_p)$. All are smooth and each lifts to exactly $p^2$ solutions of $F=r\bmod p^2$. The zero vector has no such lift because $p$ divides $r$ exactly once. Consequently, with $N_m(r)=\#\{\mathbf x\bmod m:F(\mathbf x)=r\bmod m\}$, CRT gives
$$
 \frac{N_m(r)}{m^2}
 \le 27\prod_{p\mid Q}\left(1-\frac1{p^2}
                 -\left(1-\frac1p\right)\frac{a_p}{p}\right)
 \ll \exp\left(-c\frac{\sqrt y}{\log y}\right).
$$
The factor 27 bounds the normalized count modulo 27 even by counting every residue vector. Lean checks the exact lifting identity that the total modulo $p^2$ is $p^2$ times the number of primitive rows at level zero modulo $p$. [Ramified finite count](SplitRulingFlexBarrier.lean)

## The real volume and the unbounded coordinates

With $A=x+y$ and $W=x-y$, one has $4(x^3+y^3)=A(A^2+3W^2)$. The area of the real set $0<x^3+y^3\le U$ is $\kappa U^{2/3}$ for $U>0$, with finite $\kappa$. Indeed $0<A\le(4U)^{1/3}$, $|W|\le(4U/(3A))^{1/2}$, and the linear change has constant Jacobian. Negating both coordinates gives the same area on the negative side. For $|z|\le 2X^{1/3}$, the area of $0<F\le X$ at fixed $z$ is $O(X^{2/3})$. For $|z|>2X^{1/3}$, the mean value theorem applied to the difference of two such areas bounds it by $O(X/|z|)$. The real volume with $|z|\le B$, $0<F\le X$, and unrestricted $x,y$ is therefore
$$
 O\!\left(X[1+\log(2+B/X^{1/3})]\right).
$$

Fix $X^{1/3}\ll B\ll T\le\sqrt X$, with $B/X^{1/3}$ and $T/B$ tending to infinity. First restrict $|x|,|y|\le T$. In each residue class of $\mathbb Z^3\bmod m$, the lattice count is the volume divided by $m^3$, with error $O((1+T/m)^2)$ uniform in the parameters and the residue class. The bounded regions, their translations, and their dilations form one semialgebraic family of fixed degrees. Each $j$-dimensional coordinate projection after scaling by $1/m$ has measure $O((T/m)^j)$. The lattice estimate follows from the uniform Davenport principle. Summing over the permitted classes bounds the number of triples by
$$
 \ll \frac{X(1+\log X)}m
       \exp\left(-c\frac{\sqrt y}{\log y}\right)+O(T^2+m^2).
$$
[Barroero and Widmer, Theorem 1.3](https://arxiv.org/abs/1210.5943)

It remains to count triples outside that bounded region. By symmetry assume $|x|>T$. The line $A=0$ gives only cube targets and contributes no target in the chosen progression. The bound $0<F\le X$ gives $|A|=O(B)$, so $|W|\gg T$. If $|z|\le2X^{1/3}$, then $|A|\ll X/T^2$ and $|W|\ll\sqrt{X/|A|}$. Summing first over nonzero $A$ and then over $z$ gives $O(X^{4/3}/T)$ triples. If $|z|>2X^{1/3}$, then
$$
 |A|W^2\asymp |z|^3,\quad
 |A|\ll B^3/T^2,\quad |z|\gg(|A|T^2)^{1/3}.
$$
For fixed $A,z$, the permitted integers $W$ lie in two intervals containing at most $O(1+X/(\sqrt{|A|}|z|^{3/2}))$ integers in total, by differencing squares. Summing the constant term gives $O(B^4/T^2)$. The other term contributes at most
$$
 \ll \frac{X}{T^{1/3}}\sum_{1\le a\ll B^3/T^2}a^{-2/3}
 \ll XB/T .
$$
Thus the part omitted by the auxiliary cutoff has $O(X^{4/3}/T+B^4/T^2+XB/T)$ triples even before the congruence restriction, once $A=0$ has been removed.

Take $y=(\log\log X)^3$ and any sufficiently large fixed $D>C_0+1$. Set $T=\sqrt X e^{-Dy}$ and $B=\sqrt X e^{-4Dy}$. Each tail and lattice error is $o(X/m)$, and $\exp(-c\sqrt y/\log y)\log X\to0$. Permuting coordinates covers all triples with at least one coordinate of size at most $B$. We have discarded only $o(X/m)$ possible target integers in the chosen class. The squarefreeness restriction still leaves $\gg X/m$ targets. To see this, put $c_3=3^{v_3(h)}$ and $n=c_3Qk$. The permitted $k$ form one invertible class modulo $m'=(27/c_3)Q$. For $U=X/(c_3Q)$, Möbius inversion gives the squarefree count
$$
 \frac{U}{2m'}\prod_{p\nmid m'}(1-p^{-2})+O(\sqrt U)
 \gg X/m
$$
in $U/2<k\le U$, uniformly here since $m=X^{o(1)}$. Such $n$ are cube-free and are squarefree if $v_3(h)\le1$. Enlarging the absolute constant in the statement absorbs both the progression modulus and the height loss.

## A second-derivative estimate beyond the square-root scale

The same lower bound on the number of cube-free targets holds with the larger threshold $X^{3/5}\exp[-C(\log\log X)^3]$. The congruence, natural size of the progression, and squarefree extraction above are unchanged. Denote its normalized local count by $\rho=N_m(r)/m^2$. Put $y=(\log\log X)^3$, choose $K=\exp(D_1y)$ with $D_1>C_0+1$, and take $B=X^{3/5}\exp(-D_2y)$ with $D_2$ sufficiently large in terms of $D_1,C_0$. By the preceding square-root estimate the targets with an actual triple of minimum size below $B_0=\sqrt X\exp(-4Dy)$ already number $o(X/m)$ inside the chosen progression. We count the new range $B_0\le\min(|x|,|y|,|z|)\le B$.

We use the following elementary consequence of Erdős–Turán discrepancy and the classical van der Corput second-derivative bound. If $f$ is real and twice differentiable on an interval of length at most $L$, $L\ge1$, with $\lambda\le |f''|\le C_1\lambda$ for $0<\lambda<1$, then the number of pairs of integers $(j,k)$ on that interval with $|f(j)-k|\le \delta$ is
$$
 O_{C_1}\big(L\delta + L\lambda^{1/3}+\lambda^{-1/2}\big).
$$
For $\delta\ge1/2$ this follows by counting the integers in each interval. For $\delta<1/2$ apply Erdős–Turán to the interval of length $2\delta$ on the circle, with cutoff $H=\max(1,\lfloor\lambda^{-1/3}\rfloor)$. At harmonic $h$ the exponential sum has bound $O_{C_1}(L\sqrt{h\lambda}+(h\lambda)^{-1/2})$. Summing with weights $1/h$ gives the claimed estimate. [Graham and Kolesnik, Theorem 2.2](https://assets.cambridge.org/97805213/39278/excerpt/9780521339278_excerpt.pdf#page=8)

Permute so that $z$ has smallest magnitude and $x$ largest. Split signs and use dyadic blocks $|z|\asymp U$, $|x|\asymp R$, where $B_0/2\le U\le B$, $R\gg U$. Then $|y|\asymp R$, since $R^3\gg X$ and $|y|\ge|z|$. In the part $R\le KU$, fix $x$ and set $f(z)=\sqrt[3]{-x^3-z^3}$ with the real cube root. On feasible points, $|f|\asymp R$ and any allowed $y$ lies within $O(X/R^2)$ of $f(z)$. Imposing $c_1 R\le |f(z)|\le c_2 R$ cuts the signed $z$-interval into a bounded number of intervals, and throughout each,
$$
 |f''(z)|=\frac{2|z||x|^3}{|x^3+z^3|^{5/3}}\asymp U/R^2 .
$$
For one residue vector modulo $m$ substitute $z=mj+z_0$, $y=mk+y_0$. The normalized phase $(f(mj+z_0)-y_0)/m$ has $\lambda\asymp mU/R^2$, length bound $L\ll U/m$, and width $\delta\ll X/(mR^2)$. Here $m\ll U$ and $\lambda<1$ at sufficiently large $X$. There are $O(R/m)$ choices of $x$ per residue class. With $\rho m^2$ classes, the total per block is
$$
 \ll \rho\frac Xm\frac UR
       + m^{1/3}R^{1/3}U^{4/3}
       + m^{1/2}R^2U^{-1/2}.
$$
For fixed $U$, the sum of $U/R$ over the eligible dyadic $R$ is bounded. The errors are $\ll m^{1/3}K^{1/3}B^{5/3}+m^{1/2}K^2B^{3/2}$ per block, using $\rho\ll1$. The full count is $o(X/m)$ since $\rho\log X\to0$ and there are $O((1+\log X)^2)$ blocks.

For $R>KU$ one may discard the congruence and sum all the large $R$ at once. Put $a=|x+y|>0$ and $u=|z|$. The earlier pair-sum identity and $U^3\gg X$ show that $x+y$ and $z$ have opposite signs, $a\ll U/K^2$, and $|x-y|\asymp U^{3/2}/\sqrt a$. At fixed $a,u$, the equality $F=0$ would give $|x-y|=g_a(u)$, where
$$
 g_a(u)=\sqrt{(4u^3/a-a^2)/3}.
$$
The allowed $|x-y|$ lies within $O(X/(\sqrt a U^{3/2}))$ of this function. Its second derivative has size $\asymp 1/\sqrt{aU}$ for $u\asymp U\gg a$. Indeed, putting $h=(4u^3/a-a^2)/3$, one has $g_a''=(2hh''-(h')^2)/(4h^{3/2})$ and $2hh''-(h')^2=(16/3)(u^4/a^2-au)$. Apply the same discrepancy bound in $u$, now with no lattice modulus. For $a\le D'=O(U/K^2)$ and $D'\ge1$, the three terms sum to
$$
 \ll X\sqrt{D'/U}
     + U^{5/6}(D')^{5/6}
     + U^{1/4}(D')^{5/4}
 \ll X/K+U^{5/3}K^{-5/3}+U^{3/2}K^{-5/2}.
$$
If $D'<1$ there is no term. Summing over $O(1+\log X)$ choices of $U$ again gives $o(X/m)$. This completes the claimed refinement. In particular the exponent $\theta$ in the opening consequence can be taken to be any fixed $\theta<3/5$.

## Reducible restrictions on the split midpoint ruling

For every primitive direction $V=(a,b,-s)$ with $s=a+b$ and $a b s\ne0$, consider both rulings of the split midpoint quadric. Together over **all** such directions, ruling lines where the binary restriction of $F$ has a rational linear factor can reach at most $O(X^{2/3}(1+\log X)^2)$ different nonzero targets of absolute size at most $X$. For each $\epsilon>0$ at least $\gg_\epsilon X^{2/3-\epsilon}$ such targets already occur on one direction.

A rational linear factor gives a rational boundary point. By Fermat's theorem of exponent three it is a permutation of $[1:-1:0]$. Every plane line through this point has equation $d(x+y)=c z$. The equation of the dual conic of projected rulings then factors as $c[2s^2d+(s^2+ab)c]=0$. The case $c=0$ gives cube targets. For $c\ne0$, the pair $(-2s^2,s^2+ab)$ is primitive, since $s$ is coprime to $ab$ and $s^2+ab$ is odd. Therefore the integer points of the projected plane are
$$
 x=-s^2t+v,\qquad y=-s^2t-v,\qquad z=(s^2+ab)t
$$
with integral $t,v$. Their level satisfies
$$
 n=-t(Kt^2+6s^2v^2),\qquad K=2s^6-(s^2+ab)^3\ge 3s^6/64 .
$$
The inequality uses $4ab\le s^2$. The two steps to the companion are $v/b+(a+2b)t$ and $-v/a+(2a+b)t$. Hence the respective integer-step conditions are $b\mid v$ and $a\mid v$. These formulas come from the exact factorization of $F(R+hV)-F(R)$. [Dual-conic derivation](split_midpoint_prime_multipliers.md) · [Factorization, height inequality, and steps](SplitRulingFlexBarrier.lean)

Put $j=|t|\ge1$. We have $j\ll X^{1/3}$, $|s|\ll X^{1/6}/\sqrt j$ and $|v|\ll \sqrt{X/j}/|s|$. Also $|a-b|\ll X^{1/6}/\sqrt j$, since $(a-b)^2=5s^2-4(s^2+ab)$ and any negative $s^2+ab$ has absolute cube at most $K\le X/j^3$. Sum over $j,s,a-b,v$ in these bounds and use the harmonic-series estimate, first on $s\ne0$ and then on $j$. This yields the upper bound including all three choices of flex, even before imposing integer step conditions. For $a=b=1$, the represented positive integers include $3t(t^2+8v^2)$ for $t,v>0$, with integral steps. Take $t,v\le cX^{1/3}$ for a sufficiently small absolute $c>0$. Each resulting $n$ has at most $\tau(n)$ such parameter pairs because $t\mid n$ and $v>0$ is then determined. The divisor bound proves the asserted lower exponent.

Even approximating one of the nonconstant flex-containing rulings with bounded error cannot work uniformly. For an arbitrary triple and any permitted $a,b$, put $e=(s^2+ab)(x+y)/s^2+2z$. If $z(x+y)\ge0$, then $|z|^3\le |F|$. Otherwise $2|z|\le(5/4)|x+y|+|e|$. If $|e|<|z|/100$, this implies $|x+y|\ge(199/125)|z|$, with $(199/125)^3>4$. The pair-sum identity gives
$$
 |F|\ \ge\ \big((199/125)^3/4-1\big)|z|^3 .
$$
The height theorem above therefore forces $|e|\ge|z|/100$ on every representation of its difficult targets for sufficiently large $X$, uniformly across all these directions and all coordinate permutations. The smooth irreducible rulings used in the prime-value construction remain potential sources of integral points away from this region. [Lean proof of the normalized inequality](SplitRulingFlexBarrier.lean)

## A monic irreducible form on prescribed squarefree levels

For every coprime $t>0,v\in\mathbb Z$ outside finitely many projective ratios $v:t$, the individual target
$$
 n=3t(t^2+8v^2)
$$
has an irreducible cubic $G$ from the opposite ruling at $V=(1,1,-2)$, with $G(1,0)=1$. In particular this holds for $\gg X^{2/3}$ distinct positive **squarefree** targets up to $X$.

Start at $R=(4t+v,4t-v,-5t)$. The two integral steps are $\pm v-3t$. As $v:t$ varies, these give the two lines over the one fixed projected flex-containing line. They are distinct rational lines and meet where $v=0$, so they belong to the two different rulings of the smooth split quadric. Choose the fixed line belonging to the family of the cyclic-pair line. Its points parametrize all transverse lines of the other ruling, through their unique intersections. Only finitely many of those transverse lines have reducible boundary cubic. Indeed a rational root gives one of the three rational flexes, and for each flex there are at most two projected tangent lines by the dual-conic factorization. Projection is injective along each ruling line and each projected tangent has a single lift in each ruling. Thus outside finitely many ratios, the transverse line through our marked point has an irreducible binary cubic.

The integral mark $B_0=(R,h)$ on the transverse line is primitive. Any prime common to $R$ divides $5t$ and $8t$ and hence divides $t$, and then it divides $v$. Complete $B_0$ to a basis $B_0,B_1$ of the saturated rank-two lattice of the transverse line. Set
$$
 G(u,w)=F((uB_0+n w B_1)_R)/n .
$$
Its coefficients are integral, its leading coefficient is one, and the invertible rational variable change preserves irreducibility. Its unit value at $(1,0)$ supplies an explicit integral solution of the Thue equation attached to the prescribed $n$.

For the count apply Stewart and Xiao's theorem on distinct squarefree values to the binary cubic $f(t,v)=3t(t^2+8v^2)$. Its discriminant is nonzero, its largest irreducible factor has degree two, and $f(1,0)=3$ rules out any fixed prime-square divisor. There are $\asymp X^{2/3}$ distinct squarefree values with absolute value at most $X$. Sign symmetry supplies half of them as positive values, every squarefree output has coprime parameters, and each excluded slope accounts for at most one positive squarefree value. This applies to an explicit subset of the prescribed targets. Choosing a monic order at an arbitrary other level remains open. [Stewart and Xiao, Theorem 1.1](https://arxiv.org/abs/1612.00487)
