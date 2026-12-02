# Arbitrarily strong forward tangent contractions on a fixed three-cubes surface

For every nonzero integer $n$ and every $H>1$, there are infinitely many rational representations of this fixed $n$ from which one tangent operation lowers the **exact common denominator** by a factor exceeding $H$. Both endpoint denominators grow without bound. For every finite $L$ and $1<\rho<2$, one can also choose infinitely many inputs admitting $L$ successive forward tangent moves, each lowering the denominator by a factor greater than $\rho$. The tangent points in each chain lie on one plane through the line $x=y=0$, whose slope varies with the initial representation.

The theorem also applies to $n\equiv\pm4\bmod9$. Choosing the input is essential: even these arbitrarily strong decreases coexist with the elementary obstruction to an integer point. The geometric identities, exact denominator calculation, and two final-step obstructions are kernel-checked in [FiberRatioTangentContraction.lean](FiberRatioTangentContraction.lean). The elliptic specialization and compactness arguments below are mathematical proofs outside Lean.

## The map and its moving elliptic fibers

Write a representation as $(x,y,c)$ with $x^3+y^3+c^3=n$. Define

$$
 k(c)=\frac{n+c^3}{n-2c^3},\qquad
 g(c)=-\frac{c(2n-c^3)}{n-2c^3}.
$$

Whenever the two denominators are nonzero, the new point is $(k(c)x,k(c)y,g(c))$. The two identities are $(k x)^3+(k y)^3+g^3=n$ and $x^2(k x)+y^2(k y)+c^2 g=n$. The latter says that the new point lies in the tangent plane at the old point. The two distinct points define a line in that tangent plane. For our chosen chain the line is a genuine tangent with finite residual point: the section by the ratio plane $X:Y=x:y$ is the smooth plane cubic $(x^3+y^3)u^3+v^3=n w^3$ when $x^3+y^3\ne0$. The ratio stays fixed along a chain.

The points used to arrange the decrease vary in another direction. Fix rational $c$ with $K=n-c^3\ne0$ and a nontorsion rational point $G$ on the elliptic curve $E_K:X^3+Y^3=K Z^3$, with origin $O=(1:-1:0)$. For any finite set $S$ of rational primes, infinitely many distinct multiples of $G$ approach $O$ simultaneously in all $E_K(\mathbb Q_p)$, $p\in S$. Indeed the product group is compact (each projective curve is closed in compact projective space), so some subsequence of the multiples converges. Differences of successive terms tend to $O$. A constant difference recurring infinitely often would be a torsion relation, so the differences supply infinitely many distinct multiples. The two affine coordinates $X/Z,Y/Z$ both have valuations tending to $-\infty$ there, as $X,Y$ are both units at $O$ in the projective chart $Y=1$.

For one step, put in $S$ all primes of the denominators of $c,g(c)$ and all primes where $k(c)$ is not a unit. Outside $S$ both exact local denominator exponents agree. At each $p\in S$, choose a sufficiently late multiple $(x,y)$ so the poles of $x,y$ dominate the two fixed third coordinates before and after the move. The new local denominator exponent is exactly the old one minus $v_p(k)$. Multiplying gives

$$
 \frac{\operatorname{den}(kx,ky,g)}{\operatorname{den}(x,y,c)}
 =\prod_p p^{-v_p(k)}=|k|^{-1}.
$$

For a finite chain use the union of these finite sets and the finitely many accumulated products of the multipliers. Each pair $(x_j,y_j)$ is that accumulated scalar times the original pair, giving all the exact ratios from one choice of sufficiently late multiple. At least one prime has $v_p(k)>0$ when $|k|>1$, so even the last denominator becomes arbitrarily large. The equivalent integer proof in **exact_step** writes a reduced pair as $(A/b,B/b)$, $k=s/t$, $b=sD$. Once all primes of $t$ divide $b$ and the two fixed third denominators divide their respective pair denominators, the same numerators $(A,B)$ are primitive at the new denominator $tD$. Taking $b$ a multiple of $|st|$ and suitably many powers of the third denominators ensures these conditions.

For example at $n=36$ the input $(-17/7,20/7,3)$ maps to $(17/2,-10,15/2)$, a change from denominator $7$ to $2$. Here $k=-7/2$. **example_thirty_six** checks these rational values and both exact denominators.

## Choosing a positive-rank fiber in every required real interval

A rational tangent cubic on the surface has a surjective real third coordinate and a nonconstant ratio of its first two coordinates as follows. First choose an affine rational center $R$ with nonzero coordinates $a,b,c_0$ of pairwise distinct absolute values. The explicit Richmond curve gives such points for every fixed $n\ne0$. In projective numerators its first two polynomials have degree nine in $t$, their sum is $9nt^3$, and its third has degree six; hence only finitely many specializations violate these conditions or make the denominator zero. [Richmond curve, **richAt**](UniformFirstPath.lean)

Write $R=(a,b,c_0)$ in affine coordinates. Parametrize its tangent directions at infinity by $V=(c_0^2u,c_0^2v,-a^2u-b^2v)$. Set $G=\sum V_i^3$ and $B=\sum R_iV_i^2$. The new affine point is $R-3BV/G$. The binary cubic $G$ is irreducible over $\mathbb Q$: a rational root would be a nonzero rational Fermat boundary point, necessarily a permutation of $(1,-1,0)$ up to scale by Fermat's theorem of exponent three. Such a point cannot satisfy $a^2V_1+b^2V_2+c_0^2V_3=0$. Also $B$ is nonzero by evaluating at a multiple of $(b^2,-a^2,0)$, where it equals a nonzero multiple of $ab(a^3+b^3)$. Thus the numerator $c_0G-3BV_3$ is coprime to $G$, and the third coordinate has degree three as a map $\mathbb P^1\longrightarrow\mathbb P^1$. It is surjective over the reals because a real homogeneous binary cubic of odd degree has a real projective zero. The ratio of the first two coordinates is nonconstant: if its constant value were $q$, then $(a-qb)G=3B(V_1-qV_2)$ would contradict irreducibility and the independence of $V_1,V_2$.

Here is a specialization proof avoiding any assumption about the generic or specialized rank. Choose one rational parameter $t_0$ away from the poles and with $K(t_0)=n-c(t_0)^3\ne0$. Fix two distinct primes $\ell_1,\ell_2>3$ of good reduction at $t_0$ at which all the parameter coordinates are integral and the relevant denominators are units. Restrict rational parameters to the residue of $t_0$ at both primes, preserving good reduction and the reduced fibers. Such parameters are dense in every real interval by elementary rational approximation in simultaneous congruences. The order of any rational torsion specialization divides $\#E(\mathbb F_{\ell_1})\,\#E(\mathbb F_{\ell_2})$: use injectivity of reduction on prime-to-residue-characteristic torsion at each of the two primes. [Silverman, *The Arithmetic of Elliptic Curves*, Proposition VII.3.1](https://www.pdmi.ras.ru/~lowdimma/BSD/Silverman-Arithmetic_of_EC.pdf#page=208)

Over an algebraic closure scale the affine pair by a cube root of $K(t)$ to obtain an isomorphic point on the fixed $E_1$. This scaling preserves $X/Y$ and the flex origin. There are only finitely many points of the stated bounded torsion order on $E_1$, hence only finitely many exceptional ratios. The ratio on the tangent cubic is nonconstant, so each has finitely many preimages. We can therefore choose a nontorsion seed with $c$ in any prescribed open real interval, excluding the finitely many degenerate parameters. This proof applies to every fixed nonzero $n$.

For one arbitrarily strong contraction choose $c$ near the real root of $2c^3=n$, where $|k(c)|$ is unbounded. For an $L$-step chain the map $g$ fixes the real point $c_*=\sqrt[3]{n}$ and $k(c_*)=-2$. Continuity gives a nonempty real neighborhood on which $|k(g^j(c))|>\rho$ and all maps are defined for $0\le j<L$. Choose a positive-rank seed there with $c^3\ne n$. The nonzero invariant $n-g(c)^3=k(c)^3(n-c^3)$ keeps all the fibers smooth along the chain.

## Least denominators and integral endpoints

For a primitive point $(a,b,c,d)$ with $d>0$, write $c/d=r/e$ in lowest terms, $h=d/e$, $h_0=\gcd(a,b)$, $f=ne^3-2r^3$, $B=ne^3+r^3$, $j=2ne^3-r^3$. Before primitive normalization the output is $(aB,bB,-hrj,hef)$. Its exact denominator is

$$
 \frac{d|f|}{\gcd(h_0 B,h\,\delta)},\qquad \delta=\gcd(rj,ef)=\gcd(rj,f).
$$

Indeed $\gcd(rj,e)=1$. Also $\delta\le3|n|^2$: $\gcd(r,f)\mid n$ and $\gcd(j,f)\mid3r^3$ with $\gcd(r^3,f)\mid n$ since $r,e$ are coprime. Thus a point of least denominator satisfies $\gcd(h_0 B,h\delta)\le |f|$ in every coordinate slice with $f\ne0$.

There is a direct invariant at every odd prime $p\mid d$ for which $p\nmid abc$. Put $N=nd^3$. The homogeneous coordinates of the output are $(a(N+c^3),b(N+c^3),-c(2N-c^3),d(N-2c^3))$. Modulo $p$ the numerator is multiplied by the unit $c^3$ and $N-2c^3$ is a unit. Thus $v_p(d)$ is unchanged after primitive normalization, and all three numerators remain units. Every further coordinate permutation or application of these tangent operations preserves that exponent. In particular an input with exact denominator an odd prime and all three numerator coordinates units there cannot be moved below that prime by these maps.

Independently of the other two coordinates, the reduced denominator of $g(r/e)$ is $e|f|/\delta$, a multiple of $e$. The final step of any chain leading to an integer point must choose an already integral distinguished coordinate $c$, with $n-2c^3\mid c(2n-c^3)$. If $\gcd(c,n)=1$ this forces $n-2c^3\mid3$. The two implications are checked in **last_requires_integral** and **last_thue**.

In particular for a prime $n=p>3$, a nonidentity final step implies $p=2c^3\pm1$ or $2c^3\pm3$ for an integer $c\ne0$. When $p\mid c$ and $c=pu\ne0$, integrality would require $1-2p^2u^3$ to divide $pu(2-p^2u^3)$. Its coprimality with $pu$ forces it to divide $2-p^2u^3$, hence $3$, which is impossible. The case $c=0$ is the identity. For example $11=3^3+(-2)^3+(-2)^3$ has an integral point, but $11$ meets none of the four conditions; no sequence of these moves can produce an integral point from a nonintegral one there. The existence of substantial forward decreases and the failure of this particular mechanism at the last step both hold at this same represented target.

## Quantitative restrictions on bounded outputs

For every fixed $a>1$, for a density-one set of positive integers $n$ every nonidentity move of the displayed kind has output denominator greater than $n^{1/3}/(\log n)^a$. Among primes, the corresponding density-one threshold is $p^{2/3}/(\log p)^2$. These estimates concern the final move and therefore also apply to any finite sequence ending with such a move. The count is a mathematical argument outside Lean. [FiberRatioBoundedOutput.lean](FiberRatioBoundedOutput.lean) checks the scaling identity, the prime-target divisibility bound in both branches for scaled integral coordinates, and preservation of the local denominator exponent under normalization by units.

Here are the counts. For cubefree $1\le n\le X$, separate the full part $h$ of $n$ supported on primes of the nonzero distinguished numerator $r$. Then $h\mid r^2$. Write $n=hk$, $s=r^3/h$, $F=k e^3-2s$, $J=2k e^3-s$. Every prime dividing $r$ is prime to $ke$ and divides $s$, hence $\gcd(r,F)=1$. Also $J-2F=3s$ and $s\mid r^3$, so $\gcd(rJ,F)\mid3$. The distinguished output has reduced denominator $e|F|/\gcd(rJ,F)$, since $\gcd(rJ,e)=1$. Thus output denominator at most $B$ forces $e\le B$ and $0<|F|\le3B/e$. Moreover $n=(2r^3+hF)/e^3$. If $B\le X^{1/3}$, the inequalities $h\le r^2$ and $2|r|^3\le Xe^3+3r^2 B/e$ give $|r|\ll eX^{1/3}$. For each $e,r$ count the divisors $h$ of $r^2$ and the $O(B/e)$ possibilities for $F$. The elementary estimate $\sum_{r\le R}\tau(r^2)\ll R(1+\log R)^2$ follows from $\tau(r^2)\le d_3(r)$ and summing $\lfloor R/(ij)\rfloor$ over $ij\le R$. The number of exceptional cubefree targets is therefore $O(B^2X^{1/3}(1+\log X)^2)$.

For all integers, decompose $n=m^3n_0$ with $n_0$ cubefree. Scaling the input and output by $1/m$ gives the identical move at $n_0$ with output denominator at most $mB$. For $B=X^{1/3}/(\log X)^a$ split at $M=(\log X)^{(a-1)/2}$. Summing the cubefree estimate for $m\le M$ gives $O(M^2B^2X^{1/3}(1+\log X)^2)$. Here $mB\le (X/m^3)^{1/3}$. The remaining integers all have a cube divisor $m^3$ with $m>M$, giving $O(X/M^2)$ of them. The total is $O_a(X/(\log X)^{a-1})$. The threshold $n^{1/3}/(\log n)^a$ is eventually increasing, giving the stated density.

For prime $p\le X$ take $B\le X^{2/3}$. If $p\mid r$ then $h=p$, $r=pu$ and $|e^3-2p^2u^3|\le3B/e$, so $p\ll B^{3/2}$ since $u\ne0$. If $p\nmid r$, then $h=1$, $0<|F|=|pe^3-2r^3|\le3B/e$, and $|r|\ll eX^{1/3}$. For fixed $e,F$ there are at most $2\cdot3^{\omega(e)}$ primitive root classes $r\bmod e^3$ of $2r^3\equiv-F\pmod {e^3}$. For odd prime powers this follows from cyclicity of the units, and at powers of two the unit group has order a power of two, so cubing is bijective after cancelling the factor $2$. Each residue class contributes $O(1+X^{1/3}/e^2)$ possible $r$. Sum over $0<|F|\le3B/e$ and $1\le e\le B$. The elementary bound $3^{\omega(e)}\ll e^{1/3}$ follows by separating the finitely many primes below $27$. The total is $O(B^{4/3}+BX^{1/3}+B^{3/2})=O(BX^{1/3})$. Taking $B=X^{2/3}/(\log X)^2$ gives $O(X/(\log X)^2)$ exceptional primes out of order $X/\log X$.
