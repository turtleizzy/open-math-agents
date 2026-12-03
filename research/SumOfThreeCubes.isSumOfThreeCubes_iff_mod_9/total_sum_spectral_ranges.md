# Two unconditional Fourier estimates on a fixed target

Fix nonzero integers $n$ and $\ell$. Write $F_s(x,y)=x^3+y^3+(s-x-y)^3$. We look on the integer planes $s=\ell d$, where $d>2|n|$ is positive, squarefree and coprime to $6n$. The multiplier matters because any integral solution has $s\equiv n\pmod 6$. For instance, $\ell=n$ allows $d\equiv1\pmod 6$. We make no assertion that a particular choice of multiplier or real arc must contain a solution.

Put $G=F_\ell$. Choose a nonnegative smooth bump $w$ supported in a sufficiently small translated unit square around a regular affine point of $G=0$ with nonzero curvature, positive at that point. Such points exist since the projective closure is a smooth real plane cubic and it has smooth real points away from the line at infinity. A small arc has a smooth one-to-one normal direction map. Choose a nonnegative smooth $\psi$ supported inside $(-1/2,1/2)$ and positive at zero. For $e(t)=\exp(2\pi it)$ set
$$
 E_d=\{(a,b)\bmod d : -3ab(a+b)=n\bmod d\},\quad
 S_d(h)=\sum_{v\in E_d}e(h\cdot v/d),\quad
 b_d(h)=\int_{\mathbb R^2} w(u)\psi(d^2G(u)) e(-h\cdot u)\,du .
$$
Let $T(B)$ be the sum of $w(x/d,y/d)\psi(d^2G(x/d,y/d))$ over all relevant $d\le B$ and all integers $x,y$ with $(x,y)\bmod d\in E_d$. A positive summand is an actual representation. Indeed $F_{\ell d}(x,y)\equiv n\pmod d$ and both numbers have absolute value less than $d/2$. Periodization gives exactly
$$
 T(B)=\sum_d\sum_{h\in\mathbb Z^2}b_d(h)S_d(h).
$$
The inner sum converges absolutely for each $d$. The elementary congruence, integer recovery, scaling and the rational points of the dual sextic are [in Lean](TotalSumSpectralStrip.lean). The estimates below are paper arguments.

## The diagonal term and the low modes

At a prime $p\nmid6n$ the projective completion $-3XY(X+Y)=nW^3$ is smooth. In the affine chart its $W$ derivative is nonzero, and at infinity the three distinct linear factors give transverse intersections. Hasse's bound gives $|E_p|=p+O(\sqrt p)$. Define the multiplicative function $g(d)=|E_d|/d$ on eligible squarefree $d$, with $g(1)=1$ and zero at the excluded prime powers. Here eligibility omits only the size cutoff $d>2|n|$. The convolution $f=g*\mu$ satisfies $f(p)=g(p)-1$, $f(p^2)=-g(p)$ and $f(p^k)=0$ for $k\ge3$. Consequently $\sum_m|f(m)|/m<\infty$ and harmonic summation gives
$$
 \sum_{d\le B}g(d)/d\sim c_n\log B,\qquad c_n=\prod_p(1-1/p)(1+g(p)/p)>0 .
$$
In fact $\sum |f(m)|\log(2m)/m<\infty$, giving a bounded remainder. Coarea on the local arc gives $b_d(0)=p_0d^{-2}+O(d^{-4})$, where $p_0=(\int\psi)\int_{G=0}w/|\nabla G|\,ds>0$. Thus the full diagonal is $C\log B+O(1)$ with $C=c_np_0$.

For $h\ne0\bmod p$ the function $(h_1X+h_2Y)/W$ has a simple pole at one or more infinity points. No numerator line other than $W=0$ contains all three. Every pole is simple, so the additive-character bound for rational functions on smooth curves gives $|S_p(h)|\ll\sqrt p$. At most three omitted points are regular after pole cancellation. CRT twists by local units, giving the uniform bound
$$
 |S_d(h)|\ll C_1^{\omega(d)}\sqrt{d\,(d,h_1,h_2)} .
$$
This uses the fixed genus and bounded poles in [Bombieri, On exponential sums in finite fields, Theorem 5](https://doi.org/10.2307/2373048).

Uniform stationary phase gives $|b_d(h)|\ll d^{-2}(1+|h|)^{-1/2}$ by first restricting to each level $G=\tau/d^2$. For $1\le H$,
$$
 \sum_{0<|h|\le H}(d,h_1,h_2)^{1/2}|h|^{-1/2}
 \ll H^{3/2}\sum_{e\mid d}e^{-3/2}\ll H^{3/2}.
$$
It follows that for every $0<\epsilon<1/3$ the contribution of $0<|h|\le d^{1/3-\epsilon}$ is absolutely summable over all $d$. [Stationary phase with a smooth amplitude](https://www.cambridge.org/core/books/abs/fourier-integrals-in-classical-analysis/stationary-phase/A672E786D5ECB07E7B67DCD0B921CF48)

## Every harmonic on a growing set of rational directions

Write $h=sm$ for $s\ge1$ and a primitive integer vector $m$ of length $R$. The projection $v\mapsto m\cdot v$ on $E_d$ has fibers of size at most $3^{\omega(d)}$. At every $p\mid d$ primitiveness gives a genuine line, and the smooth plane cubic has no line component. A geometric sum, grouping residues by increasing distance from $d\alpha$, therefore gives, uniformly in the starting integer, for real $\alpha$,
$$
 \left|\sum_{s_0<s\le s_0+S}S_d(sm)e(-s\alpha)\right|
 \ll 3^{\omega(d)}\bigl[d\log(2d)+\min(S,d/\|d\alpha\|)\bigr].
$$
Here $\|\cdot\|$ denotes distance to the nearest integer. The first term accounts for every residue except a nearest one.

We record the real variable estimate needed to use this bound uniformly in $m$. On an enlarged compact arc the stationary point $u_0$ of $m\cdot u$ on $G=0$, when present, has nonzero second derivative along the curve. Its intercept is $\alpha=m\cdot u_0$. For directions outside the two enlarged normal cones repeated integration by parts gives the error term below without a leading term. For the other directions, on any dyad $S<s\le2S$ one has
$$
 b_d(sm)=d^{-2}(sR)^{-1/2} e(-s\alpha)A_d(s,m)
          +O\bigl(d^{-2}(sR)^{-3/2}\bigr),
$$
where both the sup norm and total variation of $A_d$ on the dyad are $\ll_N(1+SR/d^2)^{-N}$. To see this, apply one-dimensional stationary phase on $G=\tau/d^2$ with the angular parameter $m/R$. The leading amplitude before integrating in $\tau$ is smooth on a compact set with bounded derivatives; it vanishes when the nearby stationary point leaves the support. The critical value $a(\tau/d^2)$ of $(m/R)\cdot u$ has $|a'|$ bounded away from zero, since the normal velocity for change in $G$ is $1/|\nabla G|$. Factor off the base phase $e(-sRa(0))$ and integrate repeatedly by parts in $\tau$ when $sR/d^2\ge1$. One derivative in $s$ costs at most $R/d^2$ before those integrations, giving the stated dyadic variation. The stationary phase error is uniform without the cutoff. Supporting $w$ inside the enlarged arc permits these estimates across the endpoints of its support.

Every such affine tangent has irrational intercept. A rational tangent intersects the smooth cubic in a unique repeated point, which would therefore be rational. The Fermat cubic has only its three rational flexes, by Fermat's theorem for exponent three, and all three lie at infinity in this chart. A quantitative version follows from the homogeneous sextic
$$
 D(A,B,C)=(A^3+B^3+C^3)^2-4(A^3B^3+A^3C^3+B^3C^3).
$$
At every tangent to the Fermat cubic this vanishes, since the coefficients are proportional to $(x^2,y^2,z^2)$ and $x^3+y^3+z^3=0$. For the line $m\cdot u=\alpha$ the three coefficients are $(\ell m_1-\alpha,\ell m_2-\alpha,-\alpha)$. The only rational projective zeros of $D$ are $[1:1:0]$, $[1:0:1]$, $[0:1:1]$, as verified in the Lean module. Therefore for primitive $m$ outside the six signed directions parallel to $(1,0),(0,1),(1,1)$ this polynomial in $\alpha$ has no rational zero. If $|a/q-\alpha|\le1$, evaluating at $a/q$ gives absolute value at least $q^{-6}$. Throughout this interval the polynomial derivative is $O(R^5)$ since $|\alpha|\ll R$. Hence
$$
 |q\alpha-a|\gg R^{-5}q^{-5}.
$$
For the finitely many exceptional primitive $m$, any rational zero is separated from the irrational stationary intercept by a fixed positive distance. The same lower bound follows, after adjusting the constant. A short arc contains at most one such intercept for each of these directions.

For $P<d\le2P$ and $R\le (2P)^{1/40}$, Dirichlet approximation gives relatively prime $a,q$ with $q\le\sqrt P$ and $|q\alpha-a|\ll P^{-1/2}$. Thus $q\gg P^{1/10}/R$. In each block of $q$ consecutive values of $d$, after translating the starting phase the resulting fractional parts lie within $O(P^{-1/2})$ of a translate of the full $q$-grid. In particular
$$
 \#\{P<d\le2P:\|d\alpha\|<P^{-1/20}\}
 \ll(P/q+1)\{q(P^{-1/20}+P^{-1/2})+1\}\ll P^{1-1/20}.
$$
This bound applies to all integer $d$, before arithmetic restrictions.

For $s\le d^{1/2}$ the absolute contribution per $d,m$ is $\ll d^{-5/4+o(1)}R^{-1/2}$ by the complete-sum bound and $\sum_{s\le L}(s,d)^{1/2}/\sqrt{s}\ll d^{o(1)}\sqrt L$. For $s>d^{1/2}$ partial summation on dyads and the projection estimate give $\ll d^{-5/4+1/20+o(1)}R^{-1/2}$ on the good $d$. In the exceptional case bound the nearest-residue term by the dyadic length $S$. Summing $d^{-2}R^{-1/2}S^{1/2}(1+SR/d^2)^{-2}$ over dyads costs $O(d^{-1}/R)$, with a further factor $d^{o(1)}$ from the fibers. The stationary phase errors on all $s$ are $\ll d^{-3/2+o(1)}R^{-3/2}$, since $\sum_{s\ge1}(s,d)^{1/2}s^{-3/2}\ll d^{o(1)}$.

Finally sum over primitive $m$ with $R\le(2P)^{1/40}$. The good and exceptional terms for the whole $d$-dyad are bounded respectively by
$$
 P^{-1/4+1/20+3/80+o(1)},\qquad P^{-1/20+1/40+o(1)}.
$$
Both are summable over dyadic $P$. Thus the total signed contribution of *all* harmonics whose primitive direction has norm at most $d^{1/40}$ is bounded, uniformly in $B$. The bound also holds after deleting the low modes already covered absolutely.

## The outstanding fixed-target estimate

Let $U(B)$ retain just $|h|>d^{1/3-\epsilon}$ with primitive norm greater than $d^{1/40}$. The bounds prove
$$
 T(B)=C\log B+\operatorname{Re} U(B)+O(1).
$$
In particular, $\limsup_{B\to\infty}(C\log B+\operatorname{Re}U(B))=+\infty$ implies arbitrarily many distinct integral triples in the indicated region. A strict upper limit for $-\operatorname{Re}U(B)/\log B$ below $C$ suffices as well. For just one representation a single finite strict inequality exceeding the bounded remainder suffices. The two controlled frequency ranges have unconditional estimates. The remaining one-sided estimate concerns the original critical scale, and the unbounded-limsup criterion is equivalent to unboundedness of this smoothed count. This does not settle existence for any new individual target.

There is an exact negative control for the choice of multiplier. If $n$ is even and $\ell$ odd, then every tested $d$ is odd and $F_{\ell d}(x,y)$ has odd parity. The diagonal is still positive and both proved ranges retain their bounds, so $\operatorname{Re}U(B)=-C\log B+O(1)$ on this family. This shows why a bound uniform in the multiplier, based only on the smooth curves $E_p$ away from $6n$, would be false.
