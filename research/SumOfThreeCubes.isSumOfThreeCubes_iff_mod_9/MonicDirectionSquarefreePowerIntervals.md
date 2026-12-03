# Power-saving intervals for squarefree three-cube levels with a class-number condition

Fix $M\ge1$ and a residue $k\bmod M$ admitting a representative coprime to $3M$. Given $0<\eta<1/5$, take $H=X^{1/3}$ and $\delta=H^{-\eta}$. For every sufficiently large real $X$, the interval $[X,X+\delta X]$ contains levels of $\gg_{M,\eta}\delta X$ ordered positive pairwise coprime integer triples with the following properties.

- $N=x^3+y^3+z^3$ is squarefree, $v_3(N)=1$ and $N/3\equiv k\pmod M$.
- $d=(x+y+z)^2-8(x+z)(y+z)$ is a positive fundamental discriminant and $3\nmid h(\mathbb Q(\sqrt{-3d}))$.

There are $\gg_{M,\eta,\epsilon}\delta^2 X^{5/6-\epsilon}$ distinct such integers in that interval for every $\epsilon>0$. In particular one can take any fixed interval exponent strictly above $14/15$ and at most one. The conclusion concerns nearby levels and does not give a representation at the prescribed endpoint. The proof is analytic and has not been checked in Lean. It compares the counts on two real regions for almost every discriminant using the circle method. [Original squarefree density theorem and finite sieve](MonicDirectionSquarefreeDensity.md) · [Pointwise logarithmic-window comparison along the selected discriminants](MonicDirectionSquarefreeShortIntervals.md)

## Two smooth weights with exactly the same discriminant distribution

Use $a=x+z$, $b=y-3a$, $c=2x+4z$ and then $w=(b,a-c,a+c)$. Thus $q(w)=w_1^2+w_2^2-w_3^2=b^2-4ac=d$. The rational inverse gives $a=(w_2+w_3)/2$, $c=(w_3-w_2)/2$, $x=2a-c/2$, $y=b+3a$, $z=c/2-a$. For each fixed modulus $L$ in the finite sieve, the integral lattice image and every residue restriction on $(a,b,c,x,y,z)$ are periodic in $w$ modulo $4L$. On real $w$ let $N(w)$ be the cubic under this inverse.

On $q=1$ use coordinates $(s,\ell)$ on a small positive patch, with $s=N(w)$. Such a patch exists around $(x,y,z)=(1,25,1)/\sqrt{313}$. The $x$ and $z$ derivatives of $N$ agree there and are nonzero, and $q_z-q_x=-8(x+z)\ne0$. Write $t=q(w)$, $w=\sqrt t\,y$, so $q(y)=1$. On a product patch the ambient volume element is $t^{1/2}J(s,\ell)\,dt\,ds\,d\ell$ for a positive smooth $J$ (absorbing a constant). Choose a fixed compact $t$-interval with interior such that $t^{-3/2}$ lies uniformly inside the $s$-chart. Take a smooth compact cutoff $\xi(t)$ there, equal to one on a smaller interval $I$ of positive length. Choose nonnegative smooth cutoffs $b(\ell)$, $a_0(s)$ in the interior, and $\psi\in C_c^\infty((0,1))$, all with positive integrals. Set
$$
 W_1(w)=\frac{\xi(t)b(\ell)}{J(s,\ell)}\,
           \psi\left(\frac{t^{3/2}s-1}{\delta}\right),\qquad
 W_0(w)=\frac{\xi(t)b(\ell)a_0(s)}{J(s,\ell)}\,
          \delta t^{-3/2}\frac{\int\psi}{\int a_0}.
$$
Extend by zero off the product patch. Both weights are smooth, nonnegative and bounded uniformly for small $\delta$. The support of $W_1$ has $1<N(w)<1+\delta$, and all original coordinates there lie in a fixed compact positive box. Direct integration in $s$ gives, for $W=W_1-W_0$,
$$
 \int_{\mathbb R^3}W(w)e(\lambda q(w))\,dw=0
 \quad(\lambda\in\mathbb R),\qquad e(z)=\exp(2\pi i z).
$$
Derivatives of $W$ up to order $j$ are $O_j(\delta^{-j})$; the first weight is supported in a region of volume $O(\delta)$, the second is $\delta$ times a fixed smooth function. In particular $\|W\|_2\ll\delta^{1/2}$ and $\|W\|_{H^2}\ll\delta^{-3/2}$, where $H^2$ in this norm denotes the Sobolev space of order two.

## Mean-square comparison on any fixed union of residue classes

Let $U(w)$ be the indicator of any fixed periodic set of integer vectors modulo $m$, and define
$$
 S(\alpha)=\sum_{w\in\mathbb Z^3}U(w)W(w/H)e(\alpha q(w)),\qquad
 E_d=\sum_{q(w)=d}U(w)W(w/H).
$$
Choose $4\eta<\theta<1-\eta$ and write $Q=H^\theta$. Use major arcs around reduced $a/q$, $q\le Q$, of radius $2Q/(qH^2)$. At $\alpha=a/q+\beta$ split the sum into residue classes modulo $l=\mathrm{lcm}(q,m)\le mq$ and use Poisson summation. The zero Fourier frequency vanishes by the preceding integral with $\lambda=H^2\beta$. Bounding all the other complete sums by $l^3$ gives, for $j>3$,
$$
 |S(\alpha)|\ll_{j,m} H^3
      \left(\frac{Q\delta^{-1}}{H}\right)^j.
$$
Indeed the rescaled phase frequency at $k\ne0$ is $Hk/l$ and $j$ derivatives of $W(w)e(\beta H^2q(w))$ cost $O_j((\delta^{-1}+|\beta|H^2)^j)$ on the fixed support. Use $l(\delta^{-1}+|\beta|H^2)\ll_m Q\delta^{-1}$ and sum $|k|^{-j}$. Since $\theta+\eta<1$, taking $j$ large makes this negligible.

Off these arcs Dirichlet approximation gives coprime $a,q$ with $Q<q\le H^2/Q$ and $|\alpha-a/q|\le q^{-2}$, allowing integer parts in the Dirichlet parameter. The quadratic Weyl bound, uniform in a linear phase and valid with either sign of the quadratic coefficient, gives
$$
 \sup_\lambda\left|\sum_{|v|\le A H}e(\pm\alpha v^2+\lambda v)\right|
 \ll_{A,\epsilon} H^{1+\epsilon}Q^{-1/2}
$$
for fixed $A$. The corresponding sums have fourth moments over all $\alpha$ at most $O_{A,\epsilon}(H^{2+\epsilon})$ uniformly in $\lambda$. Expand and use the ordinary divisor bound for representations by two squares, including the sum zero separately. The Weyl estimate also follows directly by differencing once and summing $\min(H,\|2\alpha j\|^{-1})$ in blocks of length comparable to $q$, replacing $q$ by $q/(2,q)$ if necessary. [Vaughan, *The Hardy–Littlewood Method*, second edition, Lemma 2.4](https://assets.cambridge.org/97805215/73474/excerpt/9780521573474_excerpt.pdf)

Periodize $W$ on a fixed cube containing its support in the interior, and use its Fourier expansion restricted to one such cube in the sum $S$. For its Fourier coefficients $c_h$, splitting at $R=\delta^{-1}$ and applying Cauchy–Schwarz twice gives
$$
 \sum_{h\in\mathbb Z^3}|c_h|
 \ll R^{3/2}\|W\|_2+R^{-1/2}\|W\|_{H^2}\ll \delta^{-1}.
$$
The Fourier expansion of the fixed periodic function $U$ has bounded $\ell^1$ norm depending only on $m$. Each resulting factorized exponential sum has three quadratic factors because $q$ is diagonal. On the minor arcs use the uniform supremum estimate for one and Cauchy–Schwarz with the two fourth moments for the others. The triangle inequality in $L^2$, followed by Parseval in $\alpha$, gives
$$
 \sum_d |E_d|^2\ll_{m,\eta,\theta,\epsilon}
     \delta^{-2} H^{4-\theta+\epsilon}.
$$
Consequently, for any fixed $c_*>0$, the number of discriminants at which $|E_d|>c_*\delta H$ is $O_{m,\eta,\theta,\epsilon,c_*}(\delta^{-4}H^{2-\theta+\epsilon})=o(H^2)$ for sufficiently small $\epsilon$. This comparison works also at primes common to $m$ and $d$ because neither Poisson summation nor the minor-arc estimate imposes coprimality on $d$.

## Applying the fixed-class theorem and removing the large squares

For a fixed sieve cutoff $B$, take $U$ to indicate the coefficient lattice and all selected finite sieve classes at the corresponding $L=L(M,B)$, using modulus $m=4L$. Apply the discriminant construction of the original squarefree theorem over the fixed rescaled interval $d/H^2\in I$. It supplies $\gg_M H^2$ fundamental $d$ with $L(1,\chi_d)\gg_M1$ and $3\nmid h(\mathbb Q(\sqrt{-3d}))$. For each such $d$ all sufficiently large, the thick count $\sum_{q(w)=d}U(w)W_0(w/H)$ is at least $2c_*\delta H$, with $c_*>0$ independent of $B$. Indeed on this range $W_0(w/H)$ is $\delta$ times $t^{-3/2}$ times one fixed nonnegative bump of positive integral on $w/\sqrt d$; $t=d/H^2$ stays in $I$. Every representation is primitive when the form discriminant is squarefree. The fixed-cover equidistribution and the finite local orbit bounds in the original theorem give a lower coefficient independent of $B$, with the starting height allowed to depend on $B$. The mean-square estimate now gives at least $c_*\delta H$ for the thin count at all but $o(H^2)$ of these $d$. Summing and using the uniform bound on $W_1$ gives $\gg_M\delta H^3$ finite-sieve triples. [Fixed-level equidistribution and local orbit proportions](MonicDirectionSquarefreeDensity.md)

The squarefree and coprimality tails in the short-interval argument cost
$$
 O_{\epsilon}\left(\frac{\delta H^3+H^2}{B}
        +H^{11/4}+\delta^{1/2}H^{23/8+\epsilon}+H^{5/2+\epsilon}\right).
$$
The fixed positive box assures that holding two coordinates restricts the third to $O(1+\delta H)$ choices. For $\eta<1/5$ each power error is $o(\delta H^3)$, since already $\eta<1/4$ suffices. Choose $B$ after fixing the lower coefficient and before taking the limit in $H$. Finally the global positive-box second moment $\sum R(n)^2\ll_\epsilon H^{7/2+\epsilon}$ bounds the multiplicity by Cauchy–Schwarz and gives the claimed distinct-level count. [Detailed tail estimates](MonicDirectionSquarefreeShortIntervals.md)
