# Additive conductors up to nearly the height

Use the [dense square sieve](total_sum_dense_mask.md) at $\delta=B^{-1/12}$ and $K\asymp B^2\delta$. For every fixed $\epsilon>0$ the total contribution of **all** nontrivial additive conductors $e\le B^{7/8-\epsilon}$ is $o(1)$. In addition, one may discard nonresonant characters at arbitrarily large conductors by choosing smooth Gevrey weights. The remaining one-sided estimate is over a thin set of near-tangencies across the larger conductors.

All statements here are on paper. The conditional positive-transfer statement remains the one in the preceding note. We treat the unrestricted lattice first. A fixed lattice restriction as in that note only replaces a frequency by a bounded-denominator shift, $h$ by $h/M_0$, and constants by quantities depending on $M_0$.

## The two-dimensional Poisson integral

Take $w,\psi$ compactly supported and smooth. The support in slope $t=x/S$ lies in a short interval strictly inside a larger interval $I^+$ on which $|f''|$ is bounded above and below. After Poisson in $y$, Poisson in $(S,x)$, and $S=Bs$, $x=Bst$, the terms in the geometric twist $A_B(\alpha,\beta)$ are
$$
 \delta B^2\,\widehat\psi(\delta h)
 \int a(s,t)e\!\left(Bs\,[h f(t)+(\beta-v)t+\alpha-u]\right)\,ds\,dt,
 \qquad h,u,v\in\mathbb Z .
$$
Here $a$ is a fixed smooth amplitude, including $s$ from the Jacobian. The zero term $h=0$ is negligible on the nontrivial conductors under consideration, as proved in the previous note.

For $h\ne0$ only $O(|h|)$ values of $v$ can have a critical point $t_0\in I^+$ satisfying $h f'(t_0)=v-\beta$. For each of them write
$$
 \Theta_{h,v}(\beta)=h f(t_0)+(\beta-v)t_0 .
$$
Fix a small $\tau>0$ and set $T=B^{-1+\tau}$. An index is resonant when $|\Theta_{h,v}(\beta)+\alpha-u|\le T$. The $t$-integral is bounded by $O((B|h|)^{-1/2})$ by the second derivative test for integrals. For a nonresonant index one obtains $O_A(B^{-A})$ after summing the indices in any polynomial-sized frequency range. Indeed stationary phase in $t$ to any fixed order has phase $Bs(\Theta+\alpha-u)$ and leading size $(B|h|)^{-1/2}$. Each smooth coefficient has bounded $s$-derivatives after its indicated power of $B|h|$ is removed. Integration by parts in $s$ gains any fixed power of $(BT)^{-1}$. Outside the derivative cone of $I^+$ the $t$-phase is nonstationary on the original support. The tails with $|u|+|v|\gg |h|+1$ have rapid decay by integration by parts; $|h|>B^{1/12+\tau}$ is negligible from $\widehat\psi(\delta h)$. For a polynomial range of conductors all truncations can use any sufficiently high fixed order. [Stationary phase](https://www.cambridge.org/core/books/abs/fourier-integrals-in-classical-analysis/stationary-phase/A672E786D5ECB07E7B67DCD0B921CF48)

## Counting rational characters near one dual arc

For fixed $h,v$ the relevant $\beta$ occupy an interval in $[0,1]$. The critical value has $\Theta'=t_0$ and $|\Theta''|=1/|hf''(t_0)|\asymp |h|^{-1}$. Denote by $N_e(h,v)$ the number of resonant characters on the full $1/e$ grid, with the appropriate $u$. For $eT<1/2$, at most one $\alpha$ works for a fixed $\beta=b/e$; it requires $\|e\Theta(b/e)\|\le eT$. For a consecutive subinterval of the allowed $b$ and an integer $j\ge1$, the one-dimensional second-derivative estimate gives
$$
 \left|\sum_b e\big(j e\Theta(b/e)\big)\right|
 \ll (ej/|h|)^{1/2}+(e|h|/j)^{1/2}.
$$
By the Erdős–Turán discrepancy inequality with $U=\lceil(e|h|)^{1/3}\rceil$,
$$
 N_e(h,v)\ll e^2 T+e/U+(eU/|h|)^{1/2}+(e|h|)^{1/2}
 \ll e^2T+e^{2/3}|h|^{-1/3}+(e|h|)^{1/2}.
$$
The implied constants are uniform in $v$. If $eT\ge1/2$, the elementary $O(e^2 T)$ count suffices. The argument is unchanged by a fixed translation of the rational grid.

## Summing with the Fourier coefficients

Local Parseval and the mean calculation in the preceding note give
$$
 \left(\sum_{\operatorname{cond}(\alpha,\beta)=e}|\widehat W(\alpha,\beta)|^2\right)^{1/2}
 \ll K^{-1} C^{\omega(e)} .
$$
Indeed the local $\ell^2$ norm at an active prime is at most one for each indicator. At inactive primes use the one- and two-condition means before applying the triangle inequality to the individual shifted terms as in the preceding note. For each $h,v$, Cauchy–Schwarz therefore bounds the coefficient mass on its resonant arc by $K^{-1}C^{\omega(e)}\sqrt{N_e(h,v)}$.

Multiply this by the integral bound and sum over the $O(|h|)$ choices of $v$ and over $h$ with $|\widehat\psi(\delta h)|$. Since $\sum_{h\ne0}|h|^a |\widehat\psi(\delta h)|\ll_a\delta^{-1-a}$ for the positive exponents that occur here, the resulting three terms for one conductor, up to $C^{\omega(e)}$, are
$$
 B^{-1/2}\delta^{-3/2}e T^{1/2},\qquad
 B^{-1/2}\delta^{-4/3}e^{1/3},\qquad
 B^{-1/2}\delta^{-7/4}e^{1/4}.
$$
For $e\le B^{7/8-\epsilon}$ and $\delta=B^{-1/12}$, choose $\tau<\min(1/16,\epsilon)$. The three exponents of $B$ are at most $-\epsilon+\tau/2$, $-7/72$, and $-13/96$, respectively. There are $B^{o(1)}$ eligible divisors in this range and $C^{\omega(e)}=B^{o(1)}$. Their total is $o(1)$.

## Nonresonant characters above that range

For this additional statement choose fixed compactly supported Gevrey bumps of order two in $w,\psi$; $f$ is analytic on $I^+$. Such bumps can be made positive on a smaller interval, as required for the positive diagonal. For every remaining $e$ it suffices to retain characters satisfying at least one of these conditions, allowing the finitely many lattice translates when a fixed lattice is used:

- The character is within $T$ of the trivial one in each coordinate.
- For some $1\le|h|\le B^{1/12+\tau}$ and critical index $v$, one has $\|\Theta_{h,v}(\beta)+\alpha\|\le T$.

The length of the excluded radial margin is large compared with $1/B$. Here are details allowing the estimate to be summed even over superpolynomially many characters. Gevrey bumps have $j$th derivative bounded by $(Cj)^{Cj}$. Off resonance, on $|t-t_0|\le c\sqrt{T/|h|}$ the absolute radial phase is at least $T/2$ by Taylor's theorem. Insert a Gevrey cutoff at this scale and integrate $m$ times in $s$, gaining $(Cm)^{Cm}(BT)^{-m}$. Outside that band integrate by parts in $t$. In the variable $w=(t-t_0)\sqrt{|h|/T}$ the absolute first derivative of the bracketed phase is bounded below by $cT|w|$, and its higher derivatives divided by $T$ are bounded by $C^j j!$ for $j\ge2$. The $s$-support is bounded away from zero. The inverse first derivative and the cutoff thus have derivatives of order $j$ bounded respectively by $T^{-1}(Cj)^{Cj}$ and $(Cj)^{Cj}$. Leibniz's rule in the $m$ integrations gives the same net bound: in each product, the total differentiation order is $m$ and there are at most $(Cm)^m$ summands. The normalization of the rescaled interval cancels the change of variables. Directions with no nearby critical point use the nonstationary bound directly. The truncation errors beyond the $h$ range and beyond $|u|+|v|\gg B^{1/12+2\tau}$ have the same arbitrary integration-order bound, with $B^\tau$ in place of $BT$ and fixed polynomial factors in front; reserve several integrations to sum the infinite tails. The case $h=0$ is ordinary Fourier decay.

Take $m=\lceil D\log\log B\rceil$, with $D$ any sufficiently large fixed constant. The preceding factors are $\exp(O(m\log m))B^{-\tau m}$ times a fixed power of $B$. They absorb the entire $\ell^1$ mass of the arithmetic weight, which by Parseval is at most $M(1+2K)=B^{O(\log\log B)}$. Thus all nonresonant characters together contribute $o(1)$.

For the surviving conductors, the elementary grid bound $N_e(h,v)\ll e+e^2T$ already bounds their possible resonant fraction by
$$
 O\!\left(B^{1/6+2\tau}(T+1/e)\right),
$$
including the $h=0$ box. This fraction tends to zero by a power of $B$ uniformly for $e>B^{7/8-\epsilon}$ with, for example, $0<\epsilon<1/16$ and $\tau<\epsilon/2$. The bound is relative to the full $e$ grid; the exact-conductor pairs have density $\prod_{p\mid e}(1-p^{-2})$ bounded below uniformly. A small fraction does not imply a sufficiently small weighted contribution. It is the signed sum on these near-tangent characters at growing conductors that still has to be compared with the positive diagonal.
