# Squarefree represented levels in every logarithmically short interval

Fix $M\ge1$ and $k\bmod M$ admitting a representative coprime to $3M$. There are constants $C_M,c_M>0$ such that, for every sufficiently large real $X$, put

$$
\delta=C_M\frac{\log\log X}{\log X}.
$$

In $[X,X(1+\delta)]$ there are at least $c_M\delta X$ ordered triples of positive pairwise coprime integers with squarefree level $N=x^3+y^3+z^3$, $v_3(N)=1$ and $N/3\equiv k\pmod M$. For each triple, $q=(x+y+z)^2-8(x+z)(y+z)>0$ is fundamental and $3\nmid h(\mathbb Q(\sqrt{-3q}))$. The number of distinct such levels is $\gg_{M,\epsilon}\delta^2 X^{5/6-\epsilon}$. All constants may be chosen for the finitely many eligible classes at fixed $M$. This paper deduction locates ordinary integral representations near each prescribed large number. Their levels vary inside the interval. The fixed-progression argument gives the local densities and class-number input used below. [Squarefree levels with the class-number condition](MonicDirectionSquarefreeDensity.md)

## Moving the real band while keeping a full interval of discriminants

Use $a=x+z,\ b=y-3a,\ c=2x+4z$, so $q=b^2-4ac$. On the normalized real surface $q=1$, write $N$ for the cubic in the three inverse linear coordinates. At the positive point $(x,y,z)=(1,25,1)/\sqrt{313}$ its differential restricted to the surface is nonzero. The $x$ and $z$ derivatives of $N$ agree and are nonzero there, whereas $q_z-q_x=-8(x+z)\ne0$. Choose a small rectangular coordinate chart with $N$ as its first coordinate, compactly contained in the positive region. Shrink the chart further if needed to admit a smooth local section for $G\to G/A$, with $G=\mathrm{PSL}_2(\mathbb R)$ and $A$ the stabilizer of the form $XY$.

Let $H=X^{1/3}$. Choose fixed $0<c_1<c_2$ so that $s_d=X/d^{3/2}$ remains in a compact subinterval of the first coordinate of this chart whenever $c_1H^2<d<c_2H^2$. Take a smooth bump $0\le\phi_{d,\delta}\le1$ supported in $s_d<N<s_d(1+\delta)$, with fixed positive-width smooth cutoff in the second coordinate. The invariant integral is $\asymp\delta$ and each fixed derivative of order $r$ is $O_r(\delta^{-r})$, uniformly in $d,X$. On scaling back, all three integer coordinates are between fixed positive multiples of $H$.

The fixed discriminant progression in the preceding squarefree theorem supplies $\gg_M H^2$ fundamental $d$ in this interval with $3\nmid h(-3d)$ and $L(1,\chi_d)\gg_M1$. Here $h(-3d)$ denotes the ordinary class number. The count uses the refined Davenport–Heilbronn asymptotics at two fixed multiples of $H^2$ and the lower tail for $L(1,\chi_d)$; arbitrarily short discriminant intervals are unnecessary. The total length $V_d$ of the closed geodesic packet attached to primitive forms of discriminant $d$ is $\asymp \sqrt d\,L(1,\chi_d)$. [Nakagawa and Horie](https://doi.org/10.1090/S0002-9939-1988-0958035-0) · [Granville and Soundararajan, Theorem 1](https://arxiv.org/pdf/math/0206031) · [Einsiedler, Lindenstrauss, Michel and Venkatesh, §§2.4–2.5](https://arxiv.org/pdf/1109.0413)

## A finite-cover estimate for thin bands

Fix the finite sieve cutoff $B$ and modulus $L=m\prod_{p\le B,\,p\nmid m}p^2$ from the preceding squarefree theorem. Write $\Gamma=\mathrm{PSL}_2(\mathbb Z)$, $\Gamma_L$ for the image of its principal congruence subgroup and $I=[\Gamma:\Gamma_L]$. Pull the whole discriminant-$d$ geodesic packet back to $Y_L=\Gamma_L\backslash G$. Its total length becomes $I V_d$. Let $\nu_d$ be its probability arclength measure, and restrict it to the closed geodesics whose primitive coefficient form satisfies the finite sieve. This produces an $A$-invariant subprobability $\nu'_d$ of mass $b_d\ge b_M>0$, with $b_M$ independent of $B$. To see the mass bound, fix a point on a base geodesic and look at its $I$ lifts, counted with uniform sheet weight. Their coefficient residues, obtained by the deck group, range uniformly over the orbit of the original residue. Along each lifted geodesic the residue is fixed up to $\Gamma_L$, which fixes it. The old finite sieve accepts a proportion at least $b_M$ of every such residue orbit, including at primes dividing $d$. Integrating along the base geodesics proves the claim. [Finite sieve proportions](MonicDirectionSquarefreeDensity.md)

Lift $\phi=\phi_{d,\delta}$ to a compactly supported smooth $\Phi$ on $G$ by multiplying in the local $A$-coordinate by a fixed nonnegative smooth density of integral one. Periodize $\Phi$ on $Y_L$ to obtain $f$. With probability Haar measure $m_L$ on $Y_L$, write $\bar f=m_L(f)$. Unfolding gives $I\bar f\asymp\delta$ uniformly in $L$, since its integral over the group is $\asymp\delta$ and the cover volume is $I$ times the base volume. Periodization has bounded overlap on the fixed compact support before projection. Thus $\|f\|_\infty\ll1$, $\|f-\bar f\|_2^2\ll_L\delta$, and each required fixed-order smooth norm is $O_L(\delta^{-r})$ for some fixed $r$. Unfolding the periodized function along the selected geodesics gives
$$
 I V_d\,\nu'_d(f)=\sum_{[a,b,c]\ {\rm passing}\ L\atop b^2-4ac=d}^{\rm primitive}\phi\left(\frac{[a,b,c]}{\sqrt d}\right)
$$
with compatible Haar and arclength conventions. In this formula every integral form, as opposed to one representative per equivalence class, enters the sum. For a single $\Gamma_L$-orbit, unfold the periodization over its stabilizer in $A$. The resulting integrals over $A$ give precisely $\phi$ at each form. [Packet and form duality formula after Theorem 2.3](https://arxiv.org/pdf/1109.0413)

For $h=f-\bar f$, let $h_T$ denote its average over geodesic flow times in $[0,T]$. On the fixed finite congruence cover exponential mixing bounds its autocorrelation at time $t\ge0$ by
$$
 |\langle h,h\circ a_t\rangle|\ll_L \min\{\delta,\delta^{-r_1}e^{-\beta t}\}
$$
for fixed $r_1,\beta>0$, using Cauchy–Schwarz at small times. Integrating the minimum on the positive half-line gives $O_L(\delta\log(2/\delta))$, whence $m_L(|h_T|^2)\ll_L\delta\log(2/\delta)/T$. To transfer this bound to $\nu_d$, average $|h_T|^2$ over the sheets of $Y_L\to\Gamma\backslash G$. Its integral against the base packet is exactly $\nu_d(|h_T|^2)$. The Sobolev norm of the sheet average on the base is $O_L(\delta^{-r_2}e^{C T})$ for fixed $r_2,C$, by the Sobolev product and translation bounds. The function equals a constant off a compact set, so one can subtract that constant before applying effective Duke on the base. Choosing $T=c\log d$ with a sufficiently small fixed $c>0$ bounds the resulting error by $O_L(d^{-\eta}\delta^{-r_2})$ for some $\eta>0$. This is the subcollection variance argument with the small-time correlation retained. [Aka and Einsiedler, Lemma 3, Theorem 5, Lemma 6 and §3](https://arxiv.org/pdf/1403.2016)

By invariance and Cauchy–Schwarz,
$$
 |\nu'_d(f)-b_d\bar f|^2=|\nu'_d(h_T)|^2
 \le b_d\,\nu_d(|h_T|^2)
 \ll_L \frac{\delta\log(2/\delta)}{\log d}+d^{-\eta}\delta^{-r_2}.
$$
With $d\asymp X^{2/3}$ and $C_M$ sufficiently large after fixing $L$, the error before squaring is at most $b_M\bar f/2$. Therefore the weighted number of passing triples for each $d$ is $\gg b_M\delta V_d$, with the implied constant independent of $B$. Summing the selected discriminants gives at least $b'_M\delta H^3$ actual triples, since the bump is bounded by one. The coefficient $b'_M>0$ is independent of $B$, although the required interval constant and threshold can depend on $B$.

## The squarefree and coprimality tails

On the chosen compact positive patch, fixing any two coordinates restricts the remaining one to an interval of length $O(\delta H)$, since the derivative of its cube is $\gg H^2$. Every triple counted so far is primitive because its form has squarefree discriminant. For $B<p\le H^{3/4}$, any solution with $p^2\mid N$ has a unit coordinate. Having fixed the other two entries, that coordinate occupies at most three residues modulo $p^2$ by Hensel. The total is $O(\delta H^3/B+H^{11/4})$, allowing any of the three coordinates to serve.

For $H^{3/4}<p\ll H^{3/2}$, the number of levels in the target interval divisible by some $p^2$ is $O(\delta H^{9/4}+H^{3/2})$ by summing $1+\delta H^3/p^2$. The full-box positive representation function satisfies $\sum R(n)^2\ll_\epsilon H^{7/2+\epsilon}$ by Hua's fourth and eighth moments and Cauchy–Schwarz. Another application of Cauchy–Schwarz makes the large-square cost $O_\epsilon(\delta^{1/2}H^{23/8+\epsilon}+H^{5/2+\epsilon})$. For the pairwise coprimality tail, two coordinates divisible by $p>B$ have $O((H/p)^2)$ positive choices, using $p\ll H$; the remaining one has $O(1+\delta H)$. This gives $O((\delta H^3+H^2)/B)$. [Cubic Weyl sums and Hua's lemma](https://www.math.purdue.edu/~twooley/publ/sum3cubfin.pdf)

First choose $B$ so that all the $O(\delta H^3/B)$ errors cost less than half the preceding main coefficient. Next fix $L$, then choose $C_M$ for the variance bound. The other errors are $o(\delta H^3)$. This proves the triple count. Its square divided by the full-box second moment gives the asserted distinct-level bound.
