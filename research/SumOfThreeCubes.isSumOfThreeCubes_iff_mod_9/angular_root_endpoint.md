# An explicitly shorter frequency test at a prescribed level

Fix a noncube integer $n$ and a real $0<\kappa<1/27$. At arbitrarily large distinct squarefree moduli $d$ one can choose $z_d$ with $d\mid z_d^3-n$ within a specified logarithmically shrinking interval next to the real double root of the pair-sum equation. There are enough such moduli for the constant Fourier terms of the integer recovery test to diverge. Only frequencies
$$
 h\ll d/(\log d)^{\kappa/2}
$$
enter this test. Thus $\kappa=1/30$ gives a power $1/60$ of the logarithm. This improves the unspecified sublinear cutoff in the previous fixed-level criterion without requiring a separate progression for each neighboring false value. [Original minorant and its coefficients](angular_root_frequency_criterion.md)

## Finding roots of the congruence near the real endpoint

Write $b=4^{-1/3}$ and $\delta_d=(\log d)^{-\kappa}$. For all selected sufficiently large moduli we achieve
$$
 b+\delta_d\le -z_d/d\le b+2\delta_d.
$$
For primes $l\nmid 6n$, take $A_l$ to be the roots of $X^3-n\bmod l$. Set all higher-prime-power sets and all omitted prime sets empty. An eligible modulus is squarefree and all its prime factors have at least one root. For each such modulus $d$ the CRT root set has normalized probability measure $\Delta_d$ on $\mathbb R/\mathbb Z$, supported at the fractions of the roots. Its discrepancy is the maximum absolute difference from arc length on a closed interval. The splitting field has group $S_3$ because the cubic is irreducible and its discriminant is $-27n^2$. Chebotarev gives density $1/6$ for the split primes and $2/3$ for all eligible primes, including the inert-in-$\mathbb Q(\sqrt{-3})$ primes. Therefore the prime-sum hypothesis of Kowalski and Soundararajan holds, and the reciprocal sum of the split primes through $T$ is $(1/6+o(1))\log\log T$. At each such prime a singleton hyperplane contains at most one of the three roots. The other eligible primes have one root. Theorem 1.4, with dimension one, gives
$$
 \frac{1}{\#\mathcal Q(T)}\sum_{d\in\mathcal Q(T)}\operatorname{disc}(\Delta_d)
 \ll_n (\log T)^{-1/27+o(1)}.
$$
The exponent is $(1/3)(1-1/3)(1/6)$. Thus all but $o(\#\mathcal Q(T))$ of the eligible $d\le T$ have discrepancy less than $\tfrac12(\log T)^{-\kappa}\le \delta_d/2$, ignoring small $d$. Every interval of length $\delta_d$ then contains a root. Applying this to the required negative interval modulo one, and choosing the appropriate signed lift, proves the assertion. [Kowalski and Soundararajan, Theorem 1.4](https://doi.org/10.1016/j.aim.2021.107776)

There are already $\gg_n T/\log T$ eligible moduli up to $T$ from good primes $2\bmod3$. A stronger elementary lower bound for their total number is $T(\log T)^{-1/3-o(1)}$. To see this, form squarefree products $a$ of eligible primes $l\le T^c$ with weight $1/a$. The total weight is $(\log T)^{2/3+o(1)}$ by Chebotarev and partial summation. The weighted expected value of $\log a$ equals $\sum_{l\le T^c,\ l\text{ eligible}} (\log l)/(l+1)\ll c\log T$ with an absolute implied constant. Choose fixed $c>0$ sufficiently small. Markov's inequality retains at least half the weight at $a\le\sqrt T$. For each retained $a$ append a prime $p\equiv2\pmod3$ in $(T/(2a),T/a]$, omitting the finitely many bad primes. There are $\gg T/(a\log T)$ choices by the prime number theorem in this fixed progression, uniformly here as $T/a\ge\sqrt T$. For large $T$ the appended prime is larger than $T^c$, so its identity is unique in the resulting product. This gives the claimed bound. Combined with the previous discrepancy estimate, the cumulative number of selected $d\le T$ is also at least $T(\log T)^{-1/3-o(1)}$.

A fixed residue condition $d\equiv a\pmod M$, $z_d\equiv c_0\pmod M$ with $(a,M)=1$ can be imposed. Enlarge $M$ to contain $3$ if necessary, choosing an invertible lift of $a$. For each unit residue $r\bmod M$ fix a squarefree multiplier $s_r$ with $r s_r\equiv a\bmod M$, using one or two distinct large primes $2\bmod3$ outside $6nM$. Such a product exists by Dirichlet. The units $2\bmod3$ cover the nonidentity coset of the index-two kernel modulo three, and every element of the kernel is the product of two elements of that coset. Pick an integer $b_r$ with $(M b_r+c_0)^3\equiv n\pmod{s_r}$, possible by bijectivity of cubing there. Exclude from the initial moduli $e$ all prime factors of $M\prod_r s_r$. Apply the discrepancy theorem simultaneously to the finitely many polynomials $(M s_r U+M b_r+c_0)^3-n$. Outside the omitted primes the changes of variables are invertible, so the eligible sets and splitting densities coincide. For $e\equiv r\bmod M$ put $d=s_re$ and choose a root $u\bmod e$ so that $z=M s_ru+M b_r+c_0$ satisfies the displayed interval condition. In $u/e$ the needed interval has length $\delta_d/M$, and has a lift to the real line. The discrepancy can be taken strictly less than this by the same Markov argument with a smaller fixed factor. This produces the stipulated congruences, $d\mid z^3-n$, and squarefree $d$. The multipliers are bounded and the map $e\mapsto d$ has bounded fibers, preserving the cumulative lower bound. This allows locally compatible residue choices at prescribed primes. Arbitrary choices of $a,c_0$ need not be compatible with an integer solution.

## A finite comparison that yields integer coordinates

For each selected $d$ put $v=-z_d/d$ and
$$
 t_d=\frac d2\left(1+\sqrt{(4v^3-1)/3}\right),\qquad
 H_d=\left\lceil 100(1+d\sqrt{\delta_d})\right\rceil .
$$
Writing $F_d(x,z)=x^3+(d-x)^3+z^3$, this $t_d$ satisfies $F_d(t_d,z_d)=0$. Since $b\le v\le1$ for large $d$ and $v-b\le2\delta_d$, one has $v^3-b^3\le 6\delta_d$ and $|2t_d-d|\le3d\sqrt{\delta_d}$. For the nearest integer $x$ write $e=x-t_d$. If $|e|<1/H_d$, the identity
$$
 F_d(t_d+e,z_d)=3de(2t_d-d+e)
$$
gives $|F_d(x,z_d)|<d/2$. Since $F_d(x,z_d)\equiv z_d^3\equiv n\pmod d$ and $d>2|n|$, this forces $F_d(x,z_d)=n$. The exact slope bound and the rounding implication are stated in Lean. [Integer recovery at the endpoint](AngularRootEndpoint.lean)

Use the finite trigonometric polynomial $P_H$ in the preceding angular criterion. Its degree is $2H-1$, its constant $c_0(H)>1/(2H)$, and positivity of $P_H(t)$ gives $\|t\|<1/H$. Writing $c_h(H)$ for its other real Fourier coefficients, it follows that the one finite inequality
$$
 2\sum_{d\in J}\sum_{h=1}^{2H_d-1}c_h(H_d)\cos(2\pi h t_d)
 \ \ge\ -\tfrac12\sum_{d\in J}1/H_d
$$
on a nonempty finite set $J$ of selected moduli yields an integral triple on the **prescribed** $n$. Rounding and evaluation extract it. Moreover partial summation of the cumulative lower bound gives
$$
 \sum_{d\le T\text{ selected}}1/H_d
 \ \gg_{n,\kappa,\epsilon} (\log T)^{2/3+\kappa/2-\epsilon}
$$
for every fixed sufficiently small $\epsilon>0$. Thus the constant mass diverges even at the reduced frequency cutoff. The published discrepancy theorem locates roots in intervals for $z_d/d$. It gives no corresponding cancellation for the unscaled phases $h t_d$ at integer $h$. The latter is the unresolved lower bound in this reduction. The frequency and supply estimates use external theorems and are paper deductions.
