# Simultaneous approximation from a prescribed rational triple

Fix a noncube integer $n\ne0$ and a rational point $P$ of $x^3+y^3+z^3=n$ with $x+y+z\ne0$. Assume at least two coordinates are unequal. Let $S$ be any finite set of primes $p>3$ prime to $n$ for which $n$ is a cube modulo $p$. For each $p\in S$, choose a cube root $\gamma_p\in\mathbb Q_p$ of $n$ and any $a_p\in\mathbb Q_p$. At the real place let $\gamma_\infty=\sqrt[3]n$ and choose any $a_\infty\in\mathbb R$. After one common permutation of the coordinate names to put an unequal pair first, the closure of the rational points reachable from $P$ by **three radial multiplications** contains the tuple
$$
 \bigl((a_p,-a_p,\gamma_p)\bigr)_{p\in S\cup\{\infty\}} .
$$
The multiplications use the planes with distinguished coordinates $z,x,z$, in that order. In particular the operations clear an arbitrary finite set of old denominator primes satisfying the displayed splitting condition, even when the reductions at the different primes have different types. The three-move lower bound at a generic pole still applies. [Generic pole and explicit example](three_flex_switch_local_descent.md)

## Simultaneously approaching the marked flex

On $E_z(P)$ the rational point $P$ is nontorsion. The rational torsion classification on a noncube level leaves only the point with equal first two coordinates as a possible affine torsion point on this plane. Its fixed slope $\lambda=z/(x+y)$ is finite and differs from $-1$. For each $p$ the compact group $E_z(P)(\mathbb Q_p)$ has arbitrarily small open subgroups around its origin. Choose a single positive multiple $Q$ of $P$ lying in sufficiently small such groups at every selected $p$, by taking a common multiple of their finite indices. Its first and second coordinates are large in $p$-adic absolute value. With $W=1/x(Q)$, $e_p=v_p(W)$ can be forced above any chosen lower bound.

In the chart at $O_z$ the implicit function $u=(x+y)/x$ satisfies $3u-3u^2+(1+\lambda^3)u^3=nW^3$, with leading term $nW^3/3$. Taking $Q$ sufficiently close makes $v_p(x(Q)+y(Q))=2e_p$ even if $\lambda$ is nonintegral. Set $\mu=x(Q)/(y(Q)+z(Q))$. Then
$$
\alpha_p=v_p(1+\mu)=3e_p+v_p(1+\lambda)\ge e_p .
$$
The numbers $\alpha_p$ can be made arbitrarily large simultaneously. At the real place ensure $y(Q)\ne z(Q)$ and $\mu$ finite and nonzero by removing finitely many intersections on the first fixed plane. This is possible in the same subgroup of rational multiples. On the new plane $E_x(Q)$ the point $Q$ is nontorsion, because its two undistinguished coordinates are unequal.

## Choosing the second plane at the finite and real places

At each selected prime the slope $\mu$ is congruent to $-1$, the second plane is good, and $Q$ reduces to the nonidentity boundary lift $T$. In the projective chart $X=1$ its coordinate $\zeta=Z(T)$ has valuation $\alpha_p$, and $v_p(Z-\zeta)=3v_p(W)$ in its residue disk, by the same quadratic identity as in the three-step calculation. Prescribe $b\equiv1\bmod3$ and $v_p(b)=\alpha_p-e_p$. Varying the leading unit of $b$ gives arbitrary nonzero residues for $z(R)$ at $R=[b]Q$. Require $z(R)\equiv\gamma_p\bmod p$ for all $p$ by CRT. This places $R$ at depth $\alpha_p$ on the second plane. Its final slope $\tau=(x(R)+y(R))/z(R)$ has
$$
 j_p=v_p(\tau)=2\alpha_p+t_p,\qquad t_p=v_p(n-z(R)^3)\ge1 .
$$

The remaining progression of choices of $b$ is dense on $E_x(Q)(\mathbb R)$, since the real group is a circle and $Q$ is nontorsion. The plane has the real point $(u,-u,\gamma_\infty)$ with $u=\mu\gamma_\infty/(1+\mu)$. Choose $b$ in this progression with $R$ sufficiently close to it, so $|\tau|$ is as small as needed and $x(R)\ne y(R)$. These ensure the third plane has a real point arbitrarily close to $(a_\infty,-a_\infty,\gamma_\infty)$: with $w=x-y=2a_\infty$ solve
$$
 (4+\tau^3)z^3+3\tau z w^2=4n
$$
near $\gamma_\infty$ by the real implicit function theorem. The third plane carries the nontorsion mark $R$. [Rational torsion and its exception](radial_rational_torsion.md)

## All integral differences in the last local disk

Choose a nonnegative integer $N_p$ such that $2a_p$ lies in $p^{-N_p}\mathbb Z_p$. Increase the initial lower bound on $e_p$ so that $\alpha_p>N_p+1$ and $j_p-2N_p$ exceeds the requested precision. On the good twist of $E_z(R)$, write $R=T_2+V$ with $T_2$ a local point of order two and $V$ of formal depth $t_p/2$, as in the explicit switch. For odd multipliers with $c=p^{\alpha_p-N_p}u$, the local resulting points are
$$
 T_2+u\,[p^{\alpha_p-N_p}]V .
$$
The right side is continuous for every $u\in\mathbb Z_p$. All the spatial coordinates there belong to $\mathbb Q_p$ by continuity from odd integer multipliers. The map $u\mapsto p^{N_p}(x-y)$ is an isometry of $\mathbb Z_p$ onto itself.

To verify this, the initial formal increment in this expression has depth $j_p/2-N_p>1/(p-1)$. The formal logarithm on that ball preserves the valuation of differences. At $T_2$, $Y/X$ is an integral uniformizer with unit derivative on the good twist. Translation and this étale parameter preserve the valuation of differences on the disk. The inverse formula $x-y=\theta Y/(3JX)$ has coefficient of valuation $-j_p/2$. Thus the output difference after scaling by $p^{N_p}$ has exactly the valuation of the difference of the two inputs $u$. At zero the output is zero. The induced map on every $\mathbb Z/p^a$ is injective, hence bijective, and compactness gives surjectivity on $\mathbb Z_p$. Throughout the disk $z$ is a unit with the same residue as $\gamma_p$, since the short abscissa stays in the residue disk at $T_2$. The cubic equation above gives $v_p(z^3-n)\ge j_p-2N_p$ and hence $v_p(z-\gamma_p)\ge j_p-2N_p$.

Consequently a congruence on $c$ at each $p$ realizes the requested precision on $x-y$, and the fixed slope already supplies it on $z$ and $x+y$. Impose oddness and all these congruences by CRT. The remaining progression of $c$ is dense on the real circle of the final plane, so the same integer $c$ also meets the real target. The argument gives approximation in ordinary local coordinates. It gives no bound on denominator primes outside the specified set.

If all three coordinates of $P$ are equal and its level is integral, they are already integers by clearing the denominator of $3x^3$. If the coordinate sum is zero, all three radial planes coincide with the fixed plane of sum zero. These two cases are excluded from the approximation assertion.
