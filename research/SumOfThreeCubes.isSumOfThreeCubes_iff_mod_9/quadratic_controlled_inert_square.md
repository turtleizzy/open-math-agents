# Odd Selmer corank on quadratic progressions for multiples of nine

Let $9\mid n$ and $n\ne0$. There are a fixed inert prime $q\equiv2\bmod3$, a sign $s$, and integer polynomials $Z,X,Y$ of degrees $2,\le3,\le3$ with

$$
Z(k)^3+sn=q^2 N(X(k)+\omega Y(k)),\qquad
\gcd(X(k),Y(k))=1,\qquad q\nmid N(X(k)+\omega Y(k))
$$

for every integer $k$. All prime factors of the norm on the right are 1 modulo 3. The signed residual at $z=-sZ(k)$ gives a Fermat slice with integral affine points over every $\mathbb Z_p$, root number $-1$, and positive odd $3^\infty$-Selmer corank. This complements [the primitive quadratic progression](quadratic_primitive_norm.md), which already gives all these properties for $9\nmid n$ without a designated inert square. The integral three-cube trace condition remains open.

## Approximating a seed with a suitable inert prime

Use $s$ so that $m=sn>0$. Choose a fixed split prime $p_0\ge13$ not dividing $m$, and put $S=\mathbb Z[1/p_0]$. Start with any large positive primitive integer seed $T$ from the quadratic progression proof. It has the following properties, which also make sense for rational $T\in S$.

1. $M=T^3+m$ is positive, a unit at every inert prime, and a unit at every prime dividing $3m$.
2. One has $M\equiv1\bmod9$ and $M\bmod7\in\{1,2,5,6\}$.

At this stage all reductions are taken away from $p_0$. A step from $T$ is

$$
Z=\frac{T^4-8mT+3u^2}{4M},\qquad u\in S.
$$

Finitely many congruences on $u$ suffice to make $Z\in S$ satisfy the same two conditions as $T$. At 2, 3 and 7 use the choices already proved in the [quadratic substitution](quadratic_primitive_norm.md). For any further prime $p\mid m$, impose $u=0\bmod p$, which gives $Z\equiv T/4\ne0$. If $7\mid m$ the same choice works at 7 since $4^3=1\bmod7$. At every prime $p\ne p_0$ dividing the numerator of $M$, one has $p\equiv1\bmod3$ and $p\nmid6m$. The numerator of $Z$ reduces to $9T^4+3u^2\bmod p^{v_p(M)}$. Choose a square root of $-3$ to make this zero. All denominators away from $p_0$ are now removed.

For an inert $p\nmid6m$, $M$ is a unit. Write $P_T(w)$ for the polynomial $P$ from the quadratic substitution. Its norm identity shows that $p\mid Z^3+m$ requires both $P_T(u\sqrt{-3})$ and $P_T(-u\sqrt{-3})$ to vanish modulo $p$. In that case $p\mid P_T(0)$ and $u=0\bmod p$, by the distinct-root argument there. Avoid $u=0$ at those finitely many inert primes. In applying the step use $T$ with $P_T(0)\ne0$, which is automatic because

$$
P_T(0)=-T^6-20mT^3+8m^2
$$

has no rational zero for nonzero $m$ (the two candidate values of $T^3/m$ are $-10\pm6\sqrt3$).

The elements of $S$ satisfying any finite family of congruences away from $p_0$ are dense in $\mathbb R$. Indeed their differences include $L/p_0^j$ for a fixed positive integer $L$ and every $j$. The range of the real quadratic $Z$ is $[f(T),\infty)$, where $f(T)=(T^4-8mT)/(4M)\le T/4$ whenever $T>0$. We can therefore choose $T/4<Z<T/2$ at every step. After finitely many steps, $T^3<m/10$ is possible and $P_T(0)>0$.

Make one last auxiliary step in this small positive range. If $m$ is even, keep the normal parity at 2, giving odd $Z$. If $m$ is odd the starting $T$ is even. Temporarily take $u\equiv2\bmod4$, giving odd $Z$ in this case too. This permits $Z^3+m$ to be even in the auxiliary step. Keep the other local conditions. Denote this particular auxiliary output by $T_a=B/D$ in lowest terms with $D>0$ a power of $p_0$. The positive numerator

$$
-B^6-20mB^3D^3+8m^2D^6
$$

is odd and is 2 modulo 3, because $9\mid m$ and $T_a$ is a unit at 3. Choose an inert prime $q$ dividing it. The numerator is prime to $6mD$. In particular $q\ge5$, $q\ne p_0$, and $T_a^3+m$ is a unit at $q$ since reducing $P_{T_a}(0)$ at $T_a^3=-m$ would give $27m^2$.

Repeat the auxiliary step from its same starting point, keeping the auxiliary $u\bmod q$ while restoring the ordinary primitive choice at 2. All congruences are compatible. The starting $M$ is a $q$-unit, so the new output $T$ is congruent to $T_a\bmod q$, giving $q\mid P_T(0)$, and its own $T^3+m$ is a $q$-unit. This last congruence also proves compatibility if $q$ was among the inert primes to avoid in the auxiliary step. We have obtained a rational primitive seed with the required $q$, and with positive real $T$.

## The final integral progression

Write this $T=B/D$ in lowest terms with $D=p_0^a$, and set $M_*=B^3+mD^3$. This is positive and coprime to $6mD$, and all its prime factors split. Let $\eta_*$ be an integral primitive Eisenstein element of norm $M_*$ and choose a primitive $\delta$ of norm $D$. The integer-polynomial version of the quadratic identity uses

$$
\begin{aligned}
H_* &=2D^2\theta^2-2BD\theta-B^2,\\
C_* &=B^4-8mBD^3,\qquad H_*^2=C_*+4D M_*\theta,\\
Z &=\frac{C_*+3U^2}{4D M_*},\qquad
\Phi=\frac{N_{\mathbb Q[\theta,\omega]/\mathbb Q[\omega]}(H_*+U\sqrt{-3})}
                {(2\delta\eta_*)^3}.
\end{aligned}
$$

Here the norm is the algebra norm when $x^3-m$ factors. One has $N(\Phi)=Z^3+m$. At primes dividing $6M_*$, and at 7, use the local choices of the quadratic primitive progression. Away from $p_0$ they are the same formulas after multiplying the former $u$ by the local unit $D^2$. At $p_0$ when $a>0$, take the root $\sqrt{-3}_{p_0}$ belonging to the prime $\pi_0\mid\delta$. Impose $U\sqrt{-3}_{p_0}\equiv B^2\bmod p_0^a$. Every coefficient of $H_*+U\sqrt{-3}_{p_0}$ in the cubic order then vanishes modulo $p_0^a$. Its cubic norm is consequently divisible by $p_0^{3a}$ above $\pi_0$, and the numerator of $Z$ is divisible by $p_0^a$. Above $\bar\pi_0$ all three leading factors reduce to $-2B^2\ne0$, so the resulting $\Phi$ is integral and a unit there. There is no primitivity problem at $p_0$.

At the designated $q$, require $v_q(U)=1$. There is a single geometric cubic root $\theta_0\bmod q$ with $H_*(\theta_0)=0$. Its existence follows from $q\mid P_T(0)$ and its uniqueness from $H_*^2=C_*+4DM_*\theta$. The root is rational over $\mathbb F_q$ and simple as a root of $\theta^3=m$, so it lifts to $\mathbb Z_q$. The element

$$
H_*(\theta_0)/q+(U/q)\sqrt{-3}
$$

is a unit over $\mathbb Z_q[\omega]$ because the coefficient $U/q$ is nonzero modulo $q$ and $\sqrt{-3}\notin\mathbb F_q$. The other two factors are already units in the residue field. Therefore the valuation of $\Phi$ at the inert prime is exactly one, and $q^2\parallel N(\Phi)$. At other primes that could divide both coordinates, impose $U\ne0$ as in the primitive proof. Take one CRT progression of $U$, increasing its period until all coefficients of $Z$ and $\Phi/q$ become integral. The constant terms are integral by these checks. This gives the asserted polynomials.

Finally $Z^3+m\equiv1\bmod9$, by the inherited congruence $Z\equiv T\bmod3$. In the positive cube-free part the same residue remains because the cube factor contains only split primes. Exactly one inert prime divides that cube-free part. The local signs and 3-isogeny parity give the asserted odd $3^\infty$-Selmer corank. [Kezuka, Proposition A.2](https://doi.org/10.5802/jtnb.1183) · [Česnavičius](https://arxiv.org/abs/1207.0431)
