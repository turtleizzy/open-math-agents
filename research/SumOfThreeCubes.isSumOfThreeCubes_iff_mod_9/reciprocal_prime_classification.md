# Prime multipliers in the integral reciprocal shift

Fix $n\ne0$. For all but finitely many primes $p\nmid6n$, every simultaneous pair produced from a primitive integral source by the reciprocal identity comes from one of finitely many univariate cubics depending on $n$. This is an unconditional paper theorem. It concerns the explicit operation in the squarefree construction. [Reciprocal identity and almost-prime supply](reciprocal_squarefree_twists.md)

Let $a,b,z$ be coprime as a triple, with $a^3+b^3+z^3=np$. Suppose nonzero rational $C,u$ satisfy
$$
3Cu^2(a+b)=n,\qquad b-a=C^2u.
$$
Suppose $(Ca+up,Cb-up,Cz)$ is integral. It has cube sum $np^2$ by the reciprocal identity.

At every prime $\ell$ one has $v_\ell(C)\ge0$. If this failed, the second displayed identity would give $v_\ell(u)>0$. Integrality of the output would then require all three source coordinates to be divisible by $\ell$. Thus $C$ is an integer. Integrality of $up$ follows as well.

If $p\nmid\operatorname{den}(u)$, both $C,u$ are integers and $3Cu^2$ divides $n$. There are finitely many such pairs. They fix the two integers $a,b$ via their sum and difference. For each such pair the prime must have the form $(z^3+a^3+b^3)/n$. Splitting $z$ into its finitely many classes modulo $|n|$ for which the quotient is integral writes these as values of finitely many integral univariate cubics. Conversely any positive prime obtained in one of these fixed-pair cubics gives the marked integral second triple by the identity. If primitivity is required, retain $\gcd(a,b,z)=1$.

In the remaining case $v_p(u)=-1$. Integrality of the difference forces $v_p(C)\ge1$, and integrality of the sum forces $v_p(C)\le2$. If $v_p(C)=1$, both $a+b$ and $b-a$ are multiples of $p$, hence $p\mid a,b$. The cube sum then gives $p\mid z$, contradicting primitivity. Thus $C=p^2 c$, $u=w/p$, for nonzero integers $c,w$ with $3cw^2\mid n$. Write $s=n/(3cw^2)$ and $D=c^2w$. Then
$$
 a+b=s,\qquad b-a=p^3D,\qquad 4z^3=4np-s^3-3sD^2p^6.
$$
In particular the source height already exceeds or equals $p^3/2$ here.

There are finitely many choices of $s,D$. For each, the polynomial $H(T)=4nT-s^3-3sD^2T^6$ has at least five distinct roots over the algebraic closure. Its derivative has only simple roots, and a common root of $H,H'$ must equal $3s^3/(10n)$ by eliminating $T^6$. Thus there are at least five ramified points of the geometrically connected cyclic triple cover $4Z^3=H(T)$, each of ramification index three. Its smooth projective normalization has genus at least three by Riemann–Hurwitz. Faltings's theorem leaves only finitely many rational, hence integral, values of $p$ on this branch. The deduction supplies no effective threshold. [Faltings, Endlichkeitssätze für abelsche Varietäten über Zahlkörpern](https://doi.org/10.1007/BF01388432)
