# Prescribing cubic and sextic factors in one quadratic family

Let $b$ be a nonzero signed integer. Define
\[
 B_b(k)=k^3-b,\qquad S_b(k)=k^6-20bk^3-8b^2.
\]
The second polynomial occurs in [the balanced divisor construction](Dec28Balance.md). Before dividing by powers of two, the square there is
\[
 (k^4+8bk)^3-b(4B_b(k))^3=S_b(k)^2.
\]

## Arbitrarily large marked primes

For every cutoff $M$ there are primes $M<p<q$ congruent to one modulo twelve with the following property. For **every** choice of $a,c\geq0$ and $u,v\in\mathbb Z$ there is an integral quadratic $k(i)=Ai^2+Bi+C$, $A>0$, satisfying the following for every integer $i$.

* $k=k(i)$ is prime to $b$. Every prime dividing $B_b(k)$ exceeds $M$ and is one modulo three.
* $B_b(k)=p^a w$ with $w\equiv u\pmod{p^a}$.
* $S_b(k)=q^c z$ with $z\equiv v\pmod{q^c}$.

For positive exponents, $u=v=1$ gives exact orders $a,c$. The two primes are chosen before the exponents or cofactor classes. The polynomial can depend on them.

[Lean proof of fresh_powers](Dec27CRTargetPair.lean). In that file, both_progression treats general disjoint moduli $d,e$ in place of $p^a,q^c$. Take $d,e>0$ prime to $42b$, with $b$ a cube modulo every prime dividing $de$. The primes dividing $d$ must be one modulo three and those dividing $e$ one modulo twelve. In this version the cutoff has exceptions for primes dividing $d$. The cofactor classes modulo $d,e$ are independent.

## Controlling the base

[The underlying theorem](Dec27CRTarget.lean) allows a more general second modulus. Every prime dividing $e$ must be one modulo three, with $\gcd(e,42bd)=1$. One can require $k\equiv y\pmod e$ for any $y$ satisfying
\[
 \gcd(e,(y^3+8b)(y^3-b))=1.
\]
At the same time prescribe $k^3-b\equiv R\pmod d$ whenever $R$ is divisible by each prime dividing $d$. The other conditions on $d$ are as above. The supplied family also satisfies these small-prime constraints.

* $k\equiv b+1\pmod 3$, with $k\equiv4(1+b/3)\pmod9$ if $9\mid b$.
* $k$ and $b$ have opposite parity, with $4\mid k$ if $b$ is odd.
* $k\equiv4\pmod\ell$ for every prime $\ell>3$ dividing $b$.
* Modulo seven use $3$ at $b\equiv3$, $4$ at $b\equiv0,4$, and $0$ otherwise.

The key local inverse in [the input lemma](Dec27CRTargetInput.lean) is
\[
 4(h^3-b)y=h^4+8bh+3v^2\pmod e .
\]
Choose $-2h\equiv y$ and $v=jh^2$ for $j^2\equiv-3\pmod e$. Then $h^3-b$ is invertible modulo $e$. The [enlarged seed](Dec27CRTargetFrame.lean) uses Dirichlet's theorem in the Lean library to select a prime $H=h^3+3h^2u-b$ with $u$ divisible by $63bde$ and $h^3+8b$. Put $K=hH+3h^2u^2$. The [integral chart](Dec27CRTargetHit.lean) has
\[
 4H(K^3-bH^3)k=K^4+8bKH^3+3t^2.
\]
Here $K\equiv hH\pmod e$, and its left coefficient is invertible modulo $e$. Moving $t$ by multiples of that coefficient achieves $t\equiv H^2v\pmod e$. At the [small primes](Dec27CRTargetSmall.lean) one takes $v=h^2$ for the special cases at seven and at divisors of $b$. The [simultaneous choice](Dec27CRTargetCombine.lean) leaves an arithmetic progression of parameters, giving the quadratic in $i$.

## Sextic and cubic simultaneously

For $\ell\equiv1\bmod12$, $\ell\nmid b$ and $a^3\equiv b\bmod\ell$, take $s^2\equiv3\bmod\ell$. Then $y=(1+s)a$ solves $S_b(y)\equiv0$ since $(1+s)^3=10+6s$. At every such root the derivative $6y^2(y^3-10b)$ and both $y^3+8b,y^3-b$ are units. [Lean verifies these facts and the prime-power lift](Dec27CRTargetSextic.lean). After [combining the lifts](Dec27CRTargetPower.lean), prescribe $S_b(k)\equiv ev\bmod e^2$ and $B_b(k)\equiv du\bmod d^2$.

There is an elementary source of arbitrarily large primes with these properties. Take a large factorial $t$, put $w=3b^2t^3$, $x=(1+w^2)^3$, and set $G=x^2-3w^2$. The identities
\[
\begin{aligned}
 G&=((1+w^2)^2)^3-b(3bt^2)^3,\\
 G&=(x-2)^2+w^2(3+2w^2)^2,\\
 4G&=(2x-3w^2)^2+3w^4(3+2w^2)^2
\end{aligned}
\]
hold over the integers. We have $G>1$ and $\gcd(G,w)=1$. Each prime factor $\ell$ is large by the choice of $t$. It cannot divide $3+2w^2$ since this would imply $64G\equiv289\bmod\ell$, contradicting $\ell>17$. The three identities now give a cube root of $b$ and square roots of $-1,-3$ modulo $\ell$. In particular $\ell\equiv1\bmod12$. [Lean proof](Dec27CRTargetSupply.lean).

This supplies integer inputs to the balanced divisor construction, with growing flexibility in norm transfers. It places no useful upper bound on the size of the quadratic relative to the prescribed factors. Matching the divisor to the sum of the two coordinates exactly is still required.
