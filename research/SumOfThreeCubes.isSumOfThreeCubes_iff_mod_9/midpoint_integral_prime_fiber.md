# When all three endpoints can be integral at the direction prime

Fix a sufficiently large prime $q$, a direction $V=(a,b,c)$ with $q\nmid abc$ and $F(V)=qg$ for $g$ a $q$-adic unit. For a nonzero $n\in\mathbb Z_q$, an ordinary line in this direction has three distinct $\mathbb Z_q$-integral points on $F=n$ if and only if
$$
v_q(n)=1\quad\text{or}\quad v_q(n)\ge3 .
$$
All three can be primitive over $\mathbb Z_q$ exactly when $v_q(n)=1$. For levels of valuation zero or two, every line with two distinct integral points has a third point of exact denominator valuation one. The existence proof at valuation one uses the Hasse bound for a smooth cubic over the residue field. Lean checks the polarity, the divided evaluation identity and the polynomial for the three reduced roots. [Local identities](MidpointIntegralPrimeFiber.lean) · [Two integral points on every local level](finite_midpoint_directions.md)

Write the three parameters as $0,h,s$ from an integral endpoint $R$. Since $V$ is primitive over $\mathbb Z_q$, integrality of all three endpoints gives $h,s\in\mathbb Z_q$. Factoring the restriction of the cubic gives
$$
 F(R+tV)-n=qg\,t(t-h)(t-s).
$$
Comparison of the linear and quadratic terms modulo $q$ gives $A(R,V)=A(V,R)=0$. Since $abc\ne0$ and $F(V)=0$ in the residue field, the two polar equations force $R=rV$ there. For instance $U=cR_1-aR_3$, $W=cR_2-bR_3$ satisfy $a^2U+b^2W=0$ and $aU^2+bW^2=0$. Eliminating $W$ gives $ac^3U^2=0$, hence $U=W=0$. In particular $q\mid n$.

Lift $r$ and write $R=rV+qZ$. Evaluating at $-r$ and dividing by $q$ gives
$$
 q^2F(Z)-n/q=g(-r)(-r-h)(-r-s).
$$
If $q^2\mid n$, then at least one of the three factors on the right vanishes modulo $q$. Its endpoint has every entry divisible by $q$, which forces $q^3\mid n$. This proves necessity. When $q^3\mid n$, take a local pair on level $n/q^3$ with third point of denominator $q$, and multiply the entire configuration by $q$. The three resulting points are distinct and integral.

For $n=qN$ with $N$ a unit, work in $\mathbb F_q$. Choose three distinct nonzero scalars $\xi,\eta,\zeta$ with pairwise product sum zero and total product $N/g$. Their reciprocals have sum zero and product $g/N$. They come from the smooth cubic $uv(-u-v)=(g/N)w^3$ in $\mathbb P^2$: at $w\ne0$ put $w=1$. The cubic is smooth for $q>3$, including at its three distinct points at infinity; only boundedly many points have repeated reciprocals. The Hasse bound gives a usable point uniformly for large $q$.

Lift $\xi$ to $\mathbb Z_q$ and put $R=\xi V+qZ$. Set $3A(V,Z)\equiv-g(\xi+\eta+\zeta)\bmod q$. Then
$$
 F(R)/q\equiv g\xi^3+3\xi^2A(V,Z)=N\bmod q.
$$
A coordinate derivative in $Z$ of $F(R)/q$ is $3(\xi V_i+qZ_i)^2$, a unit, so we can reach $F(R)=n$ exactly. The polynomial $(F(R+tV)-n)/q$ has coefficients in $\mathbb Z_q$, with reduction $g t(t+\xi-\eta)(t+\xi-\zeta)$. Its simple roots lift. The three reduced endpoints are nonzero multiples of $V$. Finally, for any two local integral endpoints the third parameter is $-3A(V,R)/(qg)-h$, with pole of order at most one. This gives the exact pole assertion at valuations zero and two.
