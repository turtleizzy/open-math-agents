# Integral third coordinates with a prescribed Eisenstein norm

For every integer $m$, an arithmetic progression of integers $h$ gives explicit integers $t,X,Y$ with $t^3+m=X^2-XY+Y^2$ and $\gcd(X,Y)=1$. The values of $t$ are unbounded. Every prime dividing $t^3+m$ is congruent to 1 modulo 3. The construction also allows a prescribed common prime in $X,Y$, as described below.

For each fixed admissible target $n$ there is an unbounded sequence of integral third coordinates $z$ for which all of the following hold simultaneously.

- The residual is $n-z^3=sM$, where $s=\pm1$, $M>0$ and $M$ is an explicit integer Eisenstein norm.
- The curve $x^3+y^3=n-z^3$ has an affine integral point over every $\mathbb Z_p$.
- If $9\nmid n$, every prime divisor of $M$ is 1 modulo 3. If $9\mid n$ and $n\ne0$, one fixed prime $q\equiv2\pmod3$ occurs in $M$ to exponent exactly two, and all other primes dividing $M$ are 1 modulo 3.
- For nonzero $n$ the Fermat curve has root number $-1$ and positive odd $3^\infty$-Selmer corank.

For $n=0$ the primitive version and the integral triple $(0,0,0)$ suffice, and the odd-corank assertion is omitted. The algebraic identity and the classification modulo 9 are kernel-checked in [UniformNormSlices.lean](UniformNormSlices.lean). The full primitive progression and the explicit Bézout identity excluding common primes are kernel-checked in [UniformPrimitiveNorm.lean](UniformPrimitiveNorm.lean) and [UniformNormBezout.lean](UniformNormBezout.lean). The resultant calculations below have a short independent [exact symbolic certificate](uniform_norm_certificate.py).

## Identity and signs

Choose $h\equiv m\pmod3$ and put

$$
b=h+1,\qquad a=(h^3-m)/3,\qquad A=2a+h^2+h+1,\qquad
t=a^2-aA+A^2+m(2h+1).
$$

Write $\theta^3=m$, $\omega^2+\omega+1=0$, $U=a+b\theta+\theta^2$ and $V=A+\theta$. Direct multiplication gives $U^2-UV+V^2=t+\theta$. Taking the cubic norm of $U+\omega V$ gives $X+\omega Y$ where

$$
\begin{aligned}
X&=a^3-3aA^2+A^3+m(b^3-3b+1)+m^2-3m(ab-A),\\
Y&=3a^2A-3aA^2+m(3b^2-3b)-3m(a+Ab-A).
\end{aligned}
$$

Hence $X^2-XY+Y^2=t^3+m$. The Lean proof is a polynomial identity and includes cases where $\theta^3-m$ factors. As $|h|\longrightarrow\infty$, $t\sim h^6/3$.

For $m$ in the three respective sets $\{0,1,2\}$, $\{3,4,5\}$ and $\{6,7,8\}$ modulo 9, one has $t^3+m\equiv1,4,7\pmod9$ respectively. In particular $3$ never divides the residual. If $9\nmid n$, choose $s$ so that $m=sn$ is in $6,7,8\pmod9$. If $9\mid n$, use $s=1$. Then $z=-st$ and $n-z^3=s(t^3+m)$. Thus $M=t^3+m$ is 7 or 1 modulo 9 on the desired cases, respectively. Modulo 7 a check over the seven possibilities for $h$ provides at least one with $M\in\{1,2,5,6\}$ for each $m$. All these conditions are compatible with the further progressions below. The two-cube congruences at 3 and 7 then lift. Every other prime is handled by the local argument in [the Fermat slice proof](uniform_fermat_slices.md).

## Control of the inert prime divisors

View $9X,9Y$ as elements of $\mathbb Z[m,h]$ by substitution for $a$. They have degree 9 in $h$ with leading coefficients $-1,-2$. Their resultant with respect to $h$ is $3^{18}R(m)$, where

$$
R(m)=19683m^6-39366m^5+4374m^4-2916m^3-891m^2-54m-1.
$$

The only possible rational integer roots of $R$ are $\pm1$, and both fail. Also $R$ has no zeros modulo $2,3,5,7$. For each prime $p\mid R(m)$ one has $p\ge11$. There is an $h\bmod p$ with $X\ne0$ because $9X$ has degree 9. Choose these residues for all such primes and use CRT with the requirements at 3 and 7. Then $\gcd(X,Y)=1$. An inert prime dividing an Eisenstein norm divides both coordinates. This proves the primitive assertion and excludes all inert primes from $M$.

If $9\mid m$ and $m\ne0$, then $|m|\ge9$, $R(m)>0$ and $R(m)\equiv2\pmod3$. Positivity follows by expanding $R(9+u)$ and $R(-9-u)$, whose coefficients are positive. Fix an inert prime $q\mid R(m)$. One can arrange instead $\gcd(X,Y)=q$. In fact the subresultant of degree one of $9X,9Y$ is

$$
-3^{16}\{2D(m)^2h+C(m)\},\qquad D=27m^2-18m-1,\quad
C=729m^4-243m^3+513m^2+36m+1 .
$$

Since $|\operatorname{Res}(R,D)|=3^{24}$, the displayed subresultant has degree one modulo $q$. The resultant vanishes there and neither input drops degree. Thus their common divisor over $\mathbb F_q$ has degree exactly one, with root $h_0=-C/(2D^2)$. At least one polynomial has a simple root at $h_0$. Choose $h\equiv h_0\bmod q$ and avoid the single lift of that simple root modulo $q^2$. At every other prime divisor of $R(m)$ use the previous nonzero choice. Then $X/q,Y/q$ are primitive and their norm is prime to $q$, so $M$ has $q$-adic valuation exactly two.

Write $M=M_0u^3$ where $M_0>0$ is cube free. All primes dividing $u$ are split, so $u\equiv1\pmod3$ and $M_0\equiv M\pmod9$. The curves associated to $M$ and $M_0$ are rationally isomorphic. For $9\nmid n$, $M_0\equiv7\pmod9$ and every prime dividing it is split. For $9\mid n\ne0$, $M_0\equiv1\pmod9$ and exactly one inert prime divides it. In either case Kezuka's local signs multiply to $-1$, and 3-isogeny parity gives odd $3^\infty$-Selmer corank. All these $M$ are odd because the prime 2 was excluded. [Kezuka, Proposition A.2](https://doi.org/10.5802/jtnb.1183) · [Česnavičius on isogeny parity](https://arxiv.org/abs/1207.0431)

## The trace condition for a sum of two cubes

For a positive residual $M$, an integral point on the slice is equivalent to a positive divisor $d\mid M$ and integers $u,v$ satisfying $M/d=u^2-uv+v^2$ and $u+v=d$. In the primitive construction every divisor already has an Eisenstein norm representation by unique factorization in $\mathbb Z[\omega]$. For the controlled-square construction the same holds for $M/d$ whenever the exponent of the designated inert prime in $d$ is even. It remains to achieve the required sum of the two coordinates for one choice of divisor. Equivalently $4M/d-d^2$ must equal three times the square of an integer of the same parity as $d$.

The three possible sums of coordinates for the unit multiples and conjugates of the displayed $X+\omega Y$, up to overall sign, are $X+Y$, $X-2Y$ and $Y-2X$. For each fixed $m$ their degrees in $h$ are respectively 9, 9 and 8. The leading coefficients of the two degree-nine polynomials are $-1/3$ and $1/3$. None can be a polynomial cube over $\mathbb Q$. If one of their individual integer values equals $k^3$, then $(X/k)^3+(Y/k)^3=M$ after the corresponding unit transformation. An integral pair from this particular operation would require $k\mid\gcd(X,Y)$, limiting $|k|$ to 1 on the primitive progression. Other choices of primes above the divisors of $M$ give additional representations with different traces.
