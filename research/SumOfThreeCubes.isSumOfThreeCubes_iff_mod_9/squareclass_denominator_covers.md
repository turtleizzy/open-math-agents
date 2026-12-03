# A single prime to odd order and every other denominator prime to order two

Fix an admissible nonzero integer $n$, a reduced class $r\bmod M$, and a finite set of excluded primes. There are infinitely many primes $p\equiv r\pmod M$ outside that set with the following property. For **each** $j\ge0$ and each further finite exclusion set, the same level $n$ has rational triples of exact denominator
$$
 p^{2j+1} S^2
$$
in all three coordinates, with $S$ squarefree, prime to $p$, and supported outside both exclusion sets. If the requested set includes $p$ the exclusion applies to $S$. For each fixed choice there are $\gg Z^{1/3}$ distinct such positive $S\le Z$. The normalized rational curve giving them keeps $p$ in the denominator at **every rational parameter** that gives an affine point. Even when the level has an integral solution, this degree-four parameter map cannot remove its chosen prime. The prime inputs here come from the fixed-form prime theorem. Alternatively the uniform prime-or-semiprime theorem supplies a squarefree anchor $a$ with at most two prime factors at polynomial height. The construction below prescribes positive odd exponents independently at all primes of $a$. The size thresholds for the subsequent squarefree sextic values may depend on the resulting cover. [Prime values on the surface](prime_progressions_uniform.md) · [Bounded almost-prime inputs](uniform_semiprime_denominators.md) · [Lean algebra and numerical example](CubicSquareDenominatorCover.lean)

## A quartic map that doubles the new valuations

Use the cubic pencil $(N_1,N_2,N_3,F)$ with $\sum N_i^3=n F^3$, irreducible $F$ and all three nonzero projective resultants. Choose a primitive parameter of positive prime value $a=p$, or of squarefree value $a$ with all prime factors greater than $3$ and outside the prime divisors of the discriminant and resultants. All three numerator values are units at each prime of $a$. Complete this primitive parameter to the first column of an integral unimodular matrix, so it becomes $(1,0)$. Write the transformed denominator as $aX^3+bX^2Y+cXY^2+dY^3$. For each $p\mid a$, the root $(1:0)$ modulo $p$ is simple, hence $p\nmid b$, and the other two roots are distinct, hence $p\nmid c^2-4bd$.

Put $C=ac$, $D=a^2d$ and $f(x,y)=x^3+bx^2y+Cxy^2+Dy^3$. Define
$$
\begin{aligned}
 U &=x^4-2C x^2y^2-8Dxy^3+(C^2-4bD)y^4,\\
 V &=4y f(x,y),\\
 G &=x^6+2bx^5y+5Cx^4y^2+20Dx^3y^3+5(4bD-C^2)x^2y^4\\
   &\qquad +(8b^2D-2bC^2-4CD)xy^5+(4bCD-C^3-8D^2)y^6 .
\end{aligned}
$$
Then $F(U,aV)=a f(U,V)=aG^2$ identically. This is duplication on the $x$-coordinate line of $w^2=f(x,1)$. The displayed map and its properties can also be verified entirely by polynomial arithmetic. It has no base point over characteristic zero or away from $2a\operatorname{disc}(F)$. At $y=0$ one has $U=x^4$. At a finite root of $f(x,1)$, the value of $U(x,1)$ equals $f_x(x,1)^2$. The sextic $G$ is separable over characteristic zero. At a hypothetical common root of $G,G_x$, one would have $V\ne0$, while
$$
 2V G_x-12 f_x(x,1)G=4(3U^2+2bUV+C V^2)
$$
at $y=1$. Hence $U/V$ would be a multiple root of $f$. Also $G(1,0)=1$. These identities and the exclusion of multiple roots are kernel checked. [Formal identities](CubicSquareDenominatorCover.lean)

At every good prime $\ell\nmid a$ of the forms and resultants, a primitive $(x,y)$ with $\ell\mid G$ maps to a nonzero projective pole of $F$. All $N_i(U,aV)$ are units by the resultants, so that the exact denominator valuation there is $2v_\ell(G)$ in each coordinate.

## Why all the old primes survive this cover

Fix $p\mid a$, put $a=pe$, and take primitive integer parameters $x,y$. When $p\nmid x$, the pair $(U,aV)$ reduces to $(x^4,0)$, and all three numerators are units. The identity gives exact exponent $1+2v_p(G)$ in the denominator. When $x=pz$, the pair $(U,aV)$ is divisible by $p^2$. After dividing both coordinates by $p^2$, its residue is
$$
 \big(e^2(c^2-4bd)y^4,0\big)
$$
with first coordinate a unit. The polynomial $G(pz,y)$ is divisible by $p^3$. Because the original forms are cubic, the normalized denominator becomes $a(G(pz,y)/p^3)^2$ and the three normalized numerators are units at $p$. Its exact valuation is again positive and odd. These two cases cover every rational parameter. [Local scaling identities](CubicSquareDenominatorCover.lean)

At any $p\mid a$ the residue of $G(x,1)$ is $x^5(x+2b)$, with simple unit root $-2b$. Thus we can require $v_p(G)=j_p$ for any prescribed $j_p\ge1$, with $x,y$ units at $p$, by Hensel lifting and choosing one digit away from the lift to the next power. For $j_p=0$ the endpoint $(1,0)$ suffices. At all other exceptional or excluded primes also use that endpoint, where $G=1$.

## Squarefree values with the exact prescribed exponents

Let $h=\prod_{p\mid a}p^{j_p}$. Let $K$ be $h$ times the product of all primes dividing $a$, $2\operatorname{disc}(F)$, the numerator resultants and the exclusion lists. Choose a primitive integer pair $(x_0,y_0)$ in the indicated local projective neighborhoods modulo $K$. Concretely take $y_0$ to be the product of the primes where the endpoint is required, and choose $x_0$ to be one modulo those primes and to have the required ratio to $y_0$ to precision $p^{j_p+1}$ at the others. Complete it to a unimodular matrix with second column $(x_1,y_1)$. The binary sextic
$$
 J(s,t)=G(x_0s+Kx_1t,y_0s+Ky_1t)/h
$$
has integral coefficients, nonzero discriminant and no fixed prime-square divisor. Indeed at every prime of $K$ its leading coefficient $G(x_0,y_0)/h$ is a unit. Elsewhere the linear substitution is invertible and $G(1,0)=1$.

The squarefree-values theorem gives $\gg Z^{1/3}$ distinct nonzero squarefree absolute values $|J(s,t)|\le Z$. Any such specialization has $p\nmid s$ for all $p\mid K$, because the coefficient of $s^{6-i}t^i$ in $J$ is divisible by $p^i$ for $i\ge1$. If $p\mid s$, then $p^6\mid J$. In particular $|J|$ is prime to $K$, and the specialized $(x,y)$ has all the required local directions. Away from $K$ it is primitive because a common prime divisor would give a sixth power in $J$. At primes of $a$ the normalization uses the unit-$x$ case above. At other primes of $K$ the endpoint gives $p\nmid F(U,aV)$. Every remaining prime of $J$ occurs to exponent exactly two, with the three numerators units. Consequently all three individual denominators are exactly $a h^2 |J|^2$. Counting absolute values can lose at most a factor two. [Stewart and Xiao, Theorem 1.1](https://ems.press/journals/rmi/articles/17090)

## An exact example at 57

At the integral point $(1,-2,4)$ use the tangent directions $(-4u-16v,u,v)$. The denominator cubic after dividing its common constant is $21u^3+256u^2v+1024uv^2+1365v^3$. The parameter $(-2,1)$ yields $(-307,-466,752)/173$, with all three fractions reduced. After the unimodular change $(u,v)=(-2X-Y,X)$, the coefficients are $(173,-252,130,-21)$. Using $(x,y)=(1,1)$ in the quartic map gives the three numerators
$$
 (251495135530547268380380613,\ -255951866722029212546315746,\ 101757509177601570599719472)
$$
and the common denominator $173(49103\cdot5999563)^2$. Lean verifies their cube sum, the three coprimalities and the primality of the displayed factors. The level already has the integral point used to find the tangent. Clearing the surviving prime on an arbitrary prescribed level requires a different argument. [Numerical certificate](CubicSquareDenominatorCover.lean)
