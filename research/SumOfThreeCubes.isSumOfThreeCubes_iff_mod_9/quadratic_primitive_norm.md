# A quadratic progression of primitive Eisenstein norm residuals

Fix an admissible integer $n$. There are an integer sign $s$ and integer polynomials $Z,X,Y$ with $\deg Z=2$ and $\max(\deg X,\deg Y)=3$ such that

$$
Z(k)^3+sn=X(k)^2-X(k)Y(k)+Y(k)^2,\qquad \gcd(X(k),Y(k))=1
$$

for every integer $k$. The third coordinate $z=-sZ(k)$ gives a slice $x^3+y^3=n-z^3$ with integral affine points over every $\mathbb Z_p$. Every prime factor of $Z(k)^3+sn$ is 1 modulo 3. For $9\nmid n$ this curve has root number $-1$ and odd $3^\infty$-Selmer corank. The polynomial progression yields $\gg_n B^{1/2}$ distinct third coordinates of absolute value at most $B$. For $n=0$, take $Z(k)=N(1+3k\omega)$ and $X(k)+Y(k)\omega=(1+3k\omega)^3$. The two conjugate linear elements have no common prime ideal above a split prime, and their norm is a unit at 3. Their cubes therefore give primitive coordinates. Every such slice has an integral point.

## Base norm and quadratic substitution

Put $m=sn$ with the sign from [the primitive norm construction](uniform_primitive_norm.md). For $m\ne0$, the construction gives arbitrarily large $T$ with $M=T^3+m>0$ a primitive norm, odd, prime to $3m$, and a unit in the classes $\{\pm1,\pm2\}$ modulo 7. To arrange coprimality with $m$, require $h=0\bmod p$ at any further $p\mid m$, which gives $T=1\bmod p$ and is compatible with the earlier conditions. At all such primes the resultant from that construction is $-1\bmod p$. The chosen $M$ has only split prime factors and $M\equiv7$ or $1\bmod9$, according as $9\nmid n$ or $9\mid n$.

Let $\eta\in\mathbb Z[\omega]$ be an element of norm $M$ for which exactly one of $\pi,\bar\pi$ divides $\eta$ at each split rational prime $p\mid M$. Put $\theta^3=m$ and define

$$
H=2\theta^2-2T\theta-T^2,\quad C=T^4-8mT,\quad
Z=\frac{C+3u^2}{4M},\qquad
\Phi=\frac{P(u\sqrt{-3})}{(2\eta)^3},
$$

where $P(w)$ is the cubic norm of $w+H$,

$$
P(w)=w^3-3T^2w^2+3T(T^3+4m)w-T^6-20mT^3+8m^2 .
$$

The identity $H^2=C+4M\theta$ gives $N(\Phi)=Z^3+m$ by transitivity of norms. Equivalently this is an identity of rational polynomials, valid if $x^3-m$ factors as well. The form $Z$ is quadratic, and $\Phi$ has degree three. The cleared identity, the cubic-root identity and the complete local tables at 3 and 7 are kernel-checked in [QuadraticNormSlices.lean](QuadraticNormSlices.lean).

## Integral coefficients and primitive values

At $2$ take $u$ odd if $T$ is odd, and $u\equiv0\bmod4$ if $T$ is even. Then $4\mid C+3u^2$ and $H+u\sqrt{-3}$ is divisible by 2 in the integral cubic algebra over $\mathbb Z[\omega]$, so $8\mid P(u\sqrt{-3})$. The first choice gives $Z$ odd and $m$ even, while the second gives $Z$ even and $m$ odd. Thus $Z^3+m$ is odd.

Let $p^e\parallel M$, let $\pi^e\parallel\eta$, and use the embedding $\omega\mapsto\omega_p$ into $\mathbb Z_p$ corresponding to $\pi$. Since $(p,3m)=1$ and $p\equiv1\bmod3$, the three roots of $\theta^3=m$ are distinct in $\mathbb Z_p$. Let $\theta_0\equiv-T\bmod p$. The factor $H(\theta_0)+u\sqrt{-3}_p$ has a simple linear zero as a function of $u$. Choose $u\bmod p^{3e+1}$ to make its valuation exactly $3e$. At $\theta_0$ one has $H\equiv3T^2\bmod p$. At the other two roots, congruent to $-T\omega_p,-T\omega_p^2$, one has $H\equiv-3T^2\bmod p$. Both other factors of $P(u\sqrt{-3}_p)$ are therefore units. Consequently $\Phi$ is integral above $\pi$ and is a unit there. At $\bar\pi$ the denominator $(2\eta)^3$ is a unit. The identity $C+3u^2=H(\theta_0)^2+3u^2-4M\theta_0$ gives $p^e\mid C+3u^2$, so $Z$ is integral as well.

For primes outside $6mM$, the two cubics $P(u\sqrt{-3})$ and $P(-u\sqrt{-3})$ have no common root over the algebraic closure unless $p\mid P(0)$. Indeed a common root would give $H(\theta_i)=-H(\theta_j)$ for two cubic roots, and $H(\theta_i)^2-H(\theta_j)^2=4M(\theta_i-\theta_j)$. The roots would coincide and then $H(\theta_i)=u=0$. At the finitely many prime divisors of $P(0)$ outside $6mM$, it suffices to require $u\ne0\bmod p$. The integer $P(0)$ is nonzero for large $T$. If $p\mid m$ with $p\nmid6M$, the sole geometric root reduces to $\theta=0$ and $H(0)=-T^2$ is a unit, hence there is no common root there either. In particular the coordinates of $\Phi=X+Y\omega$ have no common prime divisor outside the other places explicitly treated here.

Modulo 3 the numerator and denominator give $Z\equiv T$ since $4MZ\equiv T^4+mT=TM$. Hence $Z^3+m\equiv M\bmod9$, a unit. Modulo 7 there is some $u$ making $Z^3+m\in\{1,2,5,6\}$ for each pair $m,T$ with $T^3+m$ already in those four classes. This is a finite field computation. If $7\mid P(0)$, the same choice is compatible with primitivity because $Z^3+m$ is a unit at 7. The usual local two-cube conditions now give integral points over every $\mathbb Z_p$. See [the local proof](uniform_fermat_slices.md).

Choose $u$ in a single arithmetic progression satisfying these conditions by CRT. Enlarge the positive period to a multiple of $8M^3$. All three polynomials after the substitution $u=u_0+Lk$ have integer coefficients because their rational coefficients before substitution have denominators dividing $8M^3$, and their constant terms are integral by the preceding checks. Their primitive norm values are prime only at split primes. For $9\nmid n$, the cube-free part stays 7 modulo 9 and Kezuka's root signs give $-1$. For $9\mid n$, this primitive quadratic family has root number $+1$ for the nontrivial twists, while the earlier degree-six progression admits a controlled inert square and root number $-1$.

## What would give a three-cube solution

For any divisor $d$ of $Z^3+m$, one must find an Eisenstein norm representation of $(Z^3+m)/d$ whose two coordinates sum to $d$. Every positive divisor already has norm representations on this primitive progression. The exact trace remains an independent integer condition. The displayed cubic pair supplies one such orientation for $d=1$. Its three traces up to overall sign are rational linear combinations of

$$
A(u)=9T^2u^2-T^6-20mT^3+8m^2,\qquad
B(u)=-3u^3+3T(T^3+4m)u.
$$

For $T^3>4|m|$ none of these linear combinations can be the cube of a nonconstant rational polynomial. In a combination $\alpha A+\beta B$ with $\beta\ne0$, equality to a cube forces $(1+3(\alpha/\beta)^2)T^3=-4m$ by comparing the cubic, quadratic, and linear coefficients. If $\beta=0$, the degree is two. These coefficient comparisons concern a generic identity and allow individual integer values or alternative norm representations to have the desired trace.
