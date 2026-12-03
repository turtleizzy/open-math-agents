# Primitive representations on a quadratic progression around any prescribed target

Fix $n\in\mathbb Z$, $n\not\equiv4,5\pmod9$. Take $d=-1$ for $n\equiv1,3,7\pmod9$ and $d=1$ otherwise. For any positive integers $M,H$ and any reduced class $r\bmod H$, there are
$$
 \gg_{n,M,H} Y^{1/3}/\log Y
$$
distinct positive $t\le Y$ in that class, squarefree with at most four prime factors and coprime to $6MH$, such that
$$
 n+108dM^2t^2 = X^3+Y_1^3+Z^3,\qquad X+Y_1=d .
$$
In particular the triple is primitive. This is a lower bound for actual integer representations in a quadratic family with prescribed constant term, progression and divisibility of the displacement. The represented target equals $n$ only at $t=0$, which the theorem does not supply.

For example, $n=7$, $M=1$, $t=1613\equiv3\pmod5$ prime give $9668^3-9669^3-82^3=7-108\cdot1613^2$. The sign for $n=7$ is $d=-1$. A separate simpler identity for an arbitrary integer $h$ is
$$
 (j+3)^3-j^3+z^3=h+(z^3+7-h)^2,\qquad 3j=z^3+2-h .
$$
It applies for every $z\equiv h+1\pmod3$. That identity gives no control of divisibility of its square parameter by an arbitrary prescribed modulus. [Pinned Lean local results, polynomial transfers and numerical example](PrescribedQuadraticNeighbors.lean)

## Integral local points on one fixed unit pair-sum plane

For any $m\equiv n\pmod9$, the plane $x^3+(d-x)^3+z^3=m$ has points in $\mathbb Z_p$ for **every** prime $p$. For $p\ge5$ this follows from the existing elementary fixed-pair-sum finite-field lemma and a simple Hensel lift because $d$ is a unit. At two the derivative in $x$ is odd. At three, a finite table for $m\bmod27$ gives $a,c$ with $3\nmid c$ and $c^3\equiv m-a^3-(d-a)^3\pmod{27}$. Strong Hensel lifts $c$. Both the all-place result and its application to $m=n+3d(6Mt_0)^2$ are kernel-checked. [Fixed-pair-sum finite-field theorem](PairSumFibers.lean) · [Unit-sum specialization](PrescribedQuadraticNeighbors.lean)

## Constructing the family

Choose an integer $t_0\equiv r\pmod H$ coprime to $6MH$ and nonzero. Write $T_0=6Mt_0$, and let $S$ consist of the primes dividing $6MH$. For $p\in S$ take a local solution $(x_p,z_p)$ of the unit pair-sum equation at $n+3dT_0^2$. Put $u_p=2T_0-(2x_p-d)$. By swapping the pair we may assume $u_p\ne0$: the two alternatives sum to $4T_0\ne0$. At $p=2$ it is odd. The rational function
$$
 G(u,z)=\frac{4z^3+d^3-4n+3du^2}{72dMu}
$$
is defined there and $G(u_p,z_p)=t_0$. Choose congruence neighborhoods in $\mathbb Z_p$ for $u,z$ so that $v_p(u)=v_p(u_p)$ and $G(u,z)\equiv t_0\pmod{p^{\max(1,v_p(H))}}$ throughout. These ensure both the required parameter residue and its unit condition at $S$.

Take a fresh prime $q\equiv1\pmod3$, $q>7$. For $u\ne0\bmod q$ the expression $(4n-d^3-3du^2)/4$ takes $(q-1)/2$ distinct values. The cubes including zero form a set of size $(q+2)/3<(q-1)/2$. Choose a unit $u_q$ giving a noncube. This will certify irreducibility of the parameter polynomial.

Let $D=\prod_{p\in S}p^{v_p(u_p)}$. Choose $u=\sigma D\ell$, $\sigma=\pm1$, with a prime $\ell\equiv2\pmod3$ outside $S\cup\{q\}$ avoiding $4n-d^3\ne0$. The neighborhoods require $\ell$ to belong to one unit class at each $p\in S$, after dividing out the prescribed valuations. Choose the sign so its required class at 3 is 2 modulo 3. The additional unit congruence $u\equiv u_q\pmod q$ is independent. CRT and Dirichlet's theorem give such a prime. In particular $u$ is odd.

At $\ell$, cubing is bijective and $4n-d^3$ is a unit, so $4z^3+d^3-4n$ has a nonzero simple root modulo $\ell$. Choose a lift modulo $\ell^2$ with valuation exactly one. The term $3du^2$ vanishes modulo $\ell^2$. Hence $G(u,z)$ is an $\ell$-adic unit in this class. Together with the $z$-neighborhoods at $S$, this gives an arithmetic progression $z=z_*+Lk$ with no primes in $L$ outside $S\cup\{\ell\}$. Increase its exponents, if needed, so $72dMu\mid L$. The polynomial
$$
 g(k)=G(u,z_*+Lk)
$$
is integral: the constant is integral at every denominator prime, and the nonconstant coefficients are integral by the choice of $L$. It takes unit values at every prime dividing $L$. At every other prime its leading coefficient is a unit and its degree is three; these primes exceed three, so none is a fixed prime divisor. Irreducibility over $\mathbb Q$ follows from the noncube modulo $q$: the cubic in $z$ has rational root only if $(4n-d^3-3du^2)/4$ is a rational cube. Since $q$ is odd and the indicated residue is a nonzero noncube, that is impossible. The rational affine change in $z$ and the constant multiplier preserve irreducibility. Choose the sign of $L$ to make the leading coefficient positive.

Booker and Browning's Theorem 1.1 and Table 1 now give $\gg X/\log X$ positive parameters $k\le X$ where $g(k)$ is squarefree with at most four prime factors. Their polynomial is fixed after $n,M,H,r$ are fixed. Monotonicity for large $k$ makes the values distinct, and $g(k)\ll X^3$. There are only finitely many reduced classes for fixed $H$, so the implicit constant can be made uniform in $r$. [Booker and Browning, *Square-free values of reducible polynomials*](https://arxiv.org/pdf/1511.00601)

Finally put $t=g(k)$, $T=6Mt$, $a=(d-u)/2$, $b=(d+u)/2$. These are integers. The defining cubic is precisely $3d(b-a)T=z^3+a^3+b^3-n$, and expansion gives
$$
 (T+a)^3+(-T+b)^3+z^3=n+3dT^2.
$$
The first two coordinates sum to $a+b=d$. This transfer, the identity $4(a^3+b^3)=(a+b)^3+3(a+b)(b-a)^2$, the local unit-sum theorem and the explicit example are in the Lean kernel. The CRT construction, Dirichlet step and Booker–Browning application are paper arguments.
