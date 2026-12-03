# Which targets have a rational section with a monomial coordinate?

For a nonzero rational number $n$, the following are equivalent.

1. There exist $m\ge1$, $b\in\mathbb Q^\times$ and $x,y\in\mathbb Q(t)$ with $x^3+y^3+(bt^m)^3=n$.
2. The class of $n$ in $\mathbb Q^\times/\mathbb Q^{\times3}$ is one of $1,2,100$.

Every admissible integer $n\equiv3,6\pmod9$ has $v_3(n)=1$, which excludes all three classes. Thus a rational identity with a free monomial coordinate cannot give ordinary triples on any of those levels. The result permits a rational fractional-linear change of the parameter. For example, $3=1^3+1^3+1^3$ is an isolated integral representation on an excluded level. At $n=0$, $(x,y)=(-bt^m,0)$ works for any $m,b$.

## Reduction to two primitive orders

Divide the coordinates by $b$, replacing $n$ by $n/b^3$. Write $N=3m$ and $C:s^3=n-t^N$. A rational section yields a nonconstant equivariant map $C\to E_*$ with $E_*:U^3+V^3=1$. In the pullback of a holomorphic differential the only possible orders for the rotation of $t$ are $2,3,6,12,30$. If every occupied order divides six, the map is unchanged by the sixth power of the rotation. Indeed the difference is constant and vanishes at $t=0$. It descends to degree $\gcd(m,2)$; composing if necessary with $t\mapsto t^2$ gives a degree-two section. The exact square-coordinate classification then gives cube class $1$ or $2$. [Rotation and inertia proof](monomial_coordinate_uniform_degree.md) · [Degree-two classification](square_coordinate_exact_sections.md)

If the pullback differential has an occupied order $q=12$ or $30$, the rational primitive-order projector gives an equivariant elliptic quotient of $C^{(q)}_n:s^3=n-T^q$. At every $\ell\nmid q$, good reduction of $C^{(q)}_1$ and the diagonal Kummer twist give $q\mid v_\ell(n)$. Multiplication of $n$ by a rational $q$th power changes variables by a rational scaling of $T,s$, so we can work with an integer of the form $\pm 2^a3^c$ for $q=12$, or $\pm2^a3^c5^d$ for $q=30$. The exponents can be chosen between $0$ and $q-1$. [Primitive-order projection and local twist](monomial_coordinate_uniform_degree.md)

## Reduction at split primes

Write $\alpha(T,s)=(\xi_qT,s)$, $\beta(T,s)=(T,\zeta_3s)$, with $\zeta_3=\xi_q^{q/3}$. On the Jacobian apply the rational projector onto primitive rotation order $q$ and invariants of $\gamma=\alpha^{q/3}\beta^{-1}$. The order projector is a rational linear combination of rotation-subgroup averages. The projector $(1+\gamma+\gamma^2)/3$ is also defined over $\mathbb Q$, since Galois sends $\gamma$ to $\gamma$ or $\gamma^{-1}$. On the selected holomorphic weights the primitive numerators are $i\equiv1\pmod3$ and the forms are $\omega_i=T^{i-1}dT/s^2$ with $0<i<2q/3$. Thus $\gamma$ fixes them. The cleared projector applied to the elliptic map has nonzero differential. Its image factor $A$ therefore has an $E_*$ quotient up to rational isogeny. For the other $\beta$ character, holomorphic forms are $T^{i-1}dT/s$ with $i<q/3$. Invariance requires $i\equiv2\pmod3$; for $q=12,30$ no such primitive $i$ occurs. The full list of holomorphic indices on $A$ is consequently

$$I_{12}=\{1,7\},\qquad I_{30}=\{1,7,13,19\}.$$

At $p\equiv1\pmod q$ with $p\nmid n$, both curves have good reduction and the rotations are defined over $\mathbb F_p$. The idempotents have denominators prime to $p$, so the same projector separates the factor on integral differentials and on reduction. Let $j=2(p-1)/3$, $k_i=(p-1)i/q$. On $\omega_i$ the Cartier eigenvalue is

$$c_i=(-1)^{k_i}{j\choose k_i}n^{j-k_i}\pmod p.$$

Indeed $\omega_i=s^{-2p}T^{i-1}(n-T^q)^j dT$. Applying Cartier retains precisely those monomials where the exponent is $p-1$ modulo $p$. The binomial index must equal $k_i$ modulo $p$, and $0\le k_i\le j<p$ makes that index unique. The retained monomial returns a multiple of the original form. On $E_*$ the same calculation with $q=3,i=1,n=1$ gives $c_E={j\choose(p-1)/3}$, since $(p-1)/3$ is even at our primes.

For each prime in the table $c_E\ne0$. Reduction preserves the elliptic isogeny factor, so the characteristic polynomial of its Frobenius divides that of $A$. Over $\mathbb F_p$ the mod-$p$ Frobenius polynomial of an abelian variety of dimension $g$ is $X^g$ times its Cartier characteristic polynomial. Equivalently use the Hasse–Witt operator, which is adjoint over the prime field. This congruence applies to the projector summand by functoriality, or by decomposing the Jacobian up to an isogeny of degree prime to $p$ using the idempotent and its complement. Therefore **at least one** $i\in I_q$ has $c_i=c_E$. The argument applies even at primes dividing the degree of an individual elliptic quotient map. [Achter and Howe, §§2.4–2.5](https://www.math.colostate.edu/~achter/math/hwcm0618.pdf)

| $q$ | $p$ | $j$ | $(-1)^{k_i}{j\choose k_i}$ for each $i\in I_q$ | $c_E$ | Forced $n^{(p-1)/3}$ |
| --- | --- | --- | --- | --- | --- |
| 12 | 13 | 8 | 5 | 5 | 1 |
| 12 | 37 | 24 | 11 | 11 | 1 |
| 30 | 31 | 20 | 11 | 27 | 25 |
| 30 | 61 | 40 | 48 | 60 | 47 |
| 30 | 181 | 120 | 26 | 174 | 132 |

Each prime in the table is good for the normalized $n$ of its order. All values in the last column follow by testing the displayed eigenvalue equality in $\mathbb F_p$. The signs in $n$ disappear under the cubic characters. Testing the exponents of $2,3$ modulo three in the first two fields forces $(a,c)\equiv(0,0)\bmod3$. Testing $2,3,5$ in the final three fields forces $(a,c,d)\equiv(2,0,2)\bmod3$. This gives cube class $1$ at order 12 and cube class $100$ at order 30. Lean checks the factorial/binomial identity, every coefficient and eigenvalue implication in the table, and both joint exponent tests by kernel evaluation. [Lean arithmetic certificate](MonomialSectionCartier.lean)

## Existence in the three classes

For cube class $1$, take $n=c^3$ and $(x,y,z)=(c,-t,t)$. For cube class $2$, the identity $(-6+t^3/6)^3+(-6-t^3/6)^3+t^6=-432$ suffices since $-432=2(-6)^3$. The degree-ten construction at $n_0=80^5=100\cdot320^3$ supplies cube class $100$. Rescaling every coordinate by a nonzero rational gives all targets in each class. [Square-coordinate identities](SquareCoordinateExactSections.lean) · [Degree-ten construction](monomial_order_thirty_section.md)

There is also a direct polynomial certificate of existence at $100$. Put $v=50t^3$, $s=5v^2$, $d=2v(1-s^5)$. The degree-12 and degree-20 polynomials $J,K$ in the certificate satisfy
$$
 K^2=(1+s+s^2+s^3+s^4)J^3+
       3125s(s-1)^2(s^2-1)^6(s^4+13s^3-3s^2+13s+1)^6.
$$
They result from adding the four conjugate points of the degree-ten construction on the short model before applying the degree-three isogeny. This polynomial identity directly gives homogeneous coordinates $A,B,H$ with $B^2=A^3+16d^2H^6$. The isogeny and inverse Fermat coordinates give rational functions $a,b$ with $a^3+b^3=d$. The relevant denominator polynomial takes value $-7680$ at zero, so is nonzero in the rational-function field. Then $(a/t,b/t,31250000t^{10})$ has cube sum $100$. Lean proves this existential statement directly over $\mathbb Q(t)$, as well as sufficiency for all three cube classes and their exclusion by $v_3$ at the hard integer levels. [Polynomial certificate and rational-function theorem](MonomialHundredSection.lean) · [Sufficiency and valuation](MonomialCubeClasses.lean)

The necessity argument uses written mathematics on Jacobians, good reduction and elliptic quotients. Its finite arithmetic has kernel proofs. The conjecture about integer triples at every admissible level remains open.
