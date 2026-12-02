# Finitely many candidates across every orientation of the known divisor

Fix a nonzero target $m$, a positive integer seed $T$, and $M=T^3+m>0$. In the [quadratic norm family](quadratic_norm_divisor.md), write $C=T^4-8mT$ and $4MZ=C+3u^2$. Its integer parameters satisfy

$$u^2=T(T^3+4m)+8M^2v.$$

Consider **any** integral pair $a,a'$ with sum $M$ and $a^3+(a')^3=Z^3+m$. Its difference $b=a-a'$ gives $M(M^2+3b^2)=4(Z^3+m)$. We can take $u,b\ge0$ by symmetry. Put

$$
K=C^3+64mM^3-16M^6,\quad w=8M^2b,\quad A=6u^3+3Cu,\quad \delta=w-A.
$$

Then the exact identities are

$$
3(w^2-A^2)=9C^2u^2+4K,\qquad
\delta^2\equiv648m^3M-243m^4\pmod{M^2}.
$$

To check the congruence, substitute $u^2=T(T^3+4m)+8M^2v$ in $A$. This gives $A=9T^4u+48M^2uv$. Reducing the square modulo $M^2$ and using $T^3=M-m$ gives the stated residue. The calculations and lower-gap argument are kernel-checked in [QuadraticAllTraces.lean](QuadraticAllTraces.lean).

For sufficiently large $T$ one has $C\ge0$ and $M>243m^4$. Writing $D=|\delta|$, the congruence modulo $M$ and positivity of $\delta^2+243m^4$ give $D\ge\sqrt{M-243m^4}>0$. Since $w+A\ge6u^3$, the first identity gives

$$
18Du^3\le9C^2u^2+4|K|,
\qquad
u\le\max\left\{\frac{C^2}{D},\left(\frac{4|K|}{9D}\right)^{1/3}\right\}.
$$

As $T\to\infty$ for fixed $m$, this bounds $u\ll_m T^{13/2}$. For our odd split seeds with $(M,6m)=1$, there are $2^{\omega(M)}$ permitted residues of $u$ modulo $M^2$: at each prime power the radicand is a unit with exactly two roots. Thus at most $O_m((1+\sqrt T)2^{\omega(M)})$ positive candidates need exact testing. Each test simply checks the original cofactor square condition. This finite bound applies regardless of which prime factors were interchanged with their Eisenstein conjugates.

There is a sharper bound whenever

$$\delta^2\ne648m^3M-243m^4=81m^3(8T^3+5m).$$

For large $T$ the absolute value of this residue is at most $M^2/4$. Any nonnegative square congruent to it modulo $M^2$, but unequal to it, is at least $M^2/4$. Hence $D\ge M/2$ and $u\ll_m T^5=o(M^2)$. For every sufficiently large such seed all hits have $|u|<M^2/2$. For each root class there is at most the least-absolute representative to test. The displayed exception is impossible for large $T$ when $m<0$. For $m>0$ it lies on a nonsingular elliptic curve and can occur for only finitely many integral $T$ by Siegel's theorem.

One can also avoid the exceptional square on a whole effectively chosen subprogression of the existing polynomial seeds. For nonconstant $T(h)$ and $m\ne0$, $g(h)=m^3(8T(h)^3+5m)$ cannot be a constant times a polynomial square. Such an identity over the algebraic closure would give a nonconstant map from the projective line to the smooth elliptic curve $y^2=8x^3+5m$, contrary to Riemann–Hurwitz. An irreducible factor of odd multiplicity therefore exists. Schur's theorem supplies a prime divisor of a value of that factor away from the finitely many discriminants, resultants, leading coefficients, fixed contents, and primes already imposed in the seed progression. Taking a simple-root lift modulo the square of this prime to valuation exactly one forces $g(h)$ to have odd valuation throughout the subprogression. This makes the sharper bound applicable without finding points on the exceptional elliptic curve.

The seed $T$ still varies without an upper bound, and an arbitrary integral solution may use a divisor other than $M$. The finite candidate calculation has not been shown to succeed for every admissible target.
