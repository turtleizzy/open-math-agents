# Signed prime fibers with an integral third coordinate

Fix $A>0$. For all but $O_A(X/(\log X)^A)$ admissible integers $|n|\le X$, at least
$$
 \gg \frac{X^{1/3}}{(\log X)(\log\log X)^2}
$$
distinct integers $z$, with $|z|\ll X^{1/3}$, have these properties. The residual $n-z^3$ is a signed prime $\pm p$ with $p\equiv7,8\pmod9$. The smooth projective curve $x^3+y^3=n-z^3$ has rational Mordell–Weil rank one, and its affine equation has integral local points at every finite prime. In particular all these $z$ have two rational companions. The underlying rank and distribution results are external paper theorems. The local selector and algebraic transfer are in [SylvesterIntegralCoordinate.lean](SylvesterIntegralCoordinate.lean).

## Prescribing the sign and residue classes

By negation suffice to treat $1\le n\le X$. Choose $s=\pm1$ and $0\le b<126$ so that, for all $m$, the polynomial
$$
 F_n(m)=sn+(126m+b)^3
$$
is odd, belongs to $\{7,8\}$ modulo nine, and belongs to $\{1,2,5,6\}$ modulo seven. For $n\bmod9\in\{1,2,3\}$ take $s=-1$, and otherwise take $s=1$. Then $sn\bmod9$ is $0,6,7$ or $8$, to which one can add $-1,1,0$ or $0$ respectively. These are cubes. Modulo seven the cubes are $0,\pm1$, and every class can reach one of $\pm1,\pm2$ by their addition. Set the parity last by CRT. This uses finitely many fixed $(s,b)$, independent of $X$.

For any prime value $p=F_n(m)$ take $z=-s(126m+b)$. Then $n-z^3=sp$. The published preprints on Sylvester's conjecture give nonzero rational companions for $p$ and rank one in these classes. Negating both companions gives the signed result. Local integral solubility also follows for every value of $F_n$, regardless of primality, from the project's [checked two-cube local theorem](FixedCoordinateLocal.lean). [Burungale–Tian, Theorems 1.1–1.2 and the descent table](https://arxiv.org/pdf/2609.14893) · [Yin, Theorem 1.1](https://arxiv.org/abs/2605.25917)

For each prescribed noncube $n$, $F_n$ is irreducible over $\mathbb Q$ because its cubic has a rational root only if $-sn$ is an integer cube. This is invariant under an invertible rational affine change of variable. There is no fixed prime divisor. The primes $2,3,7$ are excluded by the chosen classes, and at every other prime the leading coefficient is a unit and a nonzero cubic has at most three roots. The polynomial has positive leading coefficient. Thus failure to have even a single integral third coordinate with rational companions forces an explicitly specified irreducible Bunyakovsky-admissible cubic to take **no positive prime value**. A positive prime value suffices without any conjecture. Bunyakovsky's conjecture would give infinitely many such coordinates for each noncube target. A cube target itself has an integral representation. This leaves the requirement that the two companions both be integral.

## Averaging with the constant term as the only variable

Use the November 2026 corrected version of Matthiesen–Teräväinen–Wang, Corollary 1.4, with $k=1$, $d=3$ and the fixed polynomial $P(m)=s(126m+b)^3$. This has the required nonzero degree. Their von Mangoldt function is even on $\mathbb Z$ (footnote 1). Thus it counts $F_n(m)=|n+P(m)|$ when $126m+b>X^{1/3}$. Here and below all constants are uniform over the finite set of pairs $(s,b)$. [Matthiesen–Teräväinen–Wang, Corollary 1.4](https://arxiv.org/pdf/2405.12190)

Write $N=\lceil X^{1/3}\rceil$. Apply the corollary at $T=N$ and $2N$ with the same large error exponent, so both estimates apply throughout $1\le n\le X$ except for $O_A(X/(\log X)^A)$ integers. For $L_T=(\log T)^B$, with the same fixed $B$, it gives
$$
 T^{-1}\sum_{m\le T}\Lambda(n+P(m)) = S_n(L_T)+ O_A((\log T)^{-A-3}),\qquad
 S_n(L)=\prod_{q\le L}\frac{1-\rho_n(q)/q}{1-1/q},
$$
where $\rho_n(q)$ counts the roots of $n+P$ modulo $q$. For the selected classes $\rho_n(2)=\rho_n(3)=\rho_n(7)=0$, and $\rho_n(q)\le3$ everywhere else. Mertens' product estimate and the summable quadratic tails imply $S_n(L)\gg (\log L)^{-2}$, uniformly in $n$. The ratio $S_n(L_{2N})/S_n(L_N)=1+O_B(1/\log N)$ follows by bounding the sum of reciprocals on this short multiplicative interval even by the sum over all integers there. Subtracting the two estimates leaves total weight $\gg N/(\log\log N)^2$ on $N<m\le2N$, where $F_n(m)>0$ in both sign cases.

All the counted absolute values are $O(X)$. There are $O(X^{1/2}\log X)$ prime powers of exponent at least two up to that bound. For each $m$ and each such power at most two shifts $n$ can meet it, so at most $O(X^{5/6}\log X)$ shifts admit any such term on the dyadic $m$ interval. Absorb these in the exceptional set; then each counted term is an actual prime with weight $O(\log X)$. The map from $m$ to $z$ is injective. This proves the count, also with relative density one in every fixed progression that contains admissible targets with positive relative density.

## Integer companions on the same prime fiber

For $p>3$ prime, an integer solution of $p=x^3+y^3$ forces $x+y=1$. Indeed $x^2-xy+y^2$ is positive, so $x+y\in\{1,p\}$. If $x+y=p$ then $x^2-xy+y^2=((x+y)^2+3(x-y)^2)/4\ge p^2/4>1$, a contradiction. Hence precisely the primes of the form $3t^2-3t+1$ admit an integer pair. In particular no prime $8\bmod9$ does. For $|z|\ll X^{1/3}$ and $|n|\le X$ there are only $O(X^{5/6})$ different targets $n=z^3\pm(3t^2-3t+1)$, since $t=O(X^{1/2})$. Thus for almost all admissible $n$, **each** of the many rank-one locally integral prime fibers just constructed has no integral pair, even if the companions may have arbitrary height. This exact factorization explains the limit of the signed-prime route at the natural height scale. It places no restriction on integral triples off these prime fibers or at larger $z$.
