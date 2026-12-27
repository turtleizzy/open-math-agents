# Soluble slopes and reciprocal rational points at the same level

This note uses the notation of the [primitive binary theorem](Dec27Reciprocal.md). The three existence assertions below do not identify the two slopes. The last assertion says exactly how close they can be made.

Fix any integer noncube $n\not\equiv4,5\bmod9$, and a finite set of primes $S$. For all sufficiently large $B$, at least $\gg_{n,S} B/\log B$ integers $z$ with $B/3<|z|\le B/2$ have the following properties. Write $d=n-z^3$ and $D=|d|$.

* $D$ is squarefree with at most four prime divisors, all $\ge B^{1/4}$ and outside $S$.
* The two elliptic curves $\alpha^3+\beta^3=d$ and $\gamma^3+\eta^3=d^2$ have ranks in $\{1,3,5\}$, using the external input below.
* For **every** coprime pair $a,c$ with $3\mid a$, the equation
$$ u^3+dv^3=n(da^3-c^3) \tag{1} $$
has integral points over every $\mathbb Z_p$.
* Fix any rational point $(\alpha,\beta)$ on the first affine curve and any finite set of primes $T$ containing 3. There are infinitely many primitive $a:c$ with $3\mid a$, $ac\ne0$ and primitive **integer** solutions of (1) with $da^3-c^3\mid au+cv$, for which $\alpha:\gamma$ from rational points on the second curve approximates $a:c$ to arbitrary simultaneous precision at $T$ and over $\mathbb R$. The approximating rational slopes can be taken distinct, with $3$ dividing their primitive numerators. Consequently all of them also have the local property above.

The sieve, the passage to ranks and the approximation argument are on paper. The all-prime theorem and the integer solution for arbitrarily divisible $a$ are in Lean.

## One progression for both curves

For $n\equiv0,1,2,3\bmod9$ respectively, require $z^3\equiv1,-1,1,1\bmod9$. For the negative classes reverse signs. Choose the sign of $z$ separately so that for large $|z|$ we have $D\equiv 7$ or $8\bmod9$. At 7, when $n\equiv0$, take $z^3\equiv1$. For $n\equiv1,2,3\bmod7$ take respectively $z^3\equiv-1,0,1$. Reverse signs for $n\equiv-1,-2,-3$. This gives $d\equiv\pm2$ for $7\nmid n$. Choose $z$ opposite in parity to $n$, and avoid all remaining primes of $n$ in $z$ by CRT. In particular $(z,d)=1$.

The [weighted sieve](Dec26WeightedCubeShift.md) applies to this progression, with the primes of $n$ included in $S$. Its squarefree and lower-bound conclusions supply the first assertion. Write $w=\omega(D)$ and let $r$ count distinct primes of $D$ that are $2\bmod3$. When $D\equiv7\bmod9$, $r$ is even and $w=4$ implies $r\ge2$. When $D\equiv8\bmod9$, $r$ is odd and $w=4$ implies a prime divisor outside $\{\pm1\}\bmod9$.

For $\lambda=D,D^2$ both twists are cube-free with the same $r,w$. Passing from $d$ to $D$ changes at most the signs of the two coordinates. By the [isogeny sequence and Satgé ratio](https://arxiv.org/pdf/2110.05521#page=12), the finite 3-Selmer dimension is at most
$$ 2a_\lambda-r+\mathbf1_{\lambda\equiv\pm1\bmod9}-1, $$
where $a_\lambda$ is the source isogeny Selmer dimension. The Kummer classes are supported at the $w$ primes dividing $\lambda$, so $a_\lambda\le w$. Here $7^2\equiv4$ and $8^2\equiv1\bmod9$. In the latter case the same [local Kummer exclusion](Dec26WeightedCubeShift.md) applies also to $D^2$ since it is a unit cube at three. Thus $a_\lambda\le w-1$ in that case when $w=4$. This gives the bound five for both twists. Their [signs](Dec26IntegerCoordinateBSD.md) are both negative, as the sign depends only on $r$ and membership in $\{\pm1\}\bmod9$ in this range. The rank conclusion uses parity and [the external finiteness and Selmer corank result](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/386.md). That external result is not part of this repository's axiom audit.

## Integral local points of (1)

The [Lean theorem](Dec27ReciprocalLocal.lean) uses only $(d,z)=1$, $n=z^3+d$, $(a,c)=1$, $3\mid a$ and two small-prime hypotheses. At 3 the progression ensures $n-d=z^3\equiv\pm1\bmod9$, and $da^3-c^3\equiv\pm1\bmod9$. At 7 we have $7\mid n$ or $d$ a noncube modulo 7. For $p\mid d$, lift $z$ to a cube root of $n$ and scale $(-c,a)$.

For $p\nmid3d$ with $d$ a noncube modulo $p$, the target in (1) is nonzero modulo $p$. Put $m=(p-1)/3$. The [polynomial](Dec27ReciprocalColor.lean)
$$ (X^m-1)((X+1)^m-1)((X+1)^m-X^m) $$
is nonzero with degree $\le p-1$. It vanishes at $0,-1$. Thus there are consecutive elements of the two distinct nontrivial cubic classes. This gives the missing class of $u^3+dv^3$ by dividing or multiplying by a cube and using negation. The details are [in Lean](Dec27ReciprocalFinite.lean). The [lifting proof](Dec27ReciprocalTame.lean) handles the cube coefficient case and the exceptional primes. This gives local points of the binary equation before imposing the two divisibilities for the output.

## Approximation after fixing an integer solution

Use the point $O=[1:-1:0]$ as identity on the second elliptic curve $E$. Pick an infinite-order $P\in E(\mathbb Q)$. The closure of its multiples in $\prod_{p\in T}E(\mathbb Q_p)$ contains a product of neighborhoods of $O$. Here is the argument, including bad reduction primes.

At $O$ the rational coordinate $u=1/\gamma$ is a local parameter, by the equation $1+(\eta/\gamma)^3=d^2u^3$. Near $u=0$ the group law and inverse have convergent power series over $\mathbb Q_p$ with linear terms $u+v$ and $-u$. This follows from implicit expansion of the simple root $-1$ and regularity of the group operations. After shrinking and rescaling the parameter, the resulting chart on $\mathbb Z_p$ has all nonlinear coefficients in $p^2\mathbb Z_p$. Indeed scaling by $p^b$ adds $(j-1)b$ to the valuation at total degree $j$ and convergence bounds its original negative part linearly. The chart gives an open subgroup. Its subgroups with parameter in $p^k\mathbb Z_p$ have successive indices $p$, by reducing the group law modulo $p^{k+1}$. Multiplication by $p$ raises the valuation of any nonzero parameter by exactly one, including at 2.

Compactness allows a common positive multiple $P'$ in all these subgroups at depth zero. If its scaled parameter has valuation $k_p$, it generates the cyclic quotient of the depth-$k_p$ subgroup by the depth-$(k_p+j)$ subgroup for every $j>0$, by the valuation calculation. The CRT on the integer multiplier gives simultaneous density in the depth-$k_p$ subgroups. At the real place the curve is connected since the affine part is the graph of a continuous cube root and the unique real point at infinity lies in its closure. Its compact connected one-dimensional real group is a circle. In every residue progression of the multiplier the real multiples are still dense, since $P'$ has infinite order.

Take $m$ divisible by sufficiently high powers of all primes in $T$. The [global binary theorem](Dec27ReciprocalGlobal.lean) gives $nm\mid a$ and $(a,c)=1$. Thus $a/(\alpha c)$ is arbitrarily small at all these primes, since $\alpha\ne0$. The local targets with $\gamma_*=\alpha c/a$ on the branches through $O$ belong to the open subgroups just constructed. At the real place simply solve for the real cube root $\eta_*$. Fix this primitive slope and its integer solution. The density argument now gives the required simultaneous approximation by rational $\gamma$ to **any** accuracy. Each fixed $\gamma$ has at most one real companion, so distinct multiples can avoid any finite list of slopes. Increasing the divisibility of $m$ gives infinitely many original slopes as well.

One can therefore satisfy the equality of slopes to any finite local precision. An actual rational equality, together with the two output divisibilities of the [finite test](Dec27Reciprocal.md), is open.
