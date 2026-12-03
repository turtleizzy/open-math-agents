# A one-sided Fourier test for an integral triple at a fixed target

Fix a nonzero integer $n$. The zero target has the zero triple. There is an effectively selectable infinite sequence of distinct positive moduli $d$, one integer $z_d$ per modulus, and integers $H_d\ge2$ such that
$$
 -3d<z_d<-2d,\qquad z_d^3\equiv n\pmod d,\qquad
 H_d/d\longrightarrow0,\qquad \sum_d 1/H_d=\infty.
$$
The following test can certify an integral triple at this particular $n$. Define the real phase
$$
 W_d=\frac d2+\frac d6\sqrt{-12(z_d/d)^3-3}.
$$
The phase formula is independent of $n$. The selection of residues and moduli uses $n$. At each modulus let $c_h(H_d)$ be the explicit rational Fourier coefficients given below. For any finite set $J$ from the sequence it suffices that
$$
 2\sum_{d\in J}\sum_{h=1}^{2H_d-1} c_h(H_d)\cos(2\pi h W_d)
       \ ≥\ -\frac12\sum_{d\in J}\frac1{H_d}.
$$
One rounds $W_d$ to the nearest integer for each $d$ in the test and evaluates the three cubes to recover the witness. The test uses only frequencies $h=o(d)$ along the sequence. It requires a lower bound on a signed sum for one finite set. No estimate establishing that inequality for arbitrary admissible $n$ is known here.

Booker and Sutherland instead test a discriminant for being a square, using the same cubic-root progression. Browning and Wilsch identify the conjectural logarithmic growth of the fixed-level count. Their fixed-level result remains a heuristic. Wang obtains almost-all representability conditional on analytic hypotheses, allowing any prescribed individual target to lie in the exceptional set. An equidistribution theorem for the residues $r/d$ against a fixed interval, such as Hooley's theorem, does not estimate the phases $hW_d$ in this criterion. [Booker and Sutherland, §2](https://arxiv.org/abs/2007.01209) · [Browning and Wilsch, Heuristic 5.2](https://doi.org/10.1007/s00029-025-01074-1) · [Wang, sums of cubes and the Ratios Conjectures](https://arxiv.org/abs/2108.03398) · [Hooley, distribution of roots](https://doi.org/10.1112/S0025579300003466)

## Removing nearby false values

Write $F_d(x,z)=x^3+(d-x)^3+z^3$. If $z^3\equiv n\bmod d$, every integral value of $F_d(x,z)$ equals $n+jd$ for an integer $j$. Choose an integer $K\ge1$. We can exclude all $j$ with $0<|j|\le K$ beforehand. For each such $j$ choose a fresh prime $\ell\equiv5\bmod12$ not dividing $12j$. There are residues $z_j,t_j$ modulo $\ell$, with $t_j\ne0$, such that
$$
 t_j^2=12(n-z_j^3)-3,\qquad t_j^2+12j\text{ is a nonsquare}.
$$
Here is an elementary existence proof. In the prime field $-1$ is square. Put $a=12j\ne0$. If $a$ is square and $t^2+a$ is square for every nonzero $t$, the entire set of squares is stable under adding $a$. Its nonempty additive orbit would be the whole field. If $a$ is nonsquare, then $-a$ is nonsquare, so the nonzero squares under the same assumption form a nonempty set stable under adding $a$ and avoiding zero. Both alternatives contradict transitivity. Having chosen $t_j$, solve for $z_j$ since cubing is bijective at these primes. [Lean proof of the local exclusion](AngularRootLocalSieve.lean)

By CRT take $d\equiv1\bmod L$ and $z\equiv z_0\bmod L$, with $L$ the product of these primes and $z_0\equiv z_j$ at the prime assigned to $j$. At that prime the equation $F_d(x,z)=n+jd$ would imply
$$
 (6x-3)^2=12(n-z_j^3)-3+12j,
$$
which is impossible. The central discriminant is a nonzero square at every new prime. Thus its two roots in $x$ are simple there.

For $-3d<z<-2d$, $W=W_d$ is a real zero of $F_d(x,z)$ and $|2W-d|\le 6d$. The exact difference at $x=W+e$ is $3de(2W-d+e)$. If $|n|\le d$, $1\le K\le d$ and $|e|\le K/(40d)$, then $|F_d(x,z)|<Kd$ and $|F_d(x,z)-n|<(K+1)d$. An integer $x$ satisfying that bound necessarily gives $F_d(x,z)=n$. Both the real bound and the integer implication have Lean proofs. [Certified transfer and a numerical control](AngularRootTransfer.lean)

## A root in the same real sector

Take $g(T)=(LT+z_0)^3-n$. Choose $k$ with $2^{-k}<1/(10L)$ and distinct primes $p_i>20kL$, coprime to $6nL$, where $g$ has three distinct roots. For $n\ne0$ such primes split completely in the splitting field of $T^3-n$, so Chebotarev suffices. Infinitude alone also follows from Schur's theorem applied to the minimal polynomial of an integral primitive element of that Galois field. Outside finitely many primes a root gives residue degree one, hence complete splitting. The target $n=0$ has an immediate integer solution and can be discarded throughout.

Set $A=\prod p_i$. At $p_i$ select two roots with difference $b_i\ne0$. A change between the roots alters the normalized CRT residue modulo $A$ by $b_i(A/p_i)^{-1}/p_i$ modulo one, where the inverse is taken modulo $p_i$. Choose a unit $c\bmod A$ so that the representative of $c b_i(A/p_i)^{-1}$ modulo $p_i$ is the nearest integer to $p_i 2^{-i}$ for $1\le i\le k$. The representative is nonzero because $p_i$ can additionally be taken greater than $2^{k+1}$. All choices are independent by CRT. The resulting set of normalized $c$ times the roots of $g\bmod A$ contains a translate of a perturbation of the entire grid $j/2^k$. The error of each point is at most $\sum_i1/(2p_i)<1/(40L)$ in the circle metric. Every interval of length $1/L$ therefore meets this set and every translate of it.

Take arbitrarily large primes $q$ in the reduced progression
$$
 q^{-1}\equiv c\bmod A,\qquad q\equiv A^{-1}\bmod L,\qquad q\equiv2\bmod3 .
$$
For $d=Aq$, the polynomial $g$ has a unique root $r_q$ modulo $q$. All roots modulo $d$ take the form $r_q+q t$ with $t\equiv c(r_A-r_q)\bmod A$ for a root $r_A$ modulo $A$. Their normalized fractions are precisely a translate of the normalized $c$ times the roots modulo $A$. Hence some integer $r$ with $g(r)\equiv0\bmod d$ lies in the open interval
$$
 (-3d-z_0)/(Ld)<r/d<(-2d-z_0)/(Ld).
$$
The selected $z=Lr+z_0$ then satisfies all angular and finite conditions. Use the least such $z$ to make the selection deterministic. The reciprocal sum of these $q$ diverges by the prime number theorem in arithmetic progressions, or by Dirichlet's logarithmic-density theorem. This construction uses only complete splitting, CRT, and a prime progression. It does not assume angular equidistribution of the moving prime root.

One may additionally impose fixed $z\bmod M$ and an arbitrary invertible $d\bmod M$ by choosing the auxiliary sieve primes and the grid primes away from $M$, incorporating $M$ in the congruences and the interval length. If $3\mid M$, append to $A$ an extra prime $s\equiv2\bmod3$ with its unique root of $g$ if the sign of $A\bmod3$ needs changing for compatibility with $q\equiv2\bmod3$. When using this variant $g$ uses the full modulus of $z$. For example at $n\equiv-3\bmod9$ every representation has $d\equiv1\bmod3$, which can be imposed in this way. No assumption of a positive frequency of integer solutions for any selected congruence is needed for the sufficient test.

For each $K=1,2,\ldots$ choose a disjoint block of the resulting $d$, starting above the last modulus of the previous block and above $K+|n|$. Put $H_d=\lceil40d/K\rceil$. Each fixed stage has divergent reciprocal mass, so a finite block with $\sum_d 1/H_d\ge1$ exists and is effectively enumerable. The concatenation has the four properties at the beginning.

## A finite Fourier minorant

Put $e(t)=\exp(2\pi i t)$ and use
$$
 B_H(t)=H^{-2}\left|\sum_{j=0}^{H-1}e(jt)\right|^2,
 \qquad P_H(t)=(1-H^2\sin^2(\pi t)/4) B_H(t)^2 .
$$
One has $P_H\le1$, and $P_H(t)>0$ implies $\|t\|<1/H$ since $|\sin(\pi t)|\ge2\|t\|$. The latter implication on a centered representative is checked in Lean. Write $a_j=(H-|j|)_+/H^2$, define $b_j=\sum_i a_i a_{j-i}$, and set
$$
 c_j=b_j+\frac{H^2}{16}(b_{j-1}-2b_j+b_{j+1}).
$$
These rational coefficients vanish for $|j|>2H-1$ and give the Fourier series of $P_H$. The constant coefficient of $B_H^2$ is $\sum a_j^2=(2H^2+1)/(3H^3)$. The constant of $\sin^2(\pi t) B_H^2$ is $\tfrac14\sum (a_j-a_{j-1})^2=1/(2H^3)$. Therefore
$$
 c_0=\frac{13}{24H}+\frac1{3H^3}>\frac1{2H}.
$$
Under the signed bound in the statement, $\sum_{d\in J}P_{H_d}(W_d)>0$. Some summand is positive, so rounding produces the desired integer triple by the exclusion step. A sequence of disjoint finite sets passing the test yields distinct triples because their pair sums differ. The finite triangular sums for the constant coefficient have Lean proofs. Their identification with the Fourier coefficients, together with the CRT and prime-distribution argument, is a paper proof.

For a finite positive check without auxiliary exclusions, take $n=-253$, $d=1811$, $z=-5100$, $H=40d$. Here $z\equiv333\bmod d$ and $333^3\equiv-253\bmod d$. With $x=5819$, $m=6x-3d$, the integer comparisons
$$
 (Hm-3)^2 d < H^2(-12z^3-3d^3)<(Hm+3)^2 d
$$
give $0<|W_d-x|<1/(2H)$. In fact $P_H(W_d)>1/100$. Indeed $H|W_d-x|<1/2$ gives $B_H(W_d)≥(2/\pi)^2$ and $1-H^2\sin^2(\pi W_d)/4≥1-\pi^2/16$. Using $\pi<22/7$ gives the stated lower bound. As $c_0<1/H$, the nonconstant contribution at this single modulus is positive. This control uses the direct unsieved gap: $|n|<d/4$ and $|W_d-x|<1/(40d)$ imply $|F_d(x,z)-n|<d$. The resulting triple is $(5819,-4008,-5100)$. The comparison and cube identity are checked in Lean. This modulus can be prepended to the constructed sequence at this target, and its one-term set satisfies the stated signed test.


## Unconditional individual targets from a Pell equation

An independent positive criterion comes from a rational line with two real irrational boundary directions. If $25n^2-6u^2=1$ has an integer $u$, then
$$
 (-n-u)^3+(-n+u)^3+(3n)^3=n.
$$
This is a single integer square test for a supplied $n$. The targets it covers include $1,97,9505,931393,\ldots$. Start at $(n,u)=(1,2)$ and iterate $(n,u)\mapsto(49n+24u,100n+49u)$. The map preserves the displayed Pell equation and increases both coordinates. The cube identity, the invariant for every iterate, and the period-seven reduction of the recurrence modulo thirteen are checked in Lean. [Pell identity and recurrence](AngularRootTransfer.lean)

These targets include an infinite pairwise coprime set of noncubes. Put $X_j+Y_j\sqrt6=(5+2\sqrt6)^j$. At odd $j$ one has $5\mid X_j$, either by reduction modulo five or by the recurrence. The above targets at iteration $k$ are $X_{2k+1}/5$. For positive odd coprime $r,s$ one has $\gcd(X_r,X_s)=5$. Indeed each $X_j$ is odd. Modulo the common odd divisor $g$, the norm-one unit $\epsilon=5+2\sqrt6$ in $(\mathbb Z/g)[\sqrt6]$ satisfies $\epsilon^{2r}=\epsilon^{2s}=-1$, since $\epsilon^r+\epsilon^{-r}=2X_r$, and likewise at $s$. Take integers $a,b$ with $ar+bs=1$; $a+b$ is odd. This gives $\epsilon^2=-1$, hence $10=\epsilon+\epsilon^{-1}=0$ in that ring. Thus $g\mid5$. The two factors $X_r/5,X_s/5$ are coprime.

Choose arbitrarily many pairwise coprime indices $j\equiv3\bmod14$, using CRT to choose each successive index to be one modulo the product of its predecessors. These indices are all coprime to fourteen. For every such $j$, $j=2k+1$ with $k\equiv1\bmod7$. The recurrence modulo thirteen gives $X_j/5\equiv97\equiv6\bmod13$, a noncube residue. Each represented target is primitive in the sense that the three integers in its displayed representation are jointly coprime. Indeed $n$ is odd, $u$ is even, and $\gcd(n,u)=1$ follows from the Pell equation. An odd common prime of the first two entries would divide both $n$ and $u$. In particular these examples lie in infinitely many different cube classes. The index coprimality argument is a paper proof; no result on squarefree values of a Pell sequence is being assumed.
