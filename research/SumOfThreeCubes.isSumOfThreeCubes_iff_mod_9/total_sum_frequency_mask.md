# A nonnegative signed contribution outside a prescribed frequency sublattice

Fix an admissible nonzero $n$ and choose a nonzero multiplier $\ell$ from the [everywhere local progression](total_sum_local_progression.md). For any arbitrarily large prime $g\nmid1890n\ell$, a single additional prime $q$ and a pair of residues can be chosen so that the signed contribution of **all** Fourier indices outside $g\mathbb Z^2$ is nonnegative on every selected plane $S=\ell d$. The index set has density $1-g^{-2}$. This applies after restricting the first coordinate to a single class modulo $q$. The zero frequency belongs to the complementary sublattice.

## A prime that excludes every nearby shifted target

Choose an arbitrarily large prime $q\equiv1\bmod 8\prod_{p\le g} p$ prime to $6n\ell g$. Quadratic reciprocity makes every nonzero integer $|j|\le g$ a nonzero square modulo $q$, including negative $j$. On the smooth projective diagonal cubic $a^3+2b^3=n$ over $\mathbb F_q$ choose an affine point $(a,b)$ with
$$
 \frac{6b(a+2b)}{\ell g}\text{ a nonsquare},\qquad a^2\ne b^2 .
$$
To verify availability, the function on the left has three simple zeros from $b=0$ and three from $a+2b=0$ over the algebraic closure. They are distinct and the functions have only double poles at infinity. The double cover defined by its square root is geometrically connected, smooth after normalization, and of genus four by Riemann–Hurwitz. Comparing its Hasse–Weil bound with that of the smooth genus-one base gives $q/2+O(\sqrt q)$ usable nonsquare values counted with their base points. The equality $a^2=b^2$ removes at most six affine points. This argument uses Dirichlet's theorem only to choose $q$ in the fixed progression.

Take $d=gk$ squarefree, coprime to $6nq$, with
$$
 d\equiv1\pmod{1890},\qquad \ell d\equiv a+2b\pmod q.
$$
These are nonzero compatible progressions for $k$. We can further choose $k\equiv1\pmod g$ and avoid all remaining bad primes. They admit infinitely many squarefree $k$ of positive density by Möbius summation in a coprime progression.

Restrict integer $x\equiv a\pmod q$ and use the centered real window $|F_S(x,y)-n|<d/2$. If $F_S(x,y)\equiv n\pmod k$, write $F_S(x,y)=n+jk$, where $|j|<g/2$. Modulo $q$ this gives
$$
 6b(y-b)^2=jk .
$$
If $j\ne0$, it is a nonzero square modulo $q$, while $6bk$ is a nonsquare. This is impossible. Hence even the relaxed congruence modulo $k$ implies $F_S(x,y)=n$. The central residue $(a,b,b)$ is smooth for the equation with $S$ fixed, since the partial derivative in $x$ is $3(a^2-b^2)\ne0$. This produces a $\mathbb Z_q$ point respecting the first-coordinate restriction. At all other primes the restriction is vacuous locally and the previous $S$-progression applies. [Kernel-checked square obstruction and recovery](TotalSumFrequencyMask.lean)

## Exact Fourier sign

Write $x=a+q u$, using an integer lift of $a$. For each $m\mid d$ put
$$
 E^{a,q}_m=\{(u,y)\bmod m:-3(a+qu)y(a+qu+y)\equiv n\pmod m\}.
$$
This is the inverse image of the previous $E_m$ under an invertible affine change, and factors under CRT. Periodize on the unit two-torus the nonnegative weight
$$
 w(a/d+qv_1,v_2)\,\psi\!\left(d^2G(a/d+qv_1,v_2)-n/d\right).
$$
Let its coefficients be $b^{a,q}_d(h)$, and let $S^{a,q}_d(h)$ be the positive-exponent exponential sum over $E^{a,q}_d$. Then $T_d=\sum_h b^{a,q}_d(h)S^{a,q}_d(h)$ is the smooth count of exact integral solutions specified above. For each individual $d$ the series is absolutely convergent. Projection onto characters trivial on the $g$-component of CRT gives
$$
 \sum_{h\in g\mathbb Z^2} b^{a,q}_d(h)S^{a,q}_d(h)
 =\frac{|E_g|}{g^2}
  \sum_{\substack{(u,y)\bmod d\\(u,y)\bmod k\in E^{a,q}_k}}
       W_d(u/d,y/d).
$$
Indeed summing an unrestricted CRT $g$-component contributes $g^2$ or zero to a character according as $g\mid h_1,h_2$ or otherwise. On those characters the sum over its restricted component contributes $|E_g|$. The relaxed sum on the right equals $T_d$ by the single-prime obstruction and nonnegativity of the periodized weight. Thus
$$
 \operatorname{Re}\sum_{h\notin g\mathbb Z^2}b^{a,q}_d(h)S^{a,q}_d(h)
 =\left(1-\frac{|E_g|}{g^2}\right)T_d\ge0.
$$
The finite averaging identity underlying this sign is kernel-checked. The invocation of Fourier inversion, the prime supply and the genus-four count are paper arguments. [Finite averaging identity](TotalSumFrequencyMask.lean)

The remaining sum is exactly $|E_g|T_d/g^2$. Strict positivity of that sum remains equivalent to existence in the chosen window. There is an important geometric cost: the physical frequencies of index $(gu,gv)$ are $(gu/q,gv)$ in the original real coordinates. Thus the large divisor thins the second frequency direction, while its auxiliary congruence makes the first frequency spacing finer. The result supplies an exact one-sided estimate for the complement, without asserting a positive lower bound for the remaining sublattice.

## Size of the remaining physical lattice

There is an elementary lower bound on the loss for this one-prime construction. If every signed integer $0<|j|\le g$ is a nonzero square modulo $q$, take a nonsquare $u$. The $(g+1)^2$ residues $i+uj$, $0\le i,j\le g$, are distinct: a collision with different $j$ expresses $u$ as a quotient of two nonzero signed squares, and a collision with equal $j$ has equal $i$. Thus $q\ge(g+1)^2$. The physical frequency lattice has covolume $g^2/q<1$, despite the exact nonnegativity on most indices in the transformed coordinates.

A similar limit applies if one fixes a class of $x$ at several odd primes and uses arbitrary quadratic discriminants rather than a double root. Let $M$ be their squarefree product. At any relevant prime the discriminant for shifted level $j$ has the form $A_p j+B_p$, $A_p\ne0$; a prime with $A_p=0$ cannot exclude a shift while admitting the central square. By CRT choose $c\equiv B_p/A_p\pmod p$ and set $\eta_p=(A_p/p)$. The nonnegative product
$$
 V(j)=\prod_{p\mid M}\left(1+\eta_p\left(\frac{j+c}{p}\right)\right)
$$
vanishes exactly when at least one local discriminant is a nonsquare. If it vanishes on a complete interval of $H$ consecutive shifts, expand the product and apply the Burgess short character-sum bound to each nontrivial squarefree divisor $e\mid M$. The product of local Legendre symbols has conductor $e$. For each fixed integer $r\ge2$ and $\epsilon>0$ this gives
$$
 H\ll_{r,\epsilon}2^{\omega(M)}H^{1-1/r} M^{(r+1)/(4r^2)+\epsilon}.
$$
When the interval is longer than $e$, remove complete periods first. Since $2^{\omega(M)}=M^{o(1)}$, any such mask satisfies $H\ll_\delta M^{1/4+\delta}$ for every $\delta>0$. Thus several squarefree quadratic tests cannot cover a window of order $g$ at a modulus $M\ll g^2$, either. This is a bound for one fixed class of the constrained coordinate. It does not estimate cancellation between a union of many selected classes. [Burgess, On Character Sums and L-Series II](https://doi.org/10.1112/plms/s3-13.1.524)
