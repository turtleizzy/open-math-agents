# Opposite three-isogeny Selmer imbalances on every prescribed level

Fix a nonzero integer \(n\). Vary the integer total \(S\equiv n\bmod3\) and omit the singular planes. Put \(u=2S,\ K=(S^3-n)/3,\ L=9n-S^3=u^3-27K\). Let \(\phi:E\longrightarrow E'\) be the quotient of the sum-plane curve by its three boundary points and \(\widehat\phi\) its dual. Define
\[
 d(S)=\dim_{\mathbb F_3}\mathrm{Sel}_{\phi}(E)
       -\dim_{\mathbb F_3}\mathrm{Sel}_{\widehat\phi}(E').
\]
On every fixed arithmetic progression of these totals, \(d(S)\) is unbounded in both directions. In particular, for **each prescribed admissible** \(n\ne0\) and each \(r\), there are infinitely many everywhere-integrally-soluble sum planes on which the first group has dimension at least \(r\), and infinitely many such planes on which the second has dimension at least \(r\). These are assertions about individual fixed targets. The two groups here are finite isogeny Selmer groups, whose elements may come from Tate–Shafarevich groups. [Everywhere integral local progressions](total_sum_local_progression.md)

One direction is typical. In any such progression, in natural density as \(S\to+\infty\),
\[
 \frac{d(S)}{\log\log S}\ \longrightarrow\
 -\tfrac12+\mathbf1_{9n\in\mathbb Q^{\times3}}-\mathbf1_{n\in\mathbb Q^{\times3}}.
\]
Thus for the noncube levels outside \(3\mathbb Q^{\times3}\), the dual group typically exceeds the first group in dimension by \((1/2+o(1))\log\log S\). On any density-positive subsequence of bounded Mordell–Weil rank, the three-torsion in \(\Sha(E')\) must then grow without bound in density there.

## The exact contribution away from the fixed primes

The marked model is \(E:y^2+uxy+Ky=x^3\). Vélu's quotient is
\[
 E':y^2+uxy+Ky=x^3-5uKx-K(u^3+7K).
\]
Their discriminants are \(K^3L, KL^3\). If \(p\nmid6n\) divides either \(K\) or \(L\), it divides just one and is prime to \(u\). The two models then have unit fourth invariants and multiplicative reduction. At \(p\mid K\) it is split. At \(p\mid L\) it is split exactly for \(p\equiv1\bmod3\). Split multiplicative Tamagawa numbers are the valuations of the discriminants and the nonsplit ones depend only on their parity. The local ratio is therefore \(1/3\) at \(p\mid K\), is \(3\) at split \(p\mid L\), and is one otherwise. This holds with arbitrary exponents of those primes. [Vélu's quotient formula](https://aghitza.github.io/publications/translation-velu.pdf) · [Split reduction on both divisors](nonzero_total_rank_density.md) · [Lean discriminant and common-prime identities](TotalIsogenySelmerRatio.lean)

Cassels' isogeny formula now gives
\[
 d(S)=\#\{p\mid L:p\nmid6n,\ p\equiv1\bmod3\}
      -\#\{p\mid K:p\nmid6n\}+O_n(1).
\]
The rational kernel contributes a fixed dimension one, and the real contribution is fixed. The finitely many other local terms are uniformly bounded, since the local cokernel injects into \(H^1(\mathbb Q_p,\mathbb Z/3)\) and the kernel has order three. For instance, on the locally soluble total class \(S\equiv1380\bmod1890\) at \(n=42\), the product outside \(6n\) is \(1/81\) at \(S=116670\) and \(27\) at \(S=65640\). [Cassels' formula and local ratios, Propositions 10.2–10.3](https://lemkeoliver.github.io/papers/19-3IsogenySelmer.pdf#page=14) · [Reproducible PARI checks at every tame prime in the examples](total_isogeny_selmer_ratio.gp)

## Forcing either sign on a fixed target

For a positive imbalance choose any \(r'\) distinct primes split completely in the splitting field of \(X^3-9n\), congruent to one modulo three, and outside the primes of the old progression and \(6n\). Chebotarev permits this after adjoining the cube roots of unity. Require \(S\) to be a root of that cubic at each new prime. Each contributes one to the positive count, and none divides \(K\). For a negative imbalance use instead \(r'\) primes splitting \(X^3-n\) and require \(S^3=n\) modulo them. Each divides \(K\) and none divides \(L\).

In the positive construction sieve \(K\), and in the negative construction sieve \(L\). The complementary count can be bounded by a constant independent of \(r'\). Indeed, on the resulting progression \(S=s_0+At\), the polynomial being sieved has degree three, has no zero modulo the new primes, and has at most three roots at any prime not dividing \(6nA\). Deduct the fixed primes of the original progression and \(6n\) from the count. After adding any remaining primes below five to the finite exceptions, use the lower-bound sieve of dimension at most three with \(1\le t\le T\), level \(T^{1/2}\) and prime cutoff \(T^\eta\) for a sufficiently small absolute \(\eta>0\). The product of local sifting factors is \(\gg_{n,A}(\log T)^{-3}\), by the ordinary Mertens product. For each squarefree modulus the elementary remainder is \(O(3^{\omega(d)})\), so its sum even with fixed divisor weights up to the level is \(o(T/(\log T)^3)\). The sieve leaves \(\gg_{n,A}T/(\log T)^3\) parameters. The surviving polynomial has magnitude \(O_{n,A}(T^3)\), hence at most \(4/\eta\) distinct prime factors above the cutoff for sufficiently large \(T\). All constants contributing to the complementary *number* of factors are independent of \(r'\). Choosing \(r'\) large gives an arbitrarily large signed difference in either direction. [Diamond–Halberstam, the fundamental lemma](https://www.cambridge.org/core/books/abs/higherdimensional-sieve-method/fundamental-lemma/ADA0817360576D0B04B600E5A64DBE33)

## The normal order and a consequence at rational rank one

In a progression of \(S\) the expected count of the small prime divisors of \(S^3-b\) is \(\sum\rho_b(p)/p\), with \(\rho_b(p)\) the number of roots of \(X^3-b\) modulo \(p\), apart from finitely many primes. For \(p\equiv2\bmod3\) there is one root. For \(p\equiv1\bmod3\) there are three precisely at the completely split primes of the splitting field, and zero otherwise. If \(b\) is a noncube this field has group \(S_3\), giving relative contribution \((1/2+o(1))\log\log T\) from these split primes in the sum up to \(T\). For a cube the contribution is \((3/2+o(1))\log\log T\). These statements follow from Chebotarev and partial summation. Use \(b=n\) for the total count on \(K\) and \(b=9n\) for the count restricted to \(p\equiv1\bmod3\) on \(L\).

For \(1\le S\le T\), truncate at \(p\le T^{1/5}\). Distinct primes have independent residue conditions by CRT, with counting errors \(O(1/T)\) in the normalized second moment per pair of primes on the fixed progression. The truncated count has variance \(O(\log\log T)+o(1)\). Each polynomial value has only \(O_n(1)\) prime factors above the cutoff. Chebyshev's inequality proves both normal orders. Replacing \(\log\log T\) with \(\log\log S\) affects a set of density zero at the claimed precision. This gives the formula for \(d(S)\).

There is also a simultaneous consequence when both \(S\) and \(K\) vary in the height box \(|2S|\le H, |K|\le Y=H^3\). The generic value of \(d\) is \((-1/2+o(1))\log\log Y\) in density in every fixed pair of congruence classes. At each \(p>3\), both \(K\) and \(L=(2S)^3-27K\) have exactly one root in \(K\) for a specified \(S\). Truncating at \(Y^{1/5}\) and summing in \(K\) gives the same variance proof uniformly in \(S\). The number of primes dividing both \(2S\) and \(K\) has bounded expectation. Each contributes only bounded error in the local formula by the uniform bound on the dimension of \(H^1(\mathbb Q_p,\mathbb Z/3)\) for \(p>3\). Hence the additional error divided by \(\log\log Y\) tends to zero in density.

Intersecting with the positive-proportion family of corank-one sum planes preserves this normal order. Using the October 2026 two-converse, the actual rank equals one and \(\Sha(E')\) is finite since \(E'\) is isogenous to \(E\). The Kummer exact sequence for \(\widehat\phi\) embeds the quotient by \(E(\mathbb Q)/\widehat\phi E'(\mathbb Q)\) of its Selmer group in \(\Sha(E')[3]\). The former group contributes at most \(1+\dim E(\mathbb Q)[3]\le2\) in rank one. Consequently, for each \(\epsilon>0\), the many rank-one curves at nonzero integer totals in the preceding density theorem can simultaneously satisfy
\[
       \dim_{\mathbb F_3}\Sha(E')[3]\ge (1/2-\epsilon)\log\log X.
\]
Their original plane still has no rational affine mark of small denominator. This establishes unbounded three-torsion on the isogenous curves in those families. An integral point at a prescribed target still requires an argument on the rational points themselves. [Density theorem, transfer to fixed levels and external rank input](nonzero_total_rank_density.md)
