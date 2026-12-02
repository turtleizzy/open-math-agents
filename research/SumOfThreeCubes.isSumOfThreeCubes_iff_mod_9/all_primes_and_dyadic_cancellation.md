# All-primes cancellation mass, dyadic elliptic halving, and good-reduction R3

This note extends the local cancellation mass results, fixed-total elliptic descent, and reduction structure for `SumOfThreeCubes.isSumOfThreeCubes_iff_mod_9` beyond the 2 December 2026 checkpoint. Every theorem below is kernel-checked in Lean 4.33.1 against the pinned Formal Conjectures commit (`9097e2f90e66d2f6244209cb1c07f7120d17ec53`) using only `propext`, `Classical.choice`, and `Quot.sound`. The general integer representation conjecture remains open.

## 1. Complete local cancellation mass across all primes and composite denominators

Previously verified bounds covered $p = 3$ (lower bound $1/(6e+1)$ at depth $\ge 3e+2$, sharp at $n \equiv 3, 6 \pmod 9$) and split primes $p \equiv 1 \pmod 3$ (lower bound $1/(2e+1)$ at depth $\ge 3e+1$, sharp at $p = 7$ on noncube units). The remaining cases are now closed identically:

| Prime regime and target | Modulus depth | Guaranteed fraction divisible by $p^e$ | Exact formula / Sharpness | Lean module |
|---|---|---|---|---|
| Inert $p \equiv 2 \pmod 3$ (incl. $p=2$), $p \nmid n$ | $p^{3e+k+1}$ ($k \ge 0$) | $> 1/(e+1)$ (for $e \ge 1$) | Exact $p^2/(p^2 + e(p^2 - 1))$ ($4/7$ at $p=2, e=1$) | [InertPrimeCancellation.lean](InertPrimeCancellation.lean) |
| Inert $p \equiv 2 \pmod 3$ (incl. $p=2$), any $n$ | $p^{3e+k+1}$ ($k \ge 0$) | $\ge 1/(e+1)$ ($\ge 1/2$ for $e=1$) | Sharp at every inert $p$ when $v_p(n) \in \{1, 2\}$, $k \ge 2$ | [InertPrimeCancellation.lean](InertPrimeCancellation.lean) |
| Bad reduction, any $p \ne 3$, $n = p^{3a} m$ ($v_p(m) \in \{1,2\}$) | $p^{3(a+e)+k+3}$ ($k \ge 0$) | Exact $(a+1)/(a+1+e)$ | Independent of $p$; gives exact $1/(e+1)$ for $a=0$ | [BadReductionCancellation.lean](BadReductionCancellation.lean) |
| Arbitrary composite $D > 0$, admissible $n$ | $D^3 q$ ($p^{\delta_p} \mid q$ for $p \mid D$) | $\ge \prod_{p \mid D} 1/M_p(v_p(D))$ | CRT multiplicativity + unit cube scaling | [CompositeCancellationMass.lean](CompositeCancellationMass.lean) |

Here $\delta_3 = 2$, $\delta_p = 1$ for $p \ne 3$, and $M_3(e) = 6e+1$, $M_p(e) = 2e+1$ ($p \equiv 1 \pmod 3$), $M_p(e) = e+1$ ($p \equiv 2 \pmod 3$). Because `count_unit_scale` shows scaling a target by a coprime cube preserves congruence counts, the global composite bound holds at **every** modulus $D^3 q$ divisible by $D^3 \prod_{p \mid D} p^{\delta_p}$ (not only moduli supported on the primes of $D$).

## 2. Exact dyadic cancellation ($8n \to n$) and 3-adic doubling obstruction

In [DyadicCancellation.lean](DyadicCancellation.lean), the prime $p = 2$ admits a complete structural twin to the ramified $p = 3$ classification:

1. **Exact dyadic classification (`mul_eight_iff`)**: For every integer $n$,
   $$\operatorname{IsSumOfThreeCubes}(8n) \iff \operatorname{IsSumOfThreeCubes}(n) \;\vee\; \exists u, d, w \in \mathbb Z,\; 2 \nmid u \;\wedge\; n = w^3 + d(16 d^2 + 3 u^2),$$
   with explicit reconstruction $(4d+u)^3 + (4d-u)^3 + (2w)^3 = 8n$. Every prime divisor of the primitive form $16 b^2 + 3 a^2$ ($a$ odd, $\gcd(a,b)=1$) is $3$ or $\equiv 1 \pmod 3$ (`prime_of_dyadic_form`).
2. **Four-parameter integral dyadic halving family (`dyadic_halving_family`)**: For any odd integers $r, s, B_1, C_1$ with $4 \mid (B_1 + C_1)$, setting $v = (r+s)/2$, $D = -(B_1+C_1)/2$, $B_0 = B_1 s^2$, $C_0 = C_1 r^2$, $d = D v^2$, $u = (C_0 - B_0)/2$, $w = (B_0 + C_0 - 8d)/4$, $S = 4d + w$, and $(a,b,c) = (-B_1 r v, D r s, -C_1 s v)$ yields both a primitive triple $(4d+u, 4d-u, 2w)$ for $8n$ and an integral triple $(S-a, S-b, S-c)$ for $n$ on the same fixed-total fiber $S$, satisfying the elliptic doubling relation. Unlike the ramified tripling family, this covers all five residue classes $n \equiv 0, 1, 3, 6, 8 \pmod 9$, with explicit parameter specializations `(r, s, B₁, C₁) = (-7, 5, -1, 1), (1, 5, 1, 3), (-5, 1, -5, 1), (-5, 1, 5, -1), (1, 3, 1, 3)` producing `n = 216, -20339, 12261, -12261, -1549` (cube-sum identities and mod-9 classes checked in `dyadic_five_mod9_classes`).
3. **Sharp 3-adic obstruction at $n \equiv 2, 7 \pmod 9$ (`elliptic_doubling_three_obstruction`)**: Whenever $n \equiv 2 \text{ or } 7 \pmod 9$ and $n = x^3 + y^3 + z^3$ in integers, the complementary factors $(a,b,c) = (S-x, S-y, S-z)$ are all units modulo $3$ with exactly one pair congruent modulo $3$. Consequently, for any coprime ratio $(a-b):(b-c) = r:s$, $3$ divides one of $r, s, r+s$, forcing $3 \mid D$ for every clearing denominator $D$ of the elliptic double $(b(r+s)^2/(rs), -as^2/(r(r+s)), -cr^2/((r+s)s))$. In particular, for $n \equiv 2, 7 \pmod 9$, no integral triple ever doubles on its fixed-total fiber to an integral triple, a dyadic triple on $8n$, or any rational triple with denominator coprime to $3$.
4. **Exclusion of $P_2$ for $114$ (`p2_114_no_rational_half`)**: The known denominator-2 point $P_2 = (55956937, -14232281, -55648340)/2$ on $x^3 + y^3 + z^3 = 114$ has $d = 5215582$, $B_0 = -69880621$, $C_0 = 308597$. Its fixed-total halving quartic $(B_0 r^2 + C_0 s^2)(r+s)^2 + 8 d r^2 s^2 = 0$ has no primitive solution modulo $7$, ruling out any rational elliptic half on its fixed-total fiber.

## 3. Orthogonal good-reduction asymptotic reduction (`R3`)

The standalone one-file reduction `reductions/SumOfThreeCubes.isSumOfThreeCubes_iff_mod_9.R3.lean` eliminates both the ramified prime $3$ and all primes of bad reduction ($p \mid m$) as well as all primes below any threshold $B$, reducing `SumOfThreeCubes.isSumOfThreeCubes_iff_mod_9` to two asymptotic good-reduction prime-power cancellation hypotheses:

- `H1` (good-reduction split primes): $\exists B \in \mathbb N,\; \forall p\text{ prime} > B,\; p \equiv 1 \pmod 3,\; \forall e \in \mathbb N,\; \forall m \in \mathbb Z,\; p \nmid m \to \operatorname{IsSumOfThreeCubes}(p^{3e} m) \to \operatorname{IsSumOfThreeCubes}(m)$.
- `H2` (good-reduction inert primes): $\exists B \in \mathbb N,\; \forall p\text{ prime} > B,\; p \equiv 2 \pmod 3,\; \forall e \in \mathbb N,\; \forall m \in \mathbb Z,\; p \nmid m \to \operatorname{IsSumOfThreeCubes}(p^{3e} m) \to \operatorname{IsSumOfThreeCubes}(m)$.
