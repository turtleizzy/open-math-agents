# Fixed Pair-Sum Elliptic Multiplication Cancellation, Asymptotic Split Reduction, and Polynomial Section Obstructions

This note records four new research directions pursued on the sum-of-three-cubes conjecture
$x^3 + y^3 + z^3 = n$ ($n \not\equiv 4, 5 \pmod 9$) in Lean 4.33.1 against the pinned Formal
Conjectures snapshot:

1. **Universal denominator cancellation by elliptic multiplication (`3P` and `2P`) on fixed
   pair-sum Mordell curves** ([PairSumMultiplicationCancellation.lean](PairSumMultiplicationCancellation.lean)).
2. **An unconditional Dirichlet-on-Richmond reduction to asymptotic good-reduction split-prime
   cancellation plus ramified 3-cancellation**
   ([AsymptoticSplitCancellationReduction.lean](AsymptoticSplitCancellationReduction.lean)).
3. **Low-degree polynomial section obstructions (unrestricted degrees $\le 3$ and $\le 4$ over
   $\mathbb Q$, a quartic identity over $\mathbb Q(\sqrt[3]{2})$, even/odd degree $6$) and a geometric
   reduction for multi-variable quadratic polynomial targets**
   ([LowDegreePolynomialObstruction.lean](LowDegreePolynomialObstruction.lean)).
4. **Complete formal-group and local fiber obstructions on both $E_{n, S}$ and $C_{n, d}$**
   ([FiberObstructions.lean](FiberObstructions.lean)).

The original global conjecture `SumOfThreeCubes.isSumOfThreeCubes_iff_mod_9` remains open.

---

## 1. Universal Denominator Cancellation via Elliptic Multiplication on $C_{n, d}$

### 1.1 Contrast between fixed-total fibers $E_{n, S}$ and fixed pair-sum fibers $C_{n, d}$

Let $P = (X/D, Y/D, Z/D)$ be a primitive rational point on $x^3 + y^3 + z^3 = n$ with $D \mid Z$
and $\gcd(X, D) = \gcd(Y, D) = 1$.

- On the **fixed-total** elliptic curve $E_{n, S} : x + y + z = S$, the point $P$ lies in the
  formal group $E_1(\mathbb Q_p) + T$ at every prime $p \mid D$. Because $E_1(\mathbb Q_p) + T$ is
  a subgroup, **no multiple** $k P$ can ever cancel $p$; only elliptic *division* ($k Q = P + t$)
  can descend. Moreover, fixed-total elliptic doubling has a sharp 3-adic obstruction preventing
  any denominator coprime to $3$ when $n \equiv 2, 7 \pmod 9$
  ([DyadicCancellation.lean](DyadicCancellation.lean)).
- On the **fixed pair-sum** Mordell curve
  $$C_{n, d} : x^3 + y^3 + z^3 = n,\quad x + y = d,\qquad Y^2 = X^3 + 432 d^3(4n - d^3),$$
  where $X = -12 d z$ and $Y = 36 d^2 (x - y)$, the geometry is reversed. When $d = D^2 d_0$ and
  $x - y = W / D$, the Weierstrass model is non-minimal at every $p \mid D$ ($v_p(B) \ge 6$).
  Rescaling $\hat X = X / D^2 = -12 d_0 z$, $\hat Y = Y / D^3 = 36 D d_0^2 (x - y) = 36 d_0^2 W$
  gives the good-reduction model
  $$\hat E : \hat Y^2 = \hat X^3 + 432 d_0^3 (4n - D^6 d_0^3).$$
  On $\hat E$:
  - $P$ reduces to a **smooth, finite, non-2-torsion point** $\tilde P \in \hat E(\mathbb F_p)$
    (since $p \nmid W$);
  - the **$p$-integral locus** $w = \hat Y / (36 D d_0^2) \in \mathbb Z_p$ is precisely the
    **2-torsion locus** $\hat Y \equiv 0 \pmod p$.

Consequently, **elliptic multiplication** $P \mapsto 2P, 3P, \dots$ on $C_{n, D^2 d_0}$ cancels $D$
whenever $k \tilde P$ lands on the 2-torsion point mod $p$. In particular, for $k = 3$, the
condition $3 \tilde P \in \hat E(\mathbb F_p)[2]$ holds whenever $2 \tilde P$ is a 3-torsion
inflection point $X(2 \tilde P) = 0$, which is the **linear** congruence $2 d_0 W^2 + 3 z^3 \equiv 0 \pmod D$ — carrying **no** quadratic or cubic residue obstruction at any prime!

### 1.2 Kernel-verified theorems in `PairSumMultiplicationCancellation.lean`

- **`mordell_model_of_pairSum`**, **`pairSum_double_identity`**, **`pairSum_triple_identity`**:
  Verify the exact rational formulas for $2P$ and $3P$ on $C_{n, d}$ and prove they agree with
  tangent duplication and chord addition $2P + P$ on $Y^2 = X^3 + 432 d^3 (4n - d^3)$.
- **`tripling_branch1_is_3P`**: Certifies that the Branch-1 integral output $(x_3, y_3, z_3)$ is
  literally the elliptic triple $3 P$ of the primitive denominator-$D$ point $P = (X_0/D, Y_0/D, Z_0/D)$.
- **`universal_cancellation_via_tripling`**: For **every** integer $D \ge 2$ (even or odd, prime or
  composite, split, inert, or divisible by $3$) and **every** lower bound $B \in \mathbb Z$, there
  exists an integer $n > B$ satisfying:
  - $n \equiv 1 \pmod D$ and $\gcd(n, D) = 1$ (good reduction at every prime dividing $D$),
  - $n \equiv 1 \pmod 9$,
  - $X_0^3 + Y_0^3 + Z_0^3 = D^3 n$ with $\gcd(X_0, D) = \gcd(Y_0, D) = 1$ and $D \mid Z_0$ (so $D$
    is the exact reduced denominator),
  - $x_3^3 + y_3^3 + z_3^3 = n$ with $X_0 + Y_0 = D(x_3 + y_3)$ (integral cancellation via $3P$).

  This provides the first explicit integral cancellation family covering **all** composite and prime
  denominators $D \ge 2$ simultaneously on good-reduction targets.
- **`all_seven_mod9_classes_tripling`**: Combining Branches 1, 2, and 3 of `3P` (corresponding to
  $3 \mid d_0$, $3 \mid W$, and $9 \mid W, 3 \mid z$), proves that for **every** integer $D \ge 2$
  with $3 \nmid D$ and **every** admissible residue $r \in \{0, 1, 2, 3, 6, 7, 8\}$, there exists a
  coprime target $n \equiv r \pmod 9$, $\gcd(n, D) = 1$, admitting genuine primitive
  denominator-$D$ cancellation via $3P$.
- **`pairSum_doubling_cancellation`** and **`pairSum_doubling_three_obstruction`**:
  Fixed-pair-sum doubling $2P$ cancels every odd $D \mid (1 + 6 d_0^2 W t^3 + 6 d_0^4 W^2 t^6)$
  (including every prime $p \equiv \pm 1 \pmod{12}$), reaching $\{0, 1, 2, 7, 8\} \pmod 9$ and
  thereby breaking the $\{2, 7\} \pmod 9$ barrier of fixed-total halving. Conversely, we prove a
  **sharp 3-adic obstruction**: whenever $n \equiv 3 \pmod 9$ or $n \equiv 6 \pmod 9$, no primitive
  pair-sum point with $x + y = d \in \mathbb Z$, $z \in \mathbb Z$, $x - y = W/D$ ($\gcd(W, D) = 1$,
  $D > 1$) can have integral $2P$ (for both $3 \nmid D$ and $3 \mid D$).

---

## 2. Asymptotic Good-Reduction Split-Prime Reduction

In [AsymptoticSplitCancellationReduction.lean](AsymptoticSplitCancellationReduction.lean), we combine
Richmond's identity at $k = 3 m$ ($9 k = 27 m$) with Mathlib's **Dirichlet's theorem on primes in
arithmetic progressions** (`Nat.forall_exists_prime_gt_and_zmodEq`):

- **`exists_split_good_denominator`**: Unconditionally, for every nonzero integer $m$ and every
  threshold $B \in \mathbb N$, setting $K = B + 4$, $M = K!$, and $a = 2(1 - 3m + 9m^2)^M - 1$,
  Dirichlet supplies a prime $q > \max(K, |m|)$ with $q \equiv a \pmod M$ (hence $q \equiv 1 \pmod 3$).
  The Richmond denominator $D = q^2 (q^6 - 3 m q^3 + 9 m^2) > 0$ satisfies
  $\mathrm{IsSumOfThreeCubes}(27 m D^3)$ and **every** prime factor $p \mid D$ satisfies
  $p > B$, $p \equiv 1 \pmod 3$, and $p \nmid m$.
- **`reduction_of_asymptotic_split_and_three`**: Peeling off one full prime power $p^e \parallel D$
  at a time reduces `SumOfThreeCubes.isSumOfThreeCubes_iff_mod_9` to:
  1. `H1_asymptotic_split`: $\exists B, \forall p > B$ prime with $p \equiv 1 \pmod 3$,
     $p \nmid m$, $\mathrm{IsSumOfThreeCubes}(p^{3e} \cdot 27 m) \to \mathrm{IsSumOfThreeCubes}(27 m)$;
  2. `H2_ramified_three`: $\forall n \not\equiv 4, 5 \pmod 9$,
     $\mathrm{IsSumOfThreeCubes}(27 n) \to \mathrm{IsSumOfThreeCubes}(n)$.

This strictly strengthens reduction `R2` (eliminating all small split primes $p \le B$, including
the sharp $p = 7$ local-mass equality case, and all bad-reduction primes $p \mid m$) while avoiding
inert primes $p \equiv 2 \pmod 3$ (unlike `R3`).

---

## 3. Polynomial Section Obstructions and Multi-Variable Quadratic Targets

### 3.1 Kernel-verified low-degree obstructions (`LowDegreePolynomialObstruction.lean`)

We study polynomial identities $A(t)^3 + B(t)^3 + C(t)^3 = c t + d$ ($c \ne 0$) over $\mathbb Q[t]$:

- **`rat_cube_sum_zero`**: Derived from Mathlib's `fermatLastTheoremThree`: $a^3 + b^3 + c^3 = 0$
  in $\mathbb Q$ forces $a = 0 \vee b = 0 \vee c = 0$.
- **`no_linear_section_deg_le_three`**: No polynomials $A, B, C \in \mathbb Q[X]$ of degree $\le 3$
  satisfy $A^3 + B^3 + C^3 = c X + d$ ($c \ne 0$).
- **`no_linear_section_deg_le_four`** (**unrestricted degree $\le 4$**): No polynomials
  $A, B, C \in \mathbb Q[X]$ of degree $\le 4$ (with **no** even/odd or symmetry hypothesis)
  satisfy $A^3 + B^3 + C^3 = c X + d$ ($c \ne 0$). Using `rat_cube_sum_zero`, degree balance on
  $Z^3 + 3 Z W^2 + 4 C^3 = 4(c X + d)$ uniquely forces $\deg C = 3, \deg Z = 1$; after affine
  normalization $Z(y) = \frac{4}{3} y$, $W$ monic quartic, $C$ leading $-1$, eliminating
  $c_2, c_1, c_0, w_0$ factors the $y^4$ equation into $(3 w_2 - w_3^2)(54 w_1 - 27 w_2 w_3 + 7 w_3^3) = 0$.
  The first branch forces $c = 0$ (the constant Mahler identity); the second forces either
  $(w_3^3)^2 + 1728 = 0$ (no real solution) or $(6 w_2)^3 = -3456 = -2 \cdot 12^3$ (impossible in
  $\mathbb Q$ by infinite descent at $2$).
- **`degree4_three_cubes_over_cube_root_two`**, **`degree4_section_over_cube_root_two`**, and
  **`no_rational_degree4_even_odd_section`**. Over any commutative ring containing $r$ with $r^3 = 432$ (e.g. $\mathbb Z[6\sqrt[3]{2}] \subset \mathbb Q(\sqrt[3]{2})$),
  $$(2 t^4 - 6 r t^2 + 72 t + 3 r^2)^3 + (-2 t^4 + 6 r t^2 + 72 t - 3 r^2)^3 + (-12 t^3 + 24 r t)^3 = 1679616 r t.$$
  Degree one already suffices over this field. For $u^3=2$, the identity
  $(t+1)^3+(t-1)^3+(-ut)^3=6t$ gives a section after substituting $t/6$ for $t$.
  The degree-four exclusion above uses the rational coefficient field.
- **`no_rational_degree6_even_odd_section`**: For the next square even/odd family
  $(a, b, c) = (1, 2, 3)$ ($\deg Z = 3, \deg X = 5, \deg Y = 6$, i.e.,
  $(u^3 + y_2 u^2 + y_1 u + y_0)^2 (u + z_0) - u(u^2 + x_1 u + x_0)^3 + 432 u(u + z_0)^3 = c_0$),
  three exact pseudo-division steps eliminate $y_2, y_1, y_0, K, x_0$ and factor the resultant into
  $(u_1 - 1)^2 (3 u_1 - 5)^2 (3 u_1^2 - 9 u_1 + 7) (243 u_1^3 - 1623 u_1^2 + 3313 u_1 - 2165)^2 P_8(u_1)$,
  where $P_8(u_1) = 9 u_1^8 - 378 u_1^7 + 4062 u_1^6 - 22158 u_1^5 + 72116 u_1^4 - 146066 u_1^3 +
  180750 u_1^2 - 125186 u_1 + 37199$. The linear factors fail by direct substitution, the quadratic
  has discriminant $-3$, the cubic has no projective root over $\mathbb F_{13}$, and $P_8$ has no
  projective root over $\mathbb F_5$. Hence **no** rational solution exists.

### 3.2 Geometric impossibility of genuine multi-variable quadratic identities (mathematical proof)

A natural idea for covering all admissible integers (for instance via ternary or quaternary quadratic
forms) is to seek polynomials $A, B, C \in \mathbb Q[x_1, \dots, x_m]$ satisfying
$$A(\mathbf x)^3 + B(\mathbf x)^3 + C(\mathbf x)^3 = Q(\mathbf x)$$
for a polynomial $Q$ of degree $\le 2$. The following geometric argument (outside Lean) proves that
**no genuine multi-variable identity of degree $\le 2$ can exist**: every such identity must either
have $\operatorname{rank}(Q_2) \le 1$ (reducing to a 1-variable quadratic) or factor through a
1-variable linear section $\tilde A(t)^3 + \tilde B(t)^3 + \tilde C(t)^3 = t$ in $\mathbb Q[t]$.

*Proof.* Assume $\deg Q \le 2$, and if $\deg Q = 2$ assume its quadratic part $Q_2$ has rank $\ge 2$.
Consider the hypersurface $S_Q = \{(\mathbf x, s) \in \mathbb A^{m+1} : Q(\mathbf x) = s^3\}$ and
the morphism $F : S_Q \setminus \{s = 0\} \to U_1 = X_1 \setminus D$ given by
$(\mathbf x, s) \mapsto (A(\mathbf x)/s, B(\mathbf x)/s, C(\mathbf x)/s)$, where $X_1 \subset \mathbb P^3$
is $X^3 + Y^3 + Z^3 = W^3$ and $D = X_1 \cap \{W = 0\}$ is the smooth Fermat elliptic curve.

1. **2-plane slices cannot dominate $U_1$.** Restrict to a generic affine 2-plane $\Pi \subset \mathbb A^m$.
   Over $\mathbb C$, $Q|_\Pi$ is affinely equivalent to $u v + c$ (if $\deg Q = 2$) or $u$ (if $\deg Q = 1$).
   - When $Q|_\Pi = u$, $S_{Q|_\Pi} \cong \mathbb A^2$ and $\{s = 0\}$ is a line; every component of the
     boundary of $S_{Q|_\Pi} \setminus \{s = 0\}$ in a smooth compactification has genus $0$.
   - When $Q|_\Pi = u v + c$, solving $v = (s^3 - c)/u$ exhibits $S_{Q|_\Pi} \setminus \{s = 0\}$ as
     an open subset of a blowup of $\mathbb P^1_s \times \mathbb P^1_u$ whose boundary (including
     $\{s = 0\} = \{u v + c = 0\}$) is a union of smooth rational curves ($\mathbb P^1$, genus $0$).
   Resolving the indeterminacy of $F|_\Pi : \tilde S_{Q|_\Pi} \dashrightarrow X_1$ on a smooth surface
   blows up only points, producing only $\mathbb P^1$ exceptional curves. Thus every irreducible
   component of $F|_\Pi^{-1}(D)$ has genus $0$, so its image in the smooth genus-$1$ curve $D$ is
   finite. By properness, $F|_\Pi$ cannot be dominant, hence $\operatorname{rank}(d(F|_\Pi)_p) \le 1$
   at a generic point $p \in S_{Q|_\Pi}$.

2. **Global rank drop.** At a generic point $p \in S_Q \setminus \{s = 0\}$, the projection
   $S_Q \to \mathbb A^m$ is étale, so the tangent spaces to generic 2-plane slices $S_{Q|_\Pi}$ sweep
   out all 2-dimensional subspaces of $T_p S_Q$. A linear map $\mathbb C^m \to \mathbb C^2$ of rank $2$
   would have rank $2$ on a generic 2-plane; hence $\operatorname{rank}(dF_p) \le 1$ everywhere on
   $S_Q \setminus \{s = 0\}$.

3. **Lüroth and UFD factorization.** Thus $K = \mathbb Q(A/s, B/s, C/s)^{\mu_3} \subset \mathbb Q(\mathbf x)$
   has transcendence degree $1$ over $\mathbb Q$. Since $A/B, A/C \in K$ and $\mathbb Q(\mathbf x)$
   has a $\mathbb Q$-rational place, Lüroth's theorem yields $K = \mathbb Q(f)$ with $f = P_1 / P_2$,
   $\gcd(P_1, P_2) = 1$ in $\mathbb Q[\mathbf x]$. Writing $(A:B:C) = (H_1(P_1, P_2):H_2(P_1, P_2):H_3(P_1, P_2))$
   with coprime homogeneous binary forms $H_i \in \mathbb Q[U, V]$ of degree $d \ge 1$, primitivity
   forces $A = G \cdot H_1(P_1, P_2)$, $B = G \cdot H_2(P_1, P_2)$, $C = G \cdot H_3(P_1, P_2)$ for a
   polynomial $G \in \mathbb Q[\mathbf x]$. Since $G^3 \mid Q$ and $\deg Q \le 2$, $G$ is a nonzero
   constant. Factoring $\Phi(U, V) = H_1^3 + H_2^3 + H_3^3 = c \prod_{j=1}^{3d} (\alpha_j U + \beta_j V)$
   over $\mathbb C$, at most one projective linear combination of $P_1, P_2$ can be constant; since
   $3d \ge 3 > \deg Q$, a Möbius change sets $P_2 = 1$ and $P_1 = f \in \mathbb Q[\mathbf x]$ nonconstant,
   with $\psi(f(\mathbf x)) = Q(\mathbf x)$. Since $\operatorname{rank}(Q_2) \ge 2$ rules out
   $\deg f = 1, \deg \psi = 2$, we must have $\deg \psi = 1$ and $\deg f = \deg Q$, so after an affine
   change of $t$, $H_1(t, 1)^3 + H_2(t, 1)^3 + H_3(t, 1)^3 = t$ in $\mathbb Q[t]$. $\square$

---

## 4. Complete Local and Formal-Group Fiber Obstructions (`FiberObstructions.lean`)

In [FiberObstructions.lean](FiberObstructions.lean), we formalize the complete obstruction side of
both elliptic fibrations on $x^3 + y^3 + z^3 = n$, using Mathlib's genuine
`WeierstrassCurve.Affine.Point` `AddCommGroup`:

- **General Weierstrass formal-group subgroup (`formalGroupSubgroup`)**: For **every** prime $p$
  (including $p = 2, 3$) and **every** $p$-integral Weierstrass curve $W$ over $\mathbb Q$,
  `E₁(ℚ_p) = {0} ∪ {(X, Y) : p ∣ X.den}` is an `AddSubgroup W.Point` (proved via exact pole-order
  balancing $v_p(X.\mathrm{den}) = 2 r, v_p(Y.\mathrm{den}) = 3 r$ and chord inversion
  $-P_2 = P_1 + (-P_3)$).
- **Fixed-total non-cancellation for all $k \in \mathbb Z$ (`fixedTotal_no_multiple_cancels`)**:
  On the globally minimal model $Y^2 + 2 S X Y + M Y = X^3$ ($M = (S^3 - n)/3$,
  $X = -(y+z)(z+x)$, $Y = (y+z)^2(z+x)$) of $E_{n, S}$, the rational 3-torsion point $T = (0, 0)$
  acts by cyclic coordinate permutation, and every non-$p$-integral point $P$ lies in
  $E_1(\mathbb Q_p) + \langle T \rangle$. Hence for **every** $k \in \mathbb Z$, the multiple
  $k \cdot P$ is **never** $p$-integral. Complementary local emptiness at $p = 3$ is proved in
  `fixedTotal_three_adic_empty_of_not_dvd_diff` and `fixedTotal_three_adic_empty_of_not_dvd_S`.
- **Complete sharp local obstructions on fixed pair-sum fibers $C_{n, d}$**:
  - `pairSum_non_integral_of_not_dvd_coords`: if $p \mid D$ divides none of $X_0, Y_0, Z_0$, then
    none of the three pair-sums through $P$ is $p$-integral.
  - `pairSum_forced_valuation_ne_three` & `pairSum_forced_valuation_three`: whenever $p^e \parallel D$,
    $p^e \mid Z_0$, $p \nmid X_0$, and $X_0 + Y_0 = D d$, we necessarily have $p^{2e} \mid d$ ($p \ne 3$)
    and $3^{2e-1} \mid d$ ($p = 3$).
  - `pairSum_mod3_forced_of_three_or_six_mod_nine`, `pairSum_three_adic_empty`, and
    `no_pairSum_cancellation_at_three_mod_nine`: every integer solution with $n \equiv 3 \pmod 9$
    forces $d \equiv 2 \pmod 3$, and $n \equiv 6 \pmod 9$ forces $d \equiv 1 \pmod 3$. Consequently,
    for **every** $n \equiv 3, 6 \pmod 9$ (including **all 7 remaining open targets $< 1000$**:
    $114, 390, 627, 633, 732, 921, 975$), no fixed pair-sum fiber through any primitive
    denominator-$D$ point with $3 \parallel D$ (or $3^e \parallel D, 3^e \mid Z_0$) contains any
    integer solution.
  - `pairSum_split_noncube_empty`: whenever $p \mid d$ and $n$ is not a cube mod $p$,
    $C_{n, d}(\mathbb Z) = \emptyset$ (explaining the necessity of $n \equiv \text{cube} \pmod D$ in
    all three branches of `PairSumMultiplicationCancellation.lean`).
  - `pairSum_bad_reduction_val1_empty`, `no_pairSum_cancellation_at_val1`, and
    `pairSum_bad_reduction_val2_empty`: bad-reduction obstructions at $v_p(n) = 1$ ($p \ne 3$, all
    $e \ge 1$) and $v_p(n) = 2$ ($p \ne 3$, $p^3 \mid d$).
  - `concrete_114_pairSum_obstructed`: all six fixed pair-sum curves through
    $P_2 = (55956937, -14232281, -55648340)/2$ and $P_3 = (-36, 19, 35)/3$ of $n = 114$ contain
    zero integer solutions.

---

## 5. Verification & Axiom Audit

All four modules were compiled fresh from source against the pinned Lean 4.33.1 / Formal
Conjectures environment and checked by
[check_pair_sum_and_polynomials.sh](check_pair_sum_and_polynomials.sh) and
[check_fiber_obstructions.sh](check_fiber_obstructions.sh):

- Static scan confirmed zero occurrences of `sorry`, `admit`, `axiom`, `native_decide`,
  `implemented_by`, or `extern`.
- All four modules compiled cleanly with zero warnings (`exit 0`).
- `#print axioms` verified all **38 public theorems/definitions** (11 in
  `PairSumMultiplicationCancellation`, 3 in `AsymptoticSplitCancellationReduction`, 7 in
  `LowDegreePolynomialObstruction`, 17 in `FiberObstructions`) depend only on subsets of
  `{propext, Classical.choice, Quot.sound}`.
