import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-!
# Complete Local and Formal-Group Fiber Obstructions for Sums of Three Cubes

This module establishes the sharp geometric dichotomy between the two natural elliptic fibrations
on the cubic surface `x³ + y³ + z³ = n`:

1. **General Weierstrass Formal-Group Subgroup (`formalGroupSubgroup`)**:
   For **every** prime `p` (including `p = 2, 3`) and **every** Weierstrass curve `W` over `ℚ`
   with `p`-integral coefficients `a₁, a₂, a₃, a₄, a₆ ∈ ℤ_(p)`, the set
   `E₁(ℚ_p) = {0} ∪ {(X, Y) ∈ W(ℚ) : p ∣ X.den}` forms an `AddSubgroup W.Point` under Mathlib's
   genuine elliptic-curve `AddCommGroup` law.

2. **Fixed-Total Fibers `E_{n, S} : x³ + y³ + z³ = n, x + y + z = S` (`fixedTotal_no_multiple_cancels`)**:
   Using the globally minimal Weierstrass model `Y² + 2 S X Y + M Y = X³` (`M = (S³ - n)/3`,
   `X = -(y + z)(z + x)`, `Y = (y + z)²(z + x)`), every non-`p`-integral point `P` lies in
   `E₁(ℚ_p) + ⟨T⟩` where `T = (0, 0)` is the 3-torsion cyclic coordinate shift. Consequently, for
   **every** integer `k : ℤ`, the elliptic multiple `k • P` is **never** `p`-integral for any
   prime `p` dividing the denominator of `P`.

3. **Fixed Pair-Sum Fibers `C_{n, d} : x³ + y³ + z³ = n, x + y = d`**:
   While `PairSumMultiplicationCancellation` proves elliptic multiplication `3P` universally
   cancels `D` when `n` is a cube mod `D`, we prove the complementary **sharp local obstructions**
   showing when `C_{n, d}` has **no** integer (or `p`-integral) solutions at all:
   - `pairSum_non_integral_of_not_dvd_coords`: if `p ∣ D` divides none of `X₀, Y₀, Z₀`, none of
     the three pair-sums through `P` is `p`-integral.
   - `pairSum_forced_valuation_ne_three` & `pairSum_forced_valuation_three`: if `p^e ∣ D`, `p ∣ Z₀`,
     `p ∤ X₀, Y₀`, and `X₀ + Y₀ = D d`, then `p^(2e) ∣ d` (`p ≠ 3`) and `3^(2e-1) ∣ d` (`p = 3`).
   - `no_pairSum_cancellation_at_three_mod_nine`: for **every** `n ≡ 3, 6 (mod 9)` (including all
     7 remaining open targets `< 1000`: `114, 390, 627, 633, 732, 921, 975`) and every primitive
     point with `3 ∣ D`, **none** of its three fixed pair-sum curves contains any integer solution.
   - `pairSum_split_noncube_empty`: if `p ∣ d` and `n` is not a cube mod `p`, `C_{n, d}` has no
     integer solution (explaining why `n ≡ cube (mod D)` is necessary in all branches of `3P`).
   - `no_pairSum_cancellation_at_val1` & `pairSum_bad_reduction_val2_empty`: bad-reduction
     obstructions at `v_p(n) = 1` (`p ≠ 3`, all `e ≥ 1`) and `v_p(n) = 2` (`p ≠ 3`, `e ≥ 2`).
   - `concrete_114_pairSum_obstructed`: all six fixed pair-sum curves through `P₂` and `P₃` of
     `n = 114` contain zero integer solutions.
-/

namespace ThreeCubesResearch.FiberObstructions

/- ### Part 1: Elementary `p`-integrality in `ℚ` -/

/-- A rational number `q` is `p`-integral when `p` does not divide its reduced denominator. -/
def IsPInt (p : ℕ) (q : ℚ) : Prop := ¬ (p ∣ q.den)

lemma isPInt_iff_exists_frac {p : ℕ} (_hp : p.Prime) {q : ℚ} :
    IsPInt p q ↔ ∃ (a : ℤ) (b : ℕ), ¬ (p ∣ b) ∧ q = (a : ℚ) / (b : ℚ) := by
  constructor
  · intro h
    refine ⟨q.num, q.den, h, ?_⟩
    exact (Rat.num_div_den q).symm
  · rintro ⟨a, b, hb, hq⟩
    intro hpd
    have hb0 : (b : ℚ) ≠ 0 := by
      intro h0
      have : b = 0 := Nat.cast_eq_zero.mp h0
      exact hb (this ▸ dvd_zero p)
    have hZ : q.num * (b : ℤ) = a * (q.den : ℤ) := by
      have hQ : ((q.num * (b : ℤ) : ℤ) : ℚ) = ((a * (q.den : ℤ) : ℤ) : ℚ) := by
        push_cast
        have h1 : (q.num : ℚ) = q * (q.den : ℚ) := by linarith [q.mul_den_eq_num]
        rw [h1, hq]
        field_simp [hb0]
      exact_mod_cast hQ
    have hnat : q.num.natAbs * b = a.natAbs * q.den := by
      have h := congrArg Int.natAbs hZ
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using h
    have hdvd : q.den ∣ b := by
      have h1 : q.den ∣ q.num.natAbs * b := ⟨a.natAbs, by linarith⟩
      exact q.reduced.symm.dvd_of_dvd_mul_left h1
    exact hb (hpd.trans hdvd)

lemma isPInt_int {p : ℕ} (hp : p.Prime) (n : ℤ) : IsPInt p (n : ℚ) := by
  rw [IsPInt, Rat.den_intCast]
  exact hp.not_dvd_one

lemma isPInt_nat {p : ℕ} (hp : p.Prime) (n : ℕ) : IsPInt p (n : ℚ) := by
  simpa using isPInt_int hp (n : ℤ)

lemma isPInt_zero {p : ℕ} (hp : p.Prime) : IsPInt p 0 := by
  simpa using isPInt_int hp 0

lemma isPInt_one {p : ℕ} (hp : p.Prime) : IsPInt p 1 := by
  simpa using isPInt_int hp 1

lemma isPInt_neg {p : ℕ} (hp : p.Prime) {x : ℚ} (hx : IsPInt p x) : IsPInt p (-x) := by
  rw [isPInt_iff_exists_frac hp] at hx ⊢
  obtain ⟨a, b, hb, rfl⟩ := hx
  exact ⟨-a, b, hb, by push_cast; ring⟩

lemma isPInt_add {p : ℕ} (hp : p.Prime) {x y : ℚ} (hx : IsPInt p x) (hy : IsPInt p y) :
    IsPInt p (x + y) := by
  rw [isPInt_iff_exists_frac hp] at hx hy ⊢
  obtain ⟨a, b, hb, rfl⟩ := hx
  obtain ⟨c, d, hd, rfl⟩ := hy
  have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => hb (h ▸ dvd_zero p))
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => hd (h ▸ dvd_zero p))
  refine ⟨a * (d : ℤ) + c * (b : ℤ), b * d, fun h => (hp.dvd_mul.mp h).elim hb hd, ?_⟩
  push_cast
  field_simp [hb0, hd0]

lemma isPInt_sub {p : ℕ} (hp : p.Prime) {x y : ℚ} (hx : IsPInt p x) (hy : IsPInt p y) :
    IsPInt p (x - y) := by
  rw [sub_eq_add_neg]
  exact isPInt_add hp hx (isPInt_neg hp hy)

lemma isPInt_mul {p : ℕ} (hp : p.Prime) {x y : ℚ} (hx : IsPInt p x) (hy : IsPInt p y) :
    IsPInt p (x * y) := by
  rw [isPInt_iff_exists_frac hp] at hx hy ⊢
  obtain ⟨a, b, hb, rfl⟩ := hx
  obtain ⟨c, d, hd, rfl⟩ := hy
  refine ⟨a * c, b * d, fun h => (hp.dvd_mul.mp h).elim hb hd, ?_⟩
  push_cast
  ring

lemma isPInt_pow {p : ℕ} (hp : p.Prime) {x : ℚ} (hx : IsPInt p x) (k : ℕ) :
    IsPInt p (x ^ k) := by
  induction k with
  | zero => simpa using isPInt_one hp
  | succ k ih => rw [pow_succ]; exact isPInt_mul hp ih hx

/-- Division of a `p`-integral rational by a `p`-adic unit (`a / b` with `p ∤ a`, `p ∤ b`) is `p`-integral. -/
lemma isPInt_div_of_unit {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : IsPInt p x) (hy : ∃ (a : ℤ) (b : ℕ), ¬ (p ∣ a.natAbs) ∧ ¬ (p ∣ b) ∧ y = (a : ℚ) / (b : ℚ)) :
    IsPInt p (x / y) := by
  rw [isPInt_iff_exists_frac hp] at hx ⊢
  obtain ⟨c, d, hd, rfl⟩ := hx
  obtain ⟨a, b, ha, hb, rfl⟩ := hy
  have ha0 : a ≠ 0 := fun h => ha (by simp [h])
  have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => hb (h ▸ dvd_zero p))
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => hd (h ▸ dvd_zero p))
  have haq0 : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha0
  rcases lt_or_gt_of_ne ha0 with ha_neg | ha_pos
  · refine ⟨-(c * (b : ℤ)), d * a.natAbs, fun h => (hp.dvd_mul.mp h).elim hd ha, ?_⟩
    have ha_eq : (a.natAbs : ℚ) = -(a : ℚ) := by
      rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos ha_neg.le, Int.cast_neg]
    push_cast
    rw [ha_eq]
    field_simp [hb0, hd0, haq0]
  · refine ⟨c * (b : ℤ), d * a.natAbs, fun h => (hp.dvd_mul.mp h).elim hd ha, ?_⟩
    have ha_eq : (a.natAbs : ℚ) = (a : ℚ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg ha_pos.le]
    push_cast
    rw [ha_eq]
    field_simp [hb0, hd0, haq0]

/-- Product of two non-`p`-integral rationals is non-`p`-integral. -/
lemma not_isPInt_mul {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : ¬ IsPInt p x) (hy : ¬ IsPInt p y) : ¬ IsPInt p (x * y) := by
  have hpx : p ∣ x.den := by simpa [IsPInt] using hx
  have hpy : p ∣ y.den := by simpa [IsPInt] using hy
  have hnx : ¬ (p ∣ x.num.natAbs) := fun h =>
    hp.not_dvd_one (x.reduced ▸ Nat.dvd_gcd h hpx)
  have hny : ¬ (p ∣ y.num.natAbs) := fun h =>
    hp.not_dvd_one (y.reduced ▸ Nat.dvd_gcd h hpy)
  intro hxy
  rw [isPInt_iff_exists_frac hp] at hxy
  obtain ⟨a, b, hb, heq⟩ := hxy
  have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => hb (h ▸ dvd_zero p))
  have hxden : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have hyden : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
  have hZ : x.num * y.num * (b : ℤ) = a * ((x.den : ℤ) * (y.den : ℤ)) := by
    have hQ : ((x.num * y.num * (b : ℤ) : ℤ) : ℚ) = ((a * ((x.den : ℤ) * (y.den : ℤ)) : ℤ) : ℚ) := by
      push_cast
      have hx_eq : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
      have hy_eq : y = (y.num : ℚ) / (y.den : ℚ) := (Rat.num_div_den y).symm
      rw [hx_eq, hy_eq] at heq
      field_simp [hb0, hxden, hyden] at heq ⊢
      linarith
    exact_mod_cast hQ
  have hnat : x.num.natAbs * y.num.natAbs * b = a.natAbs * (x.den * y.den) := by
    have h := congrArg Int.natAbs hZ
    simpa only [Int.natAbs_mul, Int.natAbs_natCast, mul_assoc] using h
  have hp_lhs : p ∣ x.num.natAbs * y.num.natAbs * b := by
    rw [hnat]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hpx y.den) a.natAbs
  rcases hp.dvd_mul.mp hp_lhs with h1 | h2
  · exact (hp.dvd_mul.mp h1).elim hnx hny
  · exact hb h2

/-- Stripping the exact `p`-power from the denominator of `q` yields a `p`-adic unit when `p ∣ q.den`. -/
lemma strip_p_pow {p : ℕ} (hp : p.Prime) (q : ℚ) :
    let e := q.den.factorization p
    ∃ b : ℕ, ¬ (p ∣ b) ∧ (p : ℚ) ^ e * q = (q.num : ℚ) / (b : ℚ) := by
  intro e
  have hd0 : q.den ≠ 0 := q.den_nz
  have hpe : p ^ e ∣ q.den := Nat.ordProj_dvd q.den p
  obtain ⟨b, hb_eq⟩ := hpe
  have hpb : ¬ (p ∣ b) := by
    intro hpb'
    obtain ⟨c, rfl⟩ := hpb'
    have hpow : p ^ (e + 1) ∣ q.den := ⟨c, by rw [hb_eq]; ring⟩
    have hle : e + 1 ≤ e := (hp.pow_dvd_iff_le_factorization hd0).mp hpow
    omega
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => hpb (h ▸ dvd_zero p))
  refine ⟨b, hpb, ?_⟩
  have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  conv_lhs => rw [hq, hb_eq]
  push_cast
  field_simp [hp0, hb0]

/- ### Part 2: Formal-group subgroup on any `p`-integral Weierstrass curve over `ℚ` -/

/-- A Weierstrass curve over `ℚ` has `p`-integral coefficients. -/
def CurvePIntegral (W : WeierstrassCurve.Affine ℚ) (p : ℕ) : Prop :=
  IsPInt p W.a₁ ∧ IsPInt p W.a₂ ∧ IsPInt p W.a₃ ∧ IsPInt p W.a₄ ∧ IsPInt p W.a₆

/-- On a `p`-integral Weierstrass curve, `p`-integrality of `X` implies `p`-integrality of `Y`. -/
theorem isPInt_Y_of_isPInt_X {W : WeierstrassCurve.Affine ℚ} {p : ℕ} (hp : p.Prime)
    (hW : CurvePIntegral W p) {X Y : ℚ} (heq : W.Equation X Y) (hX : IsPInt p X) :
    IsPInt p Y := by
  obtain ⟨ha1, ha2, ha3, ha4, ha6⟩ := hW
  have hB : IsPInt p (W.a₁ * X + W.a₃) := isPInt_add hp (isPInt_mul hp ha1 hX) ha3
  have hC : IsPInt p (X ^ 3 + W.a₂ * X ^ 2 + W.a₄ * X + W.a₆) :=
    isPInt_add hp (isPInt_add hp (isPInt_add hp (isPInt_pow hp hX 3)
      (isPInt_mul hp ha2 (isPInt_pow hp hX 2))) (isPInt_mul hp ha4 hX)) ha6
  rw [isPInt_iff_exists_frac hp] at hB hC
  obtain ⟨bNum, bDen, hpb, hbEq⟩ := hB
  obtain ⟨cNum, cDen, hpc, hcEq⟩ := hC
  intro hpY
  have hYn : ¬ (p ∣ Y.num.natAbs) := fun h =>
    hp.not_dvd_one (Y.reduced ▸ Nat.dvd_gcd h hpY)
  have hYeq : Y ^ 2 + (W.a₁ * X + W.a₃) * Y = X ^ 3 + W.a₂ * X ^ 2 + W.a₄ * X + W.a₆ := by
    rw [WeierstrassCurve.Affine.equation_iff] at heq
    linear_combination heq
  rw [hbEq, hcEq, (Rat.num_div_den Y).symm] at hYeq
  have hb0 : (bDen : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => hpb (h ▸ dvd_zero p))
  have hc0 : (cDen : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => hpc (h ▸ dvd_zero p))
  have hYd0 : (Y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Y.den_nz
  have hZ : Y.num ^ 2 * (bDen : ℤ) * (cDen : ℤ) +
      bNum * Y.num * (Y.den : ℤ) * (cDen : ℤ) =
      cNum * (bDen : ℤ) * (Y.den : ℤ) ^ 2 := by
    have hQ : ((Y.num ^ 2 * (bDen : ℤ) * (cDen : ℤ) +
        bNum * Y.num * (Y.den : ℤ) * (cDen : ℤ) : ℤ) : ℚ) =
        ((cNum * (bDen : ℤ) * (Y.den : ℤ) ^ 2 : ℤ) : ℚ) := by
      push_cast
      field_simp [hb0, hc0, hYd0] at hYeq
      linear_combination hYeq
    exact_mod_cast hQ
  have hpZ : (p : ℤ) ∣ Y.num ^ 2 * (bDen : ℤ) * (cDen : ℤ) := by
    have hpYd : (p : ℤ) ∣ (Y.den : ℤ) := Int.ofNat_dvd.mpr hpY
    obtain ⟨q, hq⟩ := hpYd
    refine ⟨cNum * (bDen : ℤ) * (Y.den : ℤ) * q - bNum * Y.num * (cDen : ℤ) * q, ?_⟩
    linear_combination hZ + (cNum * (bDen : ℤ) * (Y.den : ℤ) - bNum * Y.num * (cDen : ℤ)) * hq
  have hpN : p ∣ Y.num.natAbs ^ 2 * bDen * cDen := by
    have h := Int.natCast_dvd.mp hpZ
    simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using h
  rcases hp.dvd_mul.mp hpN with h1 | h2
  · rcases hp.dvd_mul.mp h1 with h3 | h4
    · exact hYn (hp.dvd_of_dvd_pow h3)
    · exact hpb h4
  · exact hpc h2

/-- On a `p`-integral Weierstrass curve, any point with `p ∣ X.den` has exact pole orders
`v_p(X.den) = 2 r` and `v_p(Y.den) = 3 r` for some `r ≥ 1`. -/
theorem pole_order_of_not_isPInt_X {W : WeierstrassCurve.Affine ℚ} {p : ℕ} (hp : p.Prime)
    (hW : CurvePIntegral W p) {X Y : ℚ} (heq : W.Equation X Y) (hX : ¬ IsPInt p X) :
    ∃ r : ℕ, 1 ≤ r ∧ X.den.factorization p = 2 * r ∧ Y.den.factorization p = 3 * r := by
  obtain ⟨ha1, ha2, ha3, ha4, ha6⟩ := hW
  have hpX : p ∣ X.den := by simpa [IsPInt] using hX
  have hXn : ¬ (p ∣ X.num.natAbs) := fun h =>
    hp.not_dvd_one (X.reduced ▸ Nat.dvd_gcd h hpX)
  let e := X.den.factorization p
  let f := Y.den.factorization p
  have he1 : 1 ≤ e := (hp.dvd_iff_one_le_factorization X.den_nz).mp hpX
  -- Clear all denominators of W.aᵢ into a single denominator M coprime to p
  rw [isPInt_iff_exists_frac hp] at ha1 ha2 ha3 ha4 ha6
  obtain ⟨n1, d1, hpd1, h1eq⟩ := ha1
  obtain ⟨n2, d2, hpd2, h2eq⟩ := ha2
  obtain ⟨n3, d3, hpd3, h3eq⟩ := ha3
  obtain ⟨n4, d4, hpd4, h4eq⟩ := ha4
  obtain ⟨n6, d6, hpd6, h6eq⟩ := ha6
  let M : ℕ := d1 * d2 * d3 * d4 * d6
  have hpM : ¬ (p ∣ M) := fun h => by
    dsimp only [M] at h
    rcases hp.dvd_mul.mp h with h | h6
    · rcases hp.dvd_mul.mp h with h | h4
      · rcases hp.dvd_mul.mp h with h | h3
        · exact (hp.dvd_mul.mp h).elim hpd1 hpd2
        · exact hpd3 h3
      · exact hpd4 h4
    · exact hpd6 h6
  let A1 : ℤ := n1 * (d2 * d3 * d4 * d6 : ℕ)
  let A2 : ℤ := n2 * (d1 * d3 * d4 * d6 : ℕ)
  let A3 : ℤ := n3 * (d1 * d2 * d4 * d6 : ℕ)
  let A4 : ℤ := n4 * (d1 * d2 * d3 * d6 : ℕ)
  let A6 : ℤ := n6 * (d1 * d2 * d3 * d4 : ℕ)
  have hM0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => hpM (h ▸ dvd_zero p))
  have hd10 : (d1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => hpd1 (h ▸ dvd_zero p))
  have hd20 : (d2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => hpd2 (h ▸ dvd_zero p))
  have hd30 : (d3 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => hpd3 (h ▸ dvd_zero p))
  have hd40 : (d4 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => hpd4 (h ▸ dvd_zero p))
  have hd60 : (d6 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => hpd6 (h ▸ dvd_zero p))
  have hA1 : (A1 : ℚ) = (M : ℚ) * W.a₁ := by dsimp only [A1, M]; rw [h1eq]; push_cast; field_simp [hd10]
  have hA2 : (A2 : ℚ) = (M : ℚ) * W.a₂ := by dsimp only [A2, M]; rw [h2eq]; push_cast; field_simp [hd20]
  have hA3 : (A3 : ℚ) = (M : ℚ) * W.a₃ := by dsimp only [A3, M]; rw [h3eq]; push_cast; field_simp [hd30]
  have hA4 : (A4 : ℚ) = (M : ℚ) * W.a₄ := by dsimp only [A4, M]; rw [h4eq]; push_cast; field_simp [hd40]
  have hA6 : (A6 : ℚ) = (M : ℚ) * W.a₆ := by dsimp only [A6, M]; rw [h6eq]; push_cast; field_simp [hd60]
  have hZ : (M : ℤ) * (X.den : ℤ) ^ 3 * Y.num ^ 2 +
      (A1 * X.num * (X.den : ℤ) ^ 2 + A3 * (X.den : ℤ) ^ 3) * Y.num * (Y.den : ℤ) =
      (Y.den : ℤ) ^ 2 * ((M : ℤ) * X.num ^ 3 + A2 * X.num ^ 2 * (X.den : ℤ) +
        A4 * X.num * (X.den : ℤ) ^ 2 + A6 * (X.den : ℤ) ^ 3) := by
    have hEqQ : Y ^ 2 + W.a₁ * X * Y + W.a₃ * Y = X ^ 3 + W.a₂ * X ^ 2 + W.a₄ * X + W.a₆ := by
      rw [WeierstrassCurve.Affine.equation_iff] at heq
      linear_combination heq
    have hQ : (((M : ℤ) * (X.den : ℤ) ^ 3 * Y.num ^ 2 +
        (A1 * X.num * (X.den : ℤ) ^ 2 + A3 * (X.den : ℤ) ^ 3) * Y.num * (Y.den : ℤ) : ℤ) : ℚ) =
        (((Y.den : ℤ) ^ 2 * ((M : ℤ) * X.num ^ 3 + A2 * X.num ^ 2 * (X.den : ℤ) +
          A4 * X.num * (X.den : ℤ) ^ 2 + A6 * (X.den : ℤ) ^ 3) : ℤ) : ℚ) := by
      push_cast
      rw [hA1, hA2, hA3, hA4, hA6]
      have hXnum : (X.num : ℚ) = X * (X.den : ℚ) := by linarith [X.mul_den_eq_num]
      have hYnum : (Y.num : ℚ) = Y * (Y.den : ℚ) := by linarith [Y.mul_den_eq_num]
      rw [hXnum, hYnum]
      linear_combination (M : ℚ) * (X.den : ℚ) ^ 3 * (Y.den : ℚ) ^ 2 * hEqQ
    exact_mod_cast hQ
  -- Let R := M * X.num^3 + A2 * X.num^2 * X.den + A4 * X.num * X.den^2 + A6 * X.den^3; p ∤ R.
  let R : ℤ := (M : ℤ) * X.num ^ 3 + A2 * X.num ^ 2 * (X.den : ℤ) +
    A4 * X.num * (X.den : ℤ) ^ 2 + A6 * (X.den : ℤ) ^ 3
  have hpR : ¬ ((p : ℤ) ∣ R) := by
    intro hdiv
    have hpXd : (p : ℤ) ∣ (X.den : ℤ) := Int.ofNat_dvd.mpr hpX
    obtain ⟨q, hq⟩ := hpXd
    have hpM_X3 : (p : ℤ) ∣ (M : ℤ) * X.num ^ 3 := by
      obtain ⟨t, ht⟩ := hdiv
      refine ⟨t - A2 * X.num ^ 2 * q - A4 * X.num * (X.den : ℤ) * q - A6 * (X.den : ℤ) ^ 2 * q, ?_⟩
      dsimp only [R] at ht
      linear_combination ht - (A2 * X.num ^ 2 + A4 * X.num * (X.den : ℤ) + A6 * (X.den : ℤ) ^ 2) * hq
    have hpN : p ∣ M * X.num.natAbs ^ 3 := by
      have h := Int.natCast_dvd.mp hpM_X3
      simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using h
    rcases hp.dvd_mul.mp hpN with h1 | h2
    · exact hpM h1
    · exact hXn (hp.dvd_of_dvd_pow h2)
  have hpe_dvd : (p : ℤ) ^ e ∣ (X.den : ℤ) := Int.ofNat_dvd.mpr (Nat.ordProj_dvd X.den p)
  have hpf_dvd : (p : ℤ) ^ f ∣ (Y.den : ℤ) := Int.ofNat_dvd.mpr (Nat.ordProj_dvd Y.den p)
  have hpf_ndvd : ¬ ((p : ℤ) ^ (f + 1) ∣ (Y.den : ℤ)) := fun h => by
    have hN : p ^ (f + 1) ∣ Y.den := Int.ofNat_dvd.mp h
    have hle : f + 1 ≤ f := (hp.pow_dvd_iff_le_factorization Y.den_nz).mp hN
    omega
  have hpe_ndvd : ¬ ((p : ℤ) ^ (e + 1) ∣ (X.den : ℤ)) := fun h => by
    have hN : p ^ (e + 1) ∣ X.den := Int.ofNat_dvd.mp h
    have hle : e + 1 ≤ e := (hp.pow_dvd_iff_le_factorization X.den_nz).mp hN
    omega
  -- Helper: p^k ∣ x ↔ k ≤ v_p(x) for prime power divisibility of products
  have hR_not_dvd : ¬ (p ∣ R.natAbs) := fun h => hpR (Int.natCast_dvd.mpr h)
  have hR0 : R.natAbs ≠ 0 := fun h => hR_not_dvd (h ▸ dvd_zero p)
  have hRHS_val : (Y.den ^ 2 * R.natAbs).factorization p = 2 * f := by
    rw [Nat.factorization_mul (pow_ne_zero 2 Y.den_nz) hR0, Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.factorization_eq_zero_of_not_dvd hR_not_dvd, add_zero]
  have hRHS_ndvd : ¬ ((p : ℤ) ^ (2 * f + 1) ∣ (Y.den : ℤ) ^ 2 * R) := fun h => by
    have hN : p ^ (2 * f + 1) ∣ Y.den ^ 2 * R.natAbs := by
      have := Int.natCast_dvd.mp h
      simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using this
    have hle : 2 * f + 1 ≤ (Y.den ^ 2 * R.natAbs).factorization p :=
      (hp.pow_dvd_iff_le_factorization (mul_ne_zero (pow_ne_zero 2 Y.den_nz) hR0)).mp hN
    omega
  -- First show e < f (if f ≤ e then p^(2f+1) divides LHS = RHS, contradiction)
  have hef : e < f := by
    by_contra hle
    push Not at hle
    have h1 : (p : ℤ) ^ (2 * f + 1) ∣ (X.den : ℤ) ^ 3 :=
      (pow_dvd_pow (p : ℤ) (show 2 * f + 1 ≤ 3 * e by omega)).trans
        (by simpa [← pow_mul, mul_comm] using pow_dvd_pow_of_dvd hpe_dvd 3)
    have h2 : (p : ℤ) ^ (2 * f + 1) ∣ (X.den : ℤ) ^ 2 * (Y.den : ℤ) := by
      have ha : (p : ℤ) ^ (2 * e) ∣ (X.den : ℤ) ^ 2 := by
        simpa [← pow_mul, mul_comm] using pow_dvd_pow_of_dvd hpe_dvd 2
      have hb : (p : ℤ) ^ (2 * e + f) ∣ (X.den : ℤ) ^ 2 * (Y.den : ℤ) := by
        rw [pow_add]; exact mul_dvd_mul ha hpf_dvd
      exact (pow_dvd_pow (p : ℤ) (show 2 * f + 1 ≤ 2 * e + f by omega)).trans hb
    have h3 : (p : ℤ) ^ (2 * f + 1) ∣ (X.den : ℤ) ^ 3 * (Y.den : ℤ) :=
      dvd_mul_of_dvd_left h1 (Y.den : ℤ)
    have hLHS : (p : ℤ) ^ (2 * f + 1) ∣ (Y.den : ℤ) ^ 2 * R := by
      rw [← hZ]
      refine dvd_add ?_ ?_
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h1 (M : ℤ)) (Y.num ^ 2)
      · have hsplit : (A1 * X.num * (X.den : ℤ) ^ 2 + A3 * (X.den : ℤ) ^ 3) * Y.num * (Y.den : ℤ) =
            (A1 * X.num * Y.num) * ((X.den : ℤ) ^ 2 * (Y.den : ℤ)) +
            (A3 * Y.num) * ((X.den : ℤ) ^ 3 * (Y.den : ℤ)) := by ring
        rw [hsplit]
        exact dvd_add (dvd_mul_of_dvd_right h2 _) (dvd_mul_of_dvd_right h3 _)
    exact hRHS_ndvd hLHS
  -- Since 1 ≤ e < f, p ∣ Y.den, so p ∤ Y.num.natAbs!
  have hpY : p ∣ Y.den := (hp.dvd_iff_one_le_factorization Y.den_nz).mpr (by omega)
  have hYn : ¬ (p ∣ Y.num.natAbs) := fun h =>
    hp.not_dvd_one (Y.reduced ▸ Nat.dvd_gcd h hpY)
  -- Show 2 * f = 3 * e!
  have h2f_eq_3e : 2 * f = 3 * e := by
    have hT1_dvd : (p : ℤ) ^ (3 * e) ∣ (M : ℤ) * (X.den : ℤ) ^ 3 * Y.num ^ 2 := by
      have ha : (p : ℤ) ^ (3 * e) ∣ (X.den : ℤ) ^ 3 := by
        simpa [← pow_mul, mul_comm] using pow_dvd_pow_of_dvd hpe_dvd 3
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ha (M : ℤ)) (Y.num ^ 2)
    have hT2_dvd : (p : ℤ) ^ (3 * e + 1) ∣
        (A1 * X.num * (X.den : ℤ) ^ 2 + A3 * (X.den : ℤ) ^ 3) * Y.num * (Y.den : ℤ) := by
      have ha : (p : ℤ) ^ (2 * e) ∣ (X.den : ℤ) ^ 2 := by
        simpa [← pow_mul, mul_comm] using pow_dvd_pow_of_dvd hpe_dvd 2
      have hb : (p : ℤ) ^ (3 * e + 1) ∣ (X.den : ℤ) ^ 2 * (Y.den : ℤ) := by
        have : (p : ℤ) ^ (2 * e + f) ∣ (X.den : ℤ) ^ 2 * (Y.den : ℤ) := by
          rw [pow_add]; exact mul_dvd_mul ha hpf_dvd
        exact (pow_dvd_pow (p : ℤ) (show 3 * e + 1 ≤ 2 * e + f by omega)).trans this
      have hc : (p : ℤ) ^ (3 * e + 1) ∣ (X.den : ℤ) ^ 3 * (Y.den : ℤ) := by
        have : (p : ℤ) ^ (3 * e + f) ∣ (X.den : ℤ) ^ 3 * (Y.den : ℤ) := by
          rw [pow_add]
          exact mul_dvd_mul (by simpa [← pow_mul, mul_comm] using pow_dvd_pow_of_dvd hpe_dvd 3) hpf_dvd
        exact (pow_dvd_pow (p : ℤ) (show 3 * e + 1 ≤ 3 * e + f by omega)).trans this
      have hsplit : (A1 * X.num * (X.den : ℤ) ^ 2 + A3 * (X.den : ℤ) ^ 3) * Y.num * (Y.den : ℤ) =
          (A1 * X.num * Y.num) * ((X.den : ℤ) ^ 2 * (Y.den : ℤ)) +
          (A3 * Y.num) * ((X.den : ℤ) ^ 3 * (Y.den : ℤ)) := by ring
      rw [hsplit]
      exact dvd_add (dvd_mul_of_dvd_right hb _) (dvd_mul_of_dvd_right hc _)
    have hT1_ndvd : ¬ ((p : ℤ) ^ (3 * e + 1) ∣ (M : ℤ) * (X.den : ℤ) ^ 3 * Y.num ^ 2) := fun h => by
      have hN : p ^ (3 * e + 1) ∣ M * X.den ^ 3 * Y.num.natAbs ^ 2 := by
        have := Int.natCast_dvd.mp h
        simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using this
      have hMne : M ≠ 0 := fun h0 => hpM (h0 ▸ dvd_zero p)
      have hYne : Y.num.natAbs ≠ 0 := fun h0 => hYn (h0 ▸ dvd_zero p)
      have hval : (M * X.den ^ 3 * Y.num.natAbs ^ 2).factorization p = 3 * e := by
        rw [Nat.factorization_mul (mul_ne_zero hMne (pow_ne_zero 3 X.den_nz)) (pow_ne_zero 2 hYne),
          Nat.factorization_mul hMne (pow_ne_zero 3 X.den_nz),
          Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_pow, Nat.factorization_pow,
          Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
          Nat.factorization_eq_zero_of_not_dvd hpM, Nat.factorization_eq_zero_of_not_dvd hYn]
        omega
      have hle : 3 * e + 1 ≤ (M * X.den ^ 3 * Y.num.natAbs ^ 2).factorization p :=
        (hp.pow_dvd_iff_le_factorization
          (mul_ne_zero (mul_ne_zero hMne (pow_ne_zero 3 X.den_nz)) (pow_ne_zero 2 hYne))).mp hN
      omega
    -- Therefore p^(3e) ∣ RHS and ¬ p^(3e+1) ∣ RHS!
    have h3e_le_2f : 3 * e ≤ 2 * f := by
      have h3e_RHS : (p : ℤ) ^ (3 * e) ∣ (Y.den : ℤ) ^ 2 * R := by
        rw [← hZ]
        exact dvd_add hT1_dvd ((pow_dvd_pow (p : ℤ) (by omega)).trans hT2_dvd)
      have hN : p ^ (3 * e) ∣ Y.den ^ 2 * R.natAbs := by
        have := Int.natCast_dvd.mp h3e_RHS
        simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using this
      have hle := (hp.pow_dvd_iff_le_factorization (mul_ne_zero (pow_ne_zero 2 Y.den_nz) hR0)).mp hN
      omega
    have h2f_le_3e : 2 * f ≤ 3 * e := by
      by_contra hgt
      push Not at hgt
      have hRHS_3e1 : (p : ℤ) ^ (3 * e + 1) ∣ (Y.den : ℤ) ^ 2 * R := by
        have ha : (p : ℤ) ^ (2 * f) ∣ (Y.den : ℤ) ^ 2 := by
          simpa [← pow_mul, mul_comm] using pow_dvd_pow_of_dvd hpf_dvd 2
        exact (pow_dvd_pow (p : ℤ) (by omega)).trans (dvd_mul_of_dvd_left ha R)
      have hT1_3e1 : (p : ℤ) ^ (3 * e + 1) ∣ (M : ℤ) * (X.den : ℤ) ^ 3 * Y.num ^ 2 := by
        have hsub : (M : ℤ) * (X.den : ℤ) ^ 3 * Y.num ^ 2 =
            (Y.den : ℤ) ^ 2 * R -
            (A1 * X.num * (X.den : ℤ) ^ 2 + A3 * (X.den : ℤ) ^ 3) * Y.num * (Y.den : ℤ) := by
          linear_combination hZ
        rw [hsub]
        exact dvd_sub hRHS_3e1 hT2_dvd
      exact hT1_ndvd hT1_3e1
    omega
  exact ⟨f - e, by omega, by omega, by omega⟩

/-- Exact chord-addition numerator identity on a general long Weierstrass curve. -/
private theorem weierstrass_addX_num {W : WeierstrassCurve.Affine ℚ} {X₁ Y₁ X₃ Y₃ : ℚ}
    (h1 : W.Equation X₁ Y₁) (h3 : W.Equation X₃ Y₃) (hne : X₁ ≠ X₃) :
    W.addX X₁ X₃ ((Y₁ - Y₃) / (X₁ - X₃)) * (X₁ - X₃) ^ 2 =
      X₁ ^ 2 * X₃ + X₁ * X₃ ^ 2 + 2 * W.a₂ * X₁ * X₃ - W.a₁ * X₁ * Y₃ + W.a₄ * X₁ -
      W.a₁ * X₃ * Y₁ + W.a₄ * X₃ - 2 * Y₁ * Y₃ - W.a₃ * Y₁ - W.a₃ * Y₃ + 2 * W.a₆ := by
  rw [WeierstrassCurve.Affine.equation_iff] at h1 h3
  have hsub : X₁ - X₃ ≠ 0 := sub_ne_zero.mpr hne
  simp only [WeierstrassCurve.Affine.addX]
  field_simp [hsub]
  linear_combination h1 + h3

/-- **General Formal-Group Subgroup Theorem**:
For every prime `p` (including `p = 2, 3`) and every `p`-integral Weierstrass curve `W` over `ℚ`,
the set `E₁(ℚ_p) = {0} ∪ {(X, Y) : p ∣ X.den}` is an `AddSubgroup` of `W.Point`. -/
def formalGroupSubgroup (W : WeierstrassCurve.Affine ℚ) {p : ℕ} (hp : p.Prime)
    (hW : CurvePIntegral W p) : AddSubgroup W.Point where
  carrier := { P | match P with | 0 => True | .some X _ _ => ¬ IsPInt p X }
  zero_mem' := trivial
  neg_mem' := by
    intro P hP
    cases P with
    | zero => trivial
    | some X Y h => exact hP
  add_mem' := by
    intro P₁ P₂ hP₁ hP₂
    cases P₁ with
    | zero =>
      rw [← WeierstrassCurve.Affine.Point.zero_def, zero_add]
      exact hP₂
    | some X₁ Y₁ h₁ =>
      cases P₂ with
      | zero =>
        rw [← WeierstrassCurve.Affine.Point.zero_def, add_zero]
        exact hP₁
      | some X₂ Y₂ h₂ =>
        change ¬ IsPInt p X₁ at hP₁
        change ¬ IsPInt p X₂ at hP₂
        -- Consider P₃ = P₁ + P₂
        generalize hP₃ : WeierstrassCurve.Affine.Point.some X₁ Y₁ h₁ +
            WeierstrassCurve.Affine.Point.some X₂ Y₂ h₂ = P₃
        cases P₃ with
        | zero => trivial
        | some X₃ Y₃ h₃ =>
          change ¬ IsPInt p X₃
          intro hX₃
          have hY₃ : IsPInt p Y₃ := isPInt_Y_of_isPInt_X hp hW h₃.1 hX₃
          obtain ⟨ha1, ha2, ha3, ha4, ha6⟩ := hW
          have hYneg3 : IsPInt p (W.negY X₃ Y₃) := by
            rw [WeierstrassCurve.Affine.negY]
            exact isPInt_sub hp (isPInt_sub hp (isPInt_neg hp hY₃) (isPInt_mul hp ha1 hX₃)) ha3
          have hne : X₁ ≠ X₃ := fun he => hP₁ (he ▸ hX₃)
          -- In AddCommGroup W.Point: -P₂ = P₁ + (-P₃)
          have hrel : -WeierstrassCurve.Affine.Point.some X₂ Y₂ h₂ =
              WeierstrassCurve.Affine.Point.some X₁ Y₁ h₁ +
              -WeierstrassCurve.Affine.Point.some X₃ Y₃ h₃ := by
            rw [← hP₃]; abel
          rw [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.neg_some,
            WeierstrassCurve.Affine.Point.add_of_X_ne hne] at hrel
          have hX₂_eq : X₂ = W.addX X₁ X₃ ((Y₁ - W.negY X₃ Y₃) / (X₁ - X₃)) := by
            have h := (WeierstrassCurve.Affine.Point.some.inj hrel).1
            simpa [WeierstrassCurve.Affine.slope_of_X_ne hne] using h
          have hEqNeg3 : W.Equation X₃ (W.negY X₃ Y₃) :=
            (WeierstrassCurve.Affine.equation_neg X₃ Y₃).mpr h₃.1
          have hnum := weierstrass_addX_num h₁.1 hEqNeg3 hne
          rw [← hX₂_eq] at hnum
          -- Use exact pole orders v_p(X₁.den) = 2r, v_p(Y₁.den) = 3r (r ≥ 1)
          obtain ⟨r, hr1, heX, heY⟩ := pole_order_of_not_isPInt_X hp ⟨ha1, ha2, ha3, ha4, ha6⟩ h₁.1 hP₁
          obtain ⟨bX, hpbX, hX1_strip⟩ := strip_p_pow hp X₁
          obtain ⟨bY, hpbY, hY1_strip⟩ := strip_p_pow hp Y₁
          rw [heX] at hX1_strip
          rw [heY] at hY1_strip
          let uX : ℚ := (p : ℚ) ^ (2 * r) * X₁
          let uY : ℚ := (p : ℚ) ^ (3 * r) * Y₁
          have huX_int : IsPInt p uX :=
            (isPInt_iff_exists_frac hp).mpr ⟨X₁.num, bX, hpbX, hX1_strip⟩
          have huY_int : IsPInt p uY :=
            (isPInt_iff_exists_frac hp).mpr ⟨Y₁.num, bY, hpbY, hY1_strip⟩
          have hpX1 : p ∣ X₁.den := by simpa [IsPInt] using hP₁
          have hpX1n : ¬ (p ∣ X₁.num.natAbs) := fun h =>
            hp.not_dvd_one (X₁.reduced ▸ Nat.dvd_gcd h hpX1)
          -- Scale hnum by p^(4*r):
          let pr : ℚ := (p : ℚ) ^ r
          have hpr_int : IsPInt p pr := isPInt_pow hp (isPInt_nat hp p) r
          have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
          have h4r_eq : X₂ * (uX - pr ^ 2 * X₃) ^ 2 =
              uX ^ 2 * X₃ + pr ^ 2 * uX * (X₃ ^ 2 + 2 * W.a₂ * X₃ - W.a₁ * W.negY X₃ Y₃ + W.a₄) +
              pr * uY * (-W.a₁ * X₃ - 2 * W.negY X₃ Y₃ - W.a₃) +
              pr ^ 4 * (W.a₄ * X₃ - W.a₃ * W.negY X₃ Y₃ + 2 * W.a₆) := by
            have hpow2 : pr ^ 2 = (p : ℚ) ^ (2 * r) := by dsimp only [pr]; rw [← pow_mul]; ring_nf
            have hpow3 : pr ^ 3 = (p : ℚ) ^ (3 * r) := by dsimp only [pr]; rw [← pow_mul]; ring_nf
            have hpow4 : pr ^ 4 = (p : ℚ) ^ (4 * r) := by dsimp only [pr]; rw [← pow_mul]; ring_nf
            dsimp only [uX, uY]
            rw [← hpow2, ← hpow3]
            linear_combination pr ^ 4 * hnum
          -- RHS is p-integral
          have hRHS_int : IsPInt p (uX ^ 2 * X₃ +
              pr ^ 2 * uX * (X₃ ^ 2 + 2 * W.a₂ * X₃ - W.a₁ * W.negY X₃ Y₃ + W.a₄) +
              pr * uY * (-W.a₁ * X₃ - 2 * W.negY X₃ Y₃ - W.a₃) +
              pr ^ 4 * (W.a₄ * X₃ - W.a₃ * W.negY X₃ Y₃ + 2 * W.a₆)) := by
            have h2 := isPInt_nat hp 2
            refine isPInt_add hp (isPInt_add hp (isPInt_add hp ?_ ?_) ?_) ?_
            · exact isPInt_mul hp (isPInt_pow hp huX_int 2) hX₃
            · exact isPInt_mul hp (isPInt_mul hp (isPInt_pow hp hpr_int 2) huX_int)
                (isPInt_add hp (isPInt_sub hp (isPInt_add hp (isPInt_pow hp hX₃ 2)
                  (isPInt_mul hp (isPInt_mul hp h2 ha2) hX₃)) (isPInt_mul hp ha1 hYneg3)) ha4)
            · exact isPInt_mul hp (isPInt_mul hp hpr_int huY_int)
                (isPInt_sub hp (isPInt_sub hp (isPInt_neg hp (isPInt_mul hp ha1 hX₃))
                  (isPInt_mul hp h2 hYneg3)) ha3)
            · exact isPInt_mul hp (isPInt_pow hp hpr_int 4)
                (isPInt_add hp (isPInt_sub hp (isPInt_mul hp ha4 hX₃) (isPInt_mul hp ha3 hYneg3))
                  (isPInt_mul hp h2 ha6))
          -- (uX - pr^2 * X₃)^2 is a p-adic unit!
          have hden_unit : ∃ (a : ℤ) (b : ℕ), ¬ (p ∣ a.natAbs) ∧ ¬ (p ∣ b) ∧
              (uX - pr ^ 2 * X₃) ^ 2 = (a : ℚ) / (b : ℚ) := by
            rw [isPInt_iff_exists_frac hp] at hX₃
            obtain ⟨c3, d3, hpd3, hX3_eq⟩ := hX₃
            have hbd : ¬ (p ∣ bX * d3) := fun h => (hp.dvd_mul.mp h).elim hpbX hpd3
            have hbd2 : ¬ (p ∣ (bX * d3) ^ 2) := fun h => hbd (hp.dvd_of_dvd_pow h)
            let num1 : ℤ := X₁.num * (d3 : ℤ) - (p : ℤ) ^ (2 * r) * c3 * (bX : ℤ)
            have hp_num1 : ¬ (p ∣ num1.natAbs) := by
              intro hdiv
              have hpZ : (p : ℤ) ∣ num1 := Int.natCast_dvd.mpr hdiv
              have hp2r : (p : ℤ) ∣ (p : ℤ) ^ (2 * r) := dvd_pow_self (p : ℤ) (by omega)
              have hpXd : (p : ℤ) ∣ X₁.num * (d3 : ℤ) := by
                have hsplit : X₁.num * (d3 : ℤ) = num1 + (p : ℤ) ^ (2 * r) * (c3 * (bX : ℤ)) := by
                  dsimp only [num1]; ring
                rw [hsplit]
                exact dvd_add hpZ (dvd_mul_of_dvd_left hp2r _)
              have hpN : p ∣ X₁.num.natAbs * d3 := by
                have h := Int.natCast_dvd.mp hpXd
                simpa only [Int.natAbs_mul, Int.natAbs_natCast] using h
              exact (hp.dvd_mul.mp hpN).elim hpX1n hpd3
            refine ⟨num1 ^ 2, (bX * d3) ^ 2, ?_, hbd2, ?_⟩
            · intro hdiv
              rw [Int.natAbs_pow] at hdiv
              exact hp_num1 (hp.dvd_of_dvd_pow hdiv)
            · have hbX0 : (bX : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => hpbX (h ▸ dvd_zero p))
              have hd30 : (d3 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => hpd3 (h ▸ dvd_zero p))
              have hdiff : uX - pr ^ 2 * X₃ = (num1 : ℚ) / ((bX * d3 : ℕ) : ℚ) := by
                have hpow2 : pr ^ 2 = (p : ℚ) ^ (2 * r) := by dsimp only [pr]; rw [← pow_mul]; ring_nf
                rw [hpow2]
                change (p : ℚ) ^ (2 * r) * X₁ - (p : ℚ) ^ (2 * r) * X₃ = _
                rw [hX1_strip, hX3_eq]
                dsimp only [num1]
                push_cast
                field_simp [hbX0, hd30]
              rw [hdiff, div_pow]
              push_cast
              rfl
          have hden_ne : (uX - pr ^ 2 * X₃) ^ 2 ≠ 0 := by
            obtain ⟨a, b, ha, hb, heq⟩ := hden_unit
            rw [heq]
            exact div_ne_zero (Int.cast_ne_zero.mpr (fun h => ha (by simp [h])))
              (Nat.cast_ne_zero.mpr (fun h => hb (h ▸ dvd_zero p)))
          have hX₂_div : X₂ = (uX ^ 2 * X₃ +
              pr ^ 2 * uX * (X₃ ^ 2 + 2 * W.a₂ * X₃ - W.a₁ * W.negY X₃ Y₃ + W.a₄) +
              pr * uY * (-W.a₁ * X₃ - 2 * W.negY X₃ Y₃ - W.a₃) +
              pr ^ 4 * (W.a₄ * X₃ - W.a₃ * W.negY X₃ Y₃ + 2 * W.a₆)) /
              (uX - pr ^ 2 * X₃) ^ 2 :=
            eq_div_of_mul_eq hden_ne h4r_eq
          exact hP₂ (hX₂_div ▸ isPInt_div_of_unit hp hRHS_int hden_unit)

/- ### Part 3: Fixed-total fibers `E_{n, S}`: formal-group non-cancellation for all `k : ℤ` -/

/-- The globally minimal long Weierstrass model `Y² + 2 S X Y + M Y = X³` for the fixed-total
cubic curve `E_{n, S} : x³ + y³ + z³ = n, x + y + z = S`, where `M = (S³ - n)/3`. -/
def fixedTotalCurve (S M : ℚ) : WeierstrassCurve.Affine ℚ :=
  ⟨2 * S, 0, M, 0, 0⟩

lemma fixedTotalCurve_pIntegral {S M : ℚ} {p : ℕ} (hp : p.Prime)
    (hS : IsPInt p S) (hM : IsPInt p M) : CurvePIntegral (fixedTotalCurve S M) p := by
  refine ⟨isPInt_mul hp (isPInt_nat hp 2) hS, isPInt_zero hp, hM, isPInt_zero hp, isPInt_zero hp⟩

/-- If `n, S : ℤ` with `3 ∤ S³ - n`, then `E_{n, S}` has no `3`-integral rational point at all. -/
theorem fixedTotal_three_adic_empty_of_not_dvd_diff {n S : ℤ} (h3 : ¬ ((3 : ℤ) ∣ S ^ 3 - n))
    {x y z : ℚ} (hS : x + y + z = S) (hn : x ^ 3 + y ^ 3 + z ^ 3 = n) :
    ¬ (IsPInt 3 x ∧ IsPInt 3 y ∧ IsPInt 3 z) := by
  intro ⟨hx, hy, hz⟩
  have hp3 : Nat.Prime 3 := by decide
  have hprod : IsPInt 3 ((x + y) * (y + z) * (z + x)) :=
    isPInt_mul hp3 (isPInt_mul hp3 (isPInt_add hp3 hx hy) (isPInt_add hp3 hy hz))
      (isPInt_add hp3 hz hx)
  have heq : (x + y) * (y + z) * (z + x) = ((S ^ 3 - n : ℤ) : ℚ) / 3 := by
    push_cast
    linear_combination (1 / 3 : ℚ) * ((x + y + z) ^ 2 + (x + y + z) * (S : ℚ) + (S : ℚ) ^ 2) * hS -
      (1 / 3 : ℚ) * hn
  rw [heq, isPInt_iff_exists_frac hp3] at hprod
  obtain ⟨a, b, hb, hab⟩ := hprod
  have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => hb (h ▸ dvd_zero 3))
  have hZ : (S ^ 3 - n) * (b : ℤ) = 3 * a := by
    have hQ : (((S ^ 3 - n) * (b : ℤ) : ℤ) : ℚ) = ((3 * a : ℤ) : ℚ) := by
      push_cast
      field_simp [hb0] at hab
      push_cast at hab
      linarith
    exact_mod_cast hQ
  have h3prod : (3 : ℤ) ∣ (S ^ 3 - n) * (b : ℤ) := ⟨a, hZ⟩
  have hprime3 : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  rcases hprime3.dvd_or_dvd h3prod with h1 | h2
  · exact h3 h1
  · exact hb (Int.ofNat_dvd.mp h2)

/-- Nonsingular point on `fixedTotalCurve S M` attached to a rational solution `(x, y, z)` of
`x + y + z = S`, `x³ + y³ + z³ = n` (with `S³ ≠ n` and `S³ ≠ 9 n`). -/
def fixedTotalPoint {n S : ℚ} (hM : (S ^ 3 - n) / 3 ≠ 0) (h9 : S ^ 3 ≠ 9 * n)
    {x y z : ℚ} (hS : x + y + z = S) (hn : x ^ 3 + y ^ 3 + z ^ 3 = n) :
    (fixedTotalCurve S ((S ^ 3 - n) / 3)).Point :=
  let u := x + y
  let v := y + z
  let w := z + x
  WeierstrassCurve.Affine.Point.some (-v * w) (v ^ 2 * w) (by
    rw [WeierstrassCurve.Affine.nonsingular_iff']
    have huvw : u * v * w = (S ^ 3 - n) / 3 := by
      dsimp only [u, v, w]
      linear_combination (1 / 3 : ℚ) * ((x + y + z) ^ 2 + (x + y + z) * S + S ^ 2) * hS -
        (1 / 3 : ℚ) * hn
    have hv0 : v ≠ 0 := fun h => hM (by rw [← huvw, h]; ring)
    have hw0 : w ≠ 0 := fun h => hM (by rw [← huvw, h]; ring)
    constructor
    · rw [WeierstrassCurve.Affine.equation_iff]
      simp only [fixedTotalCurve]
      have h2S : 2 * S = u + v + w := by dsimp only [u, v, w]; linarith
      rw [← huvw, h2S]
      ring
    · simp only [fixedTotalCurve]
      by_contra hboth
      push Not at hboth
      obtain ⟨hX0, hY0⟩ := hboth
      have h2S : 2 * S = u + v + w := by dsimp only [u, v, w]; linarith
      have hYfac : v * w * (v - w) = 0 := by
        rw [← huvw, h2S] at hY0
        linear_combination hY0
      have hvw : v = w := by
        have := (mul_eq_zero.mp hYfac).resolve_left (mul_ne_zero hv0 hw0)
        linarith
      have hXfac : v ^ 2 * w * (u + v - 2 * w) = 0 := by
        rw [h2S] at hX0
        linear_combination hX0
      have huv : u = w := by
        have := (mul_eq_zero.mp hXfac).resolve_left (mul_ne_zero (pow_ne_zero 2 hv0) hw0)
        linarith
      have hS3 : S ^ 3 = 9 * n := by
        have hx : x = w / 2 := by dsimp only [u, v, w] at huv hvw ⊢; linarith
        have hy : y = w / 2 := by dsimp only [u, v, w] at huv hvw ⊢; linarith
        have hz : z = w / 2 := by dsimp only [u, v, w] at huv hvw ⊢; linarith
        rw [hx, hy, hz] at hS hn
        linear_combination -(S ^ 2 + S * (3 * w / 2) + (3 * w / 2) ^ 2) * hS + 9 * hn
      exact h9 hS3)

/-- The rational 3-torsion point `T = (0, 0)` on `fixedTotalCurve S M` (`M ≠ 0`). -/
def fixedTotalTorsion (S M : ℚ) (hM : M ≠ 0) : (fixedTotalCurve S M).Point :=
  WeierstrassCurve.Affine.Point.some 0 0 (by
    rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff]
    simp [fixedTotalCurve, hM])

lemma fixedTotalTorsion_add_self (S M : ℚ) (hM : M ≠ 0) :
    fixedTotalTorsion S M hM + fixedTotalTorsion S M hM = -fixedTotalTorsion S M hM := by
  unfold fixedTotalTorsion
  have hne : (0 : ℚ) ≠ (fixedTotalCurve S M).negY 0 0 := by
    simp [WeierstrassCurve.Affine.negY, fixedTotalCurve, hM]
  have hslope0 : (fixedTotalCurve S M).slope 0 0 0 0 = 0 := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hne]
    simp [WeierstrassCurve.Affine.negY, fixedTotalCurve]
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hne, WeierstrassCurve.Affine.Point.neg_some]
  congr 1
  · simp only [WeierstrassCurve.Affine.addX, hslope0]
    simp [fixedTotalCurve]
  · simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.addX, hslope0]
    simp [fixedTotalCurve]

lemma fixedTotalTorsion_order_three (S M : ℚ) (hM : M ≠ 0) :
    (3 : ℤ) • fixedTotalTorsion S M hM = 0 := by
  have h2 := fixedTotalTorsion_add_self S M hM
  have h3 : (3 : ℤ) • fixedTotalTorsion S M hM =
      (fixedTotalTorsion S M hM + fixedTotalTorsion S M hM) + fixedTotalTorsion S M hM := by
    rw [show (3 : ℤ) = 1 + 1 + 1 by rfl, add_zsmul, add_zsmul, one_zsmul]
  rw [h3, h2, neg_add_cancel]

lemma fixedTotalPoint_add_torsion {n S : ℚ} (hM : (S ^ 3 - n) / 3 ≠ 0) (h9 : S ^ 3 ≠ 9 * n)
    {x y z : ℚ} (hS : x + y + z = S) (hn : x ^ 3 + y ^ 3 + z ^ 3 = n) :
    fixedTotalPoint hM h9 hS hn + fixedTotalTorsion S ((S ^ 3 - n) / 3) hM =
      fixedTotalPoint hM h9 (x := z) (y := x) (z := y) (by linarith) (by linarith) := by
  unfold fixedTotalPoint fixedTotalTorsion
  have huvw : (x + y) * (y + z) * (z + x) = (S ^ 3 - n) / 3 := by
    linear_combination (1 / 3 : ℚ) * ((x + y + z) ^ 2 + (x + y + z) * S + S ^ 2) * hS -
      (1 / 3 : ℚ) * hn
  have hXne : -(y + z) * (z + x) ≠ 0 := by
    intro h0
    apply hM
    rw [← huvw]
    linear_combination -(x + y) * h0
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hXne]
  have hslope : (fixedTotalCurve S ((S ^ 3 - n) / 3)).slope (-(y + z) * (z + x)) 0
      ((y + z) ^ 2 * (z + x)) 0 = -(y + z) := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hXne, div_eq_iff (sub_ne_zero.mpr hXne)]
    ring
  congr 1
  · simp only [WeierstrassCurve.Affine.addX, hslope]
    simp only [fixedTotalCurve]
    rw [← hS]
    ring
  · simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.addX, hslope]
    simp only [fixedTotalCurve]
    rw [← huvw, ← hS]
    ring

lemma fixedTotalPoint_sub_torsion {n S : ℚ} (hM : (S ^ 3 - n) / 3 ≠ 0) (h9 : S ^ 3 ≠ 9 * n)
    {x y z : ℚ} (hS : x + y + z = S) (hn : x ^ 3 + y ^ 3 + z ^ 3 = n) :
    fixedTotalPoint hM h9 hS hn - fixedTotalTorsion S ((S ^ 3 - n) / 3) hM =
      fixedTotalPoint hM h9 (x := y) (y := z) (z := x) (by linarith) (by linarith) := by
  have h1 := fixedTotalPoint_add_torsion hM h9 hS hn
  have h2 := fixedTotalPoint_add_torsion hM h9 (x := z) (y := x) (z := y) (by linarith) (by linarith)
  have h3 := fixedTotalTorsion_add_self S ((S ^ 3 - n) / 3) hM
  calc fixedTotalPoint hM h9 hS hn - fixedTotalTorsion S ((S ^ 3 - n) / 3) hM
      = fixedTotalPoint hM h9 hS hn + -fixedTotalTorsion S ((S ^ 3 - n) / 3) hM := sub_eq_add_neg _ _
    _ = fixedTotalPoint hM h9 hS hn +
          (fixedTotalTorsion S ((S ^ 3 - n) / 3) hM + fixedTotalTorsion S ((S ^ 3 - n) / 3) hM) := by
        rw [← h3]
    _ = (fixedTotalPoint hM h9 hS hn + fixedTotalTorsion S ((S ^ 3 - n) / 3) hM) +
          fixedTotalTorsion S ((S ^ 3 - n) / 3) hM := (add_assoc _ _ _).symm
    _ = fixedTotalPoint hM h9 (x := y) (y := z) (z := x) (by linarith) (by linarith) := by
        rw [h1, h2]

/-- **Fixed-Total Formal-Group Non-Cancellation Theorem**:
Let `E_{n, S} : x³ + y³ + z³ = n, x + y + z = S` (`n, S ∈ ℤ`, `S³ ≠ n`, `S³ ≠ 9 n`) and let `p`
be any prime (including `p = 2, 3`) such that `M = (S³ - n)/3` is `p`-integral (note that when
`p = 3` and `3 ∤ S³ - n`, `fixedTotal_three_adic_empty_of_not_dvd_diff` already rules out all
`3`-integral points). If `P = (x, y, z)` on `E_{n, S}` is **not** `p`-integral, then for **every**
integer `k : ℤ`, no `p`-integral solution `(x_k, y_k, z_k)` on `E_{n, S}` can equal `k • P` in the
elliptic-curve group law on `E_{n, S}`. -/
theorem fixedTotal_no_multiple_cancels {n S : ℤ} {p : ℕ} (hp : p.Prime)
    (hM_int : IsPInt p (((S : ℚ) ^ 3 - (n : ℚ)) / 3))
    (hM : (((S : ℚ) ^ 3 - (n : ℚ)) / 3) ≠ 0) (h9 : (S : ℚ) ^ 3 ≠ 9 * (n : ℚ))
    {x y z : ℚ} (hS : x + y + z = S) (hn : x ^ 3 + y ^ 3 + z ^ 3 = n)
    (hnotInt : ¬ (IsPInt p x ∧ IsPInt p y ∧ IsPInt p z))
    (k : ℤ)
    {xk yk zk : ℚ} (hSk : xk + yk + zk = S) (hnk : xk ^ 3 + yk ^ 3 + zk ^ 3 = n)
    (hmult : k • fixedTotalPoint hM h9 hS hn = fixedTotalPoint hM h9 hSk hnk) :
    ¬ (IsPInt p xk ∧ IsPInt p yk ∧ IsPInt p zk) := by
  let W := fixedTotalCurve (S : ℚ) (((S : ℚ) ^ 3 - (n : ℚ)) / 3)
  let G := formalGroupSubgroup W hp (fixedTotalCurve_pIntegral hp (isPInt_int hp S) hM_int)
  let T := fixedTotalTorsion (S : ℚ) (((S : ℚ) ^ 3 - (n : ℚ)) / 3) hM
  let P := fixedTotalPoint hM h9 hS hn
  -- Step 1: Among u = x+y, v = y+z, w = z+x, at least two fail IsPInt p!
  let u := x + y
  let v := y + z
  let w := z + x
  have hsum_int : IsPInt p (u + v + w) := by
    have : u + v + w = (2 * S : ℤ) := by dsimp only [u, v, w]; push_cast; linarith
    rw [this]; exact isPInt_int hp (2 * S)
  have hnotAll : ¬ (IsPInt p u ∧ IsPInt p v ∧ IsPInt p w) := by
    intro ⟨hu, hv, hw⟩
    apply hnotInt
    have hSi : IsPInt p (S : ℚ) := isPInt_int hp S
    refine ⟨?_, ?_, ?_⟩
    · have : x = (S : ℚ) - v := by dsimp only [v]; linarith
      rw [this]; exact isPInt_sub hp hSi hv
    · have : y = (S : ℚ) - w := by dsimp only [w]; linarith
      rw [this]; exact isPInt_sub hp hSi hw
    · have : z = (S : ℚ) - u := by dsimp only [u]; linarith
      rw [this]; exact isPInt_sub hp hSi hu
  have hpair : (¬ IsPInt p v ∧ ¬ IsPInt p w) ∨ (¬ IsPInt p u ∧ ¬ IsPInt p v) ∨
      (¬ IsPInt p w ∧ ¬ IsPInt p u) := by
    by_cases hu : IsPInt p u <;> by_cases hv : IsPInt p v <;> by_cases hw : IsPInt p w
    · exact absurd ⟨hu, hv, hw⟩ hnotAll
    · exfalso; apply hw
      have : w = (u + v + w) - u - v := by ring
      rw [this]; exact isPInt_sub hp (isPInt_sub hp hsum_int hu) hv
    · exfalso; apply hv
      have : v = (u + v + w) - u - w := by ring
      rw [this]; exact isPInt_sub hp (isPInt_sub hp hsum_int hu) hw
    · exact Or.inl ⟨hv, hw⟩
    · exfalso; apply hu
      have : u = (u + v + w) - v - w := by ring
      rw [this]; exact isPInt_sub hp (isPInt_sub hp hsum_int hv) hw
    · exact Or.inr (Or.inr ⟨hw, hu⟩)
    · exact Or.inr (Or.inl ⟨hu, hv⟩)
    · exact Or.inl ⟨hv, hw⟩
  -- Step 2: Therefore P = Q + j • T for some Q ∈ G and j ∈ {0, -1, 1}!
  have hP_coset : ∃ Q ∈ G, ∃ j : ℤ, P = Q + j • T := by
    rcases hpair with ⟨hv, hw⟩ | ⟨hu, hv⟩ | ⟨hw, hu⟩
    · refine ⟨P, ?_, 0, by simp⟩
      change ¬ IsPInt p (-v * w)
      have hvw : ¬ IsPInt p (v * w) := not_isPInt_mul hp hv hw
      intro hneg
      have hpos : IsPInt p (v * w) := by
        simpa [neg_mul] using isPInt_neg hp hneg
      exact hvw hpos
    · refine ⟨P + T, ?_, -1, by abel⟩
      have hPT : P + T = fixedTotalPoint hM h9 (x := z) (y := x) (z := y) (by linarith) (by linarith) :=
        fixedTotalPoint_add_torsion hM h9 hS hn
      rw [hPT]
      change ¬ IsPInt p (-(x + y) * (y + z))
      have huv : ¬ IsPInt p (u * v) := not_isPInt_mul hp hu hv
      intro hneg
      have hpos : IsPInt p (u * v) := by
        convert isPInt_neg hp hneg using 1
        dsimp only [u, v]
        ring
      exact huv hpos
    · refine ⟨P - T, ?_, 1, by abel⟩
      have hPT : P - T = fixedTotalPoint hM h9 (x := y) (y := z) (z := x) (by linarith) (by linarith) :=
        fixedTotalPoint_sub_torsion hM h9 hS hn
      rw [hPT]
      change ¬ IsPInt p (-(z + x) * (x + y))
      have hwu : ¬ IsPInt p (w * u) := not_isPInt_mul hp hw hu
      intro hneg
      have hpos : IsPInt p (w * u) := by
        convert isPInt_neg hp hneg using 1
        dsimp only [w, u]
        ring
      exact hwu hpos
  -- Step 3: Suppose (xk, yk, zk) were p-integral. Then ALL THREE of k•P, k•P+T, k•P-T have IsPInt X!
  intro ⟨hxk, hyk, hzk⟩
  obtain ⟨Q, hQ, j, hPQ⟩ := hP_coset
  have hkQ_mem : k • Q ∈ G := G.zsmul_mem hQ k
  have hkP_eq : fixedTotalPoint hM h9 hSk hnk = k • Q + (k * j) • T := by
    rw [← hmult]
    change k • P = k • Q + (k * j) • T
    rw [hPQ, zsmul_add, mul_zsmul]
  have h3T : (3 : ℤ) • T = 0 := fixedTotalTorsion_order_three _ _ hM
  -- Reduce (k * j) mod 3 to 0, 1, or 2:
  let r := (k * j) % 3
  have hr_eq : (k * j) • T = r • T := by
    have hdiv : k * j = 3 * ((k * j) / 3) + r := by dsimp only [r]; omega
    rw [hdiv, add_zsmul, mul_comm 3, mul_zsmul, h3T, zsmul_zero, zero_add]
  rw [hr_eq] at hkP_eq
  have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by dsimp only [r]; omega
  rcases hr_cases with hr0 | hr1 | hr2
  · rw [hr0, zero_zsmul, add_zero] at hkP_eq
    rw [← hkP_eq] at hkQ_mem
    exact hkQ_mem (isPInt_mul hp (isPInt_neg hp (isPInt_add hp hyk hzk)) (isPInt_add hp hzk hxk))
  · rw [hr1, one_zsmul] at hkP_eq
    have hsub : k • Q = fixedTotalPoint hM h9 hSk hnk - T := by rw [hkP_eq]; abel
    rw [fixedTotalPoint_sub_torsion hM h9 hSk hnk] at hsub
    rw [hsub] at hkQ_mem
    exact hkQ_mem (isPInt_mul hp (isPInt_neg hp (isPInt_add hp hzk hxk)) (isPInt_add hp hxk hyk))
  · rw [hr2] at hkP_eq
    have hadd : k • Q = fixedTotalPoint hM h9 hSk hnk + T := by
      have h2T : (2 : ℤ) • T = -T := by
        rw [show (2 : ℤ) = 1 + 1 by rfl, add_zsmul, one_zsmul]
        exact fixedTotalTorsion_add_self _ _ hM
      rw [hkP_eq, h2T]; abel
    rw [fixedTotalPoint_add_torsion hM h9 hSk hnk] at hadd
    rw [hadd] at hkQ_mem
    exact hkQ_mem (isPInt_mul hp (isPInt_neg hp (isPInt_add hp hxk hyk)) (isPInt_add hp hyk hzk))

/-- When `n ≡ 3, 6 (mod 9)` and `3 ∤ S`, the fixed-total fiber `E_{n, S}` has no integer point. -/
theorem fixedTotal_three_adic_empty_of_not_dvd_S {n S : ℤ}
    (hn : n ≡ 3 [ZMOD 9] ∨ n ≡ 6 [ZMOD 9]) (h3S : ¬ ((3 : ℤ) ∣ S)) :
    ¬ ∃ x y z : ℤ, x + y + z = S ∧ x ^ 3 + y ^ 3 + z ^ 3 = n := by
  rintro ⟨x, y, z, hS, hxyz⟩
  have h3n : (3 : ℤ) ∣ n := by rcases hn with h | h <;> rw [Int.ModEq] at h <;> omega
  have hid : S ^ 3 - n = 3 * (x + y) * (y + z) * (z + x) := by
    rw [← hS, ← hxyz]; ring
  have h3S3 : (3 : ℤ) ∣ S ^ 3 := by
    obtain ⟨qn, hqn⟩ := h3n
    exact ⟨(x + y) * (y + z) * (z + x) + qn, by linear_combination hid + hqn⟩
  have hprime3 : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  exact h3S (hprime3.dvd_of_dvd_pow h3S3)

/- ### Part 4: Complete sharp local integral obstructions for fixed pair-sum fibers `C_{n, d}` -/

/-- **No-Zero-Coordinate Barrier**: if `X₀³ + Y₀³ + Z₀³ = D³ n` and a prime `p ∣ D` divides
**none** of `X₀, Y₀, Z₀`, then `p` divides **none** of the three pair-sums `X₀ + Y₀`, `Y₀ + Z₀`,
`Z₀ + X₀`. In particular, none of the three fixed pair-sum curves through `(X₀/D, Y₀/D, Z₀/D)`
has a `p`-integral pair-sum `d`. -/
theorem pairSum_non_integral_of_not_dvd_coords {X₀ Y₀ Z₀ D n : ℤ} {p : ℕ} (hp : p.Prime)
    (heq : X₀ ^ 3 + Y₀ ^ 3 + Z₀ ^ 3 = D ^ 3 * n) (hpD : (p : ℤ) ∣ D)
    (hX : ¬ ((p : ℤ) ∣ X₀)) (hY : ¬ ((p : ℤ) ∣ Y₀)) (hZ : ¬ ((p : ℤ) ∣ Z₀)) :
    ¬ ((p : ℤ) ∣ X₀ + Y₀) ∧ ¬ ((p : ℤ) ∣ Y₀ + Z₀) ∧ ¬ ((p : ℤ) ∣ Z₀ + X₀) := by
  have hpZ : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hhelper : ∀ A B C : ℤ, A ^ 3 + B ^ 3 + C ^ 3 = D ^ 3 * n →
      ¬ ((p : ℤ) ∣ C) → ¬ ((p : ℤ) ∣ A + B) := fun A B C hABC hC hAB => by
    have hAB3 : (p : ℤ) ∣ A ^ 3 + B ^ 3 := by
      have : A ^ 3 + B ^ 3 = (A + B) * (A ^ 2 - A * B + B ^ 2) := by ring
      rw [this]; exact dvd_mul_of_dvd_left hAB _
    have hD3 : (p : ℤ) ∣ D ^ 3 * n := dvd_mul_of_dvd_left (dvd_pow hpD (by decide)) n
    have hC3 : (p : ℤ) ∣ C ^ 3 := by
      have : C ^ 3 = D ^ 3 * n - (A ^ 3 + B ^ 3) := by linarith
      rw [this]; exact dvd_sub hD3 hAB3
    exact hC (hpZ.dvd_of_dvd_pow hC3)
  exact ⟨hhelper X₀ Y₀ Z₀ heq hZ,
    hhelper Y₀ Z₀ X₀ (by linear_combination heq) hX,
    hhelper Z₀ X₀ Y₀ (by linear_combination heq) hY⟩

/-- **Forced Valuation (`p ≠ 3`)**: if `X₀³ + Y₀³ + Z₀³ = D³ n`, `p^e ∥ D` (`e ≥ 1`),
`p^e ∣ Z₀` (equivalently `z = Z₀ / D` is `p`-integral; automatic whenever `p ∥ D` and `p ∣ Z₀`
or whenever `D ∣ Z₀`), `p ∤ X₀`, and `X₀ + Y₀ = D * d`, then **`p^(2 * e) ∣ d`**. -/
theorem pairSum_forced_valuation_ne_three {X₀ Y₀ Z₀ D n d : ℤ} {p e : ℕ}
    (hp : p.Prime) (hp3 : p ≠ 3) (he : 1 ≤ e)
    (heq : X₀ ^ 3 + Y₀ ^ 3 + Z₀ ^ 3 = D ^ 3 * n)
    (hpe : (p : ℤ) ^ e ∣ D) (hpe1 : ¬ ((p : ℤ) ^ (e + 1) ∣ D))
    (hX : ¬ ((p : ℤ) ∣ X₀)) (hZ : (p : ℤ) ^ e ∣ Z₀) (hd : X₀ + Y₀ = D * d) :
    (p : ℤ) ^ (2 * e) ∣ d := by
  have hpZ : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hpD : (p : ℤ) ∣ D := (dvd_pow_self (p : ℤ) (by omega)).trans hpe
  have hpXY : (p : ℤ) ∣ X₀ + Y₀ := by rw [hd]; exact dvd_mul_of_dvd_left hpD d
  -- Since p ∣ X₀ + Y₀ and p ≠ 3 and p ∤ X₀, p ∤ X₀² - X₀ Y₀ + Y₀².
  have hpQ : ¬ ((p : ℤ) ∣ X₀ ^ 2 - X₀ * Y₀ + Y₀ ^ 2) := by
    intro hQ
    obtain ⟨m, hm⟩ := hpXY
    have h3X2 : (p : ℤ) ∣ 3 * X₀ ^ 2 := by
      have hid : 3 * X₀ ^ 2 = (X₀ ^ 2 - X₀ * Y₀ + Y₀ ^ 2) - (X₀ + Y₀) * (Y₀ - 2 * X₀) := by ring
      rw [hid, hm]
      exact dvd_sub hQ ⟨m * (Y₀ - 2 * X₀), by ring⟩
    rcases hpZ.dvd_or_dvd h3X2 with h3 | hX2
    · have hN : p ∣ 3 := Int.ofNat_dvd.mp h3
      have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp hN
      exact hp3 this
    · exact hX (hpZ.dvd_of_dvd_pow hX2)
  -- p^(3e) divides X₀³ + Y₀³ = (X₀ + Y₀) * (X₀² - X₀ Y₀ + Y₀²).
  have h3e_sum : (p : ℤ) ^ (3 * e) ∣ (X₀ + Y₀) * (X₀ ^ 2 - X₀ * Y₀ + Y₀ ^ 2) := by
    have hD3 : (p : ℤ) ^ (3 * e) ∣ D ^ 3 * n := by
      have : (p : ℤ) ^ (3 * e) ∣ D ^ 3 := by
        simpa [← pow_mul, mul_comm] using pow_dvd_pow_of_dvd hpe 3
      exact dvd_mul_of_dvd_left this n
    have hZ3 : (p : ℤ) ^ (3 * e) ∣ Z₀ ^ 3 := by
      simpa [← pow_mul, mul_comm] using pow_dvd_pow_of_dvd hZ 3
    have hid : (X₀ + Y₀) * (X₀ ^ 2 - X₀ * Y₀ + Y₀ ^ 2) = D ^ 3 * n - Z₀ ^ 3 := by
      linear_combination heq
    rw [hid]
    exact dvd_sub hD3 hZ3
  -- Since p ∤ Q, IsCoprime (p^(3e)) Q, so p^(3e) ∣ X₀ + Y₀ = D * d.
  have hcopQ : IsCoprime ((p : ℤ) ^ (3 * e)) (X₀ ^ 2 - X₀ * Y₀ + Y₀ ^ 2) :=
    (hpZ.coprime_iff_not_dvd.mpr hpQ).pow_left
  have h3e_Dd : (p : ℤ) ^ (3 * e) ∣ D * d := hd ▸ hcopQ.dvd_of_dvd_mul_right h3e_sum
  -- Write D = p^e * D' with p ∤ D', cancel p^e, and use IsCoprime (p^(2e)) D'.
  obtain ⟨D', hD'⟩ := hpe
  have hpD' : ¬ ((p : ℤ) ∣ D') := fun ⟨r, hr⟩ =>
    hpe1 ⟨r, by rw [hD', hr]; ring⟩
  have h2e_D'd : (p : ℤ) ^ (2 * e) ∣ D' * d := by
    obtain ⟨q, hq⟩ := h3e_Dd
    rw [hD'] at hq
    have hpe0 : (p : ℤ) ^ e ≠ 0 := pow_ne_zero e (Int.natCast_ne_zero.mpr hp.ne_zero)
    refine ⟨q, mul_left_cancel₀ hpe0 ?_⟩
    have hpow : (p : ℤ) ^ (3 * e) = (p : ℤ) ^ e * (p : ℤ) ^ (2 * e) := by
      rw [← pow_add]; congr 1; omega
    linear_combination hq - q * hpow
  have hcopD' : IsCoprime ((p : ℤ) ^ (2 * e)) D' :=
    (hpZ.coprime_iff_not_dvd.mpr hpD').pow_left
  exact hcopD'.dvd_of_dvd_mul_left h2e_D'd

/-- **Forced Valuation (`p = 3`)**: if `X₀³ + Y₀³ + Z₀³ = D³ n`, `3^e ∥ D` (`e ≥ 1`),
`3^e ∣ Z₀` (automatic whenever `3 ∥ D` and `3 ∣ Z₀`, or whenever `D ∣ Z₀`), `3 ∤ X₀`, and
`X₀ + Y₀ = D * d`, then **`3^(2 * e - 1) ∣ d`** (and in particular `3 ∣ d`). -/
theorem pairSum_forced_valuation_three {X₀ Y₀ Z₀ D n d : ℤ} {e : ℕ} (he : 1 ≤ e)
    (heq : X₀ ^ 3 + Y₀ ^ 3 + Z₀ ^ 3 = D ^ 3 * n)
    (h3e : (3 : ℤ) ^ e ∣ D) (h3e1 : ¬ ((3 : ℤ) ^ (e + 1) ∣ D))
    (hX : ¬ ((3 : ℤ) ∣ X₀)) (hZ : (3 : ℤ) ^ e ∣ Z₀) (hd : X₀ + Y₀ = D * d) :
    (3 : ℤ) ^ (2 * e - 1) ∣ d := by
  have hp3 : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have h3D : (3 : ℤ) ∣ D := (dvd_pow_self (3 : ℤ) (by omega)).trans h3e
  have h3XY : (3 : ℤ) ∣ X₀ + Y₀ := by rw [hd]; exact dvd_mul_of_dvd_left h3D d
  obtain ⟨m, hm⟩ := h3XY
  -- Write Q = X₀² - X₀ Y₀ + Y₀² = 3 * Q₁ where 3 ∤ Q₁.
  let Q₁ : ℤ := X₀ ^ 2 - 3 * m * X₀ + 3 * m ^ 2
  have hQ_eq : X₀ ^ 2 - X₀ * Y₀ + Y₀ ^ 2 = 3 * Q₁ := by
    have hY : Y₀ = 3 * m - X₀ := by linarith
    dsimp only [Q₁]; rw [hY]; ring
  have h3Q₁ : ¬ ((3 : ℤ) ∣ Q₁) := by
    intro hdiv
    have h3X2 : (3 : ℤ) ∣ X₀ ^ 2 := by
      have hid : X₀ ^ 2 = Q₁ + 3 * (m * X₀ - m ^ 2) := by dsimp only [Q₁]; ring
      rw [hid]; exact dvd_add hdiv (dvd_mul_right 3 _)
    exact hX (hp3.dvd_of_dvd_pow h3X2)
  -- 3^(3e) ∣ (X₀ + Y₀) * (3 * Q₁), hence 3^(3e - 1) ∣ (X₀ + Y₀) * Q₁.
  have h3e_sum : (3 : ℤ) ^ (3 * e) ∣ (X₀ + Y₀) * (3 * Q₁) := by
    rw [← hQ_eq]
    have hD3 : (3 : ℤ) ^ (3 * e) ∣ D ^ 3 * n := by
      have : (3 : ℤ) ^ (3 * e) ∣ D ^ 3 := by
        simpa [← pow_mul, mul_comm] using pow_dvd_pow_of_dvd h3e 3
      exact dvd_mul_of_dvd_left this n
    have hZ3 : (3 : ℤ) ^ (3 * e) ∣ Z₀ ^ 3 := by
      simpa [← pow_mul, mul_comm] using pow_dvd_pow_of_dvd hZ 3
    have hid : (X₀ + Y₀) * (X₀ ^ 2 - X₀ * Y₀ + Y₀ ^ 2) = D ^ 3 * n - Z₀ ^ 3 := by
      linear_combination heq
    rw [hid]
    exact dvd_sub hD3 hZ3
  have h3em1_sum : (3 : ℤ) ^ (3 * e - 1) ∣ (X₀ + Y₀) * Q₁ := by
    obtain ⟨q, hq⟩ := h3e_sum
    refine ⟨q, ?_⟩
    have hpow : (3 : ℤ) ^ (3 * e) = 3 * (3 : ℤ) ^ (3 * e - 1) := by
      rw [← pow_succ']; congr 1; omega
    have h3eq : 3 * ((X₀ + Y₀) * Q₁) = 3 * ((3 : ℤ) ^ (3 * e - 1) * q) := by
      linear_combination hq + q * hpow
    omega
  have hcopQ₁ : IsCoprime ((3 : ℤ) ^ (3 * e - 1)) Q₁ :=
    (hp3.coprime_iff_not_dvd.mpr h3Q₁).pow_left
  have h3em1_Dd : (3 : ℤ) ^ (3 * e - 1) ∣ D * d := hd ▸ hcopQ₁.dvd_of_dvd_mul_right h3em1_sum
  obtain ⟨D', hD'⟩ := h3e
  have h3D' : ¬ ((3 : ℤ) ∣ D') := fun ⟨r, hr⟩ =>
    h3e1 ⟨r, by rw [hD', hr]; ring⟩
  have h2em1_D'd : (3 : ℤ) ^ (2 * e - 1) ∣ D' * d := by
    obtain ⟨q, hq⟩ := h3em1_Dd
    rw [hD'] at hq
    have h3e0 : (3 : ℤ) ^ e ≠ 0 := pow_ne_zero e (by norm_num)
    refine ⟨q, mul_left_cancel₀ h3e0 ?_⟩
    have hpow : (3 : ℤ) ^ (3 * e - 1) = (3 : ℤ) ^ e * (3 : ℤ) ^ (2 * e - 1) := by
      rw [← pow_add]; congr 1; omega
    linear_combination hq + q * hpow
  have hcopD' : IsCoprime ((3 : ℤ) ^ (2 * e - 1)) D' :=
    (hp3.coprime_iff_not_dvd.mpr h3D').pow_left
  exact hcopD'.dvd_of_dvd_mul_left h2em1_D'd

private lemma pairSum_mod_nine_of_three_dvd :
    ∀ (x y z m : ZMod 9), x + y = 3 * m → x ^ 3 + y ^ 3 + z ^ 3 ≠ 3 ∧ x ^ 3 + y ^ 3 + z ^ 3 ≠ 6 := by
  decide

private lemma pairSum_mod3_forced_mod9 :
    ∀ (x y z : ZMod 9),
      (x ^ 3 + y ^ 3 + z ^ 3 = 3 → (x + y).val % 3 = 2) ∧
      (x ^ 3 + y ^ 3 + z ^ 3 = 6 → (x + y).val % 3 = 1) := by
  decide

/-- **Complete 3-Adic Pair-Sum Residue Forcing (`n ≡ 3, 6 mod 9`)**:
Every integer solution of `x³ + y³ + z³ = n` with `x + y = d` satisfies:
* `d ≡ 2 [ZMOD 3]` whenever `n ≡ 3 [ZMOD 9]`, and
* `d ≡ 1 [ZMOD 3]` whenever `n ≡ 6 [ZMOD 9]`. -/
theorem pairSum_mod3_forced_of_three_or_six_mod_nine {n d x y z : ℤ}
    (hxy : x + y = d) (hxyz : x ^ 3 + y ^ 3 + z ^ 3 = n) :
    (n ≡ 3 [ZMOD 9] → d ≡ 2 [ZMOD 3]) ∧ (n ≡ 6 [ZMOD 9] → d ≡ 1 [ZMOD 3]) := by
  have hsum : (x : ZMod 9) + (y : ZMod 9) = (d : ZMod 9) := by rw [← Int.cast_add, hxy]
  have hcube : (x : ZMod 9) ^ 3 + (y : ZMod 9) ^ 3 + (z : ZMod 9) ^ 3 = (n : ZMod 9) := by
    rw [← Int.cast_pow, ← Int.cast_pow, ← Int.cast_pow, ← Int.cast_add, ← Int.cast_add, hxyz]
  have hval : ((d : ZMod 9).val : ℤ) ≡ d [ZMOD 3] := by
    have h9 : ((d : ZMod 9).val : ℤ) ≡ d [ZMOD 9] :=
      (ZMod.intCast_eq_intCast_iff ((d : ZMod 9).val : ℤ) d 9).mp (by simp)
    exact h9.of_dvd (by decide)
  constructor
  · intro hn3
    have h3 : (x : ZMod 9) ^ 3 + (y : ZMod 9) ^ 3 + (z : ZMod 9) ^ 3 = 3 :=
      hcube.trans ((ZMod.intCast_eq_intCast_iff n 3 9).mpr hn3)
    have hmod := (pairSum_mod3_forced_mod9 (x : ZMod 9) (y : ZMod 9) (z : ZMod 9)).1 h3
    rw [hsum] at hmod
    exact hval.symm.trans (by rw [Int.ModEq]; omega)
  · intro hn6
    have h6 : (x : ZMod 9) ^ 3 + (y : ZMod 9) ^ 3 + (z : ZMod 9) ^ 3 = 6 :=
      hcube.trans ((ZMod.intCast_eq_intCast_iff n 6 9).mpr hn6)
    have hmod := (pairSum_mod3_forced_mod9 (x : ZMod 9) (y : ZMod 9) (z : ZMod 9)).2 h6
    rw [hsum] at hmod
    exact hval.symm.trans (by rw [Int.ModEq]; omega)

/-- **Ramified 3-Adic Empty-Fiber Theorem**:
Whenever `n ≡ 3 [ZMOD 9]` or `n ≡ 6 [ZMOD 9]` and `3 ∣ d`, the fixed pair-sum curve
`C_{n, d} : x³ + y³ + z³ = n, x + y = d` has **no** integer solution (in fact no solution mod `9`,
so `C_{n, d}(ℤ_3) = ∅`). -/
theorem pairSum_three_adic_empty {n d : ℤ}
    (hn : n ≡ 3 [ZMOD 9] ∨ n ≡ 6 [ZMOD 9]) (hd3 : (3 : ℤ) ∣ d) :
    ¬ ∃ x y z : ℤ, x + y = d ∧ x ^ 3 + y ^ 3 + z ^ 3 = n := by
  rintro ⟨x, y, z, hxy, hxyz⟩
  obtain ⟨m, rfl⟩ := hd3
  have hsum : (x : ZMod 9) + (y : ZMod 9) = 3 * (m : ZMod 9) := by
    rw [← Int.cast_add, hxy, Int.cast_mul, Int.cast_ofNat]
  have hcube : (x : ZMod 9) ^ 3 + (y : ZMod 9) ^ 3 + (z : ZMod 9) ^ 3 = (n : ZMod 9) := by
    rw [← Int.cast_pow, ← Int.cast_pow, ← Int.cast_pow, ← Int.cast_add, ← Int.cast_add, hxyz]
  have hne := pairSum_mod_nine_of_three_dvd (x : ZMod 9) (y : ZMod 9) (z : ZMod 9) (m : ZMod 9) hsum
  rcases hn with h3 | h6
  · exact hne.1 (hcube.trans ((ZMod.intCast_eq_intCast_iff n 3 9).mpr h3))
  · exact hne.2 (hcube.trans ((ZMod.intCast_eq_intCast_iff n 6 9).mpr h6))

/-- **Universal Fixed Pair-Sum Obstruction for `n ≡ 3, 6 (mod 9)`**:
Suppose `n ≡ 3 [ZMOD 9]` or `n ≡ 6 [ZMOD 9]` (covering **all 7 remaining open targets `< 1000`**:
`114, 390, 627, 633, 732, 921, 975`), and `P = (X₀/D, Y₀/D, Z₀/D)` is a rational point on
`x³ + y³ + z³ = n` (`X₀³ + Y₀³ + Z₀³ = D³ n`) with `3^e ∥ D` (`e ≥ 1`), not all three numerators
divisible by `3`, and with every coordinate divisible by `3` also divisible by `3^e` (automatic
whenever `3 ∥ D` or whenever `D` divides the single zero-mod-3 coordinate). Then **none** of the
three fixed pair-sum curves through `P` has any integer solution! -/
theorem no_pairSum_cancellation_at_three_mod_nine {X₀ Y₀ Z₀ D n : ℤ} {e : ℕ}
    (hn : n ≡ 3 [ZMOD 9] ∨ n ≡ 6 [ZMOD 9]) (he : 1 ≤ e)
    (heq : X₀ ^ 3 + Y₀ ^ 3 + Z₀ ^ 3 = D ^ 3 * n)
    (h3e : (3 : ℤ) ^ e ∣ D) (h3e1 : ¬ ((3 : ℤ) ^ (e + 1) ∣ D))
    (hprim : ¬ ((3 : ℤ) ∣ X₀ ∧ (3 : ℤ) ∣ Y₀ ∧ (3 : ℤ) ∣ Z₀))
    (hZlift : ((3 : ℤ) ∣ X₀ → (3 : ℤ) ^ e ∣ X₀) ∧ ((3 : ℤ) ∣ Y₀ → (3 : ℤ) ^ e ∣ Y₀) ∧
      ((3 : ℤ) ∣ Z₀ → (3 : ℤ) ^ e ∣ Z₀)) :
    (∀ d : ℤ, X₀ + Y₀ = D * d → ¬ ∃ x y z : ℤ, x + y = d ∧ x ^ 3 + y ^ 3 + z ^ 3 = n) ∧
    (∀ d : ℤ, Y₀ + Z₀ = D * d → ¬ ∃ x y z : ℤ, x + y = d ∧ x ^ 3 + y ^ 3 + z ^ 3 = n) ∧
    (∀ d : ℤ, Z₀ + X₀ = D * d → ¬ ∃ x y z : ℤ, x + y = d ∧ x ^ 3 + y ^ 3 + z ^ 3 = n) := by
  have h3D : (3 : ℤ) ∣ D := (dvd_pow_self (3 : ℤ) (by omega)).trans h3e
  have hprime3 : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have hone : ∀ A B C : ℤ, A ^ 3 + B ^ 3 + C ^ 3 = D ^ 3 * n →
      ¬ ((3 : ℤ) ∣ A ∧ (3 : ℤ) ∣ B ∧ (3 : ℤ) ∣ C) →
      ((3 : ℤ) ∣ C → (3 : ℤ) ^ e ∣ C) →
      ∀ d : ℤ, A + B = D * d → ¬ ∃ x y z : ℤ, x + y = d ∧ x ^ 3 + y ^ 3 + z ^ 3 = n := by
    intro A B C hABC hpr hClift d hd
    have h3AB : (3 : ℤ) ∣ A + B := by rw [hd]; exact dvd_mul_of_dvd_left h3D d
    -- Since 3 ∣ A + B and A³ + B³ + C³ = D³ n with 3 ∣ D, we get 3 ∣ C!
    have h3C : (3 : ℤ) ∣ C := by
      have hAB3 : (3 : ℤ) ∣ A ^ 3 + B ^ 3 := by
        rw [show A ^ 3 + B ^ 3 = (A + B) * (A ^ 2 - A * B + B ^ 2) by ring]
        exact dvd_mul_of_dvd_left h3AB _
      have hD3 : (3 : ℤ) ∣ D ^ 3 * n := dvd_mul_of_dvd_left (dvd_pow h3D (by decide)) n
      have hC3 : (3 : ℤ) ∣ C ^ 3 := by
        rw [show C ^ 3 = D ^ 3 * n - (A ^ 3 + B ^ 3) by linarith]
        exact dvd_sub hD3 hAB3
      exact hprime3.dvd_of_dvd_pow hC3
    have h3A : ¬ ((3 : ℤ) ∣ A) := fun hA => hpr ⟨hA, by
      have : B = (A + B) - A := by ring
      rw [this]; exact dvd_sub h3AB hA, h3C⟩
    have h3B : ¬ ((3 : ℤ) ∣ B) := fun hB => h3A (by
      have : A = (A + B) - B := by ring
      rw [this]; exact dvd_sub h3AB hB)
    have h2em1 : (3 : ℤ) ^ (2 * e - 1) ∣ d :=
      pairSum_forced_valuation_three he hABC h3e h3e1 h3A (hClift h3C) hd
    have hd3 : (3 : ℤ) ∣ d := (dvd_pow_self (3 : ℤ) (by omega)).trans h2em1
    exact pairSum_three_adic_empty hn hd3
  refine ⟨hone X₀ Y₀ Z₀ heq hprim hZlift.2.2,
    hone Y₀ Z₀ X₀ (by linear_combination heq) (fun ⟨h1, h2, h3⟩ => hprim ⟨h3, h1, h2⟩) hZlift.1,
    hone Z₀ X₀ Y₀ (by linear_combination heq) (fun ⟨h1, h2, h3⟩ => hprim ⟨h2, h3, h1⟩) hZlift.2.1⟩

/-- **Split-Prime Cubic Non-Residue Obstruction**:
Whenever `p ∣ d` and `n` is not a cube modulo `p`, the fixed pair-sum curve
`C_{n, d} : x³ + y³ + z³ = n, x + y = d` has no integer solution. -/
theorem pairSum_split_noncube_empty {n d : ℤ} {p : ℕ}
    (hd : (p : ℤ) ∣ d) (hnoncube : ∀ z : ZMod p, z ^ 3 ≠ (n : ZMod p)) :
    ¬ ∃ x y z : ℤ, x + y = d ∧ x ^ 3 + y ^ 3 + z ^ 3 = n := by
  rintro ⟨x, y, z, hxy, hxyz⟩
  have hxy_dvd : (p : ℤ) ∣ x ^ 3 + y ^ 3 := by
    rw [show x ^ 3 + y ^ 3 = (x + y) * (x ^ 2 - x * y + y ^ 2) by ring, hxy]
    exact dvd_mul_of_dvd_left hd _
  have hmod : (p : ℤ) ∣ z ^ 3 - n := by
    rw [show z ^ 3 - n = -(x ^ 3 + y ^ 3) by linarith]
    exact dvd_neg.mpr hxy_dvd
  have hEq : (z : ZMod p) ^ 3 = (n : ZMod p) := by
    have h0 : ((z ^ 3 - n : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hmod
    push_cast at h0
    exact sub_eq_zero.mp h0
  exact hnoncube (z : ZMod p) hEq

/-- **Bad-Reduction `v_p(n) = 1` Empty-Fiber Theorem**:
If `p` is prime, `p ∣ n`, `p² ∤ n`, and `p² ∣ d`, then `C_{n, d}` has no integer solution. -/
theorem pairSum_bad_reduction_val1_empty {n d : ℤ} {p : ℕ} (hp : p.Prime)
    (hpn : (p : ℤ) ∣ n) (hp2n : ¬ ((p : ℤ) ^ 2 ∣ n)) (hp2d : (p : ℤ) ^ 2 ∣ d) :
    ¬ ∃ x y z : ℤ, x + y = d ∧ x ^ 3 + y ^ 3 + z ^ 3 = n := by
  rintro ⟨x, y, z, hxy, hxyz⟩
  have hpZ : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hp2_xy : (p : ℤ) ^ 2 ∣ x ^ 3 + y ^ 3 := by
    rw [show x ^ 3 + y ^ 3 = (x + y) * (x ^ 2 - x * y + y ^ 2) by ring, hxy]
    exact dvd_mul_of_dvd_left hp2d _
  have hp_xy : (p : ℤ) ∣ x ^ 3 + y ^ 3 := (dvd_pow_self (p : ℤ) (by decide)).trans hp2_xy
  have hp_z3 : (p : ℤ) ∣ z ^ 3 := by
    rw [show z ^ 3 = n - (x ^ 3 + y ^ 3) by linarith]
    exact dvd_sub hpn hp_xy
  have hp_z : (p : ℤ) ∣ z := hpZ.dvd_of_dvd_pow hp_z3
  have hp2_z3 : (p : ℤ) ^ 2 ∣ z ^ 3 :=
    (pow_dvd_pow (p : ℤ) (by decide : 2 ≤ 3)).trans (pow_dvd_pow_of_dvd hp_z 3)
  exact hp2n (hxyz ▸ dvd_add hp2_xy hp2_z3)

/-- **Universal Bad-Reduction `v_p(n) = 1` Obstruction (`p ≠ 3`)**:
If `p ≠ 3` is prime with `p ∥ n`, and `P = (X₀/D, Y₀/D, Z₀/D)` has `p^e ∥ D` (`e ≥ 1`),
not all three numerators divisible by `p`, and every coordinate divisible by `p` divisible by
`p^e` (automatic whenever `p ∥ D` or `D ∣ Z₀`), then **none** of the three fixed pair-sum curves
through `P` has any integer solution! -/
theorem no_pairSum_cancellation_at_val1 {X₀ Y₀ Z₀ D n : ℤ} {p e : ℕ}
    (hp : p.Prime) (hp3 : p ≠ 3) (he : 1 ≤ e)
    (hpn : (p : ℤ) ∣ n) (hp2n : ¬ ((p : ℤ) ^ 2 ∣ n))
    (heq : X₀ ^ 3 + Y₀ ^ 3 + Z₀ ^ 3 = D ^ 3 * n)
    (hpe : (p : ℤ) ^ e ∣ D) (hpe1 : ¬ ((p : ℤ) ^ (e + 1) ∣ D))
    (hprim : ¬ ((p : ℤ) ∣ X₀ ∧ (p : ℤ) ∣ Y₀ ∧ (p : ℤ) ∣ Z₀))
    (hZlift : ((p : ℤ) ∣ X₀ → (p : ℤ) ^ e ∣ X₀) ∧ ((p : ℤ) ∣ Y₀ → (p : ℤ) ^ e ∣ Y₀) ∧
      ((p : ℤ) ∣ Z₀ → (p : ℤ) ^ e ∣ Z₀)) :
    (∀ d : ℤ, X₀ + Y₀ = D * d → ¬ ∃ x y z : ℤ, x + y = d ∧ x ^ 3 + y ^ 3 + z ^ 3 = n) ∧
    (∀ d : ℤ, Y₀ + Z₀ = D * d → ¬ ∃ x y z : ℤ, x + y = d ∧ x ^ 3 + y ^ 3 + z ^ 3 = n) ∧
    (∀ d : ℤ, Z₀ + X₀ = D * d → ¬ ∃ x y z : ℤ, x + y = d ∧ x ^ 3 + y ^ 3 + z ^ 3 = n) := by
  have hpD : (p : ℤ) ∣ D := (dvd_pow_self (p : ℤ) (by omega)).trans hpe
  have hpZ : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hone : ∀ A B C : ℤ, A ^ 3 + B ^ 3 + C ^ 3 = D ^ 3 * n →
      ¬ ((p : ℤ) ∣ A ∧ (p : ℤ) ∣ B ∧ (p : ℤ) ∣ C) →
      ((p : ℤ) ∣ C → (p : ℤ) ^ e ∣ C) →
      ∀ d : ℤ, A + B = D * d → ¬ ∃ x y z : ℤ, x + y = d ∧ x ^ 3 + y ^ 3 + z ^ 3 = n := by
    intro A B C hABC hpr hClift d hd
    have hpAB : (p : ℤ) ∣ A + B := by rw [hd]; exact dvd_mul_of_dvd_left hpD d
    have hpC : (p : ℤ) ∣ C := by
      have hAB3 : (p : ℤ) ∣ A ^ 3 + B ^ 3 := by
        rw [show A ^ 3 + B ^ 3 = (A + B) * (A ^ 2 - A * B + B ^ 2) by ring]
        exact dvd_mul_of_dvd_left hpAB _
      have hD3 : (p : ℤ) ∣ D ^ 3 * n := dvd_mul_of_dvd_left (dvd_pow hpD (by decide)) n
      have hC3 : (p : ℤ) ∣ C ^ 3 := by
        rw [show C ^ 3 = D ^ 3 * n - (A ^ 3 + B ^ 3) by linarith]
        exact dvd_sub hD3 hAB3
      exact hpZ.dvd_of_dvd_pow hC3
    have hpA : ¬ ((p : ℤ) ∣ A) := fun hA => hpr ⟨hA, by
      have : B = (A + B) - A := by ring
      rw [this]; exact dvd_sub hpAB hA, hpC⟩
    have h2e : (p : ℤ) ^ (2 * e) ∣ d :=
      pairSum_forced_valuation_ne_three hp hp3 he hABC hpe hpe1 hpA (hClift hpC) hd
    have hp2d : (p : ℤ) ^ 2 ∣ d := (pow_dvd_pow (p : ℤ) (by omega)).trans h2e
    exact pairSum_bad_reduction_val1_empty hp hpn hp2n hp2d
  refine ⟨hone X₀ Y₀ Z₀ heq hprim hZlift.2.2,
    hone Y₀ Z₀ X₀ (by linear_combination heq) (fun ⟨h1, h2, h3⟩ => hprim ⟨h3, h1, h2⟩) hZlift.1,
    hone Z₀ X₀ Y₀ (by linear_combination heq) (fun ⟨h1, h2, h3⟩ => hprim ⟨h2, h3, h1⟩) hZlift.2.1⟩

/-- **Bad-Reduction `v_p(n) = 2` Empty-Fiber Theorem**:
If `p` is prime, `p² ∣ n`, `p³ ∤ n`, and `p³ ∣ d` (forced by `pairSum_forced_valuation_ne_three`
whenever `p ≠ 3` and `p² ∣ D`), then `C_{n, d}` has no integer solution. -/
theorem pairSum_bad_reduction_val2_empty {n d : ℤ} {p : ℕ} (hp : p.Prime)
    (hp2n : (p : ℤ) ^ 2 ∣ n) (hp3n : ¬ ((p : ℤ) ^ 3 ∣ n)) (hp3d : (p : ℤ) ^ 3 ∣ d) :
    ¬ ∃ x y z : ℤ, x + y = d ∧ x ^ 3 + y ^ 3 + z ^ 3 = n := by
  rintro ⟨x, y, z, hxy, hxyz⟩
  have hpZ : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hp3_xy : (p : ℤ) ^ 3 ∣ x ^ 3 + y ^ 3 := by
    rw [show x ^ 3 + y ^ 3 = (x + y) * (x ^ 2 - x * y + y ^ 2) by ring, hxy]
    exact dvd_mul_of_dvd_left hp3d _
  have hpn : (p : ℤ) ∣ n := (dvd_pow_self (p : ℤ) (by decide)).trans hp2n
  have hp_xy : (p : ℤ) ∣ x ^ 3 + y ^ 3 := (dvd_pow_self (p : ℤ) (by decide)).trans hp3_xy
  have hp_z3 : (p : ℤ) ∣ z ^ 3 := by
    rw [show z ^ 3 = n - (x ^ 3 + y ^ 3) by linarith]
    exact dvd_sub hpn hp_xy
  have hp_z : (p : ℤ) ∣ z := hpZ.dvd_of_dvd_pow hp_z3
  have hp3_z3 : (p : ℤ) ^ 3 ∣ z ^ 3 := pow_dvd_pow_of_dvd hp_z 3
  exact hp3n (hxyz ▸ dvd_add hp3_xy hp3_z3)

/-- **Concrete Application to `n = 114`**:
Neither `P₂ = (55956937, -14232281, -55648340)/2` nor `P₃ = (-36, 19, 35)/3` admits an integer
solution on **any** of its three fixed pair-sum curves `C_{114, d}`. -/
theorem concrete_114_pairSum_obstructed :
    (∀ d : ℤ, 55956937 + (-14232281) = 2 * d → ¬ ∃ x y z : ℤ, x + y = d ∧ x ^ 3 + y ^ 3 + z ^ 3 = 114) ∧
    (∀ d : ℤ, (-14232281) + (-55648340) = 2 * d → ¬ ∃ x y z : ℤ, x + y = d ∧ x ^ 3 + y ^ 3 + z ^ 3 = 114) ∧
    (∀ d : ℤ, (-55648340) + 55956937 = 2 * d → ¬ ∃ x y z : ℤ, x + y = d ∧ x ^ 3 + y ^ 3 + z ^ 3 = 114) ∧
    (∀ d : ℤ, (-36) + 19 = 3 * d → ¬ ∃ x y z : ℤ, x + y = d ∧ x ^ 3 + y ^ 3 + z ^ 3 = 114) ∧
    (∀ d : ℤ, 19 + 35 = 3 * d → ¬ ∃ x y z : ℤ, x + y = d ∧ x ^ 3 + y ^ 3 + z ^ 3 = 114) ∧
    (∀ d : ℤ, 35 + (-36) = 3 * d → ¬ ∃ x y z : ℤ, x + y = d ∧ x ^ 3 + y ^ 3 + z ^ 3 = 114) := by
  have hP2 := no_pairSum_cancellation_at_val1 (X₀ := 55956937) (Y₀ := -14232281)
    (Z₀ := -55648340) (D := 2) (n := 114) (p := 2) (e := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (by decide) (by decide) (by decide) ⟨by simp, by simp, by simp⟩
  have hP3 := no_pairSum_cancellation_at_three_mod_nine (X₀ := -36) (Y₀ := 19)
    (Z₀ := 35) (D := 3) (n := 114) (e := 1)
    (Or.inr (by decide)) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    ⟨by simp, by simp, by simp⟩
  exact ⟨hP2.1, hP2.2.1, hP2.2.2, hP3.1, hP3.2.1, hP3.2.2⟩

end ThreeCubesResearch.FiberObstructions
