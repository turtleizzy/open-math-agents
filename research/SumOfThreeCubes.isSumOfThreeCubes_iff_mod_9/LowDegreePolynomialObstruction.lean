import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.FLT.Three
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Low-Degree Polynomial Section Obstructions for Sums of Three Cubes

We study polynomial identities `A(t)³ + B(t)³ + C(t)³ = c t + d` (`c ≠ 0`) in `ℚ[t]`
(Vaserstein's / Mordell's problem on linear progressions covered by three polynomial cubes):

1. `rat_cube_sum_zero`: over `ℚ`, `a³ + b³ + c³ = 0` forces `a = 0 ∨ b = 0 ∨ c = 0`
   (derived from Mathlib's `fermatLastTheoremThree`).
2. `no_linear_section_deg_le_three`: no polynomials `A, B, C ∈ ℚ[X]` of degree `≤ 3` satisfy
   `A³ + B³ + C³ = c X + d` with `c ≠ 0`.
3. `no_linear_section_deg_le_four`: **unrestricted degree-4 obstruction** — no polynomials
   `A, B, C ∈ ℚ[X]` of degree `≤ 4` (with no symmetry hypothesis) satisfy
   `A³ + B³ + C³ = c X + d` with `c ≠ 0`.
4. `degree4_three_cubes_over_cube_root_two`, `degree4_section_over_cube_root_two`, and
   `no_rational_degree4_even_odd_section`: an explicit quartic identity over `ℚ(∛2)` gives
   `A(t)³ + B(t)³ + C(t)³ = 1679616 r t` (`r³ = 432`). The same field also admits the
   affine-linear identity `(t + 1)³ + (t - 1)³ + (-∛2 t)³ = 6t`.
5. `no_rational_degree6_even_odd_section`: the normalized even/odd degree-6 system
   `(u³ + y₂ u² + y₁ u + y₀)² (u + z₀) - u (u² + x₁ u + x₀)³ + 432 u (u + z₀)³ = c₀`
   has **no** rational solution (`z₀, x₀, x₁, y₀, y₁, y₂ ∈ ℚ`). The proof eliminates `y₂, y₁, y₀, K`
   and `x₀` in three exact polynomial pseudo-division steps, reducing to factors obstructed
   elementarily over `ℚ`, `ZMod 13`, and `ZMod 5`.
-/

namespace ThreeCubesResearch.LowDegreePolynomialObstruction

open Polynomial

/-- Over `ℚ`, a sum of three cubes equals zero only if one of the terms vanishes. -/
theorem rat_cube_sum_zero {a b c : ℚ} (h : a ^ 3 + b ^ 3 + c ^ 3 = 0) :
    a = 0 ∨ b = 0 ∨ c = 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨ha, hb, hc⟩ := hne
  let D : ℤ := (a.den : ℤ) * (b.den : ℤ) * (c.den : ℤ)
  have hD : (D : ℚ) ≠ 0 := by
    dsimp only [D]
    push_cast
    exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr a.den_nz)
      (Nat.cast_ne_zero.mpr b.den_nz)) (Nat.cast_ne_zero.mpr c.den_nz)
  let A : ℤ := a.num * (b.den : ℤ) * (c.den : ℤ)
  let B : ℤ := b.num * (a.den : ℤ) * (c.den : ℤ)
  let C : ℤ := c.num * (a.den : ℤ) * (b.den : ℤ)
  have hAq : (A : ℚ) = (D : ℚ) * a := by
    dsimp only [A, D]
    have ha_eq : (a.num : ℚ) = a * (a.den : ℚ) := by linarith [a.mul_den_eq_num]
    push_cast
    linear_combination (b.den : ℚ) * (c.den : ℚ) * ha_eq
  have hBq : (B : ℚ) = (D : ℚ) * b := by
    dsimp only [B, D]
    have hb_eq : (b.num : ℚ) = b * (b.den : ℚ) := by linarith [b.mul_den_eq_num]
    push_cast
    linear_combination (a.den : ℚ) * (c.den : ℚ) * hb_eq
  have hCq : (C : ℚ) = (D : ℚ) * c := by
    dsimp only [C, D]
    have hc_eq : (c.num : ℚ) = c * (c.den : ℚ) := by linarith [c.mul_den_eq_num]
    push_cast
    linear_combination (a.den : ℚ) * (b.den : ℚ) * hc_eq
  have hZ : A ^ 3 + B ^ 3 + C ^ 3 = 0 := by
    have hQ : ((A ^ 3 + B ^ 3 + C ^ 3 : ℤ) : ℚ) = 0 := by
      push_cast
      rw [hAq, hBq, hCq]
      linear_combination (D : ℚ) ^ 3 * h
    exact_mod_cast hQ
  have hA0 : A ≠ 0 := fun h0 => ha (by
    have : (D : ℚ) * a = 0 := by rw [← hAq, h0]; simp
    exact (mul_eq_zero.mp this).resolve_left hD)
  have hB0 : B ≠ 0 := fun h0 => hb (by
    have : (D : ℚ) * b = 0 := by rw [← hBq, h0]; simp
    exact (mul_eq_zero.mp this).resolve_left hD)
  have hC0 : C ≠ 0 := fun h0 => hc (by
    have : (D : ℚ) * c = 0 := by rw [← hCq, h0]; simp
    exact (mul_eq_zero.mp this).resolve_left hD)
  have hflt := fermatLastTheoremThree
  have hNat : ∀ x y z : ℤ, x ≠ 0 → y ≠ 0 → z ≠ 0 → x ^ 3 + y ^ 3 + z ^ 3 = 0 → False := by
    intro x y z hx hy hz hxyz
    have hcase : ∀ u v w : ℤ, 0 < u → 0 < v → 0 < w → u ^ 3 + v ^ 3 = w ^ 3 → False := by
      intro u v w hu hv hw huvw
      have h' : u.toNat ^ 3 + v.toNat ^ 3 = w.toNat ^ 3 := by
        zify [Int.toNat_of_nonneg hu.le, Int.toNat_of_nonneg hv.le, Int.toNat_of_nonneg hw.le]
        exact huvw
      exact hflt u.toNat v.toNat w.toNat (by omega) (by omega) (by omega) h'
    rcases lt_or_gt_of_ne hx with hx' | hx' <;>
    rcases lt_or_gt_of_ne hy with hy' | hy' <;>
    rcases lt_or_gt_of_ne hz with hz' | hz'
    · have : x ^ 3 + y ^ 3 + z ^ 3 < 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
      linarith
    · exact hcase (-x) (-y) z (by omega) (by omega) hz' (by linear_combination -hxyz)
    · exact hcase (-x) (-z) y (by omega) (by omega) hy' (by linear_combination -hxyz)
    · exact hcase y z (-x) hy' hz' (by omega) (by linear_combination hxyz)
    · exact hcase (-y) (-z) x (by omega) (by omega) hx' (by linear_combination -hxyz)
    · exact hcase x z (-y) hx' hz' (by omega) (by linear_combination hxyz)
    · exact hcase x y (-z) hx' hy' (by omega) (by linear_combination hxyz)
    · have : 0 < x ^ 3 + y ^ 3 + z ^ 3 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
      linarith
  exact hNat A B C hA0 hB0 hC0 hZ

/-- Helper: if `x³ = 0` in `ℚ`, then `x = 0`. -/
private theorem eq_zero_of_cube_eq_zero {x : ℚ} (h : x ^ 3 = 0) : x = 0 := by
  have h1 : x * (x * x) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h1 with hx | hxx
  · exact hx
  · exact (mul_eq_zero.mp hxx).elim id id

/-- Helper: if `x³ + y³ = 0` in `ℚ`, then `x + y = 0`. -/
private theorem rat_add_eq_zero_of_cube_add_eq_zero {x y : ℚ} (h : x ^ 3 + y ^ 3 = 0) :
    x + y = 0 := by
  have hfac : (x + y) * (x ^ 2 - x * y + y ^ 2) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact h1
  · have hsq : 4 * (x ^ 2 - x * y + y ^ 2) = (2 * x - y) ^ 2 + 3 * y ^ 2 := by ring
    have hy : y = 0 := by nlinarith [sq_nonneg (2 * x - y), sq_nonneg y]
    have hx : x = 0 := by subst hy; nlinarith [sq_nonneg x]
    linarith

/-- A polynomial over `ℚ` vanishing at every rational point is the zero polynomial. -/
private theorem poly_zero_of_eval_zero (P : ℚ[X]) (h : ∀ t : ℚ, P.eval t = 0) : P = 0 := by
  by_contra hne
  have hsub : (Finset.range (P.natDegree + 1)).image (fun n : ℕ => (n : ℚ)) ⊆ P.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, mem_roots hne]
    exact h x
  have hcard : P.natDegree + 1 ≤ P.roots.toFinset.card := by
    calc P.natDegree + 1
        = ((Finset.range (P.natDegree + 1)).image (fun n : ℕ => (n : ℚ))).card := by
          rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
  have hle : P.roots.toFinset.card ≤ P.natDegree :=
    (Multiset.toFinset_card_le P.roots).trans (Polynomial.card_roots' P)
  omega

/-- Extract every coefficient of a degree `≤ 9` vanishing polynomial over `ℚ`. -/
private theorem coeffs_zero_of_eval_deg9 (k₀ k₁ k₂ k₃ k₄ k₅ k₆ k₇ k₈ k₉ : ℚ)
    (heq : ∀ t : ℚ,
      k₀ + k₁ * t + k₂ * t ^ 2 + k₃ * t ^ 3 + k₄ * t ^ 4 +
      k₅ * t ^ 5 + k₆ * t ^ 6 + k₇ * t ^ 7 + k₈ * t ^ 8 + k₉ * t ^ 9 = 0) :
    k₀ = 0 ∧ k₁ = 0 ∧ k₂ = 0 ∧ k₃ = 0 ∧ k₄ = 0 ∧
    k₅ = 0 ∧ k₆ = 0 ∧ k₇ = 0 ∧ k₈ = 0 ∧ k₉ = 0 := by
  let P : ℚ[X] :=
    C k₀ + C k₁ * X + C k₂ * X ^ 2 + C k₃ * X ^ 3 + C k₄ * X ^ 4 +
    C k₅ * X ^ 5 + C k₆ * X ^ 6 + C k₇ * X ^ 7 + C k₈ * X ^ 8 + C k₉ * X ^ 9
  have hP0 : P = 0 := poly_zero_of_eval_zero P (fun t => by
    dsimp only [P]
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
    exact heq t)
  have hcoeff : ∀ n : ℕ, P.coeff n = 0 := fun n => by rw [hP0]; simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [P] using hcoeff 0
  · simpa [P] using hcoeff 1
  · simpa [P] using hcoeff 2
  · simpa [P] using hcoeff 3
  · simpa [P] using hcoeff 4
  · simpa [P] using hcoeff 5
  · simpa [P] using hcoeff 6
  · simpa [P] using hcoeff 7
  · simpa [P] using hcoeff 8
  · simpa [P] using hcoeff 9

/-- Helper for degree `≤ 2` with `c₂ = 0`. -/
private theorem no_linear_deg2_aux (a₂ a₁ a₀ b₂ b₁ b₀ c₁ c₀ c d : ℚ) (hc : c ≠ 0)
    (heq : ∀ t : ℚ,
      (a₂ * t ^ 2 + a₁ * t + a₀) ^ 3 + (b₂ * t ^ 2 + b₁ * t + b₀) ^ 3 + (c₁ * t + c₀) ^ 3 =
      c * t + d) : False := by
  obtain ⟨_, h1, h2, h3, h4, h5, h6, _, _, _⟩ := coeffs_zero_of_eval_deg9
    (a₀ ^ 3 + b₀ ^ 3 + c₀ ^ 3 - d)
    (3 * (a₁ * a₀ ^ 2 + b₁ * b₀ ^ 2 + c₁ * c₀ ^ 2) - c)
    (3 * (a₂ * a₀ ^ 2 + a₁ ^ 2 * a₀ + b₂ * b₀ ^ 2 + b₁ ^ 2 * b₀ + c₁ ^ 2 * c₀))
    (a₁ ^ 3 + 6 * a₂ * a₁ * a₀ + b₁ ^ 3 + 6 * b₂ * b₁ * b₀ + c₁ ^ 3)
    (3 * (a₂ ^ 2 * a₀ + a₂ * a₁ ^ 2 + b₂ ^ 2 * b₀ + b₂ * b₁ ^ 2))
    (3 * (a₂ ^ 2 * a₁ + b₂ ^ 2 * b₁))
    (a₂ ^ 3 + b₂ ^ 3) 0 0 0 (fun t => by linear_combination heq t)
  have hb₂ : b₂ = -a₂ := by linarith [rat_add_eq_zero_of_cube_add_eq_zero h6]
  subst hb₂
  by_cases ha₂ : a₂ = 0
  · subst ha₂
    have h3' : a₁ ^ 3 + b₁ ^ 3 + c₁ ^ 3 = 0 := by linear_combination h3
    have h2' : 3 * (a₁ ^ 2 * a₀ + b₁ ^ 2 * b₀ + c₁ ^ 2 * c₀) = 0 := by linear_combination h2
    have hdeg1 : ∀ u₁ u₀ v₁ v₀ : ℚ, u₁ ^ 3 + v₁ ^ 3 = 0 →
        3 * (u₁ ^ 2 * u₀ + v₁ ^ 2 * v₀) = 0 →
        3 * (u₁ * u₀ ^ 2 + v₁ * v₀ ^ 2) - c = 0 → False := by
      intro u₁ u₀ v₁ v₀ hcube hq2 hq1
      have hv₁ : v₁ = -u₁ := by linarith [rat_add_eq_zero_of_cube_add_eq_zero hcube]
      subst hv₁
      by_cases hu₁ : u₁ = 0
      · subst hu₁; simp at hq1; exact hc hq1
      · have hsum : u₀ + v₀ = 0 := by
          have : 3 * u₁ ^ 2 * (u₀ + v₀) = 0 := by linear_combination hq2
          exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hu₁))
        have hv₀ : v₀ = -u₀ := by linarith
        subst hv₀
        exact hc (by linear_combination -hq1)
    rcases rat_cube_sum_zero h3' with ha₁ | hb₁ | hc₁
    · subst ha₁; exact hdeg1 b₁ b₀ c₁ c₀ (by linarith) (by linarith) (by linarith)
    · subst hb₁; exact hdeg1 a₁ a₀ c₁ c₀ (by linarith) (by linarith) (by linarith)
    · subst hc₁; exact hdeg1 a₁ a₀ b₁ b₀ (by linarith) (by linarith) (by linarith)
  · have h5' : 3 * a₂ ^ 2 * (a₁ + b₁) = 0 := by linear_combination h5
    have hb₁ : b₁ = -a₁ := by
      have := (mul_eq_zero.mp h5').resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 ha₂))
      linarith
    subst hb₁
    have h4' : 3 * a₂ ^ 2 * (a₀ + b₀) = 0 := by linear_combination h4
    have hb₀ : b₀ = -a₀ := by
      have := (mul_eq_zero.mp h4').resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 ha₂))
      linarith
    subst hb₀
    have hc₁ : c₁ = 0 := eq_zero_of_cube_eq_zero (by linear_combination h3)
    subst hc₁
    exact hc (by linear_combination -h1)

/-- Helper for degree `≤ 3` with `c₃ = 0`. -/
private theorem no_linear_deg3_aux (a₃ a₂ a₁ a₀ b₃ b₂ b₁ b₀ c₂ c₁ c₀ c d : ℚ) (hc : c ≠ 0)
    (heq : ∀ t : ℚ,
      (a₃ * t ^ 3 + a₂ * t ^ 2 + a₁ * t + a₀) ^ 3 +
      (b₃ * t ^ 3 + b₂ * t ^ 2 + b₁ * t + b₀) ^ 3 +
      (c₂ * t ^ 2 + c₁ * t + c₀) ^ 3 = c * t + d) : False := by
  obtain ⟨_, h1, _, h3, _, _, h6, h7, h8, h9⟩ := coeffs_zero_of_eval_deg9
    (a₀ ^ 3 + b₀ ^ 3 + c₀ ^ 3 - d)
    (3 * (a₁ * a₀ ^ 2 + b₁ * b₀ ^ 2 + c₁ * c₀ ^ 2) - c)
    (3 * (a₂ * a₀ ^ 2 + a₁ ^ 2 * a₀ + b₂ * b₀ ^ 2 + b₁ ^ 2 * b₀ + c₂ * c₀ ^ 2 + c₁ ^ 2 * c₀))
    (3 * a₃ * a₀ ^ 2 + 6 * a₂ * a₁ * a₀ + a₁ ^ 3 + 3 * b₃ * b₀ ^ 2 + 6 * b₂ * b₁ * b₀ + b₁ ^ 3 +
      6 * c₂ * c₁ * c₀ + c₁ ^ 3)
    (6 * a₃ * a₁ * a₀ + 3 * a₂ ^ 2 * a₀ + 3 * a₂ * a₁ ^ 2 +
      6 * b₃ * b₁ * b₀ + 3 * b₂ ^ 2 * b₀ + 3 * b₂ * b₁ ^ 2 + 3 * c₂ ^ 2 * c₀ + 3 * c₂ * c₁ ^ 2)
    (6 * a₃ * a₂ * a₀ + 3 * a₃ * a₁ ^ 2 + 3 * a₂ ^ 2 * a₁ +
      6 * b₃ * b₂ * b₀ + 3 * b₃ * b₁ ^ 2 + 3 * b₂ ^ 2 * b₁ + 3 * c₂ ^ 2 * c₁)
    (3 * a₃ ^ 2 * a₀ + 6 * a₃ * a₂ * a₁ + a₂ ^ 3 +
      3 * b₃ ^ 2 * b₀ + 6 * b₃ * b₂ * b₁ + b₂ ^ 3 + c₂ ^ 3)
    (3 * a₃ ^ 2 * a₁ + 3 * a₃ * a₂ ^ 2 + 3 * b₃ ^ 2 * b₁ + 3 * b₃ * b₂ ^ 2)
    (3 * a₃ ^ 2 * a₂ + 3 * b₃ ^ 2 * b₂)
    (a₃ ^ 3 + b₃ ^ 3) (fun t => by linear_combination heq t)
  have hb₃ : b₃ = -a₃ := by linarith [rat_add_eq_zero_of_cube_add_eq_zero h9]
  subst hb₃
  by_cases ha₃ : a₃ = 0
  · subst ha₃
    have h6' : a₂ ^ 3 + b₂ ^ 3 + c₂ ^ 3 = 0 := by linear_combination h6
    rcases rat_cube_sum_zero h6' with ha₂ | hb₂ | hc₂
    · subst ha₂
      exact no_linear_deg2_aux b₂ b₁ b₀ c₂ c₁ c₀ a₁ a₀ c d hc (fun t => by
        have := heq t; linarith)
    · subst hb₂
      exact no_linear_deg2_aux a₂ a₁ a₀ c₂ c₁ c₀ b₁ b₀ c d hc (fun t => by
        have := heq t; linarith)
    · subst hc₂
      exact no_linear_deg2_aux a₂ a₁ a₀ b₂ b₁ b₀ c₁ c₀ c d hc (fun t => by
        have := heq t; linarith)
  · have h8' : 3 * a₃ ^ 2 * (a₂ + b₂) = 0 := by linear_combination h8
    have hb₂ : b₂ = -a₂ := by
      have := (mul_eq_zero.mp h8').resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 ha₃))
      linarith
    subst hb₂
    have h7' : 3 * a₃ ^ 2 * (a₁ + b₁) = 0 := by linear_combination h7
    have hb₁ : b₁ = -a₁ := by
      have := (mul_eq_zero.mp h7').resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 ha₃))
      linarith
    subst hb₁
    let z₀ : ℚ := a₀ + b₀
    have h6' : 3 * z₀ * a₃ ^ 2 + c₂ ^ 3 = 0 := by dsimp only [z₀]; linear_combination h6
    by_cases hz₀ : z₀ = 0
    · have hc₂ : c₂ = 0 := eq_zero_of_cube_eq_zero (by rw [hz₀] at h6'; linarith)
      subst hc₂
      have hb₀ : b₀ = -a₀ := by dsimp only [z₀] at hz₀; linarith
      subst hb₀
      have hc₁ : c₁ = 0 := eq_zero_of_cube_eq_zero (by linear_combination h3)
      subst hc₁
      exact hc (by linear_combination -h1)
    · have hc₂ : c₂ ≠ 0 := by
        intro hc₂0
        rw [hc₂0] at h6'
        have : 3 * z₀ * a₃ ^ 2 = 0 := by linarith
        exact mul_ne_zero (mul_ne_zero (by norm_num) hz₀) (pow_ne_zero 2 ha₃) this
      let s : ℚ := -c₁ / (2 * c₂)
      let a₂' : ℚ := 3 * a₃ * s + a₂
      let a₁' : ℚ := 3 * a₃ * s ^ 2 + 2 * a₂ * s + a₁
      let a₀' : ℚ := a₃ * s ^ 3 + a₂ * s ^ 2 + a₁ * s + a₀
      let b₀' : ℚ := -a₃ * s ^ 3 - a₂ * s ^ 2 - a₁ * s + b₀
      let c₀' : ℚ := c₂ * s ^ 2 + c₁ * s + c₀
      let d' : ℚ := c * s + d
      have hsum' : a₀' + b₀' = z₀ := by dsimp only [a₀', b₀', z₀]; ring
      obtain ⟨_, hm1, _, hm3, _, hm5, _, _, _, _⟩ := coeffs_zero_of_eval_deg9
        (a₀' ^ 3 + b₀' ^ 3 + c₀' ^ 3 - d')
        (3 * z₀ * a₁' * (a₀' - b₀') - c)
        (3 * z₀ * a₂' * (a₀' - b₀') + 3 * z₀ * a₁' ^ 2 + 3 * c₂ * c₀' ^ 2)
        (3 * z₀ * a₃ * (a₀' - b₀') + 6 * z₀ * a₂' * a₁')
        (6 * z₀ * a₃ * a₁' + 3 * z₀ * a₂' ^ 2 + 3 * c₂ ^ 2 * c₀')
        (6 * z₀ * a₃ * a₂')
        (3 * z₀ * a₃ ^ 2 + c₂ ^ 3) 0 0 0 (fun u => by
          have he := heq (u + s)
          have hA : a₃ * (u + s) ^ 3 + a₂ * (u + s) ^ 2 + a₁ * (u + s) + a₀ =
              a₃ * u ^ 3 + a₂' * u ^ 2 + a₁' * u + a₀' := by dsimp only [a₂', a₁', a₀']; ring
          have hB : -a₃ * (u + s) ^ 3 + -a₂ * (u + s) ^ 2 + -a₁ * (u + s) + b₀ =
              -a₃ * u ^ 3 + -a₂' * u ^ 2 + -a₁' * u + b₀' := by dsimp only [a₂', a₁', b₀']; ring
          have hC : c₂ * (u + s) ^ 2 + c₁ * (u + s) + c₀ = c₂ * u ^ 2 + c₀' := by
            dsimp only [c₀', s]; field_simp [hc₂]; ring
          have hR : c * (u + s) + d = c * u + d' := by dsimp only [d']; ring
          rw [hA, hB, hC, hR] at he
          linear_combination he +
            (-3 * a₃ ^ 2 * u ^ 6 - 6 * a₃ * a₂' * u ^ 5 - (6 * a₃ * a₁' + 3 * a₂' ^ 2) * u ^ 4 -
              (3 * a₃ * (a₀' - b₀') + 6 * a₂' * a₁') * u ^ 3 -
              (3 * a₂' * (a₀' - b₀') + 3 * a₁' ^ 2) * u ^ 2 -
              3 * a₁' * (a₀' - b₀') * u) * hsum')
      have ha₂' : a₂' = 0 :=
        (mul_eq_zero.mp hm5).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) hz₀) ha₃)
      have hq3 : 3 * z₀ * a₃ * (a₀' - b₀') = 0 := by rw [ha₂'] at hm3; linarith
      have hab₀' : a₀' - b₀' = 0 :=
        (mul_eq_zero.mp hq3).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) hz₀) ha₃)
      rw [hab₀'] at hm1
      exact hc (by linarith)

/-- **Mordell Degree `≤ 3` Polynomial Section Obstruction**:
No rational polynomials `A, B, C ∈ ℚ[X]` of degree at most `3` satisfy `A³ + B³ + C³ = c X + d`
with `c ≠ 0`. -/
theorem no_linear_section_deg_le_three (A B C : ℚ[X])
    (hA : A.natDegree ≤ 3) (hB : B.natDegree ≤ 3) (hC : C.natDegree ≤ 3)
    (c d : ℚ) (hc : c ≠ 0) :
    A ^ 3 + B ^ 3 + C ^ 3 ≠ Polynomial.C c * X + Polynomial.C d := by
  intro heq
  have hdecomp : ∀ P : ℚ[X], P.natDegree ≤ 3 →
      ∀ t : ℚ, P.eval t = P.coeff 3 * t ^ 3 + P.coeff 2 * t ^ 2 + P.coeff 1 * t + P.coeff 0 := by
    intro P hP t
    have hPeq : P = Polynomial.C (P.coeff 3) * X ^ 3 + Polynomial.C (P.coeff 2) * X ^ 2 +
        Polynomial.C (P.coeff 1) * X + Polynomial.C (P.coeff 0) := by
      ext k
      rcases k with _ | _ | _ | _ | k
      · simp
      · simp
      · simp
      · simp
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        simp
    conv_lhs => rw [hPeq]
    simp [eval_add, eval_mul, eval_pow, eval_C, eval_X]
  have heval : ∀ t : ℚ,
      (A.coeff 3 * t ^ 3 + A.coeff 2 * t ^ 2 + A.coeff 1 * t + A.coeff 0) ^ 3 +
      (B.coeff 3 * t ^ 3 + B.coeff 2 * t ^ 2 + B.coeff 1 * t + B.coeff 0) ^ 3 +
      (C.coeff 3 * t ^ 3 + C.coeff 2 * t ^ 2 + C.coeff 1 * t + C.coeff 0) ^ 3 = c * t + d := fun t => by
    have h1 := congrArg (fun P : ℚ[X] => P.eval t) heq
    simp only [eval_add, eval_pow, eval_mul, eval_C, eval_X] at h1
    rw [hdecomp A hA t, hdecomp B hB t, hdecomp C hC t] at h1
    exact h1
  have h9 : A.coeff 3 ^ 3 + B.coeff 3 ^ 3 + C.coeff 3 ^ 3 = 0 :=
    (coeffs_zero_of_eval_deg9
      (A.coeff 0 ^ 3 + B.coeff 0 ^ 3 + C.coeff 0 ^ 3 - d)
      (3 * (A.coeff 1 * A.coeff 0 ^ 2 + B.coeff 1 * B.coeff 0 ^ 2 + C.coeff 1 * C.coeff 0 ^ 2) - c)
      (3 * (A.coeff 2 * A.coeff 0 ^ 2 + A.coeff 1 ^ 2 * A.coeff 0 +
        B.coeff 2 * B.coeff 0 ^ 2 + B.coeff 1 ^ 2 * B.coeff 0 +
        C.coeff 2 * C.coeff 0 ^ 2 + C.coeff 1 ^ 2 * C.coeff 0))
      (3 * A.coeff 3 * A.coeff 0 ^ 2 + 6 * A.coeff 2 * A.coeff 1 * A.coeff 0 + A.coeff 1 ^ 3 +
        3 * B.coeff 3 * B.coeff 0 ^ 2 + 6 * B.coeff 2 * B.coeff 1 * B.coeff 0 + B.coeff 1 ^ 3 +
        3 * C.coeff 3 * C.coeff 0 ^ 2 + 6 * C.coeff 2 * C.coeff 1 * C.coeff 0 + C.coeff 1 ^ 3)
      (6 * A.coeff 3 * A.coeff 1 * A.coeff 0 + 3 * A.coeff 2 ^ 2 * A.coeff 0 + 3 * A.coeff 2 * A.coeff 1 ^ 2 +
        6 * B.coeff 3 * B.coeff 1 * B.coeff 0 + 3 * B.coeff 2 ^ 2 * B.coeff 0 + 3 * B.coeff 2 * B.coeff 1 ^ 2 +
        6 * C.coeff 3 * C.coeff 1 * C.coeff 0 + 3 * C.coeff 2 ^ 2 * C.coeff 0 + 3 * C.coeff 2 * C.coeff 1 ^ 2)
      (6 * A.coeff 3 * A.coeff 2 * A.coeff 0 + 3 * A.coeff 3 * A.coeff 1 ^ 2 + 3 * A.coeff 2 ^ 2 * A.coeff 1 +
        6 * B.coeff 3 * B.coeff 2 * B.coeff 0 + 3 * B.coeff 3 * B.coeff 1 ^ 2 + 3 * B.coeff 2 ^ 2 * B.coeff 1 +
        6 * C.coeff 3 * C.coeff 2 * C.coeff 0 + 3 * C.coeff 3 * C.coeff 1 ^ 2 + 3 * C.coeff 2 ^ 2 * C.coeff 1)
      (3 * A.coeff 3 ^ 2 * A.coeff 0 + 6 * A.coeff 3 * A.coeff 2 * A.coeff 1 + A.coeff 2 ^ 3 +
        3 * B.coeff 3 ^ 2 * B.coeff 0 + 6 * B.coeff 3 * B.coeff 2 * B.coeff 1 + B.coeff 2 ^ 3 +
        3 * C.coeff 3 ^ 2 * C.coeff 0 + 6 * C.coeff 3 * C.coeff 2 * C.coeff 1 + C.coeff 2 ^ 3)
      (3 * A.coeff 3 ^ 2 * A.coeff 1 + 3 * A.coeff 3 * A.coeff 2 ^ 2 +
        3 * B.coeff 3 ^ 2 * B.coeff 1 + 3 * B.coeff 3 * B.coeff 2 ^ 2 +
        3 * C.coeff 3 ^ 2 * C.coeff 1 + 3 * C.coeff 3 * C.coeff 2 ^ 2)
      (3 * A.coeff 3 ^ 2 * A.coeff 2 + 3 * B.coeff 3 ^ 2 * B.coeff 2 + 3 * C.coeff 3 ^ 2 * C.coeff 2)
      (A.coeff 3 ^ 3 + B.coeff 3 ^ 3 + C.coeff 3 ^ 3)
      (fun t => by linear_combination heval t)).2.2.2.2.2.2.2.2.2
  rcases rat_cube_sum_zero h9 with hA3 | hB3 | hC3
  · exact no_linear_deg3_aux (B.coeff 3) (B.coeff 2) (B.coeff 1) (B.coeff 0)
      (C.coeff 3) (C.coeff 2) (C.coeff 1) (C.coeff 0)
      (A.coeff 2) (A.coeff 1) (A.coeff 0) c d hc (fun t => by
        have := heval t; rw [hA3] at this; linarith)
  · exact no_linear_deg3_aux (A.coeff 3) (A.coeff 2) (A.coeff 1) (A.coeff 0)
      (C.coeff 3) (C.coeff 2) (C.coeff 1) (C.coeff 0)
      (B.coeff 2) (B.coeff 1) (B.coeff 0) c d hc (fun t => by
        have := heval t; rw [hB3] at this; linarith)
  · exact no_linear_deg3_aux (A.coeff 3) (A.coeff 2) (A.coeff 1) (A.coeff 0)
      (B.coeff 3) (B.coeff 2) (B.coeff 1) (B.coeff 0)
      (C.coeff 2) (C.coeff 1) (C.coeff 0) c d hc (fun t => by
        have := heval t; rw [hC3] at this; linarith)

/- ### A quartic identity over `ℚ(∛2)` and unrestricted rational non-existence in degree ≤ 4 -/

/-- Over any commutative ring containing `r` with `r³ = 432`, there is an exact degree-4 section. -/
theorem degree4_section_over_cube_root_two {R : Type*} [CommRing R] (r t : R)
    (hr : r ^ 3 = 432) :
    let Z := t
    let X := t ^ 3 - 2 * r * t
    let Y := 2 * t ^ 4 - 6 * r * t ^ 2 + 3 * r ^ 2
    Y ^ 2 * Z - 4 * X ^ 3 + 1728 * Z ^ 3 = 9 * r ^ 4 * t := by
  dsimp only
  linear_combination 4 * t ^ 3 * (-hr)

/-- Explicit polynomial three-cube identity of degree 4 over any commutative ring containing `r`
with `r³ = 432`, for example `ℤ[6 ∛2] ⊂ ℚ(∛2)`. -/
theorem degree4_three_cubes_over_cube_root_two {R : Type*} [CommRing R] (r t : R)
    (hr : r ^ 3 = 432) :
    (2 * t ^ 4 - 6 * r * t ^ 2 + 72 * t + 3 * r ^ 2) ^ 3 +
    (-2 * t ^ 4 + 6 * r * t ^ 2 + 72 * t - 3 * r ^ 2) ^ 3 +
    (-12 * t ^ 3 + 24 * r * t) ^ 3 = 1679616 * r * t := by
  linear_combination (3888 * r * t - 1728 * t ^ 3) * hr

private theorem no_rat_cube_eq_neg_3456 (x₀ : ℚ) (hcube : x₀ ^ 3 = -3456) : False := by
  have hZ : x₀.num ^ 3 = -3456 * (x₀.den : ℤ) ^ 3 := by
    have hq : ((x₀.num ^ 3 : ℤ) : ℚ) = ((-3456 * (x₀.den : ℤ) ^ 3 : ℤ) : ℚ) := by
      push_cast
      have hnum : (x₀.num : ℚ) = x₀ * (x₀.den : ℚ) := by linarith [x₀.mul_den_eq_num]
      rw [hnum]
      linear_combination (x₀.den : ℚ) ^ 3 * hcube
    exact_mod_cast hq
  have hN : x₀.num.natAbs ^ 3 = 2 * (12 * x₀.den) ^ 3 := by
    have hnat : (x₀.num ^ 3).natAbs = (-3456 * (x₀.den : ℤ) ^ 3).natAbs := congrArg Int.natAbs hZ
    simp only [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_natCast] at hnat
    have h3456 : (-3456 : ℤ).natAbs = 3456 := by decide
    rw [h3456] at hnat
    linarith [show 3456 * x₀.den ^ 3 = 2 * (12 * x₀.den) ^ 3 by ring]
  have hden0 : 0 < 12 * x₀.den := by positivity
  have hno2 : ∀ b : ℕ, 0 < b → ∀ a : ℕ, a ^ 3 ≠ 2 * b ^ 3 := by
    intro b
    induction b using Nat.strongRecOn with
    | ind b ih =>
      intro hb a ha
      have ha2 : 2 ∣ a := by
        have h2a3 : 2 ∣ a ^ 3 := ⟨b ^ 3, ha⟩
        exact Nat.prime_two.dvd_of_dvd_pow h2a3
      obtain ⟨a', rfl⟩ := ha2
      have hb3 : 2 ∣ b ^ 3 := ⟨2 * a' ^ 3, by linarith⟩
      have hb2 : 2 ∣ b := Nat.prime_two.dvd_of_dvd_pow hb3
      obtain ⟨b', rfl⟩ := hb2
      have hb'_pos : 0 < b' := by omega
      have hb'_lt : b' < 2 * b' := by omega
      exact ih b' hb'_lt hb'_pos a' (by linarith)
  exact hno2 (12 * x₀.den) hden0 x₀.num.natAbs hN

/-- Over `ℚ`, the normalized even/odd degree-4 system has no solution. -/
theorem no_rational_degree4_even_odd_section (x₀ y₀ y₁ : ℚ)
    (h1 : -x₀ ^ 3 + 2 * y₀ * y₁ + 432 = 0)
    (h2 : -3 * x₀ ^ 2 + 2 * y₀ + y₁ ^ 2 = 0)
    (h3 : -3 * x₀ + 2 * y₁ = 0) : False := by
  have hcube : x₀ ^ 3 = -3456 := by
    have hy1 : y₁ = 3 * x₀ / 2 := by linarith
    have hy0 : y₀ = 3 * x₀ ^ 2 / 8 := by rw [hy1] at h2; linarith
    rw [hy1, hy0] at h1
    linarith
  exact no_rat_cube_eq_neg_3456 x₀ hcube

private theorem coeff_mul_add_of_natDegree_le {P Q : ℚ[X]} {m n : ℕ}
    (hP : P.natDegree ≤ m) (hQ : Q.natDegree ≤ n) :
    (P * Q).coeff (m + n) = P.coeff m * Q.coeff n := by
  rw [Polynomial.coeff_mul]
  rw [Finset.sum_eq_single (m, n)]
  · intro x hx hne
    rw [Finset.mem_antidiagonal] at hx
    rcases lt_or_gt_of_ne (show x.1 ≠ m from fun h1 => hne (Prod.ext h1 (by omega))) with hlt | hgt
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (show Q.natDegree < x.2 by omega), mul_zero]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (show P.natDegree < x.1 by omega), zero_mul]
  · intro hm; exact False.elim (hm (Finset.mem_antidiagonal.mpr rfl))

private theorem coeff_sq_of_natDegree_le {P : ℚ[X]} {n : ℕ} (hP : P.natDegree ≤ n) :
    (P ^ 2).coeff (2 * n) = P.coeff n ^ 2 := by
  rw [sq, sq, two_mul]
  exact coeff_mul_add_of_natDegree_le hP hP

private theorem coeff_cube_of_natDegree_le {P : ℚ[X]} {n : ℕ} (hP : P.natDegree ≤ n) :
    (P ^ 3).coeff (3 * n) = P.coeff n ^ 3 := by
  have hP2 : (P ^ 2).natDegree ≤ 2 * n := (Polynomial.natDegree_pow_le).trans (by omega)
  have h3 : P ^ 3 = P ^ 2 * P := by ring
  rw [h3, show 3 * n = 2 * n + n by omega, coeff_mul_add_of_natDegree_le hP2 hP,
    coeff_sq_of_natDegree_le hP]
  ring

private theorem natDegree_le_of_coeff_top_eq_zero {P : ℚ[X]} {n : ℕ}
    (hP : P.natDegree ≤ n + 1) (htop : P.coeff (n + 1) = 0) : P.natDegree ≤ n := by
  by_contra hgt
  push Not at hgt
  have heq : P.natDegree = n + 1 := by omega
  have hP0 : P ≠ 0 := by intro h0; rw [h0, natDegree_zero] at heq; omega
  have hlc : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
  rw [heq] at hlc
  exact hlc htop

/-- Core algebraic elimination for any normalized unrestricted degree-4 rational section. -/
private theorem deg4_normalized_no_sol (w₃ w₂ w₁ w₀ c₂ c₁ c₀ c' d' : ℚ) (hc' : c' ≠ 0)
    (heq : ∀ y : ℚ,
      y * (y ^ 4 + w₃ * y ^ 3 + w₂ * y ^ 2 + w₁ * y + w₀) ^ 2 +
      (-y ^ 3 + c₂ * y ^ 2 + c₁ * y + c₀) ^ 3 + (16 / 27) * y ^ 3 = c' * y + d') : False := by
  obtain ⟨_, h1, h2, h3, h4, h5, h6, h7, h8, _⟩ := coeffs_zero_of_eval_deg9
    (c₀ ^ 3 - d')
    (3 * c₀ ^ 2 * c₁ + w₀ ^ 2 - c')
    (3 * c₀ ^ 2 * c₂ + 3 * c₀ * c₁ ^ 2 + 2 * w₀ * w₁)
    (-3 * c₀ ^ 2 + 6 * c₀ * c₁ * c₂ + c₁ ^ 3 + 2 * w₀ * w₂ + w₁ ^ 2 + 16 / 27)
    (-6 * c₀ * c₁ + 3 * c₀ * c₂ ^ 2 + 3 * c₁ ^ 2 * c₂ + 2 * w₀ * w₃ + 2 * w₁ * w₂)
    (-6 * c₀ * c₂ - 3 * c₁ ^ 2 + 3 * c₁ * c₂ ^ 2 + 2 * w₀ + 2 * w₁ * w₃ + w₂ ^ 2)
    (3 * c₀ - 6 * c₁ * c₂ + c₂ ^ 3 + 2 * w₁ + 2 * w₂ * w₃)
    (3 * c₁ - 3 * c₂ ^ 2 + 2 * w₂ + w₃ ^ 2)
    (3 * c₂ + 2 * w₃) 0 (fun y => by linear_combination heq y)
  have hc₂ : c₂ = -2 * w₃ / 3 := by linarith
  have hc₁ : c₁ = -2 * w₂ / 3 + w₃ ^ 2 / 9 := by rw [hc₂] at h7; linarith
  have hc₀ : c₀ = -2 * w₁ / 3 + 2 * w₂ * w₃ / 9 - 4 * w₃ ^ 3 / 81 := by
    rw [hc₂, hc₁] at h6; linarith
  have hw₀ : w₀ = w₁ * w₃ / 3 + w₂ ^ 2 / 6 - 2 * w₂ * w₃ ^ 2 / 9 + 7 * w₃ ^ 4 / 162 := by
    rw [hc₂, hc₁, hc₀] at h5; linarith
  have h4f : (3 * w₂ - w₃ ^ 2) * (54 * w₁ - 27 * w₂ * w₃ + 7 * w₃ ^ 3) = 0 := by
    rw [hc₂, hc₁, hc₀, hw₀] at h4
    linear_combination -243 * h4
  have h3f : 729 * w₁ ^ 2 + 486 * w₁ * w₂ * w₃ - 216 * w₁ * w₃ ^ 3 - 81 * w₂ ^ 3 -
      324 * w₂ ^ 2 * w₃ ^ 2 + 225 * w₂ * w₃ ^ 4 - 35 * w₃ ^ 6 - 1296 = 0 := by
    rw [hc₂, hc₁, hc₀, hw₀] at h3
    linear_combination -2187 * h3
  have h2f : 1458 * w₁ ^ 2 * w₃ + 3645 * w₁ * w₂ ^ 2 - 2916 * w₁ * w₂ * w₃ ^ 2 +
      459 * w₁ * w₃ ^ 4 - 1944 * w₂ ^ 3 * w₃ + 1728 * w₂ ^ 2 * w₃ ^ 3 -
      486 * w₂ * w₃ ^ 5 + 44 * w₃ ^ 7 = 0 := by
    rw [hc₂, hc₁, hc₀, hw₀] at h2
    linear_combination -6561 * h2
  have hbranchA : 3 * w₂ - w₃ ^ 2 = 0 → False := by
    intro hA
    have hw₂ : w₂ = w₃ ^ 2 / 3 := by linarith
    have he3a : (27 * w₁ - w₃ ^ 3) ^ 2 = 1296 := by rw [hw₂] at h3f; linear_combination h3f
    have he2a : 2 * w₃ * (27 * w₁ - w₃ ^ 3) ^ 2 = 0 := by rw [hw₂] at h2f; linear_combination h2f
    rw [he3a] at he2a
    have hw₃0 : w₃ = 0 := by linarith
    subst hw₃0
    have hw₂0 : w₂ = 0 := by linarith
    subst hw₂0
    have hc₁0 : c₁ = 0 := by linarith
    have hw₀0 : w₀ = 0 := by linarith
    rw [hc₁0, hw₀0] at h1
    exact hc' (by linarith)
  rcases mul_eq_zero.mp h4f with hA | hB
  · exact hbranchA hA
  · have hw₁ : w₁ = (27 * w₂ * w₃ - 7 * w₃ ^ 3) / 54 := by linarith
    have he2b : w₃ * (3 * w₂ - 2 * w₃ ^ 2) * (3 * w₂ - w₃ ^ 2) ^ 2 = 0 := by
      rw [hw₁] at h2f; linear_combination -(2 / 9) * h2f
    have he3b : 108 * w₂ ^ 3 - 135 * w₂ ^ 2 * w₃ ^ 2 + 54 * w₂ * w₃ ^ 4 -
        7 * w₃ ^ 6 + 1728 = 0 := by
      rw [hw₁] at h3f; linear_combination -(4 / 3) * h3f
    rcases mul_eq_zero.mp he2b with h2b1 | hA2
    · rcases mul_eq_zero.mp h2b1 with hw₃0 | hB2
      · subst hw₃0
        have hw₂cube : (6 * w₂) ^ 3 = -3456 := by linear_combination 2 * he3b
        exact no_rat_cube_eq_neg_3456 (6 * w₂) hw₂cube
      · have hw₂ : w₂ = 2 * w₃ ^ 2 / 3 := by linarith
        have hpos : (w₃ ^ 3) ^ 2 + 1728 = 0 := by rw [hw₂] at he3b; linear_combination he3b
        nlinarith [sq_nonneg (w₃ ^ 3)]
    · exact hbranchA ((mul_eq_zero.mp (by linear_combination hA2 : (3 * w₂ - w₃ ^ 2) * (3 * w₂ - w₃ ^ 2) = 0)).elim id id)

/-- Helper for unrestricted degree `≤ 4` with `C.natDegree ≤ 3`. -/
private theorem no_linear_deg4_aux (A B C : ℚ[X])
    (hA : A.natDegree ≤ 4) (hB : B.natDegree ≤ 4) (hC : C.natDegree ≤ 3)
    (c d : ℚ) (hc : c ≠ 0)
    (heq : A ^ 3 + B ^ 3 + C ^ 3 = Polynomial.C c * X + Polynomial.C d) : False := by
  have h12 : A.coeff 4 ^ 3 + B.coeff 4 ^ 3 = 0 := by
    have h := congrArg (fun P : ℚ[X] => P.coeff 12) heq
    have hC12 : (C ^ 3).coeff 12 = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt ((Polynomial.natDegree_pow_le).trans_lt (by omega))
    have hR12 : (Polynomial.C c * X + Polynomial.C d).coeff 12 = 0 := by simp
    rw [coeff_add, coeff_add, coeff_cube_of_natDegree_le hA, coeff_cube_of_natDegree_le hB,
      hC12, hR12, add_zero] at h
    exact h
  have hb4 : B.coeff 4 = -A.coeff 4 := by linarith [rat_add_eq_zero_of_cube_add_eq_zero h12]
  by_cases ha4 : A.coeff 4 = 0
  · have hA3 : A.natDegree ≤ 3 := natDegree_le_of_coeff_top_eq_zero hA ha4
    have hB3 : B.natDegree ≤ 3 := natDegree_le_of_coeff_top_eq_zero hB (by linarith)
    exact no_linear_section_deg_le_three A B C hA3 hB3 hC c d hc heq
  · let Z : ℚ[X] := A + B
    let W : ℚ[X] := A - B
    have hZ4 : Z.natDegree ≤ 4 := (Polynomial.natDegree_add_le A B).trans (max_le hA hB)
    have hZ3 : Z.natDegree ≤ 3 := natDegree_le_of_coeff_top_eq_zero hZ4 (by
      simp only [Z, coeff_add]; linarith)
    have hW4 : W.natDegree ≤ 4 := (Polynomial.natDegree_sub_le A B).trans (max_le hA hB)
    have hW4_val : W.coeff 4 = 2 * A.coeff 4 := by simp only [W, coeff_sub]; linarith
    have hW4_ne : W.coeff 4 ≠ 0 := by rw [hW4_val]; exact mul_ne_zero (by norm_num) ha4
    have hZW_eq : Z ^ 3 + Polynomial.C 3 * (Z * W ^ 2) + Polynomial.C 4 * C ^ 3 =
        Polynomial.C (4 * c) * X + Polynomial.C (4 * d) := by
      have hid : Z ^ 3 + Polynomial.C 3 * (Z * W ^ 2) + Polynomial.C 4 * C ^ 3 =
          Polynomial.C 4 * (A ^ 3 + B ^ 3 + C ^ 3) := by
        dsimp only [Z, W]
        have h3 : (Polynomial.C 3 : ℚ[X]) = 3 := rfl
        have h4 : (Polynomial.C 4 : ℚ[X]) = 4 := rfl
        rw [h3, h4]
        ring
      rw [hid, heq]
      have h4 : (Polynomial.C 4 : ℚ[X]) = 4 := rfl
      simp only [map_mul, mul_add, mul_assoc]
    have hW2_deg : (W ^ 2).natDegree ≤ 8 := (Polynomial.natDegree_pow_le).trans (by omega)
    have hW2_top : (W ^ 2).coeff 8 = W.coeff 4 ^ 2 := coeff_sq_of_natDegree_le hW4
    -- Degree 11 gives Z.coeff 3 = 0
    have hZ_c3 : Z.coeff 3 = 0 := by
      have h := congrArg (fun P : ℚ[X] => P.coeff 11) hZW_eq
      have h1 : (Z ^ 3).coeff 11 = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt ((Polynomial.natDegree_pow_le).trans_lt (by omega))
      have h2 : (C ^ 3).coeff 11 = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt ((Polynomial.natDegree_pow_le).trans_lt (by omega))
      have hR : (Polynomial.C (4 * c) * X + Polynomial.C (4 * d)).coeff 11 = 0 := by simp
      rw [coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, h1, h2, hR, zero_add, mul_zero, add_zero,
        show (11 : ℕ) = 3 + 8 by rfl, coeff_mul_add_of_natDegree_le hZ3 hW2_deg, hW2_top] at h
      have : (3 * W.coeff 4 ^ 2) * Z.coeff 3 = 0 := by linear_combination h
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hW4_ne))
    have hZ2 : Z.natDegree ≤ 2 := natDegree_le_of_coeff_top_eq_zero hZ3 hZ_c3
    -- Degree 10 gives Z.coeff 2 = 0
    have hZ_c2 : Z.coeff 2 = 0 := by
      have h := congrArg (fun P : ℚ[X] => P.coeff 10) hZW_eq
      have h1 : (Z ^ 3).coeff 10 = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt ((Polynomial.natDegree_pow_le).trans_lt (by omega))
      have h2 : (C ^ 3).coeff 10 = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt ((Polynomial.natDegree_pow_le).trans_lt (by omega))
      have hR : (Polynomial.C (4 * c) * X + Polynomial.C (4 * d)).coeff 10 = 0 := by simp
      rw [coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, h1, h2, hR, zero_add, mul_zero, add_zero,
        show (10 : ℕ) = 2 + 8 by rfl, coeff_mul_add_of_natDegree_le hZ2 hW2_deg, hW2_top] at h
      have : (3 * W.coeff 4 ^ 2) * Z.coeff 2 = 0 := by linear_combination h
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hW4_ne))
    have hZ1 : Z.natDegree ≤ 1 := natDegree_le_of_coeff_top_eq_zero hZ2 hZ_c2
    -- Degree 9 gives 3 * Z.coeff 1 * W.coeff 4 ^ 2 + 4 * C.coeff 3 ^ 3 = 0
    have h9 : 3 * Z.coeff 1 * W.coeff 4 ^ 2 + 4 * C.coeff 3 ^ 3 = 0 := by
      have h := congrArg (fun P : ℚ[X] => P.coeff 9) hZW_eq
      have h1 : (Z ^ 3).coeff 9 = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt ((Polynomial.natDegree_pow_le).trans_lt (by omega))
      have hR : (Polynomial.C (4 * c) * X + Polynomial.C (4 * d)).coeff 9 = 0 := by simp
      rw [coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, h1, hR, zero_add,
        show (9 : ℕ) = 1 + 8 by rfl, coeff_mul_add_of_natDegree_le hZ1 hW2_deg, hW2_top,
        show (1 + 8 : ℕ) = 3 * 3 by rfl, coeff_cube_of_natDegree_le hC] at h
      linear_combination h
    by_cases hz1 : Z.coeff 1 = 0
    · have hC3_0 : C.coeff 3 = 0 := eq_zero_of_cube_eq_zero (by rw [hz1] at h9; linarith)
      have hC2 : C.natDegree ≤ 2 := natDegree_le_of_coeff_top_eq_zero hC hC3_0
      have hZ0 : Z.natDegree ≤ 0 := natDegree_le_of_coeff_top_eq_zero hZ1 hz1
      have hZ_c0 : Z.coeff 0 = 0 := by
        have h := congrArg (fun P : ℚ[X] => P.coeff 8) hZW_eq
        have h1 : (Z ^ 3).coeff 8 = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt ((Polynomial.natDegree_pow_le).trans_lt (by omega))
        have h2 : (C ^ 3).coeff 8 = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt ((Polynomial.natDegree_pow_le).trans_lt (by omega))
        have hR : (Polynomial.C (4 * c) * X + Polynomial.C (4 * d)).coeff 8 = 0 := by simp
        rw [coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, h1, h2, hR, zero_add, mul_zero, add_zero,
          show (8 : ℕ) = 0 + 8 by rfl, coeff_mul_add_of_natDegree_le hZ0 hW2_deg, hW2_top] at h
        have : (3 * W.coeff 4 ^ 2) * Z.coeff 0 = 0 := by linear_combination h
        exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hW4_ne))
      have hZ_zero : Z = 0 := by
        ext k
        rcases k with _ | k
        · simp [hZ_c0]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
      rw [hZ_zero] at hZW_eq
      have hC_cube : C ^ 3 = Polynomial.C c * X + Polynomial.C d := by
        have h4eq : Polynomial.C 4 * C ^ 3 = Polynomial.C 4 * (Polynomial.C c * X + Polynomial.C d) := by
          simpa [map_mul, mul_add, mul_assoc] using hZW_eq
        exact mul_left_cancel₀ (by simp : (Polynomial.C 4 : ℚ[X]) ≠ 0) h4eq
      have hdegR : (Polynomial.C c * X + Polynomial.C d).natDegree = 1 := by
        apply le_antisymm
        · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
          exact Polynomial.natDegree_mul_le.trans (by simp)
        · exact Polynomial.le_natDegree_of_ne_zero (by simp [hc])
      have hdegL : (C ^ 3).natDegree = 3 * C.natDegree := Polynomial.natDegree_pow C 3
      have : 3 * C.natDegree = 1 := by rw [← hdegL, hC_cube, hdegR]
      omega
    · have hc3 : C.coeff 3 ≠ 0 := by
        intro hc30
        rw [hc30] at h9
        have : 3 * Z.coeff 1 * W.coeff 4 ^ 2 = 0 := by linarith
        exact mul_ne_zero (mul_ne_zero (by norm_num) hz1) (pow_ne_zero 2 hW4_ne) this
      -- Decompose Z (deg ≤ 1), W (deg ≤ 4), C (deg ≤ 3) explicitly for affine normalization
      have hZ_eval : ∀ t : ℚ, Z.eval t = Z.coeff 1 * t + Z.coeff 0 := fun t => by
        have hP : Z = Polynomial.C (Z.coeff 1) * X + Polynomial.C (Z.coeff 0) := by
          ext k
          rcases k with _ | _ | k
          · simp
          · simp
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
        conv_lhs => rw [hP]
        simp [eval_add, eval_mul, eval_C, eval_X]
      have hW_eval : ∀ t : ℚ, W.eval t =
          W.coeff 4 * t ^ 4 + W.coeff 3 * t ^ 3 + W.coeff 2 * t ^ 2 + W.coeff 1 * t + W.coeff 0 := fun t => by
        have hP : W = Polynomial.C (W.coeff 4) * X ^ 4 + Polynomial.C (W.coeff 3) * X ^ 3 +
            Polynomial.C (W.coeff 2) * X ^ 2 + Polynomial.C (W.coeff 1) * X + Polynomial.C (W.coeff 0) := by
          ext k
          rcases k with _ | _ | _ | _ | _ | k
          · simp
          · simp
          · simp
          · simp
          · simp
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
        conv_lhs => rw [hP]
        simp [eval_add, eval_mul, eval_pow, eval_C, eval_X]
      have hC_eval : ∀ t : ℚ, C.eval t =
          C.coeff 3 * t ^ 3 + C.coeff 2 * t ^ 2 + C.coeff 1 * t + C.coeff 0 := fun t => by
        have hP : C = Polynomial.C (C.coeff 3) * X ^ 3 + Polynomial.C (C.coeff 2) * X ^ 2 +
            Polynomial.C (C.coeff 1) * X + Polynomial.C (C.coeff 0) := by
          ext k
          rcases k with _ | _ | _ | _ | k
          · simp
          · simp
          · simp
          · simp
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
        conv_lhs => rw [hP]
        simp [eval_add, eval_mul, eval_pow, eval_C, eval_X]
      let z₁ := Z.coeff 1
      let z₀ := Z.coeff 0
      let w₄ := W.coeff 4
      let w₃ := W.coeff 3
      let w₂ := W.coeff 2
      let w₁ := W.coeff 1
      let w₀ := W.coeff 0
      let c₃ := C.coeff 3
      let c₂ := C.coeff 2
      let c₁ := C.coeff 1
      let c₀ := C.coeff 0
      let s : ℚ := -z₀ / z₁
      let u : ℚ := -c₃ / w₄
      let lam : ℚ := w₄ * u ^ 4
      have hz1' : z₁ ≠ 0 := hz1
      have hw4' : w₄ ≠ 0 := hW4_ne
      have hc3' : c₃ ≠ 0 := hc3
      have hu : u ≠ 0 := div_ne_zero (neg_ne_zero.mpr hc3') hw4'
      have hlam : lam ≠ 0 := mul_ne_zero hw4' (pow_ne_zero 4 hu)
      have h9' : 3 * z₁ * w₄ ^ 2 + 4 * c₃ ^ 3 = 0 := h9
      have hz_scale : z₁ * u = (4 / 3) * lam := by
        have h3 : 3 * (z₁ * u) = 4 * lam := by
          dsimp only [lam, u]
          field_simp [hw4']
          linear_combination -h9'
        linarith
      let W3 : ℚ := (4 * w₄ * u ^ 3 * s + w₃ * u ^ 3) / lam
      let W2 : ℚ := (6 * w₄ * u ^ 2 * s ^ 2 + 3 * w₃ * u ^ 2 * s + w₂ * u ^ 2) / lam
      let W1 : ℚ := (4 * w₄ * u * s ^ 3 + 3 * w₃ * u * s ^ 2 + 2 * w₂ * u * s + w₁ * u) / lam
      let W0 : ℚ := (w₄ * s ^ 4 + w₃ * s ^ 3 + w₂ * s ^ 2 + w₁ * s + w₀) / lam
      let C2 : ℚ := (3 * c₃ * u ^ 2 * s + c₂ * u ^ 2) / lam
      let C1 : ℚ := (3 * c₃ * u * s ^ 2 + 2 * c₂ * u * s + c₁ * u) / lam
      let C0 : ℚ := (c₃ * s ^ 3 + c₂ * s ^ 2 + c₁ * s + c₀) / lam
      let c' : ℚ := c * u / lam ^ 3
      let d' : ℚ := (c * s + d) / lam ^ 3
      have hc' : c' ≠ 0 := div_ne_zero (mul_ne_zero hc hu) (pow_ne_zero 3 hlam)
      refine deg4_normalized_no_sol W3 W2 W1 W0 C2 C1 C0 c' d' hc' (fun y => ?_)
      have he := congrArg (fun P : ℚ[X] => P.eval (u * y + s)) hZW_eq
      simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X] at he
      rw [hZ_eval, hW_eval, hC_eval] at he
      have hZ_s : Z.coeff 1 * (u * y + s) + Z.coeff 0 = (4 / 3) * lam * y := by
        have h1 : z₁ * (u * y + s) + z₀ = (z₁ * u) * y := by dsimp only [s]; field_simp [hz1']; ring
        change z₁ * (u * y + s) + z₀ = (4 / 3) * lam * y
        rw [h1, hz_scale]
      have hW_s : W.coeff 4 * (u * y + s) ^ 4 + W.coeff 3 * (u * y + s) ^ 3 +
          W.coeff 2 * (u * y + s) ^ 2 + W.coeff 1 * (u * y + s) + W.coeff 0 =
          lam * (y ^ 4 + W3 * y ^ 3 + W2 * y ^ 2 + W1 * y + W0) := by
        dsimp only [W3, W2, W1, W0]
        change w₄ * (u * y + s) ^ 4 + w₃ * (u * y + s) ^ 3 +
          w₂ * (u * y + s) ^ 2 + w₁ * (u * y + s) + w₀ = _
        have hlam_eq : w₄ * u ^ 4 = lam := rfl
        field_simp [hlam]
        linear_combination y ^ 4 * hlam_eq
      have hC_s : C.coeff 3 * (u * y + s) ^ 3 + C.coeff 2 * (u * y + s) ^ 2 +
          C.coeff 1 * (u * y + s) + C.coeff 0 =
          lam * (-y ^ 3 + C2 * y ^ 2 + C1 * y + C0) := by
        dsimp only [C2, C1, C0]
        change c₃ * (u * y + s) ^ 3 + c₂ * (u * y + s) ^ 2 + c₁ * (u * y + s) + c₀ = _
        have hcu : c₃ * u ^ 3 = -lam := by dsimp only [lam, u]; field_simp [hw4']
        field_simp [hlam]
        linear_combination y ^ 3 * hcu
      have hR_s : 4 * c * (u * y + s) + 4 * d = 4 * lam ^ 3 * (c' * y + d') := by
        dsimp only [c', d']
        field_simp [hlam]
        ring
      rw [hZ_s, hW_s, hC_s, hR_s] at he
      have hmul : 4 * lam ^ 3 * (y * (y ^ 4 + W3 * y ^ 3 + W2 * y ^ 2 + W1 * y + W0) ^ 2 +
          (-y ^ 3 + C2 * y ^ 2 + C1 * y + C0) ^ 3 + 16 / 27 * y ^ 3 - (c' * y + d')) = 0 := by
        linear_combination he
      have hzero := (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 3 hlam))
      linarith

/-- **Unrestricted Degree-4 Polynomial Section Obstruction**:
No rational polynomials `A, B, C ∈ ℚ[X]` of degree at most `4` (without any symmetry hypothesis)
satisfy `A³ + B³ + C³ = c X + d` with `c ≠ 0`. -/
theorem no_linear_section_deg_le_four (A B C : ℚ[X])
    (hA : A.natDegree ≤ 4) (hB : B.natDegree ≤ 4) (hC : C.natDegree ≤ 4)
    (c d : ℚ) (hc : c ≠ 0) :
    A ^ 3 + B ^ 3 + C ^ 3 ≠ Polynomial.C c * X + Polynomial.C d := by
  intro heq
  have h12 : A.coeff 4 ^ 3 + B.coeff 4 ^ 3 + C.coeff 4 ^ 3 = 0 := by
    have h := congrArg (fun P : ℚ[X] => P.coeff 12) heq
    have hR : (Polynomial.C c * X + Polynomial.C d).coeff 12 = 0 := by simp
    rw [coeff_add, coeff_add, coeff_cube_of_natDegree_le hA, coeff_cube_of_natDegree_le hB,
      coeff_cube_of_natDegree_le hC, hR] at h
    exact h
  rcases rat_cube_sum_zero h12 with hA4 | hB4 | hC4
  · exact no_linear_deg4_aux B C A hB hC (natDegree_le_of_coeff_top_eq_zero hA hA4) c d hc
      (by linear_combination heq)
  · exact no_linear_deg4_aux A C B hA hC (natDegree_le_of_coeff_top_eq_zero hB hB4) c d hc
      (by linear_combination heq)
  · exact no_linear_deg4_aux A B C hA hB (natDegree_le_of_coeff_top_eq_zero hC hC4) c d hc heq

/- ### Degree 6 even/odd section: exact elimination and local rational obstruction -/

/-- Helper: a homogeneous polynomial with no nonzero root over `ZMod p` has no rational root. -/
theorem no_rat_root_of_mod_prime {p : ℕ} [Fact p.Prime] {d : ℕ} (c : Fin (d + 1) → ℤ)
    (hmod : ∀ (u v : ZMod p), (u ≠ 0 ∨ v ≠ 0) →
      (∑ i : Fin (d + 1), (c i : ZMod p) * u ^ (d - i.val) * v ^ i.val) ≠ 0)
    (x : ℚ) :
    (∑ i : Fin (d + 1), (c i : ℚ) * x ^ (d - i.val)) ≠ 0 := by
  intro hx
  let u : ℤ := x.num
  let v : ℤ := (x.den : ℤ)
  have hcop : IsCoprime u v := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    simpa [u, v, Int.gcd, Nat.Coprime] using x.reduced
  have hZ : (∑ i : Fin (d + 1), c i * u ^ (d - i.val) * v ^ i.val) = 0 := by
    have hQ : (((∑ i : Fin (d + 1), c i * u ^ (d - i.val) * v ^ i.val) : ℤ) : ℚ) = 0 := by
      push_cast
      have hterm : ∀ i : Fin (d + 1),
          (c i : ℚ) * (u : ℚ) ^ (d - i.val) * (v : ℚ) ^ i.val =
          ((c i : ℚ) * x ^ (d - i.val)) * (v : ℚ) ^ d := fun i => by
        have hu : (u : ℚ) = x * (v : ℚ) := by
          dsimp only [u, v]
          push_cast
          linarith [x.mul_den_eq_num]
        rw [hu, mul_pow]
        have hi : d - i.val + i.val = d := Nat.sub_add_cancel (Nat.le_of_lt_succ i.isLt)
        calc (c i : ℚ) * (x ^ (d - i.val) * (v : ℚ) ^ (d - i.val)) * (v : ℚ) ^ i.val
            = (c i : ℚ) * x ^ (d - i.val) * ((v : ℚ) ^ (d - i.val) * (v : ℚ) ^ i.val) := by ring
          _ = (c i : ℚ) * x ^ (d - i.val) * (v : ℚ) ^ d := by rw [← pow_add, hi]
      simp_rw [hterm, ← Finset.sum_mul, hx, zero_mul]
    exact_mod_cast hQ
  have hmod0 : (∑ i : Fin (d + 1), (c i : ZMod p) * (u : ZMod p) ^ (d - i.val) * (v : ZMod p) ^ i.val) = 0 := by
    have := congrArg (fun z : ℤ => (z : ZMod p)) hZ
    simpa using this
  have hnz : (u : ZMod p) ≠ 0 ∨ (v : ZMod p) ≠ 0 := by
    by_contra hboth
    push Not at hboth
    obtain ⟨hu0, hv0⟩ := hboth
    have hpu : (p : ℤ) ∣ u := (ZMod.intCast_zmod_eq_zero_iff_dvd u p).mp hu0
    have hpv : (p : ℤ) ∣ v := (ZMod.intCast_zmod_eq_zero_iff_dvd v p).mp hv0
    obtain ⟨a, b, hab⟩ := hcop
    obtain ⟨qu, hqu⟩ := hpu
    obtain ⟨qv, hqv⟩ := hpv
    have hp1 : (p : ℤ) ∣ 1 := ⟨a * qu + b * qv, by linear_combination -hab + a * hqu + b * hqv⟩
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hle : p ≤ 1 := Int.ofNat_le.mp (Int.le_of_dvd (by decide) hp1)
    omega
  exact hmod (u : ZMod p) (v : ZMod p) hnz hmod0

private theorem lcRA_mod13 :
    ∀ (u v : ZMod 13), (u ≠ 0 ∨ v ≠ 0) →
      (∑ i : Fin 4, ((![243, -1623, 3313, -2165] : Fin 4 → ℤ) i : ZMod 13) *
        u ^ (3 - i.val) * v ^ i.val) ≠ 0 := by decide

private theorem lcRA_no_rat_root (x : ℚ) :
    243 * x ^ 3 - 1623 * x ^ 2 + 3313 * x - 2165 ≠ 0 := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  have h := no_rat_root_of_mod_prime (p := 13) (![243, -1623, 3313, -2165]) lcRA_mod13 x
  intro h0
  apply h
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ]
  norm_num
  linear_combination h0

private theorem P8_mod5 :
    ∀ (u v : ZMod 5), (u ≠ 0 ∨ v ≠ 0) →
      (∑ i : Fin 9, ((![9, -378, 4062, -22158, 72116, -146066, 180750, -125186, 37199] :
        Fin 9 → ℤ) i : ZMod 5) * u ^ (8 - i.val) * v ^ i.val) ≠ 0 := by decide

private theorem P8_no_rat_root (x : ℚ) :
    9 * x ^ 8 - 378 * x ^ 7 + 4062 * x ^ 6 - 22158 * x ^ 5 + 72116 * x ^ 4 -
      146066 * x ^ 3 + 180750 * x ^ 2 - 125186 * x + 37199 ≠ 0 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h := no_rat_root_of_mod_prime (p := 5)
    (![9, -378, 4062, -22158, 72116, -146066, 180750, -125186, 37199]) P8_mod5 x
  intro h0
  apply h
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ]
  norm_num
  linear_combination h0

private theorem quad_ne_zero (x : ℚ) : 3 * x ^ 2 - 9 * x + 7 ≠ 0 := by
  intro hq
  nlinarith [sq_nonneg (6 * x - 9)]

private theorem deg6_step1_id (u₀ u₁ : ℚ) :
    4 * ((-11664 * u₁ ^ 4 + 97344 * u₁ ^ 3 - 288864 * u₁ ^ 2 + 368960 * u₁ - 173200) * u₀ ^ 2 +
      (5832 * u₁ ^ 6 - 18000 * u₁ ^ 5 - 99240 * u₁ ^ 4 + 595296 * u₁ ^ 3 -
        1171144 * u₁ ^ 2 + 1023216 * u₁ - 335960) * u₀ +
      (-729 * u₁ ^ 8 + 3456 * u₁ ^ 7 - 12276 * u₁ ^ 6 + 93264 * u₁ ^ 5 -
        419934 * u₁ ^ 4 + 949088 * u₁ ^ 3 - 1135748 * u₁ ^ 2 + 692944 * u₁ - 170065)) =
    3 * (2304 * u₀ ^ 4 - 25344 * u₀ ^ 3 * u₁ ^ 2 + 109056 * u₀ ^ 3 * u₁ - 118528 * u₀ ^ 3 +
      13536 * u₀ ^ 2 * u₁ ^ 4 - 28800 * u₀ ^ 2 * u₁ ^ 3 - 110016 * u₀ ^ 2 * u₁ ^ 2 +
      307584 * u₀ ^ 2 * u₁ - 170016 * u₀ ^ 2 - 2160 * u₀ * u₁ ^ 6 + 16992 * u₀ * u₁ ^ 5 -
      74448 * u₀ * u₁ ^ 4 + 235584 * u₀ * u₁ ^ 3 - 403728 * u₀ * u₁ ^ 2 + 301920 * u₀ * u₁ -
      74160 * u₀ + 81 * u₁ ^ 8 - 1080 * u₁ ^ 7 - 180 * u₁ ^ 6 + 27288 * u₁ ^ 5 -
      106986 * u₁ ^ 4 + 177592 * u₁ ^ 3 - 128340 * u₁ ^ 2 + 23400 * u₁ + 8225) -
    (-36 * u₀ + 351 * u₁ ^ 2 - 1662 * u₁ + 1831) *
      (-192 * u₀ ^ 3 + 240 * u₀ ^ 2 * u₁ ^ 2 - 224 * u₀ ^ 2 * u₁ + 112 * u₀ ^ 2 -
        84 * u₀ * u₁ ^ 4 - 48 * u₀ * u₁ ^ 3 + 712 * u₀ * u₁ ^ 2 - 1200 * u₀ * u₁ + 620 * u₀ +
        9 * u₁ ^ 6 - 6 * u₁ ^ 5 + 63 * u₁ ^ 4 - 500 * u₁ ^ 3 + 1175 * u₁ ^ 2 - 1126 * u₁ + 385) := by
  ring

private theorem deg6_step2_id (u₀ u₁ : ℚ) :
    147456 * (u₁ - 1) ^ 3 * (3 * u₁ - 5) ^ 2 *
      ((972 * u₁ ^ 6 - 95376 * u₁ ^ 5 + 745140 * u₁ ^ 4 - 2409792 * u₁ ^ 3 +
          3936308 * u₁ ^ 2 - 3233184 * u₁ + 1067068) * u₀ +
        (729 * u₁ ^ 8 - 4122 * u₁ ^ 7 + 59916 * u₁ ^ 6 - 502110 * u₁ ^ 5 +
          1961850 * u₁ ^ 4 - 4095170 * u₁ ^ 3 + 4762664 * u₁ ^ 2 - 2921494 * u₁ + 737737)) =
    (-11664 * u₁ ^ 4 + 97344 * u₁ ^ 3 - 288864 * u₁ ^ 2 + 368960 * u₁ - 173200) ^ 2 *
      (-192 * u₀ ^ 3 + 240 * u₀ ^ 2 * u₁ ^ 2 - 224 * u₀ ^ 2 * u₁ + 112 * u₀ ^ 2 -
        84 * u₀ * u₁ ^ 4 - 48 * u₀ * u₁ ^ 3 + 712 * u₀ * u₁ ^ 2 - 1200 * u₀ * u₁ + 620 * u₀ +
        9 * u₁ ^ 6 - 6 * u₁ ^ 5 + 63 * u₁ ^ 4 - 500 * u₁ ^ 3 + 1175 * u₁ ^ 2 - 1126 * u₁ + 385) -
    (2239488 * u₀ * u₁ ^ 4 - 18690048 * u₀ * u₁ ^ 3 + 55461888 * u₀ * u₁ ^ 2 -
        70840320 * u₀ * u₁ + 33254400 * u₀ - 1679616 * u₁ ^ 6 + 22519296 * u₁ ^ 5 -
        111492864 * u₁ ^ 4 + 278455296 * u₁ ^ 3 - 381427456 * u₁ ^ 2 + 276577792 * u₁ - 83902720) *
      ((-11664 * u₁ ^ 4 + 97344 * u₁ ^ 3 - 288864 * u₁ ^ 2 + 368960 * u₁ - 173200) * u₀ ^ 2 +
        (5832 * u₁ ^ 6 - 18000 * u₁ ^ 5 - 99240 * u₁ ^ 4 + 595296 * u₁ ^ 3 -
          1171144 * u₁ ^ 2 + 1023216 * u₁ - 335960) * u₀ +
        (-729 * u₁ ^ 8 + 3456 * u₁ ^ 7 - 12276 * u₁ ^ 6 + 93264 * u₁ ^ 5 -
          419934 * u₁ ^ 4 + 949088 * u₁ ^ 3 - 1135748 * u₁ ^ 2 + 692944 * u₁ - 170065)) := by
  ring

private theorem deg6_step3_id (u₁ : ℚ) :
    (-11664 * u₁ ^ 4 + 97344 * u₁ ^ 3 - 288864 * u₁ ^ 2 + 368960 * u₁ - 173200) *
      (729 * u₁ ^ 8 - 4122 * u₁ ^ 7 + 59916 * u₁ ^ 6 - 502110 * u₁ ^ 5 +
        1961850 * u₁ ^ 4 - 4095170 * u₁ ^ 3 + 4762664 * u₁ ^ 2 - 2921494 * u₁ + 737737) ^ 2 -
    (5832 * u₁ ^ 6 - 18000 * u₁ ^ 5 - 99240 * u₁ ^ 4 + 595296 * u₁ ^ 3 -
        1171144 * u₁ ^ 2 + 1023216 * u₁ - 335960) *
      (729 * u₁ ^ 8 - 4122 * u₁ ^ 7 + 59916 * u₁ ^ 6 - 502110 * u₁ ^ 5 +
        1961850 * u₁ ^ 4 - 4095170 * u₁ ^ 3 + 4762664 * u₁ ^ 2 - 2921494 * u₁ + 737737) *
      (972 * u₁ ^ 6 - 95376 * u₁ ^ 5 + 745140 * u₁ ^ 4 - 2409792 * u₁ ^ 3 +
        3936308 * u₁ ^ 2 - 3233184 * u₁ + 1067068) +
    (-729 * u₁ ^ 8 + 3456 * u₁ ^ 7 - 12276 * u₁ ^ 6 + 93264 * u₁ ^ 5 -
        419934 * u₁ ^ 4 + 949088 * u₁ ^ 3 - 1135748 * u₁ ^ 2 + 692944 * u₁ - 170065) *
      (972 * u₁ ^ 6 - 95376 * u₁ ^ 5 + 745140 * u₁ ^ 4 - 2409792 * u₁ ^ 3 +
        3936308 * u₁ ^ 2 - 3233184 * u₁ + 1067068) ^ 2 =
    -768 * (u₁ - 1) ^ 2 * (3 * u₁ - 5) ^ 2 * (3 * u₁ ^ 2 - 9 * u₁ + 7) *
      (243 * u₁ ^ 3 - 1623 * u₁ ^ 2 + 3313 * u₁ - 2165) ^ 2 *
      (9 * u₁ ^ 8 - 378 * u₁ ^ 7 + 4062 * u₁ ^ 6 - 22158 * u₁ ^ 5 + 72116 * u₁ ^ 4 -
        146066 * u₁ ^ 3 + 180750 * u₁ ^ 2 - 125186 * u₁ + 37199) := by
  ring

private theorem quad_elim_u0 {a b c m1 m0 u0 : ℚ}
    (hQ : a * u0 ^ 2 + b * u0 + c = 0) (hL : m1 * u0 + m0 = 0) :
    a * m0 ^ 2 - b * m0 * m1 + c * m1 ^ 2 = 0 := by
  linear_combination m1 ^ 2 * hQ - (a * (m1 * u0 - m0) + b * m1) * hL

/-- Core elimination on the rescaled degree-6 system in pure variables `(u₀, u₁, K)`. -/
private theorem deg6_scaled_no_sol (u₀ u₁ K : ℚ) (hK0 : K ≠ 0)
    (hF3 : -32 * (3 * u₁ - 5) * K + (-48 * u₀ ^ 2 + 24 * u₀ * u₁ ^ 2 + 48 * u₀ * u₁ -
        72 * u₀ - 3 * u₁ ^ 4 - 4 * u₁ ^ 3 - 18 * u₁ ^ 2 + 60 * u₁ - 35) = 0)
    (hF2 : -32 * (12 * u₀ + 3 * u₁ ^ 2 + 6 * u₁ - 25) * K +
        (-192 * u₀ ^ 2 * u₁ + 96 * u₀ * u₁ ^ 3 + 288 * u₀ * u₁ ^ 2 - 480 * u₀ * u₁ +
        96 * u₀ - 12 * u₁ ^ 5 - 24 * u₁ ^ 4 - 104 * u₁ ^ 3 + 384 * u₁ ^ 2 - 300 * u₁ + 56) = 0)
    (hF1 : 1024 * K ^ 2 + (-3072 * u₀ * u₁ - 3072 * u₀ + 256 * u₁ ^ 3 - 768 * u₁ ^ 2 +
        768 * u₁ + 3840) * K + (-4096 * u₀ ^ 3 + 2304 * u₀ ^ 2 * u₁ ^ 2 + 4608 * u₀ ^ 2 * u₁ -
        6912 * u₀ ^ 2 - 384 * u₀ * u₁ ^ 4 + 768 * u₀ * u₁ ^ 3 - 4608 * u₀ * u₁ ^ 2 +
        8448 * u₀ * u₁ - 4224 * u₀ + 16 * u₁ ^ 6 - 96 * u₁ ^ 5 - 336 * u₁ ^ 4 +
        1984 * u₁ ^ 3 - 3216 * u₁ ^ 2 + 2208 * u₁ - 560) = 0) : False := by
  have hu1_ne1 : u₁ ≠ 1 := by
    intro h1e; subst h1e
    have e3 : 4 * K - 3 * u₀ ^ 2 = 0 := by linear_combination hF3 / 16
    have e2 : 6 * K * u₀ - 8 * K + 3 * u₀ ^ 2 = 0 := by linear_combination -hF2 / 64
    have e1 : -K ^ 2 + 6 * K * u₀ - 4 * K + 4 * u₀ ^ 3 = 0 := by linear_combination -hF1 / 1024
    have hK_fac : K * (6 * u₀ - 4) = 0 := by linear_combination e2 + e3
    have hu0 : u₀ = 2 / 3 := by linarith [(mul_eq_zero.mp hK_fac).resolve_left hK0]
    rw [hu0] at e3 e1
    have hKv : K = 1 / 3 := by linarith
    rw [hKv] at e1
    norm_num at e1
  have hu1_ne53 : 3 * u₁ - 5 ≠ 0 := by
    intro h53
    have hu1v : u₁ = 5 / 3 := by linarith
    rw [hu1v] at hF3 hF2 hF1
    have hfac : (u₀ - 1) * (9 * u₀ - 5) = 0 := by linear_combination -3 * hF3 / 16
    rcases mul_eq_zero.mp hfac with h01 | h05
    · have hu0 : u₀ = 1 := by linarith
      rw [hu0] at hF2 hF1
      have hKv : K = 7 / 54 := by linarith
      rw [hKv] at hF1
      norm_num at hF1
    · have hu0 : u₀ = 5 / 9 := by linarith
      rw [hu0] at hF2
      norm_num at hF2
  -- Eliminate K linearly:
  have hE2 : -192 * u₀ ^ 3 + 240 * u₀ ^ 2 * u₁ ^ 2 - 224 * u₀ ^ 2 * u₁ + 112 * u₀ ^ 2 -
      84 * u₀ * u₁ ^ 4 - 48 * u₀ * u₁ ^ 3 + 712 * u₀ * u₁ ^ 2 - 1200 * u₀ * u₁ + 620 * u₀ +
      9 * u₁ ^ 6 - 6 * u₁ ^ 5 + 63 * u₁ ^ 4 - 500 * u₁ ^ 3 + 1175 * u₁ ^ 2 - 1126 * u₁ + 385 = 0 := by
    linear_combination
      (-(3 * u₁ - 5) / 3) * hF2 + ((12 * u₀ + 3 * u₁ ^ 2 + 6 * u₁ - 25) / 3) * hF3
  have hE1 : 2304 * u₀ ^ 4 - 25344 * u₀ ^ 3 * u₁ ^ 2 + 109056 * u₀ ^ 3 * u₁ - 118528 * u₀ ^ 3 +
      13536 * u₀ ^ 2 * u₁ ^ 4 - 28800 * u₀ ^ 2 * u₁ ^ 3 - 110016 * u₀ ^ 2 * u₁ ^ 2 +
      307584 * u₀ ^ 2 * u₁ - 170016 * u₀ ^ 2 - 2160 * u₀ * u₁ ^ 6 + 16992 * u₀ * u₁ ^ 5 -
      74448 * u₀ * u₁ ^ 4 + 235584 * u₀ * u₁ ^ 3 - 403728 * u₀ * u₁ ^ 2 + 301920 * u₀ * u₁ -
      74160 * u₀ + 81 * u₁ ^ 8 - 1080 * u₁ ^ 7 - 180 * u₁ ^ 6 + 27288 * u₁ ^ 5 -
      106986 * u₁ ^ 4 + 177592 * u₁ ^ 3 - 128340 * u₁ ^ 2 + 23400 * u₁ + 8225 = 0 := by
    linear_combination
      (3 * u₁ - 5) ^ 2 * hF1 +
      (32 * (3 * u₁ - 5) * K + (-48 * u₀ ^ 2 + 24 * u₀ * u₁ ^ 2 + 48 * u₀ * u₁ - 72 * u₀ -
        3 * u₁ ^ 4 - 4 * u₁ ^ 3 - 18 * u₁ ^ 2 + 60 * u₁ - 35) +
      (3 * u₁ - 5) * (-3072 * u₀ * u₁ - 3072 * u₀ + 256 * u₁ ^ 3 - 768 * u₁ ^ 2 +
        768 * u₁ + 3840) / 32) * hF3
  -- Step 1: 4 * RA = 3 * E1 - QA * E2
  have hRA : (-11664 * u₁ ^ 4 + 97344 * u₁ ^ 3 - 288864 * u₁ ^ 2 + 368960 * u₁ - 173200) * u₀ ^ 2 +
      (5832 * u₁ ^ 6 - 18000 * u₁ ^ 5 - 99240 * u₁ ^ 4 + 595296 * u₁ ^ 3 -
        1171144 * u₁ ^ 2 + 1023216 * u₁ - 335960) * u₀ +
      (-729 * u₁ ^ 8 + 3456 * u₁ ^ 7 - 12276 * u₁ ^ 6 + 93264 * u₁ ^ 5 -
        419934 * u₁ ^ 4 + 949088 * u₁ ^ 3 - 1135748 * u₁ ^ 2 + 692944 * u₁ - 170065) = 0 := by
    have hs := deg6_step1_id u₀ u₁
    rw [hE1, hE2] at hs
    have : 4 * ((-11664 * u₁ ^ 4 + 97344 * u₁ ^ 3 - 288864 * u₁ ^ 2 + 368960 * u₁ - 173200) * u₀ ^ 2 +
      (5832 * u₁ ^ 6 - 18000 * u₁ ^ 5 - 99240 * u₁ ^ 4 + 595296 * u₁ ^ 3 -
        1171144 * u₁ ^ 2 + 1023216 * u₁ - 335960) * u₀ +
      (-729 * u₁ ^ 8 + 3456 * u₁ ^ 7 - 12276 * u₁ ^ 6 + 93264 * u₁ ^ 5 -
        419934 * u₁ ^ 4 + 949088 * u₁ ^ 3 - 1135748 * u₁ ^ 2 + 692944 * u₁ - 170065)) = 0 := by
      simpa using hs
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  -- Step 2: 147456 * (u₁ - 1)³ * (3 u₁ - 5)² * (M1 * u₀ + M0) = aR² * E2 - QB * RA
  have hRB_raw : 147456 * (u₁ - 1) ^ 3 * (3 * u₁ - 5) ^ 2 *
      ((972 * u₁ ^ 6 - 95376 * u₁ ^ 5 + 745140 * u₁ ^ 4 - 2409792 * u₁ ^ 3 +
          3936308 * u₁ ^ 2 - 3233184 * u₁ + 1067068) * u₀ +
        (729 * u₁ ^ 8 - 4122 * u₁ ^ 7 + 59916 * u₁ ^ 6 - 502110 * u₁ ^ 5 +
          1961850 * u₁ ^ 4 - 4095170 * u₁ ^ 3 + 4762664 * u₁ ^ 2 - 2921494 * u₁ + 737737)) = 0 := by
    have hs := deg6_step2_id u₀ u₁
    rw [hE2, hRA] at hs
    simpa using hs
  have hM_lin : (972 * u₁ ^ 6 - 95376 * u₁ ^ 5 + 745140 * u₁ ^ 4 - 2409792 * u₁ ^ 3 +
        3936308 * u₁ ^ 2 - 3233184 * u₁ + 1067068) * u₀ +
      (729 * u₁ ^ 8 - 4122 * u₁ ^ 7 + 59916 * u₁ ^ 6 - 502110 * u₁ ^ 5 +
        1961850 * u₁ ^ 4 - 4095170 * u₁ ^ 3 + 4762664 * u₁ ^ 2 - 2921494 * u₁ + 737737) = 0 := by
    have hpref : 147456 * (u₁ - 1) ^ 3 * (3 * u₁ - 5) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 (sub_ne_zero.mpr hu1_ne1)))
        (pow_ne_zero 2 hu1_ne53)
    exact (mul_eq_zero.mp hRB_raw).resolve_left hpref
  -- Step 3: eliminate u₀ between hRA and hM_lin
  have hRes := quad_elim_u0 hRA hM_lin
  rw [deg6_step3_id u₁] at hRes
  have hne1 : -768 * (u₁ - 1) ^ 2 * (3 * u₁ - 5) ^ 2 * (3 * u₁ ^ 2 - 9 * u₁ + 7) *
      (243 * u₁ ^ 3 - 1623 * u₁ ^ 2 + 3313 * u₁ - 2165) ^ 2 ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero
        (mul_ne_zero
          (mul_ne_zero (by norm_num) (pow_ne_zero 2 (sub_ne_zero.mpr hu1_ne1)))
          (pow_ne_zero 2 hu1_ne53))
        (quad_ne_zero u₁))
      (pow_ne_zero 2 (lcRA_no_rat_root u₁))
  exact P8_no_rat_root u₁ ((mul_eq_zero.mp hRes).resolve_left hne1)

/-- **Degree-6 Even/Odd Polynomial Section Obstruction**:
The normalized even/odd degree-6 system
`(u³ + y₂ u² + y₁ u + y₀)² (u + z₀) - u (u² + x₁ u + x₀)³ + 432 u (u + z₀)³ = c₀`
has **no** solution in `ℚ`. -/
theorem no_rational_degree6_even_odd_section (z₀ x₀ x₁ y₀ y₁ y₂ : ℚ)
    (h1 : -x₀ ^ 3 + y₀ ^ 2 + 2 * y₀ * y₁ * z₀ + 432 * z₀ ^ 3 = 0)
    (h2 : -3 * x₀ ^ 2 * x₁ + 2 * y₀ * y₁ + 2 * y₀ * y₂ * z₀ + y₁ ^ 2 * z₀ + 1296 * z₀ ^ 2 = 0)
    (h3 : -3 * x₀ ^ 2 - 3 * x₀ * x₁ ^ 2 + 2 * y₀ * y₂ + 2 * y₀ * z₀ + y₁ ^ 2 +
      2 * y₁ * y₂ * z₀ + 1296 * z₀ = 0)
    (h4 : -6 * x₀ * x₁ - x₁ ^ 3 + 2 * y₀ + 2 * y₁ * y₂ + 2 * y₁ * z₀ + y₂ ^ 2 * z₀ + 432 = 0)
    (h5 : -3 * x₀ - 3 * x₁ ^ 2 + 2 * y₁ + y₂ ^ 2 + 2 * y₂ * z₀ = 0)
    (h6 : -3 * x₁ + 2 * y₂ + z₀ = 0) : False := by
  by_cases hz₀ : z₀ = 0
  · subst hz₀
    have hy2 : y₂ = 3 * x₁ / 2 := by linarith
    have hy1 : y₁ = (12 * x₀ + 3 * x₁ ^ 2) / 8 := by rw [hy2] at h5; linarith
    have hy0 : y₀ = (12 * x₀ * x₁ - x₁ ^ 3 - 3456) / 16 := by rw [hy2, hy1] at h4; linarith
    have he3 : 16 * x₀ ^ 2 - 8 * x₀ * x₁ ^ 2 + x₁ ^ 4 + 13824 * x₁ = 0 := by
      rw [hy2, hy1, hy0] at h3; linear_combination -(64 / 3) * h3
    have he2 : 16 * x₀ ^ 2 * x₁ - 8 * x₀ * x₁ ^ 3 + 13824 * x₀ + x₁ ^ 5 + 3456 * x₁ ^ 2 = 0 := by
      rw [hy2, hy1, hy0] at h2; linear_combination -(64 / 3) * h2
    have hx0 : 4 * x₀ - 3 * x₁ ^ 2 = 0 := by
      have : 3456 * (4 * x₀ - 3 * x₁ ^ 2) = 0 := by linear_combination he2 - x₁ * he3
      linarith
    have hfac : x₁ * (x₁ ^ 3 + 3456) = 0 := by
      linear_combination he3 / 4 - (x₀ + x₁ ^ 2 / 4) * hx0
    rcases mul_eq_zero.mp hfac with hx10 | hcube
    · subst hx10
      have hx00 : x₀ = 0 := by linarith
      subst hx00
      rw [hy0] at h1
      norm_num at h1
    · exact no_rat_cube_eq_neg_3456 x₁ (by linarith)
  · obtain ⟨u₁, hx1⟩ : ∃ u₁ : ℚ, x₁ = u₁ * z₀ := ⟨x₁ / z₀, by field_simp [hz₀]⟩
    obtain ⟨u₀, hx0⟩ : ∃ u₀ : ℚ, x₀ = u₀ * z₀ ^ 2 := ⟨x₀ / z₀ ^ 2, by field_simp [hz₀]⟩
    obtain ⟨K, h432⟩ : ∃ K : ℚ, (432 : ℚ) = K * z₀ ^ 3 := ⟨432 / z₀ ^ 3, by field_simp [hz₀]⟩
    have hK0 : K ≠ 0 := by
      intro h0
      rw [h0] at h432
      norm_num at h432
    have hy2 : y₂ = (3 * u₁ - 1) / 2 * z₀ := by rw [hx1] at h6; linarith
    have hy1 : y₁ = (12 * u₀ + 3 * u₁ ^ 2 - 6 * u₁ + 3) / 8 * z₀ ^ 2 := by
      rw [hx0, hx1, hy2] at h5; linarith
    have hy0 : y₀ = (12 * u₀ * u₁ - 12 * u₀ - u₁ ^ 3 - 3 * u₁ ^ 2 + 9 * u₁ - 5 - 8 * K) / 16 * z₀ ^ 3 := by
      rw [hx0, hx1, hy2, hy1, h432] at h4; linarith
    have hF3 : -32 * (3 * u₁ - 5) * K + (-48 * u₀ ^ 2 + 24 * u₀ * u₁ ^ 2 + 48 * u₀ * u₁ -
        72 * u₀ - 3 * u₁ ^ 4 - 4 * u₁ ^ 3 - 18 * u₁ ^ 2 + 60 * u₁ - 35) = 0 := by
      have h3' : z₀ ^ 4 * (-32 * (3 * u₁ - 5) * K + (-48 * u₀ ^ 2 + 24 * u₀ * u₁ ^ 2 + 48 * u₀ * u₁ -
          72 * u₀ - 3 * u₁ ^ 4 - 4 * u₁ ^ 3 - 18 * u₁ ^ 2 + 60 * u₁ - 35)) = 0 := by
        rw [hx0, hx1, hy2, hy1, hy0] at h3
        linear_combination 64 * h3 - 192 * z₀ * h432
      exact (mul_eq_zero.mp h3').resolve_left (pow_ne_zero 4 hz₀)
    have hF2 : -32 * (12 * u₀ + 3 * u₁ ^ 2 + 6 * u₁ - 25) * K +
        (-192 * u₀ ^ 2 * u₁ + 96 * u₀ * u₁ ^ 3 + 288 * u₀ * u₁ ^ 2 - 480 * u₀ * u₁ +
        96 * u₀ - 12 * u₁ ^ 5 - 24 * u₁ ^ 4 - 104 * u₁ ^ 3 + 384 * u₁ ^ 2 - 300 * u₁ + 56) = 0 := by
      have h2' : z₀ ^ 5 * (-32 * (12 * u₀ + 3 * u₁ ^ 2 + 6 * u₁ - 25) * K +
          (-192 * u₀ ^ 2 * u₁ + 96 * u₀ * u₁ ^ 3 + 288 * u₀ * u₁ ^ 2 - 480 * u₀ * u₁ +
          96 * u₀ - 12 * u₁ ^ 5 - 24 * u₁ ^ 4 - 104 * u₁ ^ 3 + 384 * u₁ ^ 2 - 300 * u₁ + 56)) = 0 := by
        rw [hx0, hx1, hy2, hy1, hy0] at h2
        linear_combination 256 * h2 - 768 * z₀ ^ 2 * h432
      exact (mul_eq_zero.mp h2').resolve_left (pow_ne_zero 5 hz₀)
    have hF1 : 1024 * K ^ 2 + (-3072 * u₀ * u₁ - 3072 * u₀ + 256 * u₁ ^ 3 - 768 * u₁ ^ 2 +
        768 * u₁ + 3840) * K + (-4096 * u₀ ^ 3 + 2304 * u₀ ^ 2 * u₁ ^ 2 + 4608 * u₀ ^ 2 * u₁ -
        6912 * u₀ ^ 2 - 384 * u₀ * u₁ ^ 4 + 768 * u₀ * u₁ ^ 3 - 4608 * u₀ * u₁ ^ 2 +
        8448 * u₀ * u₁ - 4224 * u₀ + 16 * u₁ ^ 6 - 96 * u₁ ^ 5 - 336 * u₁ ^ 4 +
        1984 * u₁ ^ 3 - 3216 * u₁ ^ 2 + 2208 * u₁ - 560) = 0 := by
      have h1' : z₀ ^ 6 * (1024 * K ^ 2 + (-3072 * u₀ * u₁ - 3072 * u₀ + 256 * u₁ ^ 3 - 768 * u₁ ^ 2 +
          768 * u₁ + 3840) * K + (-4096 * u₀ ^ 3 + 2304 * u₀ ^ 2 * u₁ ^ 2 + 4608 * u₀ ^ 2 * u₁ -
          6912 * u₀ ^ 2 - 384 * u₀ * u₁ ^ 4 + 768 * u₀ * u₁ ^ 3 - 4608 * u₀ * u₁ ^ 2 +
          8448 * u₀ * u₁ - 4224 * u₀ + 16 * u₁ ^ 6 - 96 * u₁ ^ 5 - 336 * u₁ ^ 4 +
          1984 * u₁ ^ 3 - 3216 * u₁ ^ 2 + 2208 * u₁ - 560)) = 0 := by
        rw [hx0, hy1, hy0] at h1
        linear_combination 4096 * h1 - 4096 * z₀ ^ 3 * h432
      exact (mul_eq_zero.mp h1').resolve_left (pow_ne_zero 6 hz₀)
    exact deg6_scaled_no_sol u₀ u₁ K hK0 hF3 hF2 hF1

end ThreeCubesResearch.LowDegreePolynomialObstruction
