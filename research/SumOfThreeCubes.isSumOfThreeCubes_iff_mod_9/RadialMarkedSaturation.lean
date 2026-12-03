import Mathlib.Algebra.Order.Round
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic

/-! The section lattice with orthogonal squared lengths 6 and 12 is
saturated in any quadratic-height group with nonzero minimum 6. -/
namespace ThreeCubesResearch.RadialMarkedSaturation

private theorem round_square (x : ℝ) : (x - round x)^2 ≤ (1 / 2 : ℝ)^2 := by
  have h := pow_le_pow_left₀ (abs_nonneg (x - round x)) (abs_sub_round x) 2
  simpa only [sq_abs] using h

theorem saturated {G : Type*} [AddCommGroup G] (height : G → ℝ) (U V : G)
    (minimum : ∀ P : G, P ≠ 0 → 6 ≤ height P)
    (scaled : ∀ (k : ℤ) (P : G), height (k • P) = (k : ℝ)^2 * height P)
    (gram : ∀ a b : ℤ, height (a • U + b • V) = 6 * (a : ℝ)^2 + 12 * (b : ℝ)^2)
    {k a b : ℤ} (hk : k ≠ 0) {P : G} (multiple : k • P = a • U + b • V) :
    ∃ x y : ℤ, P = x • U + y • V := by
  let x := round ((a : ℝ) / k)
  let y := round ((b : ℝ) / k)
  let S := P - (x • U + y • V)
  have reduced : k • S = (a - k*x) • U + (b - k*y) • V := by
    dsimp only [S]
    rw [zsmul_sub, multiple, zsmul_add, ← mul_smul, ← mul_smul, sub_zsmul, sub_zsmul]
    abel
  have kn : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have e : (k : ℝ)^2 * height S =
      (k : ℝ)^2 * (6 * ((a : ℝ)/k - x)^2 + 12 * ((b : ℝ)/k - y)^2) := by
    rw [← scaled, reduced, gram]
    push_cast
    field_simp
  have hS := mul_left_cancel₀ (pow_ne_zero 2 kn) e
  have S0 : S = 0 := by
    by_contra nz
    have low := minimum S nz
    have hx := round_square ((a : ℝ)/k)
    have hy := round_square ((b : ℝ)/k)
    change ((a : ℝ)/k-x)^2 ≤ _ at hx
    change ((b : ℝ)/k-y)^2 ≤ _ at hy
    linarith
  exact ⟨x,y,sub_eq_zero.mp S0⟩

#print axioms saturated
end ThreeCubesResearch.RadialMarkedSaturation
