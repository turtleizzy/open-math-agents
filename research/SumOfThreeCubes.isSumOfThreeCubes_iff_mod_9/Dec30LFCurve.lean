import Dec30LFBump

/-! A nonnegative weight after taking a discrete second difference. -/
namespace ThreeCubesResearch.LF

open Finset AddChar ZMod ComplexConjugate
open scoped Classical
set_option maxHeartbeats 1400000

noncomputable section

variable {q : ℕ} [NeZero q] {a b d t : ZMod q} {x y z r : ℤ} {v w u : Point q}

def adjust (r : ℤ) (a : ZMod q) : ℝ :=
  4*bump r a + (r:ℝ)^2*(bump r (a+1)+bump r (a-1)-2*bump r a)

theorem adjust_nn (p : 0 < r) (a : ZMod q) : 0 ≤ adjust r a := by
  have u : hill r (a.valMinAbs+1) ≤ bump r (a+1) := bump_max _ _ _ (by simp)
  have w : hill r (a.valMinAbs-1) ≤ bump r (a-1) := bump_max _ _ _ (by simp)
  by_cases e : bump r a = 0
  · rw [adjust,e]
    nlinarith [mul_nonneg (sq_nonneg (r:ℝ)) (add_nonneg (bump_nn r (a+1)) (bump_nn r (a-1)))]
  have t := bump_support p e
  have l := abs_lt.mp t
  rw [hill_formula (abs_le.mpr ⟨by omega,by omega⟩)] at u w
  push_cast at u w
  have y := mul_le_mul_of_nonneg_left (add_le_add u w) (sq_nonneg (r:ℝ))
  unfold adjust
  have e₀ : bump r a = ((r:ℝ)^2 - (a.valMinAbs:ℝ)^2)^2 := hill_formula t.le
  rw [e₀]
  nlinarith only [y,sq_nonneg ((r:ℝ)*a.valMinAbs),sq_nonneg ((a.valMinAbs:ℝ)^2),sq_nonneg (r:ℝ)]

theorem adjust_support (p : 0 < r) (h : adjust r a ≠ 0) : |a.valMinAbs| ≤ r := by
  have x (b : ZMod q) (i : ℤ) (l : |i| ≤ 1) (e : a=b+(i:ZMod q))
      (d : bump r b ≠ 0) : |a.valMinAbs| ≤ r := by
    have k := bump_support p d
    apply (centered_le a (b.valMinAbs+i) (by simp [e])).trans
    exact (abs_add_le _ _).trans (by omega)
  by_contra! bad
  have u : bump r (a+1) = 0 := by
    by_contra y
    exact bad.not_ge (x _ (-1) (by decide) (by simp) y)
  have v : bump r (a-1) = 0 := by
    by_contra y
    exact bad.not_ge (x _ 1 (by decide) (by simp) y)
  have j : bump r a = 0 := by
    by_contra y
    exact bad.not_ge (bump_support p y).le
  exact h (by simp [adjust,u,v,j])

#print axioms adjust_nn
#print axioms adjust_support

end
end ThreeCubesResearch.LF
