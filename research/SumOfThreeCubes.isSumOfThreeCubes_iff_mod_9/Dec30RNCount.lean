import Dec30QCDrawBatch

/-! Counts in an affine line, with the third coefficient free. -/
namespace ThreeCubesResearch.RN

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p


abbrev Trip (R : Type) := R × R × R
abbrev Plane (p : ℕ) := ZMod p × ZMod p

def val (w : Trip F) (u : Plane p) := w.1*u.1 + w.2.1*u.2 + w.2.2

def test (w : Trip F) (u : Plane p) : ℝ := if val w u = 0 then 1 else 0

def regular (w : Trip F) : Prop := w.1 ≠ 0 ∨ w.2.1 ≠ 0

theorem line_count (x y z : F) (h : x ≠ 0 ∨ y ≠ 0) :
    ∑ a : F, ∑ b : F, (if x*a+y*b+z=0 then (1:ℝ) else 0) = p := by
  rcases h with h|h
  · rw [sum_comm]
    have eq (a b : F) : x*a+y*b+z=0 ↔ a=-(y*b+z)/x := by
      rw [eq_div_iff h, mul_comm a]
      constructor <;> intro e <;> linear_combination e
    simp_rw [eq]
    simp [ZMod.card]
  have eq (a b : F) : x*a+y*b+z=0 ↔ b=-(x*a+z)/y := by
    rw [eq_div_iff h,mul_comm b]
    constructor <;> intro e <;> linear_combination e
  simp_rw [eq]
  simp [ZMod.card]

theorem total_test (w : Trip F) (h : regular w) :
    ∑ u, test w u = p := by
  rw [Fintype.sum_prod_type]
  exact line_count _ _ _ h

theorem one_sum (u : Plane p) :
    ∑ w : Trip F, test w u = (p:ℝ)^2 := by
  have eq (a b c : F) : a*u.1+b*u.2+c=0 ↔ c=-(a*u.1+b*u.2) := by
    constructor <;> intro e <;> linear_combination e
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (α₁ := F) (α₂ := F)]
  simp only [test,val,eq]
  simp [ZMod.card,pow_two]

#print axioms total_test
#print axioms one_sum

end
end ThreeCubesResearch.RN
