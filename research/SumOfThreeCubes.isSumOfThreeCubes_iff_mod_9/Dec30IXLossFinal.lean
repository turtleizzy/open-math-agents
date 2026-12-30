import Mathlib

/-! Four fixed weights suffice once the two internal slopes are counted separately. -/
namespace ThreeCubesResearch.IX.LossFinal

variable {z d x p j f : ℝ}

/-- Costs of the two possible truncations have already been included
in the last argument to this theorem. -/
theorem obstruction
    (hz : 0 ≤ z) (hd : 0 ≤ d) (hx : 0 ≤ x)
    (hbd : 2*d+7*x ≤ 3-3*z)
    (hj : 0 ≤ j) (hjp : j ≤ p)
    (h1 : p+j ≤ 1/4+9*z/4-d/2)
    (hf : f=53*z/10-179/50+3*p-2*d)
    (hf' : f ≤ 0)
    (h0 : f+min (2+z-2*d) (1-z+2*p)/2 ≤ 0)
    (h : ∀ r : ℝ, z ≤ 4/5 → 0 < r → r ≤ 5/6 → p < 1/2+z →
      (1+r^2)*p < (1-r)*(1/2+z+3*r/2) →
      f+3*r*(1/2+z+min (3/2) (1+3*r/4))-x-3*j ≤ 0) : False := by
  have hz' : z ≤ 4/5 := by linarith
  have h3 : p < 1/2+z ∧ p < 3*(1+z)/5 := by
    rcases le_total (2+z-2*d) (1-z+2*p) with he|he
    · rw [min_eq_left he] at h0
      constructor <;> linarith
    rw [min_eq_right he] at h0
    constructor <;> linarith
  have ht := h (1/3) hz' (by norm_num) (by norm_num) h3.1 (by linarith only [h3.2])
  rw [min_eq_right (by norm_num : (1:ℝ)+3*(1/3)/4 ≤ 3/2)] at ht
  have h4 : p < 1/2+2*z/5 := by linarith
  have hu := h (1/2) hz' (by norm_num) (by norm_num) h3.1 (by linarith only [h4])
  rw [min_eq_right (by norm_num : (1:ℝ)+3*(1/2)/4 ≤ 3/2)] at hu
  have h5 : p < 9/26+3*z/13 := by linarith
  have hv := h (2/3) hz' (by norm_num) (by norm_num) h3.1 (by linarith only [h5])
  rw [min_eq_left (by norm_num : (3:ℝ)/2 ≤ 1+3*(2/3)/4)] at hv
  have h6 : p < 21/122+6*z/61 := by linarith
  have hw := h (5/6) hz' (by norm_num) (by norm_num) h3.1 (by linarith only [h6])
  rw [min_eq_left (by norm_num : (3:ℝ)/2 ≤ 1+3*(5/6)/4)] at hw
  linarith

#print axioms obstruction

end ThreeCubesResearch.IX.LossFinal
