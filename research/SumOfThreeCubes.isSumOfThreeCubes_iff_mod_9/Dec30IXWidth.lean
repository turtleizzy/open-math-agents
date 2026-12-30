import Mathlib

/-! The unscaled common-factor budget at a cubic contact. -/
namespace ThreeCubesResearch.IX.Width

/-- The gap cost gives an upper bound on the combined number
of common factors. Here z is the axial order, h counts copies of the
remaining linear factor, g is the inheritance loss and r is the
difference between the degree budget and the cubic multiplicity. -/
theorem common_budget {e r z h g : ℕ} {w y H c : ℝ}
    (hw : 0 < w) (hy : 0 ≤ y)
    (hr : r ≤ e) (hg : g ≤ e) (hg' : g ≤ z) (ht : r=e → g<z)
    (hh : min (w+y) (2*w) ≤ H)
    (hc : 2*z*w ≤ c)
    (hφ : y ≤ w → 2*z*w+h*(2*w-y) ≤ c)
    (hcost : c + ((e:ℝ)-g)*H < ((e:ℝ)+r+1/2)*w) :
    2*(z+h) ≤ r+g := by
  have hge : 0 ≤ (e:ℝ)-g := by
    have he : (g:ℝ) ≤ e := by exact_mod_cast hg
    linarith
  by_cases h₀ : y ≤ w
  · by_contra! hn
    have h₁ : (r:ℝ)+g+1 ≤ 2*(z+h) := by
      exact_mod_cast (by omega : r+g+1 ≤ 2*(z+h))
    have h₂ : (e:ℝ)+r+2*g+1 ≤ 2*e+2*z+h := by
      exact_mod_cast (by omega : e+r+2*g+1 ≤ 2*e+2*z+h)
    rw [min_eq_left (by linarith : w+y ≤ 2*w)] at hh
    have hx := mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr h₀)
    have hy' := mul_le_mul_of_nonneg_right h₂ hy
    linarith [hφ h₀, mul_le_mul_of_nonneg_left hh hge]
  · rw [min_eq_right (by linarith : 2*w ≤ w+y)] at hh
    have hu : (e:ℝ)+r+2*g+1 ≤ 2*z+2*e := by
      exact_mod_cast (by omega : e+r+2*g+1 ≤ 2*z+2*e)
    linarith [mul_le_mul_of_nonneg_left hh hge,
      mul_le_mul_of_nonneg_right hu hw.le]

/-- If t is the maximum index, the unmatched width is at most the
opposite initial order j. The integer I records a possible extra
unit of support at zero price. -/
theorem transfer {r g z h t j I : ℕ}
    (hcost : 2*(z+h) ≤ r+g) (hs : t ≤ z+h+j)
    (ht : r+g+I ≤ t) : r+g+2*I ≤ 2*j := by omega

#print axioms common_budget
#print axioms transfer

end ThreeCubesResearch.IX.Width
