import Mathlib

/-! The single-component cost at both ends of a cubic change. -/
namespace ThreeCubesResearch.IX.Presence

/-- A single formulation for the first and last actual gaps.
The natural q counts all exponents away from the specified initial
power on the one active component, with z the opposite axial order.
The coefficient content is bounded both directly and by transporting
the linear factor in the leading cubic. -/
theorem cost {e l n j z g q : ℕ} {w y H c : ℝ}
    (hw : 0 < w) (hy : 0 ≤ y) (he : 0 < e)
    (hs : l+2*j ≤ e) (hg : g ≤ j) (hz : g ≤ z) (hq : l+j ≤ q)
    (hh : min (w+y) (2*w) ≤ H)
    (hc : 2*z*w ≤ c)
    (hφ : y ≤ w →
      2*z*w + ((q:ℝ)-z-n)*(2*w-y) ≤ c)
    (hcost : c + ((e:ℝ)-g)*H < ((e:ℝ)+l+1/2)*w) :
    (l+j ≤ 2*n ∧ (n=0 → q=0)) ∨ (l=e ∧ z=0) := by
  have hj : (l:ℝ)+2*j ≤ e := by exact_mod_cast hs
  have hgj : (g:ℝ) ≤ j := by exact_mod_cast hg
  have hgz : (g:ℝ) ≤ z := by exact_mod_cast hz
  have hge : (0:ℝ) ≤ (e:ℝ)-g := by linarith
  by_cases h : y ≤ w
  · left
    have ha : (e:ℝ)+l+1 ≤ e-g+2*((q:ℝ)-n) →
        (e:ℝ)+l+1 ≤ 2*((e:ℝ)-g)+(q-n : ℝ) → False := by
      intro h₁ h₂
      rw [min_eq_left (by linarith : w+y ≤ 2*w)] at hh
      have hr := mul_le_mul_of_nonneg_left hh hge
      have hx := mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr h)
      have hy' := mul_le_mul_of_nonneg_right h₂ hy
      have hz' : 0 ≤ (z:ℝ)*y := mul_nonneg (Nat.cast_nonneg _) hy
      linarith [hφ h]
    by_cases hl : l+j ≤ 2*n ∧ (n=0 → q=0)
    · exact hl
    exfalso
    have h₁ : e+l+1+g+2*n ≤ e+2*q := by omega
    have h₂ : e+l+1+2*g+n ≤ 2*e+q := by omega
    apply ha
    · have hr : (e:ℝ)+l+1+g+2*n ≤ e+2*q := by exact_mod_cast h₁
      linarith
    · have hr : (e:ℝ)+l+1+2*g+n ≤ 2*e+q := by exact_mod_cast h₂
      linarith
  · right
    rw [min_eq_right (by linarith : 2*w ≤ w+y)] at hh
    have hz' : 2*z+2*e ≤ e+l+2*g := by
      by_contra! hn
      have hu : (e:ℝ)+l+2*g+1 ≤ 2*z+2*e := by
        exact_mod_cast (by omega : e+l+2*g+1 ≤ 2*z+2*e)
      linarith [mul_le_mul_of_nonneg_left hh hge,
        mul_le_mul_of_nonneg_right hu hw.le]
    omega

#print axioms cost

end ThreeCubesResearch.IX.Presence
