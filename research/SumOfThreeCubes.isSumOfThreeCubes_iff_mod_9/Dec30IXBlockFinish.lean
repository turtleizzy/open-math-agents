import Mathlib

/-! Final comparisons for both endpoint tilts and the one missing power. -/
namespace ThreeCubesResearch.IX.Block

/-- One common power was lost. -/
theorem lost {e w G s : ℝ}
    (he : 15 ≤ e) (hw : 0 < w)
    (hg : (e-3/2)*G < (2*e-9/2)*w)
    (hs : s < 3*w/28)
    (hp : (e-3)*w < 3*w+9/2*G+3*s) :
    False := by
  have h₀ := mul_le_mul_of_nonneg_right he hw.le
  have h₁ : G < 2*w := by
    by_contra! hn
    have h := mul_le_mul_of_nonneg_left hn (show 0 ≤ e-3/2 by linarith)
    linarith
  by_cases h : e ≤ 31/2
  · have h₂ := mul_le_mul_of_nonneg_right h (show 0 ≤ 2*w-G by linarith)
    linarith
  · have h₂ := mul_le_mul_of_nonneg_right (not_le.mp h).le hw.le
    linarith

/-- Full transfer with the left tilt. -/
theorem left {e w H G : ℝ}
    (he : 15 ≤ e) (hw : 0 < w) (hH : w ≤ H)
    (hg : (e-1/2)*G < (2*e-7/2)*w)
    (hp : (e+5)*w+3*e*(H-w) < 21/2*max H G) :
    False := by
  have h₀ := mul_le_mul_of_nonneg_right he hw.le
  have hc := mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hH)
  rcases le_total G H with h | h
  · rw [max_eq_left h] at hp
    linarith
  rw [max_eq_right h] at hp
  have h₁ : G < 2*w := by
    by_contra! hn
    have hu := mul_le_mul_of_nonneg_left hn (show 0 ≤ e-1/2 by linarith)
    linarith
  by_cases h' : e ≤ 16
  · have h₂ := mul_le_mul_of_nonneg_right h' (show 0 ≤ 2*w-G by linarith)
    linarith
  · have h₂ := mul_le_mul_of_nonneg_right (not_le.mp h').le hw.le
    linarith

theorem right_height {e w H G D : ℝ}
    (he : 15 ≤ e) (hw : 0 < w) (hH : H < 2*w) (hd : D ≤ H+G)
    (hg : e*G < (2*e-3/2)*w+5/2*D) :
    G < 3*w := by
  by_contra! h
  have h₀ := mul_le_mul_of_nonneg_right he hw.le
  have h₁ := mul_le_mul_of_nonneg_left h (show 0 ≤ e-5/2 by linarith)
  linarith

/-- Full transfer with the right tilt. J distinguishes whether
the tilted index still occurs at the earlier intermediate frame. -/
theorem right {e w v H G D Z J : ℝ}
    (he : 15 ≤ e) (hw : 0 < w) (hv : 0 < v) (hH : w ≤ H)
    (hG : G < 3*w) (hG' : G < 2*v) (hd : D ≤ H+G)
    (hj : (J=0 ∧ -max 0 (H-G) ≤ Z) ∨
          (J=1 ∧ 0 ≤ Z ∧ H+G-w-v < w/8))
    (hp : (e-4-2*J)*w+3*e*(H-w) < -3/2*v+3*(D-Z)) :
    False := by
  have h₀ := mul_le_mul_of_nonneg_right he hw.le
  have hc := mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hH)
  rcases hj with ⟨rfl,h⟩ | ⟨rfl,h,h'⟩
  · rcases le_total H G with hx | hx
    · rw [max_eq_left (sub_nonpos.mpr hx)] at h
      linarith
    · rw [max_eq_right (sub_nonneg.mpr hx)] at h
      linarith
  · linarith

#print axioms lost
#print axioms left
#print axioms right_height
#print axioms right

end ThreeCubesResearch.IX.Block
