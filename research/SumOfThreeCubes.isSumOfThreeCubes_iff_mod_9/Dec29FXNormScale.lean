import Dec29FXNormCorrection

/-! Exponent arithmetic with j the base-m logarithm of the radical
retained outside the fixed exceptional set, and b the base-m logarithm
of the scale of a coefficient of the norm preimage. -/
namespace ThreeCubesResearch.FX.NormHeight

noncomputable def beta (j : ℝ) : ℝ := max ((6+3*j)/11) ((3+3*j)/7)

theorem error_exponents {b d j : ℝ} (dj : 0 ≤ d)
    (j1 : j ≤ 1) (size : 2*d + beta j ≤ b) :
    11/6*(d-b)+j/2 ≤ -1 ∧
    7/3*(d-b)+j ≤ -1 ∧ 3*(d+j/2-b) ≤ -1 := by
  unfold beta at size
  have e := le_max_right ((6+3*j)/11) ((3+3*j)/7)
  have f := le_max_left ((6+3*j)/11) ((3+3*j)/7)
  constructor
  · linarith
  constructor <;> linarith

theorem interval_exponent {e d j : ℝ} (slack : 200*d < e)
    (d0 : 0 < d) :
    0 < (6+e+72*beta j)/6-(1+12*(2*d+beta j)) := by
  linarith

theorem scale {j : ℝ} :
    6+72*beta j=6+max ((432+216*j)/11) ((216+216*j)/7) := by
  unfold beta
  rcases le_total ((6+3*j)/11) ((3+3*j)/7) with h|h
  · rw [max_eq_right h,max_eq_right (show (432+216*j)/11 ≤ (216+216*j)/7 by linarith)]
    ring
  · rw [max_eq_left h,max_eq_left (show (216+216*j)/7 ≤ (432+216*j)/11 by linarith)]
    ring

theorem endpoints :
    6+72*beta 0=498/11 ∧ 6+72*beta 1=474/7 ∧
    (∀ j : ℝ, j ≤ 1 → 6+72*beta j ≤ 474/7) := by
  constructor
  · norm_num [beta,max_def]
  constructor
  · norm_num [beta,max_def]
  intro j h
  unfold beta
  rw [max_def]
  split <;> linarith

#print axioms error_exponents
#print axioms interval_exponent
#print axioms scale
#print axioms endpoints
end ThreeCubesResearch.FX.NormHeight
