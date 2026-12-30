import Mathlib

/-! Accounting for the archimedean and p-adic resultant bounds at a run. -/
namespace ThreeCubesResearch.IX.SpacingArch

/-- The local losses of the two normalized crosses bound the defect
of the middle resultant, leaving the actual p-order and the overlap. -/
theorem budget {h E n m f e x y U A R L W : ℝ}
    (hs : h/4 = U + A + R)
    (ha : A ≤ L)
    (hr : R ≤ n*m*E/2 - L - W)
    (hp : e*(m-f)*x + (n-e)*f*y + e*f*min E (x+y) ≤ W) :
    h/4 ≤ U + n*m*E/2 - e*(m-f)*x - (n-e)*f*y - e*f*min E (x+y) := by
  linarith

theorem cubic {h E n m f e x y U : ℝ}
    (hn : n = 3*e) (hm : m = 3*f) (hover : E ≤ x+y)
    (hb : h/4 ≤ U + n*m*E/2 - e*(m-f)*x - (n-e)*f*y - e*f*min E (x+y)) :
    h/4 ≤ U + e*f*(7*E/2 - 2*x - 2*y) := by
  rw [hn, hm, min_eq_left hover] at hb
  linarith

/-- For each of the e roots of the first cross near the forward axis.
Here i is the exponent marked by the full displacement E, and x ≤ E. -/
theorem root_term {x y E m f i : ℝ}
    (hx : x ≤ E)
    (hf : 0 ≤ f)
    (hi : 0 ≤ i) :
    (m-f)*x + f*min E (x+y) ≤ i*E + (m-i)*x + max 0 (f-i)*y := by
  rcases le_total f i with h|h
  · rw [max_eq_left (by linarith : f-i ≤ 0)]
    nlinarith [min_le_left E (x+y), mul_le_mul_of_nonneg_left
      (min_le_left E (x+y)) hf]
  · rw [max_eq_right (by linarith : 0 ≤ f-i)]
    nlinarith [mul_le_mul_of_nonneg_left (min_le_left E (x+y)) hi,
      mul_le_mul_of_nonneg_left (min_le_right E (x+y)) (sub_nonneg.mpr h)]

#print axioms budget
#print axioms cubic
#print axioms root_term

end ThreeCubesResearch.IX.SpacingArch
