import Mathlib

/-! The scalar estimate and the length of the intervening interval. -/
namespace ThreeCubesResearch.IX.Extreme

/-- Prices on the rational direction seen from the left of the
last gap. The logarithm h is that of its left frame. -/
theorem price {h v M D ρ z e J : ℝ}
    (ht : 3/5*(h+v-M+D) ≤ h/2+D+ρ)
    (hd : z+D+ρ < h/4) (hz : z=e*v+J)
    (hm : M ≤ J+v) :
    2*e*v < 3*ρ+J := by
  linarith

/-- Combine the price with the height of the cross with the
positive-price law. -/
theorem budget {e w D c v J ρ : ℝ}
    (h : 2*e*v < 3*ρ+J)
    (hj : J+ρ < (2*e+1/2)*(w+D)-c-e*v) :
    5*e*v+2*J+3*c < (6*e+3/2)*(w+D) := by
  linarith

/-- The middle half-length exceeds the entire height of the cubic
in the first intervening frame. In particular one internal gap is
not enough. -/
theorem length {e w D c v J H : ℝ}
    (he : 7 ≤ e) (hw : 0 < w) (hd : 0 ≤ D)
    (hc : 0 ≤ c) (hj : 0 ≤ J)
    (hu : 2*w ≤ H)
    (hleft : 5*e*v+2*J+3*c < (6*e+3/2)*(w+D))
    (hright : e*(H+D) < (e+1/2)*v) :
    H < D := by
  have he' : 0 < e := by linarith
  have h : 5*e^2*(H+D) < (6*e+3/2)*(e+1/2)*(w+D) := by
    linarith [mul_lt_mul_of_pos_left hright he',
      mul_lt_mul_of_pos_right (by linarith : 5*e*v < (6*e+3/2)*(w+D))
        (by linarith : 0 < e+1/2)]
  by_contra! h'
  have ha : 3*((6*e+3/2)*(e+1/2)) ≤ 20*e^2 := by nlinarith
  have hb : 4*(w+D) ≤ 3*(H+D) := by linarith
  have h₁ := mul_le_mul_of_nonneg_right ha (by linarith : 0 ≤ H+D)
  have h₂ := mul_le_mul_of_nonneg_left hb
    (by positivity : 0 ≤ (6*e+3/2)*(e+1/2))
  linarith

#print axioms price
#print axioms budget
#print axioms length

end ThreeCubesResearch.IX.Extreme
