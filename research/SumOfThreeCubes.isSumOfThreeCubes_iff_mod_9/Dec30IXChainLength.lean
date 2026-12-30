import Mathlib

/-! The two resultant inequalities force incompatible run lengths. -/
namespace ThreeCubesResearch.IX.Chain

/-- Two estimates for the ratio r of the preceding run length to the
current one. The coverages x,y are both in units of the current length. -/
theorem incompatible {e a b p d g h r x y : ℝ}
    (he : 1000 ≤ e) (hp : 0 < p) (hg : 0 ≤ g)
    (hr : 0 < r) (h₀ : 14*e + 15 ≤ 10*a) (h₁ : 5*b ≤ 8*e)
    (h₂ : 17*e + 25 ≤ 25*h) (h₃ : 136*e + 25 ≤ 50*d)
    (h₄ : g ≤ 6*e) (h₅ : 19*p + 15 ≤ 10*a + 20*h)
    (h₆ : 19*p + 5 ≤ 10*d)
    (hc : 2*a-3 + 4*h ≤ 4*p*x) (hc' : (2*d-1)*r ≤ 4*p*y)
    (hu : (2*d-1)*y+4*(b+h-1)*x ≤ 3*(2*b-1))
    (hl : (2*a-3)*x+4*g*y ≤ (6*g+3)*r)
    (hb : 0 ≤ b) : False := by
  have hx : 19/20 ≤ x := by
    apply le_of_mul_le_mul_left _ hp
    linarith
  have hy : 19/20*r ≤ y := by
    apply le_of_mul_le_mul_left _ hp
    nlinarith [mul_le_mul_of_nonneg_right h₆ hr.le]
  have hd : 0 ≤ 2*d-1 := by linarith
  have hh : 0 ≤ b+h-1 := by linarith
  have ha : 0 ≤ 2*a-3 := by linarith
  have h₇ : (136/25*e)*(19/20*r)+4*(b+17/25*e)*(19/20) ≤ 3*(2*b-1) := by
    nlinarith [mul_le_mul_of_nonneg_left hy hd,
      mul_le_mul_of_nonneg_left hx hh, mul_le_mul_of_nonneg_right h₃ hr.le]
  have h₈ : r < 19/100 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ e by linarith)
    linarith
  have h₉ : 14/5*e*(19/20) ≤ (11/5*g+3)*r := by
    nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hg]
  nlinarith [mul_le_mul_of_nonneg_right h₄ hr.le,
    mul_lt_mul_of_pos_left h₈ (show 0 < e by linarith)]

#print axioms incompatible

end ThreeCubesResearch.IX.Chain
