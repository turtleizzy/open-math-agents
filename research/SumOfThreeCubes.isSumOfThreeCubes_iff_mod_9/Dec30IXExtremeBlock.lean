import Mathlib

/-! Height of the opposite transport of the first quotient. -/
namespace ThreeCubesResearch.IX.ExtremeBlock

variable {e v w H D A β r J ρ δ : ℝ}

/-- Two bounds on the relative lengths from the last scalar estimate. -/
theorem widths (he : 9 ≤ e) (hv : 0 < v) (hu : 2*w ≤ H)
    (hB : e*(H+D) < (e+1/2)*v)
    (hS : 5*e*v < (6*e+3/2)*(w+D)) :
    2*w+D < 19/18*v ∧ w < v/4 := by
  have he' : 0 < e := by linarith
  have hhi : 2*w+D < 19/18*v := by
    apply lt_of_mul_lt_mul_left _ he'.le
    linarith [mul_le_mul_of_nonneg_left hu he'.le, mul_le_mul_of_nonneg_right he hv.le]
  have hlo : 30/37*v < w+D := by
    apply lt_of_mul_lt_mul_left _ (by linarith : 0 ≤ 6*e+3/2)
    linarith [mul_le_mul_of_nonneg_right he hv.le]
  exact ⟨hhi,by linarith⟩

theorem lower (he : 9 ≤ e) (hv : 0 < v) (hw : 0 < w)
    (hu : 2*w ≤ H)
    (hB : e*(H+D) < (e+1/2)*v)
    (hS : 2*w+D < 19/18*v)
    (hp : 2*e*v < 3*ρ+J)
    (hj : J+ρ < (2*e+1/2)*(w+D)-e*v)
    (hb : ρ ≤ β+e*(H+D-v)) :
    (e-8/3)*v+2*e*w < 2*β := by
  linarith [mul_le_mul_of_nonneg_left hu (by linarith : 0 ≤ e)]

/-- The real resultant gain is supplied after multiplying by e.
The other two inputs are the local order at the transported Y-axis
and the contribution of the first rational factor. -/
theorem upper (he : 9 ≤ e) (hr : e ≤ r) (hu : 2*w ≤ H)
    (hd : H ≤ D) (ha : A ≤ (2*e+1/2)*w-e*H)
    (hb : 0 ≤ β)
    (hδ : r*D-A-(e+1/2)*D ≤ δ)
    (hR : e*(δ+2*w)+(e-1)*β ≤ e*(r*H+3*A)) :
    8/9*β ≤ 2*e*w+D/2 := by
  have he' : 0 < e := by linarith
  have h₀ : δ+2*w+8/9*β ≤ r*H+3*A := by
    apply le_of_mul_le_mul_left _ he'
    linarith [mul_le_mul_of_nonneg_right he hb]
  linarith [mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hd),
    mul_le_mul_of_nonneg_left hu he'.le]

theorem incompatible (he : 9 ≤ e) (hv : 0 < v)
    (hw : w < v/4) (hd : 2*w+D < 19/18*v)
    (hl : (e-8/3)*v+2*e*w < 2*β)
    (hu : 8/9*β ≤ 2*e*w+D/2) : False := by
  linarith [mul_le_mul_of_nonneg_left hw.le (by linarith : 0 ≤ 10/9*e-1),
    mul_le_mul_of_nonneg_right he hv.le]

#print axioms widths
#print axioms lower
#print axioms upper
#print axioms incompatible

/-- Apply the same budget at any later occurrence. When r ≤ e
no growth of the transported content is needed. -/
theorem early {t : ℝ}
    (he : 9 ≤ e) (hw : 0 ≤ w) (hu : 2*w ≤ H) (hd : 0 ≤ D)
    (ht : t ≤ D) (ha : A ≤ (2*e+1/2)*w-e*H)
    (hb : 0 ≤ β) (hδ₀ : 0 ≤ δ)
    (hδ : r*t-A-(e+1/2)*t ≤ δ)
    (hR : e*(δ+2*w)+(e-1)*β ≤ e*(r*H+3*A))
    (hstrict : 2*e*w+D/2 < 8/9*β) :
    e < r ∧ t < H := by
  have he' : 0 < e := by linarith
  have hx : 0 ≤ H := by linarith
  have hr : e < r := by
    by_contra! h
    have h₀ : δ+2*w+8/9*β ≤ r*H+3*A := by
      apply le_of_mul_le_mul_left _ he'
      linarith [mul_le_mul_of_nonneg_right he hb]
    linarith [mul_le_mul_of_nonneg_right h hx, mul_le_mul_of_nonneg_left hu he'.le]
  refine ⟨hr,?_⟩
  by_contra! hn
  linarith [upper he hr.le hu hn ha hb hδ hR]

#print axioms early

end ThreeCubesResearch.IX.ExtremeBlock
