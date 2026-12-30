import Mathlib

/-! Orders at the cap used for a cubic change. -/
namespace ThreeCubesResearch.IX.Hinge

/-- Degree 2m means the incoming order at full coverage cannot equal
λ+1, which has nonzero fractional part. -/
theorem full_not_tied {m f : ℤ} {E : ℝ} (hE : 0 < E)
    (h : (f : ℝ)*E = ((m : ℝ)+1/4)*E) : False := by
  have h' := mul_right_cancel₀ hE.ne' h
  have h'' : 4*(f : ℝ)=4*(m : ℝ)+1 := by linarith
  have hh : 4*f=4*m+1 := by exact_mod_cast h''
  omega

/-- One denominator coefficient in Y-index ≤1 bounds all active indices
of Y times the denominator after any positive forward displacement. -/
theorem projected_slope {z z₀ z₁ j j₀ t : ℝ}
    (ht : 0 < t) (hz : z ≤ z₁) (hz₀ : z₀ = z) (hj₀ : j₀ ≤ 1)
    (hj : z₁+j*t ≤ z₀+(j₀+1)*t) : j ≤ 2 := by
  nlinarith [mul_le_mul_of_nonneg_right hj₀ ht.le]

/-- At the outgoing cap T, the incoming cap x remains strictly later.
The last equality is the comparison in the residual Plücker identity. -/
theorem split {m e L lam E x s T : ℝ}
    (hL : L=m/2+1/4) (hl : lam=m/2-1/4)
    (hm : 0 < m) (he : L < e) (hem : e < m) (hE : 0 < E)
    (hx : m*x=lam*E) (hs : e*s=L*E) (hT : T=E-s) :
    0 < T ∧ T < x ∧ 0 < s ∧ (m-lam)*T=(e-L)*s := by
  have hpos : 0 < L := by linarith
  have hep : 0 < e := by linarith
  have hs' : 0 < s := pos_of_mul_pos_right (by rw [hs]; exact mul_pos hpos hE) hep.le
  have hT' : 0 < T := by
    apply pos_of_mul_pos_right _ hep.le
    nlinarith [mul_lt_mul_of_pos_right he hE]
  refine ⟨hT', ?_, hs', ?_⟩
  · apply lt_of_mul_lt_mul_left _ hm.le
    nlinarith [mul_lt_mul_of_pos_right hem hs']
  · nlinarith

/-- A zero-price run of degree at least ten has four low residual
coefficients absent throughout its positive interior. -/
theorem residual_floor {a k : ℤ} (ha : 10 ≤ a) (hk : 3*k ≤ 2*a) :
    4 ≤ a-k := by omega

#print axioms full_not_tied
#print axioms projected_slope
#print axioms split
#print axioms residual_floor

end ThreeCubesResearch.IX.Hinge
