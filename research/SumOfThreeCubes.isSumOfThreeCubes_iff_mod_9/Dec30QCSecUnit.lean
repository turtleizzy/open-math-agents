import Dec30SecQuintic

/-! Every nondegenerate rotated incidence at z = −1 gives a valid quintic specialization. -/
namespace ThreeCubesResearch.QC

open GURotateSecant SecantMap Rotate

set_option maxHeartbeats 1050000

theorem unit_chart {t s d u : ℚ} (ht : t ≠ 0) (h₁ : t ≠ 1) (hm : t ≠ -1)
    (h : ImageAt t s d u (-1)) :
    ∃ y : ℚ, den y t ≠ 0 ∧
      s*den y t = left y t+right y t ∧
      d*den y t = left y t-right y t ∧
      u*den y t = third y t := by
  obtain ⟨y,k,hy,hw,hu,hd⟩ := h
  unfold V at hy
  have yn : y ≠ 0 := by
    intro e
    rw [e] at hy
    exact hm (by linarith)
  have hk : k = (-1-t-2*y^3)/(3*y) := by
    apply (eq_div_iff (by positivity : (3:ℚ)*y ≠ 0)).mpr
    linear_combination -hy
  have hw' : 9*y^3*W t y k = -Rotate.l (y^3) t := by
    rw [hk]
    unfold W Rotate.l
    field_simp
    ring
  have hs : s*den y t = left y t+right y t := by
    rw [pair]
    unfold den
    linear_combination -162*y^5*hw+18*s*y^2*hw'
  have hn : den y t ≠ 0 := by
    intro e
    rw [e,mul_zero,pair] at hs
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (486:ℚ) ≠ 0)
      (pow_ne_zero 6 yn)) ht) (sub_ne_zero.mpr (Ne.symm h₁)) hs.symm
  refine ⟨y,hn,hs,?_,?_⟩
  · have hq : 3*Q t y k = 8*t-1-2*y^3 := by
      unfold Q
      linear_combination -hy
    have hp : 3*y^2*P t y k = 18*y^3*t-2*(t+1+2*y^3)*(t+1) := by
      rw [hk]
      unfold P
      field_simp
      ring
    have h₀ : 3*d*den y t + Q t y k*(left y t+right y t)+P t y k*den y t = 0 := by
      linear_combination -den y t*hd-Q t y k*hs
    have he : (8*t-1-2*y^3)*(left y t+right y t)+
        18*(18*y^3*t-2*(t+1+2*y^3)*(t+1))*Rotate.l (y^3) t =
        -9*(left y t-right y t) := by
      unfold left right axis p Rotate.l
      ring
    unfold den at h₀ ⊢
    linear_combination (3*h₀-(left y t+right y t)*hq-18*Rotate.l (y^3) t*hp-he)/9
  · apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (3:ℚ) ≠ 0) yn)
    have hb : 3*y*B y k=y^3-1-t := by
      unfold B
      linear_combination -hy
    linear_combination 3*y*den y t*hu-s*den y t*hb+
      (t+1-y^3)*hs-Rotate.linear y t

#print axioms unit_chart

end ThreeCubesResearch.QC
