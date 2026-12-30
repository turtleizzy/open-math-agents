import Dec30QCBoxOdd

/-! Rational points on w² = (1−r²)(1+15r²) and the associated quadratic. -/
namespace ThreeCubesResearch.QC

namespace Box

theorem quartic {r : ℚ} (hs : IsSquare ((1-r^2)*(1+15*r^2))) :
    r = 0 ∨ r^2 = 1 := by
  by_cases h : r = 0
  · exact Or.inl h
  right
  by_contra hn
  have hr : r^2 < 1 := by
    obtain ⟨w,hw⟩ := (isSquare_iff_exists_sq _).mp hs
    rcases lt_or_gt_of_ne hn with h₁|h₁
    · exact h₁
    have he : (1-r^2)*(1+15*r^2) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) (by positivity)
    rw [hw] at he
    exact False.elim ((sq_nonneg _).not_gt he)
  obtain ⟨a,b,ha,hb,hc,h₀⟩ := split_fraction (abs_pos.mpr h)
  have h₁ : r^2 = (a:ℚ)^2/(b:ℚ)^2 := by rw [← sq_abs r,h₀,div_pow]
  rw [h₁] at hr hs
  have h₂ : a^2 < b^2 := by
    exact_mod_cast (div_lt_one (by positivity : (0:ℚ)<(b:ℚ)^2)).mp hr
  apply integer_quartic ha (Nat.sub_pos_of_lt h₂) hc (Nat.sub_add_cancel h₂.le).symm
  apply Rat.isSquare_natCast_iff.mp
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_sub h₂.le]
  push_cast
  rw [show ((b:ℚ)^2-a^2)*(b^2-a^2+16*a^2:ℚ) =
     ((b:ℚ)^2)^2*((1-(a:ℚ)^2/b^2)*(1+15*((a:ℚ)^2/b^2))) by field_simp;ring]
  exact (IsSquare.sq _).mul hs

theorem quadratic {r x : ℚ}
    (he : 2*r^2*(1-3*r^2)*x^2 + (9*r^2-1)*x - 4 = 0) :
    (r = 0 ∧ x = -4) ∨ (r^2 = 1 ∧ x = 1) := by
  have hs : IsSquare ((1-r^2)*(1+15*r^2)) := by
    rw [isSquare_iff_exists_sq]
    refine ⟨4*r^2*(1-3*r^2)*x+(9*r^2-1),?_⟩
    linear_combination -8*r^2*(1-3*r^2)*he
  rcases quartic hs with h|h
  · left
    rw [h] at he
    exact ⟨h,by linarith⟩
  · right
    rw [h] at he
    exact ⟨h,by nlinarith⟩

#print axioms quartic
#print axioms quadratic

end Box

end ThreeCubesResearch.QC
