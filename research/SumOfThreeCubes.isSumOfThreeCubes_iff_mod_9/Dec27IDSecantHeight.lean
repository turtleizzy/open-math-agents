import Dec27IDSecantDetector

/-! An effective height bound for fixed level, denominators and
abscissa gap. -/
namespace ThreeCubesResearch.ID.Secant

variable {d U V E F L H m A B : ℤ}

private theorem product_abs (h : A*B=m^2*(4*m^4-3*H^2*m^2+1944*H*L)) :
    |A*B|≤|m|^2*(4*|m|^4+3*|H|^2*|m|^2+1944*|H| *|L|) := by
  rw [h,abs_mul,abs_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [sub_eq_add_neg]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · apply (abs_add_le _ _).trans
    rw [abs_neg,abs_mul,abs_mul,abs_mul,abs_pow,abs_pow,abs_pow]
    norm_num
  · rw [abs_mul,abs_mul]
    norm_num

private theorem sum_abs (h : A+B=4*H^3-6*H*m^2-216*L) :
    4*|H|^3≤|A+B|+6*|H| *|m|^2+216*|L| := by
  calc
    _ = |4*H^3| := by rw [abs_mul,abs_pow];norm_num
    _ = |A+B+6*H*m^2+216*L| := by rw [h];ring_nf
    _ ≤ |A+B+6*H*m^2|+|216*L| := abs_add_le _ _
    _ ≤ |A+B|+|6*H*m^2|+|216*L| := add_le_add_left (abs_add_le _ _) _
    _ = _ := by rw [abs_mul (6*H),abs_mul,abs_mul,abs_pow];norm_num

theorem alternatives (hm : m≠0) (h : A+B=4*H^3-6*H*m^2-216*L)
    (e : A*B=m^2*(4*m^4-3*H^2*m^2+1944*H*L)) :
    |H|≤4*m^4 ∨ H^2≤4096*m^2*|L| := by
  by_cases ht : A*B=0
  · have hv := (mul_eq_zero.mp (e.symm.trans ht)).resolve_left (pow_ne_zero 2 hm)
    have hdvd : H∣4*m^4 := ⟨3*H*m^2-1944*L,by linear_combination hv⟩
    have hp : 0<4*m^4 := by positivity
    exact Or.inl (abs_le.mpr ⟨by have := Int.le_of_dvd hp (neg_dvd.mpr hdvd);omega,
      Int.le_of_dvd hp hdvd⟩)
  have h₁ : 1≤|A| := by have h' := abs_pos.mpr (left_ne_zero_of_mul ht);omega
  have h₂ : 1≤|B| := by have h' := abs_pos.mpr (right_ne_zero_of_mul ht);omega
  have h₃ : |A+B|≤2*|A*B| := by
    rw [abs_mul]
    nlinarith only [abs_add_le A B,h₁,h₂]
  have h₄ : |A+B|≤2*(|m|^2*(4*|m|^4+3*|H|^2*|m|^2+1944*|H| *|L|)) :=
    h₃.trans (mul_le_mul_of_nonneg_left (product_abs e) (by decide))
  have hb := (sum_abs h).trans (add_le_add_left (add_le_add_left h₄ _) _)
  by_contra! hc
  apply absorption (X:=|H|) (M:=|m|) (Y:=|L|) _ _ (by have := abs_pos.mpr hm;omega) (abs_nonneg _) hb
  · rw [← abs_pow,abs_of_nonneg (show 0 ≤ m^4 by positivity)]
    exact hc.1
  · simpa using hc.2

theorem height (hm : U-V≠0) (h₁ : 4*U^3-d*E^2=27*L) (h₂ : 4*V^3-d*F^2=27*L) :
    |U+V|≤4*(U-V)^4 ∨ (U+V)^2≤4096*(U-V)^2*|L| :=
  alternatives hm (sum_test h₁ h₂) (product_test h₁ h₂)

#print axioms height

end ThreeCubesResearch.ID.Secant
