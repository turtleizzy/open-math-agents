import Dec29FXNormRoots

/-! The exact double-root adjustment of the normalized relative norm. -/
namespace ThreeCubesResearch.FX.NormHeight
noncomputable section

def P (n W a t c : ℂ) := a^3+n*t^3+n^2*c^3-3*n*a*t*c-W

private theorem sign_sqrt (a W : ℂ) :
    ∃ x : ℂ, x^2 = a*W ∧ ‖a‖ ≤ ‖a+x‖ := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (a*W) (show 0 < 2 by decide)
  by_cases h : ‖a‖ ≤ ‖a+x‖
  · exact ⟨x,hx,h⟩
  refine ⟨-x,by rw [neg_sq,hx],?_⟩
  have q := norm_add_le (a+x) (a + -x)
  rw [show a+x+(a + -x)=2*a by ring,norm_mul,Complex.norm_ofNat] at q
  linarith

private theorem near_sqrt {a W : ℂ} (ha : a ≠ 0) (hw : ‖a-W‖ ≤ ‖a‖) :
    ∃ v : ℂ, (a-v)^2 = a*W ∧ ‖v‖ ≤ ‖a-W‖ ∧ ‖a-W‖ ≤ 3*‖v‖ := by
  obtain ⟨x,e,hx⟩ := sign_sqrt a W
  have pos := norm_pos_iff.mpr ha
  have prod : ‖a-x‖*‖a+x‖ = ‖a-W‖*‖a‖ := by
    rw [← norm_mul,← norm_mul,show (a-x)*(a+x)=(a-W)*a by linear_combination -e]
  have upper : ‖a-x‖ ≤ ‖a-W‖ := by
    apply le_of_mul_le_mul_right _ pos
    exact (mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans prod.le
  refine ⟨a-x,by rw [sub_sub_cancel,e],upper,?_⟩
  have u := norm_sub_le (2*a) (a-x)
  rw [show 2*a-(a-x)=a+x by ring,norm_mul,Complex.norm_ofNat] at u
  have v : ‖a+x‖ ≤ 3*‖a‖ := by linarith
  apply le_of_mul_le_mul_right _ pos
  rw [← prod,mul_comm (3:ℝ) ‖a-x‖,mul_assoc]
  exact mul_le_mul_of_nonneg_left v (norm_nonneg _)

theorem double_root {n W a : ℂ} (hn : n ≠ 0) (ha : a ≠ 0)
    (hw : ‖a^3-W‖ ≤ ‖a^3‖) :
    ∃ t c : ℂ, t^2 = a*c ∧ P n W a t c = 0 ∧
      ‖n‖*‖t‖^3 ≤ ‖a^3-W‖ ∧ ‖a^3-W‖ ≤ 3*‖n‖*‖t‖^3 := by
  obtain ⟨v,e,hv,hv'⟩ := near_sqrt (pow_ne_zero 3 ha) hw
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (v/n) (show 0 < 3 by decide)
  have h : n*t^3=v := by rw [ht,mul_div_cancel₀ _ hn]
  rw [← h,norm_mul,norm_pow] at hv hv'
  refine ⟨t,t^2/a,by rw [mul_div_cancel₀ _ ha],?_,hv,by rwa [mul_assoc]⟩
  rw [← h] at e
  unfold P
  field_simp
  linear_combination e

theorem shift (n W a c t u : ℂ) :
    P n W a (t+u) c =
        n*u^3+3*n*t*u^2+3*n*(t^2-a*c)*u+P n W a t c := by
  unfold P
  ring

theorem step (n W a c t v : ℂ) :
    P n W a t (c+v) = P n W a t c +
      n*v*(n*(3*c^2+3*c*v+v^2)-3*a*t) := by
  unfold P
  ring

#print axioms double_root
#print axioms shift
#print axioms step
end
end ThreeCubesResearch.FX.NormHeight
