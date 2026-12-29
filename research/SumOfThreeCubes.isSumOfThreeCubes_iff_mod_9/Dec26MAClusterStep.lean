import Dec26MAMobiusPrime

/-! A reciprocal recurrence that alternates m² and m⁴ in a sixth-power
divisibility. The auxiliary variable w controls reduction modulo nine. -/
namespace ThreeCubesResearch.Cluster

variable {m l l' a b w A V : ℤ}

theorem lift_pow (h : 9∣m*b) (he : m^2*l*b^6-1=a*A) :
    9*(m*b)∣(a*A)^6-1 ∧ 9∣a*A+1 := by
  have h1 : 9*(m*b)∣a*A+1 := by
    obtain ⟨k,hk⟩ := h
    refine ⟨k*l*b^4,?_⟩
    linear_combination -he+m*b^5*l*hk
  have h2 : (-1:ℤ) ≡ a*A [ZMOD 9*(m*b)] := by
    rw [Int.modEq_iff_dvd,sub_neg_eq_add]
    exact h1
  have h3 := Int.modEq_iff_dvd.mp (h2.pow 6)
  norm_num at h3
  exact ⟨h3,(dvd_mul_right _ _).trans h1⟩

theorem update (h : 9∣m*b) (he : m^2*l*b^6-1=a*A)
    (hw : a^6-1=m*b*w) : ∃ V : ℤ, A^6-1=m*b*V ∧ 9∣V+w := by
  obtain ⟨k,hk⟩ := (lift_pow h he).1
  refine ⟨9*k-w*A^6,?_,?_⟩
  · linear_combination hk-A^6*hw
  · have h9 : 9∣A^6-1 := by
      rw [show A^6-1=m*b*(9*k-w*A^6) by linear_combination hk-A^6*hw]
      exact dvd_mul_of_dvd_left h _
    obtain ⟨j,hj⟩ := h9
    exact ⟨k-w*j,by linear_combination -w*hj⟩

theorem rotate (hl : l*l'=m^2) (he : m^2*l*b^6-1=a*A)
    (hv : A^6-1=m*b*V) : A∣m^2*l'*V^6-1 := by
  have hr : (-1:ℤ) ≡ m*b*V [ZMOD A] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨A^5, by linear_combination -hv⟩
  have h1 := Int.modEq_iff_dvd.mp (hr.pow 6)
  norm_num at h1
  obtain ⟨k,hk⟩ := h1
  refine ⟨k-a*m^2*l'*V^6,?_⟩
  linear_combination hk-m^2*l'*V^6*he + m^4*b^6*V^6*hl

theorem grow (hm : 1≤ m) (hl : 1≤l) (ha : 1≤a) (hab : a≤b) (hp : 9≤ m*b)
    (he : m^2*l*b^6-1=a*A) (hv : A^6-1=m*b*V) : 2*m*b≤A ∧ 2*A≤V := by
  have hb : 1≤b := ha.trans hab
  have h0 : 2*m*b≤A := by
    apply le_of_mul_le_mul_left _ (show 0<a from ha)
    have hu : 1≤l*b^3 := one_le_mul_of_one_le_of_one_le hl (one_le_pow₀ hb)
    have hu' := mul_le_mul_of_nonneg_right hu (show 0≤ m^2*b^3 by positivity)
    have ht := mul_le_mul_of_nonneg_right hp (show 0≤ m*b^2 by positivity)
    have ht' := mul_le_mul_of_nonneg_left hab (show 0≤ m*b by positivity)
    nlinarith [show 0< m*b^2 by positivity]
  have hi : 2≤A := by nlinarith
  refine ⟨h0,?_⟩
  apply le_of_mul_le_mul_left _ (show 0< m*b by omega)
  have hr : 2≤A^4 := by
    have hx : A≤A^4 := by
      have hh : 1≤A^3 := one_le_pow₀ (by omega)
      nlinarith [mul_le_mul_of_nonneg_left hh (show 0≤A by omega)]
    omega
  nlinarith [mul_le_mul_of_nonneg_right hr (sq_nonneg A),sq_nonneg (A-1)]

#print axioms lift_pow
#print axioms update
#print axioms rotate
#print axioms grow
end ThreeCubesResearch.Cluster
