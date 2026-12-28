import Dec28GRPower

/-!
A sharp small-point test and a lower bound for integer Pell units.
-/

namespace ThreeCubesResearch.GRGap

variable {A h M R P g d u v : ℤ}

theorem Data.companion (a : Data A h M R P) (good : M∣A*h^2) :
    ∃ g d : ℤ, R*g^2-A*d^2=4*M ∧ 1<g ∧ 4*M^2*g≤P^2 := by
  obtain ⟨t,ht⟩ := good
  have hM := abs_pos.mpr a.hm
  have hb : 6*|M|≤P := by
    have hh := a.hh
    have h₁ : A≤A*h^2 := le_mul_of_one_le_right a.ha.le (by nlinarith)
    have h₂ := a.large
    have h₃ := neg_le_abs M
    rw [a.hp]
    omega
  have h₀ : |M| *(t+1 : ℤ).natAbs=P-M := by
    rw [Int.natCast_natAbs,←abs_mul,show M*(t+1)=P-M by rw [a.hp,ht];ring,
      abs_of_nonneg (by have := le_abs_self M;omega)]
  refine ⟨|(t+1)|,h*(t+3),?_,?_,?_⟩
  · rw [sq_abs,a.hr,ht]
    linear_combination -(t+3)^2*ht
  · apply lt_of_mul_lt_mul_left _ hM.le
    rw [Int.natCast_natAbs] at h₀
    rw [h₀,mul_one]
    have := le_abs_self M
    omega
  · rw [Int.natCast_natAbs] at h₀
    rw [show 4*M^2*|t+1|=4*|M| *(P-M) by rw [←h₀,←sq_abs M];ring]
    have h₁ := mul_nonneg (abs_nonneg M) (show 0≤M+|M| by linarith [neg_le_abs M])
    have h₂ := mul_le_mul_of_nonneg_left hb (abs_nonneg M)
    nlinarith only [h₁,h₂,sq_nonneg (P-3*|M|)]

theorem Data.small_iff (a : Data A h M R P) (size : 64*M^4≤A) :
    M∣A*h^2 ↔ ∃ g d : ℤ, R*g^2-A*d^2=4*M ∧ 1<g ∧ 4*M^2*g≤P^2 := by
  refine ⟨a.companion,?_⟩
  rintro ⟨g,d,he,hg,hsmall⟩
  by_contra bad
  obtain ⟨e,p,m,r⟩ := a.reduced bad
  have t : ∀ i : ℕ, i<2 → 16*M^2*scale M i^2≤A := by
    intro i hi
    interval_cases i
    · simp only [scale,pow_zero,one_pow,mul_one]
      have h : 1≤M^2 := by have := sq_pos_of_ne_zero a.hm;omega
      nlinarith only [h,size,sq_nonneg (M^2-1)]
    · rw [scale,pow_one,mul_pow,sq_abs]
      linarith only [size]
  have h₁ : On A R M 1 g |d| :=
    ⟨by decide,by omega,abs_nonneg _,by rw [sq_abs];simpa using he⟩
  obtain ⟨s,w,_,_,h₂,h₃⟩ := a.gap_aux r h₁ hg 2 t
  rw [scale,mul_pow,sq_abs] at h₃
  linarith only [h₂,h₃,hsmall]

theorem Data.unit_gap (a : Data A h M R P) (bad : ¬M∣A*h^2)
    (hu : 1<u) (hv : 0<v) (e : u^2-A*R*v^2=1) (k : ℕ)
    (bound : 16*M^2*scale M k^2≤A) :
    P^k<3*u*scale M k := by
  have ha := a.ha
  have hh := a.hh
  have hr := a.sizes.1
  have hu₀ : 0<u := by omega
  have hg : 1<u+A*h*v := by
    exact lt_add_of_lt_of_nonneg hu (by positivity)
  have c : On A R M 1 (u+A*h*v) (h*u+R*v) := by
    refine ⟨by decide,by omega,by positivity,?_⟩
    linear_combination (R-A*h^2)*e+a.hr
  have h₁ : A*h^2≤4*R := by
    have h₂ : A≤A*h^2 := le_mul_of_one_le_right ha.le (by nlinarith)
    have h₃ := a.large
    have h₄ := neg_le_abs M
    rw [a.hr]
    omega
  have h₂ := mul_le_mul_of_nonneg_right h₁ (show 0≤A*v^2 by positivity)
  have h₃ : A*h*v≤2*u := by
    apply le_of_pow_le_pow_left₀ (show (2:ℕ)≠0 by decide) (by positivity)
    nlinarith only [h₂,e]
  have h₄ : u+A*h*v≤3*u := by omega
  exact (a.gap bad c hg k bound).trans_le
    (mul_le_mul_of_nonneg_right h₄ (by unfold scale;positivity))

#print axioms Data.companion
#print axioms Data.small_iff
#print axioms Data.unit_gap

end ThreeCubesResearch.GRGap
