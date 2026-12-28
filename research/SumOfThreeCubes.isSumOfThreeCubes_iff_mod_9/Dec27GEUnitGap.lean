import Dec27GEUnitHeight

/-! Noncube small norms have absolute value at least 256 in this window. -/
namespace ThreeCubesResearch.Dec27GE.Units

variable {a b K m s t x y z : ℤ}

theorem short_gap (ha : 1≤a) (hb : 1≤b) (hk : 16≤K)
    (hs : 6*|s|≤K*(a+b)) (hn : F a b K s t=m)
    (hc : ¬∃ w : ℤ, w^3=m) : K≤|m| := by
  have h₀ : t≠0 ∧ t-a*s≠0 ∧ t+b*s≠0 := by
    unfold F at hn
    refine ⟨?_,?_,?_⟩ <;> intro e <;> apply hc <;> exact ⟨s,by simpa only
      [e,mul_zero,zero_mul,add_zero] using hn⟩
  obtain ⟨ht,hv,hw⟩ := h₀
  have h₁ : K*|t| * |t-a*s| * |t+b*s|≤|m|+|s|^3 := by
    have e := abs_sub m (s^3)
    have eq : m-s^3=K*t*(t-a*s)*(t+b*s) := by rw [←hn]; unfold F; ring
    rwa [eq,abs_mul,abs_mul,abs_mul,abs_pow,abs_of_nonneg (show 0≤K by omega)] at e
  have h₂ := (norm_bounds ha hb hk ht hv hw hs hn).2
  have h₃ : |s|^2≤2*(|t| * |t-a*s| * |t+b*s|) := by
    linarith only [gap_prod ha hb ht hv hw,
      mul_le_mul_of_nonneg_right (show 1≤a*b by nlinarith) (sq_nonneg |s|)]
  have l : 1≤|t| := by have := abs_pos.mpr ht; omega
  have l' : 1≤|t-a*s| := by have := abs_pos.mpr hv; omega
  have l'' : 1≤|t+b*s| := by have := abs_pos.mpr hw; omega
  by_contra h
  have h₄ : |t| * |t-a*s| * |t+b*s|<3 := by
    apply lt_of_mul_lt_mul_left _ (show 0≤K by omega)
    linarith only [h,h₂]
  have hu : |s|≤2 := by
    have h₅ : |t| * |t-a*s| * |t+b*s|≤2 := by omega
    nlinarith
  by_cases sz : s=0
  · rw [sz,abs_zero,zero_pow (by decide),add_zero] at h₁
    have h₅ : 1≤|t| * |t-a*0| * |t+b*0| := by
      simp only [mul_zero,sub_zero,add_zero]
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le l l) l
    linarith only [h,h₁,mul_le_mul_of_nonneg_left h₅ (show 0≤K by omega)]
  have h₅ : 2≤|t| * |t-a*s| * |t+b*s| := by
    by_contra h'
    have h₆ : |t| * |t-a*s|≤1 := by nlinarith
    have h₇ : |t+b*s|≤1 := by
      have h₆' : |t| * |t-a*s|=1 := le_antisymm h₆ (one_le_mul_of_one_le_of_one_le l l')
      rw [h₆',one_mul] at h'
      omega
    have h₈ : |t|≤1 ∧ |t-a*s|≤1 := by constructor <;> nlinarith
    have hu' : a*s≠0 := mul_ne_zero (by omega) sz
    have hv' : b*s≠0 := mul_ne_zero (by omega) sz
    have hw' : a*s+b*s≠0 := by
      rw [←add_mul]
      exact mul_ne_zero (by omega) sz
    have he := abs_le.mp h₇
    have he' := abs_le.mp h₈.1
    have he'' := abs_le.mp h₈.2
    omega
  have h₆ : |s|^3≤2^3 := by gcongr
  linarith only [h,h₁,hk,h₆,mul_le_mul_of_nonneg_left h₅ (show 0≤K by omega)]

theorem noncube_gap (ha : 1≤a) (hb : 1≤b) (hk : 16≤K)
    (small : 256*|m|≤K^2) (hn : N a b K x y z=m)
    (hc : ¬∃ w : ℤ, w^3=m) : 256≤K ∧ K≤|m| := by
  have hm : m≠0 := fun e => hc ⟨0,by simp [e]⟩
  obtain ⟨s,t,hf,h⟩ := short ha hb hk hm small hn
  have h₁ := short_gap ha hb hk h hf hc
  exact ⟨by nlinarith,h₁⟩

end ThreeCubesResearch.Dec27GE.Units
#print axioms ThreeCubesResearch.Dec27GE.Units.short_gap
#print axioms ThreeCubesResearch.Dec27GE.Units.noncube_gap
