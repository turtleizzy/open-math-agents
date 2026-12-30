import Dec30IXResSlope

/-! Normalized slopes, rational multiplicities and the cost up to weight two. -/
namespace ThreeCubesResearch.IX.Res

theorem rise_limits {i d s t u v S T : ℝ}
    (hi : 0 ≤ i) (hd : 0 ≤ d) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu' : u ≤ 1/4 - 17*i/4 - d/2)
    (hv' : v ≤ 1/4 - 13*i/4 - d/2)
    (hov : 3-i ≤ s+t) (htie : s+u=t+v-i)
    (hS : s+6/7*(3-i-t) ≤ S) (hT : t+6/7*(3-i-s) ≤ T) :
    i ≤ 1/17 ∧ d ≤ 1/2 ∧
    143/56+13*d/28 ≤ S ∧ 143/56+13*d/28 ≤ T ∧
    39/7-13*i/7 ≤ S+T := by
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem slope_ranges {x i c d h r g g' α ρ M N a b : ℝ}
    (hi : 0 ≤ i) (hd : 0 ≤ d) (hh : i ≤ h)
    (ha : a = (3-x)/2) (hb : b = (3+x)/2)
    (hr : 0 ≤ r) (hM : M = 2+2*x-d+r) (hN : N=M+x+h)
    (hg : N - (1-x-4*i) ≤ g) (hg' : M - (1+x+2*i) ≤ g')
    (hα : g ≤ α) (he : α+ρ ≤ 1+x-d+b)
    (hρ : 3*(1-x)/4+3*i+d/2 ≤ ρ)
    (hc : 4*i ≤ c) :
    x ≤ 3/7 ∧ N ≤ 2*b ∧ 2 ≤ 2*(a-i)+g-N ∧
    2-2*i ≤ 2*b+g'-M ∧ 0 ≤ c := by
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem upper_cost {x a b c d h : ℝ}
    (ha : a = (3-x)/2) (hb : b = (3+x)/2)
    (ha' : 0 ≤ a) (hb' : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hh : 0 ≤ h) :
    a*(1+x-d+b)+b*(1-x-c) ≤ 21/4 ∧
    a*(1+x-d)+b*(1-x-c+a-h) ≤ 21/4 := by
  have h : a*(1+x-d+b)+b*(1-x-c) = 21/4 - 5*x^2/4 - a*d-b*c := by
    rw [ha,hb]
    ring
  have h' : a*(1+x-d+b)+b*(1-x-c) ≤ 21/4 := by
    linarith only [h, sq_nonneg x, mul_nonneg ha' hd, mul_nonneg hb' hc]
  exact ⟨h',by linarith only [h', mul_nonneg hb' hh]⟩

theorem cross_factors {k k' S T x i r r' : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 3/7) (hi : i ≤ 1/17)
    (hk : 2*k ≤ 21/4) (hk' : 2*k' ≤ 21/4)
    (hS : 143/56 ≤ S) (hT : 143/56 ≤ T)
    (hr : 0 ≤ r) (hr' : 0 ≤ r')
    (he : r ≤ k+1-S) (he' : r' ≤ k'+1-T) :
    0 ≤ k ∧ 0 ≤ k' ∧ k+1-S ≤ 15/14 ∧ k'+1-T ≤ 15/14 ∧
    r < (3-x)/2 ∧ r' < (3+x)/2-i := by
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- The two possible losses before weight two have small total. -/
theorem first_loss {x i d S T A B : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 3/7) (hi : 0 ≤ i) (hi' : i ≤ 1/17)
    (hd : 0 ≤ d) (hd' : d ≤ 1/2)
    (hS : 143/56+13*d/28 ≤ S) (hT : 143/56+13*d/28 ≤ T)
    (hst : 39/7-13*i/7 ≤ S+T)
    (ha : A = max 0 (3+x-S)) (hb : B = max 0 (3-x-T)) :
    A+B ≤ 3/7+x+2*i+(1/2-d)/28 ∧ A+B ≤ 1 := by
  have h : A+B ≤ 3/7+x+2*i+(1/2-d)/28 := by
    rw [ha,hb]
    rcases le_total (0:ℝ) (3+x-S) with ha|ha <;>
      rcases le_total (0:ℝ) (3-x-T) with hb|hb
    · rw [max_eq_right ha,max_eq_right hb]
      linarith
    · rw [max_eq_right ha,max_eq_left hb]
      linarith
    · rw [max_eq_left ha,max_eq_right hb]
      linarith
    · rw [max_eq_left ha,max_eq_left hb]
      linarith
  exact ⟨h,by linarith only [h,hx',hi',hd]⟩

theorem first_loss_cost {x i d S T A B h : ℝ}
    (hx : 0 ≤ x) (hh : 0 ≤ h)
    (ha : A = max 0 (3+x-S)) (hb : B = max 0 (3-x-T))
    (h0 : A+B ≤ 3/7+x+2*i+(1/2-d)/28) (h1 : A+B ≤ 1) :
    A/2*(S+x) + B/2*(T-x-h) ≤ 117/196 + 16*x/7 + 18*i/7 + 9*(1/2-d)/196 := by
  have ha' : A*(S+x) = (3+2*x-A)*A := by
    rw [ha]
    rcases le_total (0:ℝ) (3+x-S) with h|h
    · rw [max_eq_right h]
      ring
    rw [max_eq_left h]
    ring
  have hb' : B*(T-x-h) = (3-2*x-h-B)*B := by
    rw [hb]
    rcases le_total (0:ℝ) (3-x-T) with h'|h'
    · rw [max_eq_right h']
      ring
    rw [max_eq_left h']
    ring
  have hb0 : 0 ≤ B := hb.symm ▸ le_max_left _ _
  linarith only [ha',hb',h0, mul_le_mul_of_nonneg_left h1 hx,
    mul_nonneg hx hb0, mul_nonneg hh hb0, sq_nonneg (A-B), sq_nonneg (A+B-3/7)]

#print axioms rise_limits
#print axioms slope_ranges
#print axioms upper_cost
#print axioms cross_factors
#print axioms first_loss
#print axioms first_loss_cost

end ThreeCubesResearch.IX.Res
