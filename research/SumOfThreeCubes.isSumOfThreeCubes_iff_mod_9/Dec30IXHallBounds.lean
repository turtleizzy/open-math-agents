import Dec30IXHallForm

/-! Size bounds for the height and displacement. -/
namespace ThreeCubesResearch.IX.Hall

set_option maxHeartbeats 1200000

variable {n b w t x H j : ℤ}

private theorem P_lower (ht : 20 ≤ t) : t^12 ≤ P t := by
  have t0 : 0 < t := by omega
  have h : 0 ≤ (t-6)*t^11 + (24*t-38)*t^9 + (78*t-48)*t^7 +
      60*t^6 + (72*t-30)*t^4 + 120*t^3 + 27*t^2 + 9*t + 29 := by
    have a : 0 ≤ t-6 := by omega
    have b : 0 ≤ 24*t-38 := by omega
    have c : 0 ≤ 78*t-48 := by omega
    have d : 0 ≤ 72*t-30 := by omega
    positivity
  unfold P
  linarith only [h]

private theorem f_bounds (ht : 20 ≤ t) : t^5 ≤ f t ∧ f t ≤ 10*t^5 := by
  have t0 : 0 < t := by omega
  have h : 0 ≤ (3*t-5)*t^4 + (18*t-3)*t^2 + 14*t + 31 := by
    have a : 0 ≤ 3*t-5 := by omega
    have b : 0 ≤ 18*t-3 := by omega
    positivity
  have g : 0 ≤ (6*t^2-18)*t^3 + 5*t^4 + 3*t^2-14*t-31 := by
    have a : 0 ≤ 6*t^2-18 := by nlinarith
    have b : 0 ≤ 3*t^2-14*t-31 := by nlinarith
    linarith only [b, mul_nonneg a (pow_nonneg t0.le 3), show 0 ≤ t^4 by positivity]
  unfold f
  constructor <;> linarith

theorem mono {v : ℤ} (hv : 0 < v) {k : ℕ} (hk : 1 ≤ k) : v ≤ v^k := by
  exact (pow_one v).symm.trans_le (pow_le_pow_right₀ (by omega) hk)

structure Bounds (n b w t : ℤ) : Prop where
  small : 20 ≤ b
  target : |4*n| ≤ b
  lower : b ≤ w
  window : w^2 ≤ t

theorem Bounds.height (u : Bounds n b w t) (h : Row n b w t x H j) :
    b^3*t^12 ≤ 9*w*H ∧ b^6*t^5 ≤ 12*w^2*j ∧ w^2*j ≤ b^6*t^5 := by
  have hb : 20 ≤ b := u.small
  have hl := u.lower
  have hq := u.window
  have bp : 0 < b := by omega
  have wp : 0 < w := by omega
  have wt : w ≤ t := (mono wp (by decide : 1 ≤ 2)).trans hq
  have ht : 20 ≤ t := by omega
  have h₁ := P_lower ht
  have h₂ := f_bounds ht
  have h₃ : |4*n| ≤ w^6 := u.target.trans (hl.trans (mono wp (by decide)))
  have h₄ : w^6 ≤ b^6*t^5 := by
    calc
      w^6 = (w^2)^3 := by ring
      _ ≤ t^3 := by gcongr
      _ ≤ t^5 := pow_le_pow_right₀ (by omega) (by decide)
      _ ≤ b^6*t^5 := le_mul_of_one_le_left (by positivity)
        (show 1 ≤ b^6 by exact one_le_pow₀ (by omega))
  have h₅ := le_abs_self (4*n)
  have h₆ := neg_le_abs (4*n)
  have b6 : 0 < b^6 := by positivity
  have h₇ := mul_le_mul_of_nonneg_left h₂.1 b6.le
  have h₈ := mul_le_mul_of_nonneg_left h₂.2 b6.le
  refine ⟨?_,?_,?_⟩
  · rw [h.diff]; gcongr
  · linarith only [h₃,h₅,h₇,h.shift]
  · linarith only [h₃,h₄,h₆,h₈,h.shift]

#print axioms Bounds.height

end ThreeCubesResearch.IX.Hall
