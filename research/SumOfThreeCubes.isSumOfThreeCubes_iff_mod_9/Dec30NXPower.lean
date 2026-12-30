import Dec30NXNear

/-! Eliminate the auxiliary denominator from the displacement inequality. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace SplitShift
variable {n g K M B σ x c H j Z : ℤ}

theorem Estimates.short (h : Estimates g K B σ x c H j) (hg : 0 < g)
    (hk : 0 < K) (hb : 0 < B) (hs : σ^2=1) (hz : 72*g^4*Z < B) :
    Z < H ∧ 0 < c ∧ 0 < σ*j ∧
      |j|^13 ≤ 8^13*72^5*K^20*H^5 := by
  obtain ⟨⟨cl,_⟩,_,⟨hl,_⟩,jl,ju⟩ := h
  have p1 : 0 < 2*g*c := by
    rw [mul_assoc]
    exact lt_of_lt_of_le (by positivity) cl
  have p2 : 0 < 48*g^2*(σ*j) := by
    rw [mul_assoc]
    exact lt_of_lt_of_le (by positivity) jl
  have pp := pos_of_mul_pos_right p2 (by positivity)
  have e : |j| = σ*j := by
    rcases Bounds.sign_cases hs with rfl|rfl
    · rw [one_mul] at pp ⊢
      exact abs_of_pos pp
    rw [neg_one_mul] at pp ⊢
    exact abs_of_neg (by omega)
  have bh : B ≤ K^9*B^26 := by
    calc
      B = K^0*B^1 := by ring
      _ ≤ _ := by
        have h1 : 1 ≤ B := hb
        have h2 : 1 ≤ K := hk
        gcongr <;> decide
  have hZ : Z < H := by
    apply lt_of_mul_lt_mul_left _ (show (0:ℤ) ≤ 72*g^4 by positivity)
    linarith only [hz,bh,hl]
  refine ⟨hZ,pos_of_mul_pos_right p1 (by positivity),pp,?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < g^26 by positivity)
  have ph : 0 ≤ H := by
    have hh : 0 < (72*g^4)*H := by
      rw [mul_assoc]; exact lt_of_lt_of_le (by positivity) hl
    exact (pos_of_mul_pos_right hh (by positivity)).le
  calc
    g^26 * |j|^13 = (g^2*(σ*j))^13 := by rw [e];ring
    _ ≤ (8*(K^5*B^10))^13 := pow_le_pow_left₀ (mul_nonneg (sq_nonneg g) pp.le) ju _
    _ = 8^13*K^20*(K^9*B^26)^5 := by ring
    _ ≤ 8^13*K^20*(72*(g^4*H))^5 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hl _) (by positivity)
    _ = g^20*(8^13*72^5*K^20*H^5) := by ring
    _ ≤ g^26*(8^13*72^5*K^20*H^5) := by
      have h1 : 1 ≤ g := hg
      gcongr
      decide

#print axioms Estimates.short
end SplitShift

end ThreeCubesResearch.NX
