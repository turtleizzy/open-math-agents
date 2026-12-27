import Dec27RayCut

/-! The range between two rational slopes is strictly inside the band for large sums. -/
namespace ThreeCubesResearch.RayConic

variable {n q S h : ℤ}

theorem height (hb : 64*|n|+4 < q) (hlo : (1:ℝ)/4 < (S:ℝ)/q^2)
    (hhi : (S:ℝ)/q^2 < 1/3) (hc : IsCoprime (q^2) 6)
    (he : n-(S-q^2)^3=q^2*h) : Band n (q^2) (S-q^2) q h := by
  have hq : 4 ≤ q := by linarith only [hb,abs_nonneg n]
  have hp : 0 < q := by omega
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hp
  have hl : q^2 < 4*S := by
    have h' := (div_lt_div_iff₀ (by norm_num : (0:ℝ)<4) (sq_pos_of_pos hq')).mp hlo
    exact_mod_cast (show (q:ℝ)^2 < 4*(S:ℝ) by linarith only [h'])
  have hu : 3*S < q^2 := by
    have h' := (div_lt_div_iff₀ (sq_pos_of_pos hq') (by norm_num : (0:ℝ)<3)).mp hhi
    exact_mod_cast (show 3*(S:ℝ) < (q:ℝ)^2 by linarith only [h'])
  have hh : 64*|n| ≤ (q^2)^3 := by
    rw [←pow_mul]
    exact le_trans (by omega : 64*|n| ≤ q)
      (by simpa using pow_le_pow_right₀ (show 1 ≤ q by omega) (by decide : 1 ≤ 2*3))
  have hpos := sq_pos_of_pos hp
  have hu' := pow_le_pow_left₀ (show 0 ≤ 2*q^2 by positivity)
    (show 2*q^2 ≤ 3*(q^2-S) by omega) 3
  have hl' := pow_le_pow_left₀ (show 0 ≤ 4*(q^2-S) by omega)
    (show 4*(q^2-S) ≤ 3*q^2 by omega) 3
  refine ⟨hq,rfl,hc,he,?_,?_⟩
  · apply le_of_mul_le_mul_left _ hpos
    linarith only [he,hh,hu',neg_le_abs n,show 0 < q^6 by positivity]
  · apply le_of_mul_le_mul_left _ hpos
    linarith only [he,hh,hl',le_abs_self n,show 0 < q^6 by positivity]

#print axioms height
end ThreeCubesResearch.RayConic
