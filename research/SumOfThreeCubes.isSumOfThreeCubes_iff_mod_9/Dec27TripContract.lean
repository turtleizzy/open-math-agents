import Dec27TripNegative

/-! Explicit finite bounds in the large negative range, including split primes. -/
namespace ThreeCubesResearch.NormPell.Trip
namespace Return

variable {n S W : ℤ} {a s w : ℚ} (r : Contact n a s w S W)
include r

theorem Contact.contract (he : a^3+(n:ℚ)<0) :
    0 < (S:ℚ) ∧ (S:ℚ) < s := by
  have hn : 0<(n:ℚ) := by exact_mod_cast r.level
  have hs := r.pair
  have hw := r.diff
  have ha : 0 < (n:ℚ)-a^3 := by linarith only [he,hn]
  have hc : 0 < 5*n-4*a^3 := by linarith only [he,hn]
  have hd : 0 < denom (n:ℚ) a s w := by unfold denom;positivity
  have h : 0 < s := by
    refine pos_of_mul_pos_left ?_ (show 0 ≤ s^2+3*w^2 by positivity)
    rw [←r.source]
    positivity
  constructor
  · refine pos_of_mul_pos_left ?_ hd.le
    rw [r.add]
    unfold sumNum
    positivity
  refine lt_of_mul_lt_mul_right ?_ hd.le
  rw [r.add]
  unfold denom sumNum
  have hj := neg_pos.mpr he
  linarith only [show 0 < s*(-(a^3+n))*w^2 by positivity]

theorem Contact.negative_size (he : a^3+(n:ℚ)<0) :
    (a.den:ℤ)^3 < 24*n^4 ∧ -a.num^3 < 24*n^5 ∧
      w.num^2 < 144*n^6 ∧ (w.den:ℤ)^2 < 4608*n^10 := by
  obtain ⟨hf,ha,hg,hk⟩ := r.negative he
  obtain ⟨hp,hs⟩ := r.contract he
  have hn := r.level
  have hd := a.den_pos
  have hS : 0 < S := by exact_mod_cast hp
  have hu : S^3*(a.den:ℤ)^3 < 4*(n*(a.den:ℤ)^3-a.num^3) := by
    suffices (S:ℚ)^3*(a.den:ℚ)^3 < 4*(n*(a.den:ℚ)^3-(a.num:ℚ)^3) by
      exact_mod_cast this
    rw [←Rat.mul_den_eq_num]
    have hsp := hp.trans hs
    have v : (S:ℚ)^3 < 4*((n:ℚ)-a^3) := by
      linarith only [r.source,pow_lt_pow_left₀ hs hp.le (by decide : 3≠0),
        show 0 ≤ s*w^2 by positivity]
    linarith only [mul_lt_mul_of_pos_right v (show 0 < (a.den:ℚ)^3 by positivity)]
  have hh : S < 192*n^5 := by
    have u := le_self_pow₀ (show 1 ≤ S from hS) (by decide : 3≠0)
    have b := le_mul_of_one_le_right (show 0≤S^3 by positivity)
      (one_le_pow₀ (show (1:ℤ) ≤ a.den by omega) (n:=3))
    linarith only [u,b,hu,hf,ha]
  refine ⟨?_,ha,?_,?_⟩
  · refine lt_of_mul_lt_mul_left ?_ hn.le
    linarith only [hf,ha]
  · linarith only [hg,mul_lt_mul_of_pos_left hf hn,mul_lt_mul_of_pos_left ha hn]
  · rw [abs_of_neg (by linarith only [hf] : a.num^3+n*(a.den:ℤ)^3<0),
      abs_of_pos hS] at hk
    have j : -(a.num^3+n*(a.den:ℤ)^3)<24*n^5 := by
      linarith only [ha,show 0 < n*(a.den:ℤ)^3 by positivity]
    linarith only [hk,mul_lt_mul_of_pos_right j hS,
      mul_lt_mul_of_pos_left hh (show 0<n^5 by positivity)]

#print axioms Contact.negative_size

end Return
end ThreeCubesResearch.NormPell.Trip
