import Dec30IXCrossProduct

/-! Two different pairs cannot have products in the same integral cube class. -/
namespace ThreeCubesResearch.IX.Cross

set_option maxHeartbeats 600000

variable {r N : ℤ}

private theorem cube_gap (d a b : ℤ) (hd : 0 < d) (ha : 0 < a) (hab : a < b) :
    (d*a^3)^2 ≤ (d*b^3-d*a^3)^3 ∧ 0 ≤ d*b^3-d*a^3 := by
  have hab' := pow_le_pow_left₀ (show 0 ≤ a+1 by omega) (show a+1 ≤ b by omega) 3
  have h1 : a^2 ≤ b^3-a^3 := by nlinarith
  have h2 : d*a^2 ≤ d*b^3-d*a^3 := by
    nlinarith only [mul_le_mul_of_nonneg_left h1 hd.le]
  have h3 : 0 ≤ d*a^2 := by positivity
  refine ⟨?_,h3.trans h2⟩
  calc
    (d*a^3)^2 ≤ (d*a^2)^3 := by
      nlinarith only [mul_nonneg (show 0 ≤ d-1 by omega)
        (show 0 ≤ d^2*a^6 by positivity)]
    _ ≤ _ := pow_le_pow_left₀ h3 h2 _

private theorem cube_exclusion (d a b : ℤ) (hd : 0 < d) (ha : 0 < a) (hab : a < b)
    (hn : 0 < N) (hr : N^3 < r) (h1 : r^4 < d*a^3)
    (h2 : d*b^3-d*a^3 ≤ N*r^2) : False := by
  obtain ⟨h3,h4⟩ := cube_gap d a b hd ha hab
  have hp : 0 < r := lt_trans (by positivity) hr
  have hg : N^3 < r^2 := by nlinarith
  have : (r^4)^2 < (r^4)^2 := by
    calc
      _ ≤ (d*a^3)^2 := pow_le_pow_left₀ (by positivity) h1.le _
      _ ≤ (d*b^3-d*a^3)^3 := h3
      _ ≤ (N*r^2)^3 := pow_le_pow_left₀ h4 h2 _
      _ < (r^4)^2 := by
        nlinarith only [mul_lt_mul_of_pos_right hg (show 0 < r^6 by positivity)]
  exact lt_irrefl _ this

theorem no_repeated_multiplier (u v : Move) (hu : u.limit ≤ N) (hv : v.limit ≤ N)
    (hr : N^3 < r) (ht : 2*N < r^2) (d a b : ℤ) (hd : 0 < d)
    (ha : 0 < a) (hb : 0 < b)
    (pa : u.product r = d*a^3) (pb : v.product r = d*b^3) : u = v := by
  obtain ⟨g1,g2,g3⟩ := u.interval hu ht
  obtain ⟨h1,h2,h3⟩ := v.interval hv ht
  have hp : 0 < N := lt_of_lt_of_le (by norm_num) (u.bounds hu).1
  rcases lt_trichotomy a b with h|h|h
  · exact (cube_exclusion d a b hd ha h hp hr (pa ▸ g1) (by omega)).elim
  · apply product_injective u v hu hv ht
    rw [pa,pb,h]
  · exact (cube_exclusion d b a hd hb h hp hr (pb ▸ h1) (by omega)).elim

#print axioms no_repeated_multiplier

end ThreeCubesResearch.IX.Cross
