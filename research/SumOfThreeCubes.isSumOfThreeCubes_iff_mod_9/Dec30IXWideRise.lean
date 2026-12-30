import Mathlib

/-! Varying the weight to force both endpoint gains. -/
namespace ThreeCubesResearch.IX.WideRise

variable {z d W r Q i x s t v u ρ B a b Δ D G A C X Y : ℝ}

/-- The minimum of the two relative improvements never stops below r. -/
theorem move_both
    (hr' : r < 1) (hQ : 0 ≤ Q)
    (hA : 0 < A) (hC : 0 < C) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hd : D+X+Y ≤ Δ)
    (hlo : ∀ j : ℝ, 0 < j → j ≤ r →
      min (j*A) (Δ-Q*j/(1-j)) ≤ X ∧ min (j*C) (Δ-Q*j/(1-j)) ≤ Y)
    (hgap : ∀ j : ℝ, 0 ≤ j → j < r →
      Q*j < (1-j)*(D+j*A) ∧ Q*j < (1-j)*(D+j*C)) :
    r*A ≤ X ∧ r*C ≤ Y := by
  let j := min (X/A) (Y/C)
  have hj : 0 ≤ j := le_min (div_nonneg hX hA.le) (div_nonneg hY hC.le)
  have h1 := (le_div_iff₀ hA).mp (show j ≤ X/A from min_le_left _ _)
  have h2 := (le_div_iff₀ hC).mp (show j ≤ Y/C from min_le_right _ _)
  rcases le_or_gt r j with h|h
  · exact ⟨(mul_le_mul_of_nonneg_right h hA.le).trans h1,
           (mul_le_mul_of_nonneg_right h hC.le).trans h2⟩
  let F := min (D+X) (D+Y)
  have hF : Q*j < (1-j)*F := by
    obtain ⟨h3,h4⟩ := hgap j hj h
    have hj' : 0 ≤ 1-j := by linarith only [h,hr']
    rcases le_total (D+X) (D+Y) with h5|h5
    · dsimp only [F]
      rw [min_eq_left h5]
      linarith only [h3,mul_le_mul_of_nonneg_left h1 hj']
    dsimp only [F]
    rw [min_eq_right h5]
    linarith only [h4,mul_le_mul_of_nonneg_left h2 hj']
  have hFp : 0 < F := pos_of_mul_pos_right
    ((mul_nonneg hQ hj).trans_lt hF) (by linarith only [h, hr'])
  have hsum : 0 < F+Q := add_pos_of_pos_of_nonneg hFp hQ
  have hB := (lt_div_iff₀ hsum).mpr (show j*(F+Q) < F from by linarith only [hF])
  obtain ⟨j',hh,hh'⟩ := exists_between (lt_min h hB)
  obtain ⟨h3,h4⟩ := lt_min_iff.mp hh'
  obtain ⟨hl,hr⟩ := hlo j' (hj.trans_lt hh) h3.le
  have hp : Q*j'/(1-j') < F := by
    rw [div_lt_iff₀ (by linarith only [h3,hr'] : 0 < 1-j')]
    linarith only [(lt_div_iff₀ hsum).mp h4]
  have hp' : Q*j'/(1-j') < D+X := hp.trans_le (min_le_left _ _)
  have hp'' : Q*j'/(1-j') < D+Y := hp.trans_le (min_le_right _ _)
  exfalso
  rcases min_lt_iff.mp hh with h5|h5
  · exact (lt_irrefl X) ((lt_min ((div_lt_iff₀ hA).mp h5)
      (by linarith only [hp'',hd])).trans_le hl)
  exact (lt_irrefl Y) ((lt_min ((div_lt_iff₀ hC).mp h5)
    (by linarith only [hp',hd])).trans_le hr)

theorem gap
    (hz : 0 ≤ z) (hW : W=3-z) (hd : 0 ≤ d)
    (hi : 0 ≤ i) (hG : G=3-i) (hD : D=(s+t-u-v-i)/2+W-3)
    (hr : r ≤ 31*z/40+d/4) (hr' : r < 1)
    (hQ : Q ≤ 5*W/4-9/4-13*i/4-d/2)
    (hu : u+i ≤ Q) (hv : v ≤ Q) (hs : G ≤ s+t) (ht : s+u=t+v-i)
    (j : ℝ) (hj : 0 ≤ j) (hj' : j < r) :
    Q*j < (1-j)*(D+j*(G-t)) ∧ Q*j < (1-j)*(D+j*(G-s)) := by
  have h1 : 0 < 1-j := by linarith only [hj',hr']
  have h2 : 0 < z/4+z*j+d/2-3*j^2/2 := by
    linarith only [hz,hd,hj,hj',hr,mul_le_mul_of_nonneg_left (hj'.le.trans hr) hj,
      mul_nonneg hz h1.le, mul_nonneg hd h1.le]
  have h3 : Q*j < (1-j)*(W-3+(1+j)*G/2-Q) := by
    rw [hG]
    rw [hW] at hQ ⊢
    linarith only [h2,hi,hQ,mul_nonneg (sq_nonneg j) hi]
  have h4 : W-3+(1+j)*G/2-Q ≤ D+j*(G-t) := by
    rw [hD]
    linarith only [mul_le_mul_of_nonneg_left hs h1.le,
      mul_le_mul_of_nonneg_left hu (add_nonneg zero_le_one hj),
      mul_le_mul_of_nonneg_left hv h1.le,congrArg (fun t : ℝ => j*t) ht]
  have h5 : W-3+(1+j)*G/2-Q ≤ D+j*(G-s) := by
    rw [hD]
    linarith only [mul_le_mul_of_nonneg_left hs h1.le,
      mul_le_mul_of_nonneg_left hv (add_nonneg zero_le_one hj),
      mul_le_mul_of_nonneg_left hu h1.le,congrArg (fun t : ℝ => j*t) ht]
  exact ⟨h3.trans_le (mul_le_mul_of_nonneg_left h4 h1.le),
    h3.trans_le (mul_le_mul_of_nonneg_left h5 h1.le)⟩

theorem gains
    (hz : 0 ≤ z) (hW : W=3-z) (hd : 0 ≤ d)
    (hi : 0 ≤ i) (hG : G=3-i) (hD : D=(s+t-u-v-i)/2+W-3)
    (hr : r ≤ 31*z/40+d/4) (hr' : r < 1)
    (hQ : Q ≤ 5*W/4-9/4-13*i/4-d/2)
    (hu : u+i ≤ Q) (hv : v ≤ Q) (hv' : 0 ≤ v)
    (hs : G ≤ s+t) (ht : s+u=t+v-i)
    (hS : s < G) (hT : t < G)
    (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hΔ : D+X+Y ≤ Δ)
    (hlo : ∀ j : ℝ, 0 < j → j ≤ r →
      min (j*(G-t)) (Δ-i*j-u*j/(1-j)) ≤ X ∧
      min (j*(G-s)) (Δ-v*j/(1-j)) ≤ Y) :
    r*(G-t) ≤ X ∧ r*(G-s) ≤ Y := by
  apply move_both hr' (hv'.trans hv) (sub_pos.mpr hT) (sub_pos.mpr hS)
    hX hY hΔ _ (gap hz hW hd hi hG hD hr hr' hQ hu hv hs ht)
  intro j hj hj'
  obtain ⟨ha,hb⟩ := hlo j hj hj'
  have hp : 0 < 1-j := by linarith only [hj',hr']
  have hq : i*j+u*j/(1-j) ≤ Q*j/(1-j) := by
    rw [← le_sub_iff_add_le, ← sub_div, le_div_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_right hu hj.le,mul_nonneg hi (sq_nonneg j)]
  have hq' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hv hj.le) hp.le
  exact ⟨(min_le_min le_rfl (by linarith only [hq] : Δ-Q*j/(1-j) ≤ Δ-i*j-u*j/(1-j))).trans ha,
    (min_le_min le_rfl (sub_le_sub_left hq' Δ)).trans hb⟩

#print axioms move_both
#print axioms gap
#print axioms gains

end ThreeCubesResearch.IX.WideRise
