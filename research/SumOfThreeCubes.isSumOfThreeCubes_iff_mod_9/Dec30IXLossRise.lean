import Mathlib

/-! A two-sided estimate throughout an interval of weights. -/
namespace ThreeCubesResearch.IX.LossRise

open Filter Topology

variable {z d W r Q i x s t v u ρ B a b Δ D G A C X Y p q k j₀ : ℝ}

/-- The lower endpoints in the two estimates have different penalties. -/
theorem move_both {P R : ℝ → ℝ}
    (hA : 0 < A) (hC : 0 < C) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hd : D+X+Y ≤ Δ)
    (hlo : ∀ j : ℝ, 0 < j → j ≤ r →
      min (j*A) (Δ-P j) ≤ X ∧ min (j*C) (Δ-R j) ≤ Y)
    (hgap : ∀ j : ℝ, 0 ≤ j → j < r →
      P j < D+j*C ∧ R j < D+j*A ∧ ContinuousAt P j ∧ ContinuousAt R j) :
    r*A ≤ X ∧ r*C ≤ Y := by
  let j := min (X/A) (Y/C)
  have hj : 0 ≤ j := le_min (div_nonneg hX hA.le) (div_nonneg hY hC.le)
  have h1 := (le_div_iff₀ hA).mp (show j ≤ X/A from min_le_left _ _)
  have h2 := (le_div_iff₀ hC).mp (show j ≤ Y/C from min_le_right _ _)
  rcases le_or_gt r j with h|h
  · exact ⟨(mul_le_mul_of_nonneg_right h hA.le).trans h1,
           (mul_le_mul_of_nonneg_right h hC.le).trans h2⟩
  obtain ⟨hp,hq,hc,hc'⟩ := hgap j hj h
  have hp' : P j < D+Y := hp.trans_le (by linarith only [h2])
  have hq' : R j < D+X := hq.trans_le (by linarith only [h1])
  have hh : ∀ᶠ j' in 𝓝[>] j, j < j' ∧ j' < r ∧ P j' < D+Y ∧ R j' < D+X := by
    filter_upwards [Ioo_mem_nhdsGT h,hc.continuousWithinAt.tendsto.eventually_lt_const hp',
      hc'.continuousWithinAt.tendsto.eventually_lt_const hq'] with _ hf hu hv
    exact ⟨hf.1,hf.2,hu,hv⟩
  obtain ⟨j',hh,hh',h3,h4⟩ := hh.exists
  obtain ⟨hl,hr⟩ := hlo j' (hj.trans_lt hh) hh'.le
  exfalso
  rcases min_lt_iff.mp hh with h5|h5
  · exact (lt_irrefl X) ((lt_min ((div_lt_iff₀ hA).mp h5)
      (by linarith only [h3,hd])).trans_le hl)
  exact (lt_irrefl Y) ((lt_min ((div_lt_iff₀ hC).mp h5)
    (by linarith only [h4,hd])).trans_le hr)

theorem gap (hi : 0 ≤ i) (hG : G=3-i)
    (hD : D=(s+t)/2-q+z-1)
    (hp : p=q+i/2) (hq : q=(u+v+i)/2)
    (hj0 : j₀=(v-u-i)/2) (hk : |j₀| ≤ k)
    (hs : G ≤ s+t) (ht : s-t=2*j₀)
    (hr : 0 < r) (hr' : r < 1)
    (h0 : p < 1/2+z)
    (hend : p+k*r^2 < (1-r)*(1/2+z+3*r/2))
    (j : ℝ) (hj : 0 ≤ j) (hj' : j < r) :
    i*j+u*j/(1-j) < D+j*(G-s) ∧ v*j/(1-j) < D+j*(G-t) := by
  have hh := abs_nonneg j₀ |>.trans hk
  have h1 : 0 < 1-j := by linarith only [hj',hr']
  have h2 : p+k*j^2 < (1-j)*(1/2+z+3*j/2) := by
    apply lt_of_mul_lt_mul_left _ hr.le
    linarith only [mul_lt_mul_of_pos_left h0 (sub_pos.mpr hj'),
      mul_le_mul_of_nonneg_left hend.le hj,
      mul_nonneg (mul_nonneg (mul_nonneg hr.le hj) (sub_nonneg.mpr hj'.le)) (add_nonneg hh
        (by norm_num : (0:ℝ) ≤ 3/2))]
  have h3 := mul_le_mul_of_nonneg_left hs (sq_nonneg (1-j))
  have h4 : D=(s+t)/2-(u+v+i)/2+z-1 := by rw [hD,hq]
  have h5 : p=(u+v+i)/2+i/2 := by rw [hp,hq]
  rw [h5] at h2
  obtain ⟨hk1,hk2⟩ := abs_le.mp hk
  have hl : s=t+2*j₀ := by linarith only [ht]
  rw [h4,hG,hl,hj0]
  rw [hG,hl,hj0] at h3
  rw [hj0] at hk1 hk2
  constructor
  · rw [← lt_sub_iff_add_lt',div_lt_iff₀ h1]
    linarith only [h2,h3,mul_nonneg (sq_nonneg j) hi,
      mul_le_mul_of_nonneg_left hk1 (sq_nonneg j)]
  rw [div_lt_iff₀ h1]
  linarith only [h2,h3,mul_nonneg (sq_nonneg j) hi,
    mul_le_mul_of_nonneg_left hk2 (sq_nonneg j)]

theorem gains {s₀ t₀ S T : ℝ}
    (hi : 0 ≤ i) (hG : G=3-i) (hD : D=(s+t)/2-q+z-1)
    (hp : p=q+i/2) (hq : q=(u+v+i)/2)
    (hj0 : j₀=(v-u-i)/2) (hk : |j₀| ≤ k)
    (hs : G ≤ s+t) (ht : s-t=2*j₀)
    (hs' : s < G) (ht' : t < G)
    (hs0 : s₀=G/2+j₀) (ht0 : t₀=G/2-j₀)
    (hr : 0 < r) (hr' : r < 1)
    (h0 : p < 1/2+z)
    (hend : p+k*r^2 < (1-r)*(1/2+z+3*r/2))
    (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hS : X ≤ S-s) (hT : Y ≤ T-t)
    (hΔ : D+X+Y ≤ Δ)
    (hlo : ∀ j : ℝ, 0 < j → j ≤ r →
      min (j*(G-t)) (Δ-(i*j+u*j/(1-j))) ≤ X ∧
      min (j*(G-s)) (Δ-v*j/(1-j)) ≤ Y) :
    (1+r)*s₀ ≤ S ∧ (1+r)*t₀ ≤ T := by
  have hh : r*(G-t) ≤ X ∧ r*(G-s) ≤ Y := by
    apply move_both (P:=fun j => i*j+u*j/(1-j)) (R:=fun j => v*j/(1-j))
      (sub_pos.mpr ht') (sub_pos.mpr hs') hX hY hΔ hlo
    intro j hj hj'
    obtain ⟨h1,h2⟩ := gap hi hG hD hp hq hj0 hk hs ht hr hr' h0 hend j hj hj'
    have hn : 1-j ≠ 0 := by linarith only [hj',hr']
    exact ⟨h1,h2,by fun_prop (disch := assumption),by fun_prop (disch := assumption)⟩
  rw [hs0,ht0]
  constructor <;> linarith only [hh.1,hh.2,hS,hT,ht,congrArg (fun z => r*z) ht,
    mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hr'.le)]

#print axioms move_both
#print axioms gap
#print axioms gains

end ThreeCubesResearch.IX.LossRise
