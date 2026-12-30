import Dec30QCDrawSmooth

/-! A uniform cutoff for every sampling length and every finite prime support. -/
namespace ThreeCubesResearch.QC

namespace Draw

open Finset

variable {ε a β ρ H : ℝ}

theorem choose_base (he : 0 < ε) (hp : 0 < H) :
    ∃ Q : ℕ, 1 < Q ∧ ∀ q : ℕ, Q ≤ q → H*(q:ℝ)^(-2*ε) ≤ (q:ℝ)^(-ε) := by
  obtain ⟨n,p⟩ := exists_nat_gt (H^(ε⁻¹))
  refine ⟨n+2,by omega,fun q g => ?_⟩
  have u : H^(ε⁻¹) ≤ (q:ℝ) := p.le.trans (Nat.cast_le.mpr (by omega))
  have t := Real.rpow_le_rpow (by positivity) u he.le
  rw [Real.rpow_inv_rpow hp.le he.ne'] at t
  have qp : 0 < q := by omega
  apply (mul_le_mul_of_nonneg_right t (show 0 ≤ (q:ℝ)^(-2*ε) by positivity)).trans
  rw [← Real.rpow_add (by positivity),show ε + -2*ε = -ε by ring]

theorem envelope {m : ℤ} (A : Anchor m) (he : 0 < ε)
    (e : a+3*β+3*ε = 2) (hr : 0 < ρ) (hp : 0 < H) :
    ∃ Q : ℕ, 1 < Q ∧ ∀ (K : Pack A) (w : K.Plan) (L R : ℕ), 0 < R →
    ∀ s : Finset ℕ, (∀ q ∈ s, Q ≤ q ∧ q ∣ L ∧ rad q ∣ R) →
    H * ∑ q ∈ s, ((w.thin L q (cutoff β q)).card:ℝ) * (q:ℝ)^a ≤
      Fintype.card (K.Sample L) * (R:ℝ)^ρ := by
  obtain ⟨C,cp,hC⟩ := thin_bound A he e
  obtain ⟨S,sp,hS⟩ := smooth he hr
  obtain ⟨Q,hq,f⟩ := choose_base he (show 0 < S*H*C by positivity)
  refine ⟨Q,hq,?_⟩
  intro K w L R hR s hs
  let X := Fintype.card (K.Sample L)
  have pos (q) (t : q ∈ s) : 0 < q := lt_of_lt_of_le (by omega : 0 < Q) (hs q t).1
  apply (mul_le_mul_iff_of_pos_left sp).mp
  rw [← mul_assoc,mul_sum]
  calc
    _ ≤ ∑ q ∈ s, (X:ℝ)*(q:ℝ)^(-ε) := by
      apply sum_le_sum
      intro q t
      obtain ⟨g,dl,_⟩ := hs q t
      apply (mul_le_mul_of_nonneg_left (hC K w q L (pos q t) dl)
        (show 0 ≤ S*H by positivity)).trans
      calc
        _ = (X:ℝ)*(S*H*C*(q:ℝ)^(-2*ε)) := by unfold X; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (f q g) (by positivity)
    _ = (X:ℝ)*∑ q ∈ s, (q:ℝ)^(-ε) := (mul_sum ..).symm
    _ ≤ (X:ℝ)*(S*(R:ℝ)^ρ) := mul_le_mul_of_nonneg_left
      (hS R hR s fun q t => ⟨pos q t,(hs q t).2.2⟩) (by positivity)
    _ = _ := by unfold X; ring

#print axioms envelope

end Draw

end ThreeCubesResearch.QC
