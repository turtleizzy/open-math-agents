import Dec30QCDrawIff

/-! Weighted incidence inequalities by peeling off the least remaining weight. -/
namespace ThreeCubesResearch.QC

namespace Draw

open Finset

theorem weighted_cover {ι κ : Type} [DecidableEq ι] [DecidableEq κ]
    (S : ι → Finset κ) (a : ι → ℝ) (b : κ → ℝ) (bp : ∀ i, ∀ p ∈ S i, 0 ≤ b p)
    (I : Finset ι)
    (h : ∀ J ⊆ I, J.Nonempty → ∑ i ∈ J, a i < ∑ p ∈ J.biUnion S, b p)
    (w : ι → ℝ) (z : κ → ℝ) (wp : ∀ i ∈ I, 0 ≤ w i)
    (link : ∀ i ∈ I, ∀ p ∈ S i, w i ≤ z p) :
    (∑ i ∈ I, a i*w i ≤ ∑ p ∈ I.biUnion S, b p*z p) ∧
      (I.Nonempty → (∀ i ∈ I, 0 < w i) →
        ∑ i ∈ I, a i*w i < ∑ p ∈ I.biUnion S, b p*z p) := by
  induction I using Finset.strongInductionOn generalizing w z with
  | _ I ih =>
    by_cases g : I.Nonempty
    · obtain ⟨u,hu,lo⟩ := exists_min_image I w g
      let J := I.erase u
      let W (i) := w i - w u
      let Z (p) := z p - w u
      have d : J ⊆ I := erase_subset _ _
      have t := (ih J (erase_ssubset hu) (fun K hK => h K (hK.trans d)) W Z
        (fun i e => sub_nonneg.mpr (lo i (d e)))
        (fun i e p v => sub_le_sub_right (link i (d e) p v) _)).1
      have sd : J.biUnion S ⊆ I.biUnion S := by
        intro p e
        obtain ⟨i,j,k⟩ := mem_biUnion.mp e
        exact mem_biUnion.mpr ⟨i,d j,k⟩
      have pz (p) (v : p ∈ I.biUnion S) (_ : p ∉ J.biUnion S) : 0 ≤ b p*Z p := by
        obtain ⟨i,j,k⟩ := mem_biUnion.mp v
        exact mul_nonneg (bp i p k)
          (sub_nonneg.mpr ((lo i j).trans (link i j p k)))
      have t' : ∑ i ∈ I, a i*W i ≤ ∑ p ∈ I.biUnion S, b p*Z p := by
        rw [← add_sum_erase I _ hu,show W u=0 by simp [W],mul_zero,zero_add]
        exact t.trans (sum_le_sum_of_subset_of_nonneg sd pz)
      simp only [W,Z,mul_sub,sum_sub_distrib,← sum_mul] at t'
      have s := h I (Subset.refl _) g
      constructor
      · linarith [mul_le_mul_of_nonneg_right s.le (wp u hu)]
      intro _ hw
      linarith [mul_lt_mul_of_pos_right s (hw u hu)]
    simp [not_nonempty_iff_eq_empty.mp g]

#print axioms weighted_cover

end Draw

end ThreeCubesResearch.QC
