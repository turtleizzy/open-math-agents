import Dec30SieveCost

/-! Two elementary estimates for the harmonic weight of the squarefree integers. -/
namespace ThreeCubesResearch.Sieve

noncomputable section
open Finset Filter
set_option maxHeartbeats 1200000

variable {p m n i j d q R : ℕ} {f g : Plane}

theorem cover {A B : Type*} [DecidableEq B] {s : Finset A} {t : Finset B}
    (f : B → A) (u : A → ℝ) (v : B → ℝ) (nv : ∀ x ∈ t, 0≤ v x)
    (g : ∀ a ∈ s, ∃ b ∈ t, f b=a ∧ u a≤ v b) :
    ∑ a ∈ s, u a ≤ ∑ b ∈ t, v b := by
  classical
  choose r m h i using g
  let j : (a : A) → a ∈ s → B := r
  have d : s.attach.image (fun a => j a.1 a.2) ⊆ t := by
    intro x hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    exact m _ _
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg d (fun x a _ => nv x a))
  rw [sum_image]
  · rw [←Finset.sum_attach s u]
    exact sum_le_sum fun x _ => i _ _
  intro x _ y _ eq
  exact Subtype.ext ((h _ _).symm.trans ((congrArg f eq).trans (h _ _)))

theorem square_sum (h : 2≤ R) :
    ∑ i ∈ Icc 2 R, (1:ℝ)/(i:ℝ)^2 ≤ 3/4 := by
  rw [←sum_erase_add _ _ (left_mem_Icc.mpr h),Icc_erase_left]
  have z := gap_total 3 (R+1) (by decide) (by omega)
  have e : ∑ i ∈ Ico 3 (R+1), (1:ℝ)/(i:ℝ)^2 ≤ ∑ i ∈ Ico 3 (R+1), gap i := by
    refine sum_le_sum fun i hi => ?_
    have t : (2:ℝ)< i := by exact_mod_cast (show 2< i from (mem_Ico.mp hi).1)
    have m : 0<(i:ℝ)*((i:ℝ)-1) := mul_pos (by linarith) (by linarith)
    exact one_div_le_one_div_of_le m (by nlinarith)
  rw [show Ioc 2 R=Ico 3 (R+1) by ext x; simp; omega]
  apply (add_le_add e le_rfl).trans
  apply (add_le_add z le_rfl).trans
  norm_num

#print axioms cover
#print axioms square_sum

end

end ThreeCubesResearch.Sieve
