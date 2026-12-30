import Dec30NXCommonPlain

/-! Every admissible nonzero target has a common row for all bounded-width product arrays. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne Solid

set_option maxHeartbeats 2000000

namespace Common

def ArrayRows (n σ : ℤ) : Prop :=
  ∀ d e : ℕ → ℕ, (∀ j, scale n d j∣e j) →
    ∀ ι : Type, [Fintype ι] → ∀ a : ι → ℕ → ℕ, (∀ i j, Eligible n (a i j)) →
      (∀ j, width (fun i => a i j) ≤ d j) → ∀ r : ℕ, ∀ m : ℤ, m≠0 →
        Joint n m (fun i => σ*∏ j ∈ Finset.range r, (a i j:ℤ)^(e j))

theorem eligible_one (n : ℤ) : Eligible n 1 :=
  ⟨one_ne_zero,fun p h t => (h.not_dvd_one t).elim⟩

theorem criterion (n : ℤ) (nz : n≠0) :
    (n%9≠4 ∧ n%9≠5) ↔ ∃ σ : ℤ, (σ=1 ∨ σ= -1) ∧ ArrayRows n σ := by
  constructor
  · intro ad
    obtain ⟨σ,h,t⟩ := signed_rows nz ad
    exact ⟨σ,h,fun d e q ι _ a f v r m hm => (t d e q ι a f v r m hm).joint⟩
  rintro ⟨σ,_,t⟩
  let d : ℕ → ℕ := fun _ => 1
  have v (j : ℕ) : width (fun _ : Unit => (1:ℕ)) ≤ d j :=
    Finset.card_image_le.trans (by simp [d])
  exact (t d (scale n d) (fun _ => dvd_refl _) Unit (fun _ _ => 1)
    (fun _ _ => eligible_one _) v 0 9 (by decide)).admissible ()

#print ArrayRows
#print Joint
#print Eligible
#print Allowed
#print axioms criterion
#print axioms scale_pos
#print axioms arbitrarily_large

end Common

end ThreeCubesResearch.NX
