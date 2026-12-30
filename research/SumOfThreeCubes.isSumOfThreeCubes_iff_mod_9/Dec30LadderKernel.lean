import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic

/-! Vanishing maximal minors give a single rational relation on any collection of integer rows. -/
namespace ThreeCubesResearch.Ladder

open Matrix Fintype

theorem common_kernel {ι α : Type} [Fintype ι] [DecidableEq ι]
    (v : α → ι → ℤ) (h : ∀ a : ι → α, (of (fun i => v (a i))).det=0) :
    ∃ w : ι → ℚ, w≠0 ∧ ∀ i, (fun j => (v i j : ℚ)) ⬝ᵥ w=0 := by
  classical
  let f : α → ι → ℚ := fun i j => (v i j : ℚ)
  obtain ⟨κ,g,_,sp,li⟩ := exists_linearIndependent' ℚ f
  let _ := li.finite
  let _ := Fintype.ofFinite κ
  have sz : Fintype.card κ< Fintype.card ι := by
    by_contra ne
    obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le (le_of_not_gt ne)
    let M : Matrix ι ι ℚ := of (fun i => f (g (a i)))
    have l : LinearIndependent ℚ M.row := li.comp a a.injective
    have u := (M.isUnit_iff_isUnit_det.mp (Matrix.linearIndependent_rows_iff_isUnit.mp l)).ne_zero
    apply u
    let H := Int.castRingHom ℚ
    change (H.mapMatrix (of (fun i => v (g (a i))))).det=0
    rw [←RingHom.map_det,h (fun i => g (a i)),map_zero]
  let N : Matrix κ ι ℚ := of (f ∘ g)
  have k : LinearMap.ker N.mulVecLin ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt
    (by rwa [Module.finrank_pi,Module.finrank_pi])
  obtain ⟨w,z,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot k
  change N *ᵥ w = 0 at z
  refine ⟨w,ne,fun i => ?_⟩
  have mem : f i ∈ Submodule.span ℚ (Set.range (f ∘ g)) := by
    rw [sp]
    exact Submodule.subset_span ⟨i,rfl⟩
  refine Submodule.span_induction (p:=fun x _ => x ⬝ᵥ w=0) ?_ ?_ ?_ ?_ mem
  · rintro _ ⟨j,rfl⟩
    exact congrFun z j
  · simp
  · intro x y _ _ a b
    rw [add_dotProduct,a,b,zero_add]
  · intro c x _ a
    rw [smul_dotProduct,a,smul_zero]

#print axioms common_kernel

end ThreeCubesResearch.Ladder
