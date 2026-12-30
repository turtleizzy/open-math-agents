import Dec30NXSyncAvoid

/-! Choosing a finite family with pairwise coprime norms. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne Solid

set_option maxHeartbeats 2000000

namespace Sync

variable {m n B H D : ℤ} {U R : Eis} {ι : Type*}

theorem Factor.nz (h : Factor n B m H U R) : R.norm≠0 :=
  ((abs_nonneg H).trans_lt h.large).ne'

theorem family (hb : B≠0) (hb3 : 3*n∣B) (hm : m≠0) (c : IsCoprime B m)
    (U : ι → Eis) (u : ∀ i, IsCoprime (U i).norm m) (H : ℤ) (d : D≠0) (s : Finset ι) :
    ∃ R : ι → Eis, (∀ i ∈ s, Factor n B m H (U i) (R i) ∧ IsCoprime (R i).norm D) ∧
      ∀ i ∈ s, ∀ j ∈ s, i≠j → IsCoprime (R i).norm (R j).norm := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 1,by simp⟩
  | @insert i s v ih =>
    obtain ⟨R,p,q⟩ := ih
    have e : ∏ j ∈ s, (R j).norm ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun j a => (p j a).1.nz)
    obtain ⟨X,w,f⟩ := avoid hb hb3 hm c (u i) H (mul_ne_zero d e)
    have b := IsCoprime.prod_right_iff.mp f.of_mul_right_right
    refine ⟨Function.update R i X,?_,?_⟩
    · intro j a
      rcases Finset.mem_insert.mp a with rfl|r
      · simpa using And.intro w f.of_mul_right_left
      simpa [show j≠i by rintro rfl; exact v r] using p j r
    intro j a k l t
    rcases Finset.mem_insert.mp a with rfl|r <;> rcases Finset.mem_insert.mp l with rfl|e
    · exact (t rfl).elim
    · simpa [Ne.symm t] using b k e
    · simpa [t] using (b j r).symm
    simpa [show j≠i by rintro rfl; exact v r,show k≠i by rintro rfl; exact v e] using q j r k e t

#print axioms family

end Sync

end ThreeCubesResearch.NX
