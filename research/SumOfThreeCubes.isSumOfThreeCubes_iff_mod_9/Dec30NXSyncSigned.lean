import Dec30NXSyncNegative

/-! One sign works for all target moduli, cube residues and finite lists of norm coordinates. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne Solid

set_option maxHeartbeats 2000000

namespace Sync

def Prescribe (n σ : ℤ) : Prop :=
  ∀ (B m D H s : ℤ), B≠0 → 3*n∣B → m≠0 → IsCoprime B m → D≠0 →
    ∀ T : Eis, IsCoprime T.norm m → s^3+σ*T.norm ≡ n [ZMOD m] →
    ∀ (ι : Type) [Fintype ι] (X : ι → Eis), (∀ i, Target n m s (X i)) →
      Together n σ m B D H s T X

theorem signed {n : ℤ} (ad : n%9≠4 ∧ n%9≠5) :
    ∃ σ : ℤ, (σ=1 ∨ σ= -1) ∧ Prescribe n σ := by
  by_cases e : Positive n
  · refine ⟨1,.inl rfl,?_⟩
    intro B m D H s hb hb3 hm c d T j f ι _ X p
    rw [one_mul] at f
    simpa [Together,Matches,Fixes] using bundle e hb hb3 hm c j f X p H d
  have l : Positive (-n) := by unfold Positive at *; omega
  refine ⟨-1,.inr rfl,?_⟩
  intro B m D H s hb hb3 hm c d T j f ι _ X p
  exact negative l hb hb3 hm c j f X p H d

theorem uniform {n σ m B D : ℤ} (g : Prescribe n σ) (w : σ=1 ∨ σ= -1)
    (hb : B≠0) (hb3 : 3*n∣B) (hm : m≠0) (c : IsCoprime B m) (d : D≠0)
    (H s : ℤ) (q : IsCoprime (n-s^3) m) :
    ∃ T : Eis, ∀ (ι : Type) [Fintype ι] (X : ι → Eis), (∀ i, Target n m s (X i)) →
      Together n σ m B D H s T X := by
  have j : IsCoprime (σ*(n-s^3)) m := by
    rcases w with rfl|rfl
    · simpa using q
    simpa using q.neg_left
  obtain ⟨T,e⟩ := (complete_int hm).1 _ (restrict c ((dvd_mul_right _ _).trans hb3) (dvd_refl _)) j
  refine ⟨T,g B m D H s hb hb3 hm c d T (cop_transfer e.symm j) ?_⟩
  have l : s^3+σ*(σ*(n-s^3))=n := by rcases w with rfl|rfl <;> ring
  exact ((e.mul_left σ).add_left _).trans (by rw [l])

#print axioms signed
#print axioms uniform

end Sync

end ThreeCubesResearch.NX
