import Dec30RNLevels

/-! Compatible approximations with exponentially rare large indices. -/
namespace ThreeCubesResearch.RN

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

open QC.Draw Stride FX.Mesh
variable {m a b c : ℤ} {A : Anchor m} {K : Pack A} {p q d L g : ℕ}


set_option maxHeartbeats 240000

def ExistsLaw (m : ℤ) (C : ℕ → ℝ) (L : ℕ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω), ∃ T B, PrefixLaw (Ω:=Ω) m C L T B

theorem make_law {C : ℕ → ℝ} (hl : 0 < L) (A : Anchor m)
    (s : ∀ d : ℕ, ∀ (w : (bundle A L).Plan) (X : (bundle A L).Sample (L^2) → Vec),
      (∀ x, (L:ℤ)^2 ∣ cube (X x)-m) →
      (∀ x, Aligned ((L:ℤ)^2) A.c (w.u x) (w.v x) (X x)) →
      ∃ T : (bundle A L).Sample (L^2) → ℕ → Vec,
        (∀ x, Prefix m L (T x)) ∧
        (∀ x q, q ∣ L → ∀ j, T x q j ≡ X x j [ZMOD (q:ℤ)]) ∧
        ∀ q, q ∣ L → 4^d*(univ.filter (fun x => ¬ Guard (C d) (2/3) q (T x q))).card ≤
          Fintype.card ((bundle A L).Sample (L^2))) :
    ExistsLaw m C L := by
  obtain ⟨w⟩ := (bundle A L).plan
  choose X f g using sampled hl w
  let _ : Nonempty (Fin (L^2)) := ⟨⟨0,pow_pos hl _⟩⟩
  choose T a b t using fun d : ℕ => s d w X f g
  refine ⟨(bundle A L).Sample (L^2),inferInstance,inferInstance,?_⟩
  exact assemble (X:=X) (C:=C) (L:=L) T a b t

theorem laws (h : QC.Kit.GoodTarget m) :
    ∃ C : ℕ → ℝ, (∀ d, 0 < C d) ∧ ∀ L : ℕ, 0 < L → ExistsLaw m C L := by
  obtain ⟨A⟩ := has_anchor h
  choose E e u using light h.1 A
  refine ⟨fun d => E (4^d),fun d => e _,fun L hl => ?_⟩
  exact make_law hl A fun d => u (4^d) L hl

#print axioms laws

end
end ThreeCubesResearch.RN
