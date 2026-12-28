import HBMTranslatedDiscrepancy
import Dec26LiftNorm
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Int.Basic

/-! Sieve one more prime by subtracting its disjoint residue classes. -/
namespace ThreeCubesResearch.IntervalSift

open Finset
open scoped Classical
variable {p : ℕ} {m : ℤ}
abbrev Forbidden := (p : ℕ) → Finset (ZMod p)

def Safe (F : Forbidden) (s : Finset ℕ) (x : ℤ) :=
  ∀ p ∈ s, (x : ZMod p) ∉ F p

noncomputable def box (F : Forbidden) (s : Finset ℕ) (a b m t : ℤ) :=
  (Ico a b).filter (fun x => x ≡ t [ZMOD m] ∧ Safe F s x)

theorem crt (hp : p.Prime) (cp : IsCoprime m (p:ℤ)) (t : ℤ) (v : ZMod p) :
    ∃ j : ℤ, ∀ x : ℤ, (x ≡ t [ZMOD m] ∧ (x:ZMod p)=v) ↔ x ≡ j [ZMOD m*p] := by
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨j,u,w⟩ := NormLift.crt cp t (v.val:ℤ)
  refine ⟨j,?_⟩
  intro x
  have e : (x:ZMod p)=v ↔ x ≡ j [ZMOD p] := by
    have g := (ZMod.intCast_eq_intCast_iff _ _ _).mpr w
    simpa using (show (x:ZMod p)=((v.val:ℤ):ZMod p) ↔ x ≡ j [ZMOD p] by
      rw [g,ZMod.intCast_eq_intCast_iff])
  rw [← Int.modEq_and_modEq_iff_modEq_mul (Int.isCoprime_iff_nat_coprime.mp cp),e]
  exact and_congr ⟨fun h => h.trans u,fun h => h.trans u.symm⟩ Iff.rfl

theorem split (hp : p.Prime) (cp : IsCoprime m (p:ℤ))
    (F : Forbidden) (s : Finset ℕ) (a b t : ℤ) :
    ∃ j : ZMod p → ℤ, (box F (insert p s) a b m t).card +
      (∑ v ∈ F p, (box F s a b (m*p) (j v)).card)=(box F s a b m t).card := by
  choose j eq using crt hp cp t
  let S := box F s a b m t
  have e (v : ZMod p) : box F s a b (m*p) (j v) = S.filter (fun x : ℤ => (x:ZMod p)=v) := by
    ext x
    simp only [S,box,mem_filter,← eq]
    tauto
  have d : box F (insert p s) a b m t = S.filter (fun x : ℤ => (x:ZMod p) ∉ F p) := by
    ext x
    simp only [S,box,mem_filter]
    simp only [Safe,forall_mem_insert]
    tauto
  refine ⟨j,?_⟩
  simp_rw [e]
  rw [d,add_comm,sum_card_fiberwise_eq_card_filter]
  exact card_filter_add_card_filter_not (s:=S) (fun x : ℤ => (x:ZMod p) ∈ F p)

#print axioms split

end ThreeCubesResearch.IntervalSift
