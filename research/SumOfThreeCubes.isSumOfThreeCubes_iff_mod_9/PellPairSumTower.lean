import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-! Galois orbit counts at the six branch points of a double cover used in the Pell construction. -/
namespace ThreeCubesResearch.PellPairSumTower

theorem no_complement_six {α : Type*} [Fintype α] [DecidableEq α]
    (six : Fintype.card α = 6) (S : Finset α) (he : Even S.card) (σ : α ≃ α) :
    S.map σ.toEmbedding ≠ Sᶜ := by
  intro h
  have hh := congrArg Finset.card h
  rw [Finset.card_map, Finset.card_compl, six] at hh
  have le := Finset.card_le_univ S
  rw [six] at le
  obtain ⟨r,hr⟩ := he
  omega

theorem orbit_card_six {α : Type*} [Fintype α] (six : Fintype.card α = 6)
    (S : Finset α) (he : Even S.card) (h₃ : 3 ∣ S.card) :
    S.card = 0 ∨ S.card = 6 := by
  have le := Finset.card_le_univ S
  rw [six] at le
  obtain ⟨r,hr⟩ := he
  omega

#print axioms no_complement_six
#print axioms orbit_card_six
end ThreeCubesResearch.PellPairSumTower
