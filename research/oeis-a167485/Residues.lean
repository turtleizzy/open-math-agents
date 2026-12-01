import Mathlib.Combinatorics.Additive.SubsetSum
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace A167485

open Finset

private theorem escapes_translation {d : ℕ} [NeZero d] {S : Finset (ZMod d)}
    (hS : S.Nonempty) (hne : S ≠ univ) {p : ℕ} (hp : p.Coprime d) :
    ∃ x ∈ S, x + (p : ZMod d) ∉ S := by
  classical
  by_contra! closed
  obtain ⟨x, hx⟩ := hS
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime p d).mpr hp
  have iter (k : ℕ) : x + (k : ZMod d) * p ∈ S := by
    induction k with
    | zero => simpa using hx
    | succ k ih => simpa [Nat.cast_succ, add_mul, add_assoc] using closed _ ih
  apply hne
  apply eq_univ_of_forall
  intro y
  let z := (y-x) * (↑u⁻¹ : ZMod d)
  have hz := iter z.val
  rw [ZMod.natCast_zmod_val, ← hu] at hz
  simpa [z, mul_assoc] using hz

private theorem residues_grow {d : ℕ} [NeZero d] (P : Finset ℕ)
    (units : ∀ p ∈ P, p.Coprime d) :
    let S := P.subsetSum.image (fun x : ℕ => (x : ZMod d))
    S = univ ∨ P.card + 1 ≤ S.card := by
  classical
  induction P using Finset.induction_on with
  | empty => simp [Finset.subsetSum]
  | @insert p P hnew ih =>
    let S := P.subsetSum.image (fun x : ℕ => (x : ZMod d))
    let T := (insert p P).subsetSum.image (fun x : ℕ => (x : ZMod d))
    have hsub : S ⊆ T := image_mono _ (subsetSum_mono (subset_insert _ _))
    change T = univ ∨ (insert p P).card + 1 ≤ T.card
    by_cases hfull : S = univ
    · exact Or.inl <| univ_subset_iff.mp (hfull ▸ hsub)
    have hsize : P.card + 1 ≤ S.card :=
      (ih fun q hq => units q (mem_insert_of_mem hq)).resolve_left hfull
    obtain ⟨w, hw, hmiss⟩ := escapes_translation (S := S)
      ((subsetSum_nonempty).image _) hfull (units p (mem_insert_self ..))
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hw
    have hadded : (n : ZMod d) + p ∈ T := by
      refine mem_image.mpr ⟨p+n, ?_, by push_cast; ring⟩
      obtain ⟨A, hA, rfl⟩ := mem_subsetSum_iff.mp hn
      exact mem_subsetSum_iff.mpr ⟨insert p A, insert_subset_insert _ hA,
        sum_insert (fun h => hnew (hA h))⟩
    have hcard := card_le_card (insert_subset hadded hsub)
    rw [card_insert_of_notMem hmiss] at hcard
    rw [card_insert_of_notMem hnew]
    exact Or.inr (by omega)

theorem subset_sum_residue {d : ℕ} [NeZero d] (P : Finset ℕ)
    (units : ∀ p ∈ P, p.Coprime d) (size : d ≤ P.card + 1) (r : ZMod d) :
    ∃ n ∈ P.subsetSum, (n : ZMod d) = r := by
  classical
  have hfull : P.subsetSum.image (fun x : ℕ => (x : ZMod d)) = univ := by
    rcases residues_grow P units with h | h
    · exact h
    · apply eq_univ_of_card
      have hc := card_le_univ (P.subsetSum.image (fun x : ℕ => (x : ZMod d)))
      rw [ZMod.card] at hc ⊢
      omega
  exact mem_image.mp (hfull ▸ mem_univ r)

end A167485
