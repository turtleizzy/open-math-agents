import Mathlib.NumberTheory.Bertrand
import Mathlib.Combinatorics.Additive.SubsetSum
import Mathlib.Tactic

namespace A167485

open Finset

theorem subset_sum_insert_add {P : Finset ℕ} {p n : ℕ} (hp : p ∉ P) (h : n ∈ P.subsetSum) :
    p+n ∈ (insert p P).subsetSum := by
  obtain ⟨A,hA,rfl⟩ := mem_subsetSum_iff.mp h
  exact mem_subsetSum_iff.mpr ⟨insert p A, insert_subset_insert _ hA,
    sum_insert (fun h => hp (hA h))⟩

theorem extend_primes (P : Finset ℕ) (u T a w : ℕ) (hu : 2 ≤ u) (hw : 2*u ≤ w)
    (hP : ∀ p ∈ P, p ≤ u) (hseed : ∀ n, a ≤ n → n ≤ a+w → n ∈ P.subsetSum) :
    ∀ n, a ≤ n → n ≤ a + w + ∑ q ∈ (Finset.Ioc u T).filter Nat.Prime, q →
      n ∈ (P ∪ (Finset.Ioc u T).filter Nat.Prime).subsetSum := by
  let Q (t : ℕ) := (Ioc u t).filter Nat.Prime
  suffices hall : ∀ t : ℕ,
      (∀ p ∈ Q t, 2*p ≤ w + ∑ q ∈ Q t, q) ∧
      (∀ n, a ≤ n → n ≤ a+w+∑ q ∈ Q t, q → n ∈ (P ∪ Q t).subsetSum) from (hall T).2
  intro t
  induction t with
  | zero => simpa [Q] using hseed
  | succ t ih =>
    by_cases h : u < t+1 ∧ Nat.Prime (t+1)
    · have hnew : t+1 ∉ Q t := by simp [Q]
      have hnew' : t+1 ∉ P ∪ Q t := by
        simpa [hnew] using (fun hp => (h.1.not_ge <| hP _ hp) : t+1 ∉ P)
      have heq : Q (t+1) = insert (t+1) (Q t) := by
        ext p
        simp only [Q, mem_filter, mem_Ioc, mem_insert]
        constructor
        · rintro ⟨⟨h1,h2⟩,h3⟩
          by_cases he : p=t+1
          · exact Or.inl he
          · exact Or.inr ⟨⟨h1,by omega⟩, h3⟩
        · rintro (rfl | ⟨⟨h1,h2⟩,h3⟩)
          · exact ⟨⟨h.1,by omega⟩,h.2⟩
          · exact ⟨⟨h1,by omega⟩,h3⟩
      have hwidth : t+1 ≤ w + ∑ q ∈ Q t, q := by
        obtain ⟨p, hp, hl, hr⟩ := Nat.exists_prime_lt_and_le_two_mul ((t+1)/2) (by omega)
        have hodd := h.2.eq_two_or_odd
        have hpt : p ≤ t := by omega
        by_cases hpu : u < p
        · have hi := ih.1 p (show p ∈ Q t by exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpu,hpt⟩,hp⟩)
          omega
        · omega
      rw [heq, sum_insert hnew, union_insert]
      constructor
      · intro p hp
        rcases mem_insert.mp hp with rfl | hp
        · omega
        · have := ih.1 p hp
          omega
      · intro n hn hupper
        by_cases hold : n ≤ a+w+∑ q ∈ Q t, q
        · exact subsetSum_mono (subset_insert _ _) (ih.2 n hn hold)
        · have old := ih.2 (n-(t+1)) (by omega) (by omega)
          have hsum := subset_sum_insert_add hnew' old
          rwa [show t+1+(n-(t+1))=n by omega] at hsum
    · have heq : Q (t+1) = Q t := by
        ext p
        simp only [Q, mem_filter, mem_Ioc]
        by_cases he : p=t+1
        · subst p; tauto
        · constructor <;> rintro ⟨⟨h1,h2⟩,h3⟩ <;> exact ⟨⟨h1,by omega⟩,h3⟩
      rwa [heq]

end A167485
