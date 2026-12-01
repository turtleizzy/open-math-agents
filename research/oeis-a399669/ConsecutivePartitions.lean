import GapTypical

namespace A399669
open Finset

private lemma new_of_partner {n p q : ℕ} (hn : 1<n) (hp : p.Prime) (hq : q.Prime)
    (hs : p+q=2*n+2) (hbad : ¬(q-2).Prime) : p ∈ counts n := by
  have hq2 : 2<q := by
    have := hq.two_le
    rcases hp.eq_two_or_odd with h | h <;> omega
  simp only [counts, mem_filter, mem_range]
  exact ⟨by omega, hp, by simpa only [show 2*n-p=q-2 by omega] using hbad,
    by simpa only [show 2*n+2-p=q by omega] using hq⟩

private lemma three_primes_step_two {q : ℕ} (h : q.Prime) (h' : (q-2).Prime)
    (h'' : (q-4).Prime) : q=7 := by
  have h4 := h''.two_le
  have hd (a : ℕ) (ha : a.Prime) (hm : a%3=0) : a=3 := by
    rcases ha.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero hm) with h | h <;> omega
  by_cases h0 : q%3=0
  · have := hd q h h0; omega
  by_cases h2 : (q-2)%3=0
  · have := hd _ h' h2; omega
  have := hd _ h'' (by omega)
  omega

/-- For each ordered prime partition, its first summand was counted as new at
the current or previous index, except when its partner runs through 3, 5 and 7
in three successive partitions. -/
theorem new_in_three_partitions {n p q : ℕ} (hn : 3<n) (hp : p.Prime)
    (hq : q.Prime) (hs : p+q=2*n+2) :
    p ∈ counts n ∨ p ∈ counts (n-1) ∨ (q=7 ∧ p ∈ counts (n-2)) := by
  by_cases h2 : (q-2).Prime
  · by_cases h4 : (q-4).Prime
    · have he := three_primes_step_two hq h2 h4
      right; right
      exact ⟨he, new_of_partner (q:=3) (by omega) hp (by decide) (by omega) (by decide)⟩
    · right; left
      apply new_of_partner (q:=q-2) (by omega) hp h2
      · have := h2.two_le; omega
      · simpa only [Nat.sub_sub] using h4
  · exact Or.inl (new_of_partner (by omega) hp hq hs h2)

/-- The total number of ordinary ordered representations never exceeds the
two adjacent counts of new summands plus the single possible partner 7. -/
theorem ordinary_le_two_new {n : ℕ} (hn : 3<n) :
    (ordinarySummands n).card ≤ (counts n).card+(counts (n-1)).card+1 := by
  have hsub : ordinarySummands n ⊆ (counts n ∪ counts (n-1)) ∪ {2*n-5} := by
    intro p h
    obtain ⟨hr,hp,hq⟩ := mem_filter.mp h
    have hr' := mem_range.mp hr
    have := hq.two_le
    rcases new_in_three_partitions hn hp hq (by omega) with h | h | ⟨he,_⟩
    · exact mem_union_left _ (mem_union_left _ h)
    · exact mem_union_left _ (mem_union_right _ h)
    · exact mem_union_right _ (mem_singleton.mpr (by omega))
  calc
    _ ≤ _ := card_le_card hsub
    _ ≤ (counts n ∪ counts (n-1)).card + ({2*n-5} : Finset ℕ).card := card_union_le ..
    _ ≤ _ := by simpa using Nat.add_le_add_right (card_union_le (counts n) (counts (n-1))) 1

/-- Whenever 2n+2 > 14 has a Goldbach partition, the sequence has a new
summand at n or at n-1. Swapping the summands removes the exception 7+7. -/
theorem one_of_two_indices {n p q : ℕ} (hn : 6<n) (hp : p.Prime) (hq : q.Prime)
    (hs : p+q=2*n+2) : (counts n).Nonempty ∨ (counts (n-1)).Nonempty := by
  rcases new_in_three_partitions (by omega) hp hq hs with h | h | ⟨he,_⟩
  · exact Or.inl ⟨_,h⟩
  · exact Or.inr ⟨_,h⟩
  rcases new_in_three_partitions (by omega : 3<n) hq hp (by omega) with h | h | ⟨he',_⟩
  · exact Or.inl ⟨_,h⟩
  · exact Or.inr ⟨_,h⟩
  · omega

end A399669
#print axioms A399669.new_in_three_partitions
#print axioms A399669.ordinary_le_two_new
#print axioms A399669.one_of_two_indices
