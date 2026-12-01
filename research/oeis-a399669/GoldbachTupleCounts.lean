import GoldbachTupleOffsets
import TuplePrimeCandidates
import GapTypical

namespace A399669.TupleSieve
open Finset

private lemma triple_mem {p E h : ℕ} (hp : p.Prime) (hq : (E-p).Prime) (hprev : (E-h-p).Prime) :
    p∈primeTuples (tripleOffsets E h) E := by
  have hpos := hprev.pos
  have hqpos := hq.pos
  refine mem_filter.2 ⟨mem_range.2 (by omega),?_⟩
  intro t ht
  simp only [tripleOffsets,mem_insert,mem_singleton] at ht
  rcases ht with rfl | rfl | rfl
  · simpa only [Nat.dist_eq_sub_of_le_right (Nat.zero_le _),Nat.sub_zero] using hp
  · simpa only [Nat.dist_eq_sub_of_le (by omega : p≤E-h)] using hprev
  · simpa only [Nat.dist_eq_sub_of_le (by omega : p≤t)] using hq

private lemma missed_shift {n p H : ℕ} (hn : 1<n) (hp : p∈ordinarySummands n) (hmiss : p∉newAcross H n) :
    ∃j∈Icc 1 H,(2*n+2-2*j-p).Prime := by
  by_contra! h
  rw [←newAcross_zero_eq_ordinary n hn] at hp
  obtain ⟨hr,pp,pq,_⟩ := mem_filter.1 hp
  exact hmiss (mem_filter.2 ⟨hr,pp,pq,h⟩)

/-- Every ordered representation lost to at most H previous partitions is
counted by at least one of H three-prime systems, including all endpoints. -/
theorem removed_le_triples (H n : ℕ) (hn : 1<n) :
    removedSummands H n ≤ ∑ j∈Icc 1 H,(primeTuples (tripleOffsets (2*n+2) (2*j)) (2*n+2)).card := by
  let E := 2*n+2
  have hsub : newAcross H n ⊆ ordinarySummands n := by
    rw [←newAcross_zero_eq_ordinary n hn]
    exact newAcross_antitone n (Nat.zero_le _)
  have hc : ordinarySummands n \ newAcross H n ⊆
      (Icc 1 H).biUnion (fun j => primeTuples (tripleOffsets E (2*j)) E) := by
    intro p hp
    obtain ⟨h1,h2⟩ := mem_sdiff.1 hp
    obtain ⟨j,hj,ht⟩ := missed_shift hn h1 h2
    obtain ⟨_,pp,pq⟩ := mem_filter.1 h1
    exact mem_biUnion.2 ⟨j,hj,triple_mem pp pq ht⟩
  rw [removedSummands,←card_sdiff_of_subset hsub]
  exact (card_le_card hc).trans card_biUnion_le

private lemma missed_one {n p : ℕ} (hn : 1<n) (hp : p∈ordinarySummands n) (hmiss : p∉newAcross 1 n) :
    (2*n+2-2-p).Prime := by
  obtain ⟨j,hj,ht⟩ := missed_shift hn hp hmiss
  have : j=1 := by simpa using hj
  simpa only [this,Nat.mul_one] using ht

/-- An unordered representation contributes a source witness in one of its
two orientations unless both summands are the upper members of twin primes. -/
theorem ordinary_le_new_and_quadruples (n : ℕ) (hn : 1<n) :
    (ordinarySummands n).card ≤ 2*(newAcross 1 n).card+
      (primeTuples (quadOffsets (2*n+2) 2) (2*n+2)).card := by
  let E := 2*n+2
  let S := newAcross 1 n
  let Q := primeTuples (quadOffsets E 2) E
  have hsub : ordinarySummands n ⊆ (S ∪ S.image (fun q => E-q)) ∪ Q := by
    intro p hp
    obtain ⟨_,pp,pq⟩ := mem_filter.1 hp
    have hpos := pq.pos
    have hpE : p≤E := by dsimp [E];omega
    have he : E-(E-p)=p := by omega
    by_cases h : p∈S
    · exact mem_union_left _ (mem_union_left _ h)
    by_cases hq : E-p∈S
    · exact mem_union_left _ (mem_union_right _ (mem_image.2 ⟨E-p,hq,he⟩))
    have hqO : E-p∈ordinarySummands n := by
      refine mem_filter.2 ⟨mem_range.2 (by dsimp [E];omega),pq,?_⟩
      change (E-(E-p)).Prime
      rwa [he]
    have hprev := missed_one hn hp h
    have hother := missed_one hn hqO hq
    have htwo : E-2-(E-p)=p-2 := by omega
    change (E-2-(E-p)).Prime at hother
    rw [htwo] at hother
    have h2 := hother.pos
    have ht := mem_filter.1 (triple_mem pp pq hprev)
    apply mem_union_right
    refine mem_filter.2 ⟨ht.1,?_⟩
    intro t hmem
    rcases mem_insert.1 hmem with rfl | ht'
    · simpa only [Nat.dist_eq_sub_of_le_right (by omega : 2≤p)] using hother
    · exact ht.2 t ht'
  exact (card_le_card hsub).trans ((card_union_le ..).trans (by
    have h₁ := card_union_le S (S.image (fun q => E-q))
    have h₂ := card_image_le (s:=S) (f:=fun q => E-q)
    change _≤2*S.card+Q.card
    omega))

end A399669.TupleSieve
#print axioms A399669.TupleSieve.removed_le_triples
#print axioms A399669.TupleSieve.ordinary_le_new_and_quadruples
