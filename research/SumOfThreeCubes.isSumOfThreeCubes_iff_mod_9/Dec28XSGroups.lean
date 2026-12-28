import Dec28XSGather

/-! One gathering step conserves the shell budget and increases the
minimum number of original occurrences in an unmarked group. -/
namespace ThreeCubesResearch.XS.Sparse

open Finset Filter
open scoped Classical

variable {S : Set ℕ} {R B i j M K t : ℕ} {ρ p : ℕ → ℕ} {w : ℕ → Label}

noncomputable def total (S : Set ℕ) (ρ : ℕ → ℕ) (R : ℕ) (p : ℕ → ℕ) (i : ℕ) : ℕ :=
  ∑ j∈children S ρ R i, p j

theorem Moves.fibers (m : Moves S ρ R) {A : Finset ℕ}
    (B : Finset ℕ) (h : ∀ i∈A, ∀ j ∈ children S ρ R i, j∈B)
    (s : ∀ j∈B, j∈S) (i : ℕ) (hi : i∈A) :
    children S ρ R i = (B.filter (fun j => ρ j ∈ A)).filter (fun j => ρ j=i) := by
  ext j
  rw [mem_filter,mem_filter]
  constructor
  · intro e
    have f := (m.mem.mp e).2
    exact ⟨⟨h i hi j e,by rwa [f]⟩,f⟩
  · exact fun e => m.mem.mpr ⟨s j e.1.1,e.2⟩

theorem Quota.total (q : Quota S p K) (m : Moves S ρ R) :
    Quota (ρ '' S) (Sparse.total S ρ R p) K := by
  constructor
  · intro i hi
    exact (q.1 i (m.subset hi)).trans (single_le_sum (f:=p) (fun _ _ => Nat.zero_le _) (m.self hi))
  intro D
  filter_upwards [q.2 (D+R)] with N hn
  let A := box (ρ '' S) N (2*N+D)
  let B := box S N (2*N+(D+R))
  let F := B.filter (fun j => ρ j∈A)
  have e (i : ℕ) (hi : i∈A) :
      children S ρ R i=F.filter (fun j => ρ j=i) := by
    apply m.fibers B _ (fun _ hj => (in_box.mp hj).2.2) i hi
    intro k hk j hj
    obtain ⟨l,u,_⟩ := in_box.mp hk
    obtain ⟨sj,f⟩ := m.mem.mp hj
    have := m.le j sj
    have := m.span j sj
    exact in_box.mpr ⟨by omega,by omega,sj⟩
  calc
    _ = ∑ i∈A, ∑ j∈F with ρ j=i, p j := by
      apply sum_congr rfl
      intro i hi
      rw [Sparse.total,e i hi]
    _ = ∑ j∈F, p j := sum_fiberwise_of_maps_to (fun _ hj => (mem_filter.mp hj).2) _
    _ ≤ ∑ j∈B, p j := sum_le_sum_of_subset (filter_subset _ _)
    _ ≤ K := hn

theorem Quota.limit (q : Quota S p K) : ∀ᶠ i : ℕ in atTop, i∈S → p i≤K := by
  filter_upwards [q.2 0] with i h hi
  exact (single_le_sum (f:=p) (fun _ _ => Nat.zero_le _)
    (in_box.mpr ⟨le_rfl,by omega,hi⟩)).trans h

theorem gather_groups (m : Moves S (gather S w B) R)
    (hb : ∀ i>B, Lonely S B i → Rich S w (w i))
    (hi : i∈(gather S w B) '' S) (big : B< i) :
    (children S (gather S w B) R i={i} ∧ Rich S w (w i)) ∨
    ∃ j∈children S (gather S w B) R i, ¬Rich S w (w j) ∧
      ∃ k∈children S (gather S w B) R i, k≠j := by
  have si := m.subset hi
  by_cases e : Clean S w B i
  · left
    refine ⟨eq_singleton_iff_unique_mem.mpr ⟨m.self hi,?_⟩,e i si (Linked.refl _ _ _)⟩
    intro j hj
    obtain ⟨sj,f⟩ := m.mem.mp hj
    unfold gather at f
    split at f
    · exact f
    · rename_i bad
      have link := (first_spec (B:=B) sj).2
      rw [f] at link
      exact (bad (link.clean_iff.mp e)).elim
  right
  have same (j : ℕ) (sj : j∈S) (l : Linked S B i j) :
      j∈children S (gather S w B) R i := by
    apply m.mem.mpr
    have f := m.fixed hi
    have bad : ¬Clean S w B j := fun h => e (l.clean_iff.mpr h)
    refine ⟨sj,?_⟩
    rw [gather,if_neg bad,←l.first_eq]
    simpa [gather,e] using f
  unfold Clean at e
  push Not at e
  obtain ⟨j,sj,l,bad⟩ := e
  have hj := same j sj l
  refine ⟨j,hj,bad,?_⟩
  have lower := m.le _ sj
  rw [(m.mem.mp hj).2] at lower
  have ne : ¬Lonely S B j := fun h => bad (hb j (by omega) h)
  unfold Lonely at ne
  push Not at ne
  obtain ⟨k,sk,kj,a,b⟩ := ne sj
  exact ⟨k,same k sk (l.trans (Linked.near sj sk (by omega) (by omega))),kj⟩

#print axioms Quota.total
#print axioms gather_groups
end ThreeCubesResearch.XS.Sparse
