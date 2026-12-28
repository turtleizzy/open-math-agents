import Dec28XSLinks

/-! Gather only groups containing a label with no arbitrarily distant
isolated occurrences. Previously isolated occurrences remain available. -/
namespace ThreeCubesResearch.XS.Sparse

open Finset Filter
open scoped Classical

variable {S : Set ℕ} {R B i j M : ℕ} {ρ : ℕ → ℕ} {w : ℕ → Label}

def Rich (S : Set ℕ) (w : ℕ → Label) (a : Label) : Prop :=
  ∀ M, ∃ i, M< i ∧ w i=a ∧ Lonely S M i

def Palette (S : Set ℕ) (w : ℕ → Label) : Prop :=
  ∃ A : Finset Label, ∀ i ∈ S, w i ∈ A

theorem Palette.radius (a : Palette S w) :
    ∃ B, ∀ i>B, Lonely S B i → Rich S w (w i) := by
  obtain ⟨A,hA⟩ := a
  have cutoff : ∀ᶠ B : ℕ in atTop, ∀ v∈A, ∀ i>B, w i=v → Lonely S B i → Rich S w v := by
    simp only [Finset.eventually_all]
    intro v _
    by_cases r : Rich S w v
    · exact Eventually.of_forall (fun _ _ _ _ _ => r)
    have t := r
    unfold Rich at t
    push Not at t
    obtain ⟨B,hB⟩ := t
    filter_upwards [eventually_ge_atTop B] with D hd i hi wi l
    exact (hB i (by omega) wi (l.shrink hd)).elim
  obtain ⟨B,hB⟩ := cutoff.exists
  exact ⟨B,fun i hi li => hB _ (hA _ li.1) i hi rfl li⟩

def Clean (S : Set ℕ) (w : ℕ → Label) (B i : ℕ) : Prop :=
  ∀ j∈S, Linked S B i j → Rich S w (w j)

theorem Linked.clean_iff (h : Linked S B i j) : Clean S w B i ↔ Clean S w B j :=
  ⟨fun hi k sk lk => hi k sk (h.trans lk),fun hj k sk lk => hj k sk (h.symm.trans lk)⟩

noncomputable def gather (S : Set ℕ) (w : ℕ → Label) (B i : ℕ) : ℕ :=
  if Clean S w B i then i else first S B i

structure Moves (S : Set ℕ) (ρ : ℕ → ℕ) (R : ℕ) : Prop where
  range : ∀ i∈S, ρ i∈S
  le : ∀ i∈S, ρ i≤ i
  span : ∀ i∈S, i≤ρ i+R
  idem : ∀ i∈S, ρ (ρ i)=ρ i

theorem gather_moves (b : Bounded S) (w : ℕ → Label) (B : ℕ) :
    ∃ R, Moves S (gather S w B) R := by
  obtain ⟨R,hr⟩ := b.reach B
  refine ⟨R,?_,?_,?_,?_⟩
  · intro i hi
    unfold gather
    split
    · exact hi
    · exact (first_spec hi).1
  · intro i hi
    unfold gather
    split
    · exact le_rfl
    · exact first_le hi
  · intro i hi
    unfold gather
    split
    · omega
    · exact hr _ _ (first_spec hi).2
  · intro i hi
    by_cases t : Clean S w B i
    · simp [gather,t]
    have e := (first_spec (B:=B) hi).2
    have u : ¬Clean S w B (first S B i) := fun h => t (e.clean_iff.mp h)
    simp only [gather,if_neg t,if_neg u]
    exact e.first_eq

noncomputable def children (S : Set ℕ) (ρ : ℕ → ℕ) (R i : ℕ) : Finset ℕ :=
  (box S i (i+R)).filter (fun j => ρ j=i)

theorem Moves.mem (m : Moves S ρ R) :
    j∈children S ρ R i ↔ j∈S ∧ ρ j=i := by
  rw [children,mem_filter,in_box]
  exact ⟨fun h => ⟨h.1.2.2,h.2⟩,fun h =>
    ⟨⟨h.2 ▸ m.le _ h.1,h.2 ▸ m.span _ h.1,h.1⟩,h.2⟩⟩

theorem Moves.subset (m : Moves S ρ R) : ρ '' S ⊆ S := by
  rintro _ ⟨i,hi,rfl⟩
  exact m.range _ hi

theorem Moves.fixed (m : Moves S ρ R) (h : i∈ρ '' S) : ρ i=i := by
  obtain ⟨i,hi,rfl⟩ := h
  exact m.idem _ hi

theorem Moves.self (m : Moves S ρ R) (h : i∈ρ '' S) : i∈children S ρ R i :=
  m.mem.mpr ⟨m.subset h,m.fixed h⟩

theorem Moves.alone (m : Moves S ρ R) (l : Lonely S M i) (d : R≤M) :
    i∈ρ '' S ∧ children S ρ R i={i} := by
  have e : ρ i=i := by
    by_contra ne
    have := l.2 _ (m.range _ l.1) ne
    have := m.le _ l.1
    have := m.span _ l.1
    omega
  have hi : i∈ρ '' S := ⟨i,l.1,e⟩
  refine ⟨hi,eq_singleton_iff_unique_mem.mpr ⟨m.self hi,?_⟩⟩
  intro j hj
  obtain ⟨s,k⟩ := m.mem.mp hj
  by_contra ne
  have := l.2 _ s ne
  have := m.le _ s
  have := m.span _ s
  omega

#print axioms gather_moves
end ThreeCubesResearch.XS.Sparse
