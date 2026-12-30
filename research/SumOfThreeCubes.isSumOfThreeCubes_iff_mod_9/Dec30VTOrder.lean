import Dec30VTGate

/-! Number candidate labels by their first appearance. No loss for the number of earlier lists. -/
namespace ThreeCubesResearch.VT.Menu

open Finset NX.Toric Monitor CubeDetect
open scoped Classical

set_option maxHeartbeats 1900000

noncomputable section

variable {n a b c : ℤ} {G H : ℕ}

theorem nested (e : G≤H) : candidates n G ⊆ candidates n H := by
  intro x h
  obtain ⟨g,u,w⟩ := mem_biUnion.mp h
  obtain ⟨i,j⟩ := mem_Icc.mp u
  exact mem_biUnion.mpr ⟨g,mem_Icc.mpr ⟨i,j.trans e⟩,w⟩

def arrival (n a : ℤ) :=
  if h : ∃ G : ℕ, a ∈ candidates n G then Nat.find h else 0

theorem entered (e : a ∈ candidates n G) :
    a∈candidates n (arrival n a) ∧ arrival n a≤G := by
  have t : ∃ G : ℕ, a ∈ candidates n G := ⟨G,e⟩
  rw [arrival,dif_pos t]
  exact ⟨Nat.find_spec t,Nat.find_min' t e⟩

def Precedes (n a b : ℤ) :=
  arrival n a < arrival n b ∨ arrival n a=arrival n b ∧ a<b

theorem Precedes.step (e : Precedes n a b) : arrival n a ≤ arrival n b := by
  unfold Precedes at e; omega

theorem Precedes.trans (e : Precedes n a b) (f : Precedes n b c) : Precedes n a c := by
  unfold Precedes at *; omega

def before (n b : ℤ) := (candidates n (arrival n b)).filter (fun a => Precedes n a b)

def code (n b : ℤ) := (before n b).card

theorem misses (n a : ℤ) : a ∉ before n a := by
  intro z
  have h : Precedes n a a := (mem_filter.mp z).2
  unfold Precedes at h; omega

theorem cheaper (w : a∈candidates n G) : code n a < (candidates n G).card := by
  apply card_lt_card
  exact ⟨(filter_subset ..).trans (nested (entered w).2),fun i => misses n a (i w)⟩

theorem smaller (w : a∈candidates n G) (e : Precedes n a b) : code n a < code n b := by
  apply card_lt_card
  constructor
  · intro x u
    obtain ⟨i,j⟩ := mem_filter.mp u
    exact mem_filter.mpr ⟨nested e.step i,j.trans e⟩
  intro u
  exact misses n a (u (mem_filter.mpr ⟨nested e.step (entered w).1,e⟩))

theorem unique (w : a∈candidates n G) (y : b∈candidates n H)
    (e : code n a=code n b) : a=b := by
  have x : ¬Precedes n a b := fun u => (smaller w u).ne e
  have z : ¬Precedes n b a := fun u => (smaller y u).ne e.symm
  unfold Precedes at *
  omega

def At (n : ℤ) (i : ℕ) (a : ℤ) := ∃ G, a∈candidates n G ∧ code n a=i

def lookup (n : ℤ) (i : ℕ) :=
  if h : ∃ a, At n i a then Classical.choose h else 0

def table (j i : ℕ) := lookup (Index.numbering.symm j) i

theorem lookup_code (w : a∈candidates n G) : table (Index.numbering n) (code n a)=a := by
  have y : ∃ b, At n (code n a) b := ⟨a,G,w,rfl⟩
  rw [table,Equiv.symm_apply_apply,lookup,dif_pos y]
  obtain ⟨_,k,z⟩ := Classical.choose_spec y
  exact unique k w z

#print axioms lookup_code
#print axioms cheaper

end

end ThreeCubesResearch.VT.Menu
