import Dec29FXMeshCovering

/-! The normalized low-dimensional chains used for the affine labels. -/
namespace ThreeCubesResearch.MeshIncidence

open Finset

abbrev Pair (V : Type*) := V × V
abbrev Triple (V : Type*) := V × V × V

section Atoms

variable {A B : Type*}

def atom [DecidableEq A] (a : A) (b : A) : ℤ :=
  if a = b then 1 else 0

@[simp] theorem bd_zero [Fintype A] (d : A → B → ℤ) : bd d 0 = 0 := by
  ext
  simp [bd]

@[simp] theorem bd_add [Fintype A] (d : A → B → ℤ) (x y : A → ℤ) :
    bd d (x + y) = bd d x + bd d y := by
  ext b
  simp only [bd, Pi.add_apply, add_mul, sum_add_distrib]

@[simp] theorem bd_atom [Fintype A] [DecidableEq A] (d : A → B → ℤ) (a : A) :
    bd d (atom a) = d a := by
  ext b
  simp [atom,bd]

@[simp] theorem aug_atom [Fintype A] [DecidableEq A] (a : A) :
    ∑ b, atom a b = 1 := by simp [atom]

theorem eq_of_atom {a b : A} [DecidableEq A] (h : atom a b ≠ 0) : a = b := by
  by_contra hab
  exact h (if_neg hab)

end Atoms

variable {V : Type*} [DecidableEq V]

def path (a b : V) : Pair V → ℤ :=
  if a = b then 0 else atom (a,b)

def cell (a b c : V) : Triple V → ℤ :=
  if a = b then 0 else if b = c then 0 else atom (a,b,c)

def pairBd (e : Pair V) : V → ℤ := atom e.2 - atom e.1

def tripleBd (t : Triple V) : Pair V → ℤ :=
  path t.2.1 t.2.2 - path t.1 t.2.2 + path t.1 t.2.1

def addTip (h : V) (e : Pair V) : Triple V → ℤ :=
  cell e.1 e.2 h

def edgeNodes (e : Pair V) : Finset V := {e.1,e.2}
def triNodes (t : Triple V) : Finset V := {t.1,t.2.1,t.2.2}

@[simp] theorem path_self (a : V) : path a a = 0 := if_pos rfl

theorem path_support {a b : V} {e : Pair V} (h : path a b e ≠ 0) :
    e = (a,b) := by
  by_cases hab : a = b
  · exact (h (by simp [hab])).elim
  rw [path,if_neg hab] at h
  exact (eq_of_atom h).symm

theorem cell_support {a b c : V} {t : Triple V} (h : cell a b c t ≠ 0) :
    t = (a,b,c) := by
  by_cases hab : a = b
  · exact (h (by simp [cell,hab])).elim
  by_cases hbc : b = c
  · exact (h (by simp [cell,hbc])).elim
  rw [cell,if_neg hab, if_neg hbc] at h
  exact (eq_of_atom h).symm

theorem pair_mem (e : Pair V) (v : V) (h : pairBd e v ≠ 0) :
    v ∈ edgeNodes e := by
  by_contra hn
  simp only [edgeNodes, mem_insert, mem_singleton, not_or] at hn
  exact h (by simp [pairBd, atom, Ne.symm hn.1, Ne.symm hn.2])

theorem triple_mem (t : Triple V) (e : Pair V) (h : tripleBd t e ≠ 0) :
    edgeNodes e ⊆ triNodes t := by
  by_contra hn
  have p : path t.2.1 t.2.2 e = 0 := by
    by_contra h'
    apply hn
    rw [path_support h']
    simp [edgeNodes,triNodes]
  have q : path t.1 t.2.2 e = 0 := by
    by_contra h'
    apply hn
    rw [path_support h']
    simp [edgeNodes,triNodes]
  have r : path t.1 t.2.1 e = 0 := by
    by_contra h'
    apply hn
    rw [path_support h']
    simp [edgeNodes,triNodes]
  exact h (by simp [tripleBd,p,q,r])

variable [Fintype V]

@[simp] theorem bd_path (a b : V) : bd pairBd (path a b) = atom b - atom a := by
  by_cases h : a = b
  · simp [h]
  simp [path,h,pairBd]

@[simp] theorem bd_cell (a b c : V) :
    bd tripleBd (cell a b c) = path b c - path a c + path a b := by
  by_cases hab : a = b
  · simp [cell,hab]
  by_cases hbc : b = c
  · subst c
    simp [cell,hab]
  simp [cell,hab,hbc,tripleBd]

@[simp] theorem tip_path (a b h : V) :
    bd (addTip h) (path a b) = cell a b h := by
  by_cases hab : a = b
  · simp [cell,hab]
  simp [path,hab,addTip]

def labels (V : Type*) [Fintype V] [DecidableEq V] :
    Target ℤ V (Pair V) (Triple V) where
  d₁ := pairBd
  d₂ := tripleBd
  edge := edgeNodes
  tri := triNodes
  aug := by
    intro e
    simp [pairBd,sum_sub_distrib]
  comp := by
    intro t v
    simp only [tripleBd,bd_add,bd_sub,bd_path,Pi.sub_apply,Pi.add_apply]
    ring
  edgeSize := by
    intro e
    exact le_trans (card_insert_le _ _) (by simp)
  triSize := by
    intro t
    exact le_trans (card_insert_le _ _)
      (Nat.add_le_add_right (le_trans (card_insert_le _ _) (by simp)) 1)
  edgeMem := pair_mem
  triMem := triple_mem

/-- Only equality or a strict increase of rank is needed. -/
def stepRank (r : V → ℕ) (a b : V) := a = b ∨ r a < r b

theorem close_three {a b c h : V} {r : V → ℕ}
    (p : stepRank r a b) (q : stepRank r b c)
    (s : stepRank r c h) (t : r h ≤ 2) :
    bd (addTip h) (bd tripleBd (cell a b c)) = cell a b c := by
  rcases p with rfl | p
  · simp [cell]
  rcases q with rfl | q
  · simp [cell]
  rcases s with rfl | s
  · rw [bd_cell]
    simp only [bd_add, bd_sub, tip_path]
    simp [cell]
  omega

#print axioms labels
#print axioms close_three
#print axioms bd_cell

end ThreeCubesResearch.MeshIncidence
