import Dec29FXMeshSubdivision

/-! Affine labels on small finite sets of points of a simplex. -/
namespace ThreeCubesResearch.MeshIncidence
open Finset

variable {I V : Type*} [Fintype I]

structure Patch (A : Finset I) (r : ℝ) (P : Finset (Coord I)) : Prop where
  support : ∀ x ∈ P, Weights A x
  diameter : ∀ x ∈ P, ∀ y ∈ P, near r x y

variable {A : Finset I} {P D : Finset (Coord I)} {r s : ℝ} {x y z w : Coord I}

theorem Patch.restrict (h : Patch A r P) (inc : D ⊆ P) : Patch A r D :=
  ⟨fun x hx => h.support x (inc hx),
    fun x hx y hy => h.diameter x (inc hx) y (inc hy)⟩

theorem Patch.enlarge (h : Patch A r P) (le : r ≤ s) : Patch A s P :=
  ⟨h.support,fun x hx y hy i => (h.diameter x hx y hy i).trans le⟩

theorem Patch.nonempty_face (h : Patch A r P) (ne : P.Nonempty) :
    0 < A.card := by
  obtain ⟨a,ha⟩ := ne
  have hs := h.support a ha
  by_contra h0
  have hz : A = ∅ := card_eq_zero.mp (by omega)
  have ht := hs.mass
  rw [sum_eq_zero (fun i _ => hs.support i (by simp [hz]))] at ht
  exact zero_ne_one ht

theorem Patch.one (hx : Weights A x) (hr : 0 ≤ r) : Patch A r {x} := by
  refine ⟨?_,?_⟩
  · simpa using hx
  · simpa using near.same hr x

theorem Patch.insert_left (h : Patch A r P) (hx : Weights A x)
    (hr : 0 ≤ r) (fit : ∀ y ∈ P, near r x y) :
    Patch A r (insert x P) := by
  refine ⟨?_,?_⟩
  · intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact hx
    · exact h.support y hy
  · intro u hu v hv
    rcases mem_insert.mp hu with rfl | hu' <;> rcases mem_insert.mp hv with rfl | hv'
    · exact near.same hr _
    · exact fit _ hv'
    · exact (fit _ hu').flip
    · exact h.diameter u hu' v hv'

theorem Patch.two (hx : Weights A x) (hy : Weights A y)
    (hr : 0 ≤ r) (h : near r x y) : Patch A r {x,y} :=
  (Patch.one hy hr).insert_left hx hr (by simpa using h)

theorem Patch.three (hx : Weights A x) (hy : Weights A y) (hz : Weights A z)
    (hr : 0 ≤ r) (h : small3 r x y z) : Patch A r {x,y,z} :=
  (Patch.two hy hz hr h.yz).insert_left hx hr (by simpa using And.intro h.xy h.xz)

theorem Patch.four (hx : Weights A x) (hy : Weights A y) (hz : Weights A z)
    (hw : Weights A w) (hr : 0 ≤ r) (h : small4 r x y z w) :
    Patch A r {x,y,z,w} :=
  (Patch.three hy hz hw hr h.faces.1).insert_left hx hr
    (by simpa using And.intro h.tri.xy (And.intro h.tri.xz h.xw))

variable (lab : Finset (Coord I) → V)

/-- A label is allowed at an original face if it occurs on a small patch there. -/
def available (r : ℝ) (A : Finset I) (v : V) : Prop :=
  ∃ P : Finset (Coord I), P.Nonempty ∧ Patch A r P ∧ lab P = v

noncomputable def labelBlocks (r : ℝ) (v : V) : Finset (Finset I) := by
  classical
  exact univ.filter fun A => A.card ≤ 3 ∧ available lab r A v

theorem in_labelBlocks {v : V} :
    A ∈ labelBlocks lab r v ↔ A.card ≤ 3 ∧ available lab r A v := by
  classical
  simp [labelBlocks]

theorem block_sizes (r : ℝ) (v : V) (B : Finset I) (h : B ∈ labelBlocks lab r v) :
    0 < B.card ∧ B.card ≤ 3 := by
  obtain ⟨len,C,ne,p,_⟩ := (in_labelBlocks lab).mp h
  exact ⟨p.nonempty_face ne,len⟩

theorem Patch.occurs (h : Patch A r P) (len : A.card ≤ 3)
    (inc : D ⊆ P) (ne : D.Nonempty) :
    A ∈ labelBlocks lab r (lab D) :=
  (in_labelBlocks lab).mpr ⟨len,D,ne,h.restrict inc,rfl⟩

/-- Distinct nested labels must increase rank up to two. -/
structure OrderedLabels (rank : V → ℕ) (r : ℝ) : Prop where
  bound : ∀ v, rank v ≤ 2
  step : ∀ {A : Finset I}, A.card ≤ 4 →
    ∀ {P D : Finset (Coord I)}, Patch A r P → D ⊆ P → D.Nonempty →
      stepRank rank (lab D) (lab P)

theorem OrderedLabels.less {rank : V → ℕ} (h : OrderedLabels lab rank r) (le : s ≤ r) :
    OrderedLabels lab rank s :=
  by
  refine ⟨h.bound,?_⟩
  intro A ha P D p inc ne
  exact h.step ha (p.enlarge le) inc ne

#print axioms Patch.four
#print axioms block_sizes
#print axioms Patch.occurs

end ThreeCubesResearch.MeshIncidence
