import Dec29FXMeshPatch

/-! Flags of nested affine labels provide the initial chain map. -/
namespace ThreeCubesResearch.MeshIncidence
open Finset

variable {I V : Type*} [Fintype I] [DecidableEq V]
  (lab : Finset (Coord I) → V)

noncomputable def flagLine (x y : Coord I) : Pair V → ℤ :=
  path (lab {x}) (lab {x,y}) - path (lab {y}) (lab {x,y})

noncomputable def segment (x y : Coord I) (P : Finset (Coord I)) : Triple V → ℤ :=
  cell (lab {x}) (lab {x,y}) (lab P) - cell (lab {y}) (lab {x,y}) (lab P)

noncomputable def flagFace (x y z : Coord I) : Triple V → ℤ :=
  segment lab y z {x,y,z} - segment lab x z {x,y,z} + segment lab x y {x,y,z}

noncomputable def flags : GridMap I V where
  pt x := atom (lab {x})
  line := flagLine lab
  face := flagFace lab

variable [Fintype V]

theorem boundary_flagLine (x y : Coord I) :
    bd pairBd (flagLine lab x y) = atom (lab {y}) - atom (lab {x}) := by
  simp only [flagLine,bd_sub,bd_path]
  abel

theorem boundary_flagFace (x y z : Coord I) :
    bd tripleBd (flagFace lab x y z) =
      flagLine lab y z - flagLine lab x z + flagLine lab x y := by
  simp only [flagFace,segment,bd_sub,bd_add,bd_cell,flagLine]
  abel

variable {A : Finset I} {P D : Finset (Coord I)} {r : ℝ} {rank : V → ℕ}
  {x y z w : Coord I}

theorem segment_fixed (ord : OrderedLabels lab rank r)
    (ha : A.card ≤ 4) (p : Patch A r P) (inc : D ⊆ P) (hx : x ∈ D) (hy : y ∈ D) :
    bd (addTip (lab P)) (bd tripleBd (segment lab x y D)) = segment lab x y D := by
  have dp := p.restrict inc
  have si : ({x,y} : Finset (Coord I)) ⊆ D := insert_subset hx (singleton_subset_iff.mpr hy)
  have sp := dp.restrict si
  have xo := ord.step ha sp (D := {x}) (by simp) (by simp)
  have yo := ord.step ha sp (D := {y}) (by simp) (by simp)
  have do' := ord.step ha dp si (by simp)
  have po := ord.step ha p inc ⟨x,hx⟩
  rw [segment,bd_sub,bd_sub,close_three xo do' po (ord.bound _),
      close_three yo do' po (ord.bound _)]

theorem face_fixed (ord : OrderedLabels lab rank r)
    (ha : A.card ≤ 4) (p : Patch A r P) (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ P) :
    flagFace lab x y z = bd (addTip (lab P))
      (flagLine lab y z - flagLine lab x z + flagLine lab x y) := by
  have inc : ({x,y,z} : Finset (Coord I)) ⊆ P := insert_subset hx
    (insert_subset hy (singleton_subset_iff.mpr hz))
  have dx : x ∈ ({x,y,z} : Finset (Coord I)) := by simp
  have dy : y ∈ ({x,y,z} : Finset (Coord I)) := by simp
  have dz : z ∈ ({x,y,z} : Finset (Coord I)) := by simp
  rw [← boundary_flagFace,flagFace,bd_add,bd_sub,bd_add,bd_sub,
      segment_fixed lab ord ha p inc dy dz,
      segment_fixed lab ord ha p inc dx dz,
      segment_fixed lab ord ha p inc dx dy]

theorem boundary_four (ord : OrderedLabels lab rank r) (hr : 0 ≤ r)
    (ha : A.card ≤ 4) (hx : Weights A x) (hy : Weights A y)
    (hz : Weights A z) (hw : Weights A w) (sm : small4 r x y z w) :
    flagFace lab y z w - flagFace lab x z w +
      flagFace lab x y w - flagFace lab x y z = 0 := by
  let P : Finset (Coord I) := {x,y,z,w}
  have p : Patch A r P := Patch.four hx hy hz hw hr sm
  have dx : x ∈ P := by simp [P]
  have dy : y ∈ P := by simp [P]
  have dz : z ∈ P := by simp [P]
  have dw : w ∈ P := by simp [P]
  rw [face_fixed lab ord ha p dy dz dw,face_fixed lab ord ha p dx dz dw,
      face_fixed lab ord ha p dx dy dw,face_fixed lab ord ha p dx dy dz]
  simp only [bd_add,bd_sub]
  abel

omit [Fintype I] [Fintype V] in
theorem path_onFace {B : V → Finset (Finset I)} {a b : V}
    (ha : A ∈ B a) (hb : A ∈ B b) :
    onFace B A edgeNodes (path a b) := by
  intro e he v hv
  rw [path_support he] at hv
  simp only [edgeNodes,mem_insert,mem_singleton] at hv
  rcases hv with rfl | rfl <;> assumption

omit [Fintype I] [Fintype V] in
theorem cell_onFace {B : V → Finset (Finset I)} {a b c : V}
    (ha : A ∈ B a) (hb : A ∈ B b) (hc : A ∈ B c) :
    onFace B A triNodes (cell a b c) := by
  intro t ht v hv
  rw [cell_support ht] at hv
  simp only [triNodes,mem_insert,mem_singleton] at hv
  rcases hv with rfl | rfl | rfl <;> assumption

omit [Fintype V] in
theorem line_onFace (p : Patch A r {x,y}) (ha : A.card ≤ 3) :
    onFace (labelBlocks lab r) A edgeNodes (flagLine lab x y) := by
  have hx := Patch.occurs lab p ha (D := {x}) (by simp) (by simp)
  have hy := Patch.occurs lab p ha (D := {y}) (by simp) (by simp)
  have hxy := Patch.occurs lab p ha (D := {x,y}) (by simp) (by simp)
  exact (path_onFace hx hxy).sub (path_onFace hy hxy)

omit [Fintype V] in
theorem segment_onFace (p : Patch A r P) (ha : A.card ≤ 3)
    (hx : x ∈ P) (hy : y ∈ P) :
    onFace (labelBlocks lab r) A triNodes (segment lab x y P) := by
  have a := Patch.occurs lab p ha (D := {x}) (by simp [hx]) (by simp)
  have b := Patch.occurs lab p ha (D := {y}) (by simp [hy]) (by simp)
  have c := Patch.occurs lab p ha (D := {x,y}) (insert_subset hx (singleton_subset_iff.mpr hy)) (by simp)
  have d := Patch.occurs lab p ha (D := P) (by simp) ⟨x,hx⟩
  exact (cell_onFace a c d).sub (cell_onFace b c d)

theorem valid_flags (ord : OrderedLabels lab rank r) (hr : 0 ≤ r) :
    Valid (labelBlocks lab r) r (flags lab) := by
  refine ⟨fun x => aug_atom _,boundary_flagLine lab,boundary_flagFace lab,
    ?_,?_,?_,?_⟩
  · intro A ha x y z w hx hy hz hw sm
    exact boundary_four lab ord hr ha hx hy hz hw sm
  · intro A ha x hx v hv
    have h : atom (lab {x}) v ≠ 0 := hv
    rw [← eq_of_atom h]
    exact Patch.occurs lab (Patch.one hx hr) ha (by simp) (by simp)
  · intro A ha x y hx hy sm
    exact line_onFace lab (Patch.two hx hy hr sm) ha
  · intro A ha x y z hx hy hz sm
    have p := Patch.three hx hy hz hr sm
    have dx : x ∈ ({x,y,z} : Finset (Coord I)) := by simp
    have dy : y ∈ ({x,y,z} : Finset (Coord I)) := by simp
    have dz : z ∈ ({x,y,z} : Finset (Coord I)) := by simp
    exact ((segment_onFace lab p ha dy dz).sub
      (segment_onFace lab p ha dx dz)).add (segment_onFace lab p ha dx dy)

/-- The overlap conclusion for arbitrary finite labels on patches at
any positive resolution. -/
theorem overlap_labels (ord : OrderedLabels lab rank r) (hr : 0 < r)
    {s : ℕ} (many : 9 * (s - 1) < Fintype.card I) :
    ∃ (v : V) (G : Finset (Finset I)), s ≤ G.card ∧
      (G : Set (Finset I)).PairwiseDisjoint id ∧
      ∀ B ∈ G, B.card ≤ 3 ∧ available lab r B v := by
  classical
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hr (show (3:ℝ)/4 < 1 by norm_num)
  let r' := (1:ℝ) * (3/4)^n
  have le : r' ≤ r := by simpa [r'] using hn.le
  have ord' := OrderedLabels.less lab ord le
  have start := valid_flags lab ord' (show 0 ≤ r' by unfold r'; positivity)
  obtain ⟨g,hg⟩ := refine_scales (flags lab) n (r := 1) start
  obtain ⟨v,G,sub,disj,len⟩ :=
    overlap (hg.to_carrier (block_sizes lab r')) many
  refine ⟨v,G,len,disj,?_⟩
  intro B hB
  obtain ⟨size,P,ne,p,hp⟩ := (in_labelBlocks lab).mp (sub hB)
  exact ⟨size,P,ne,p.enlarge le,hp⟩

#print axioms segment_fixed
#print axioms boundary_four
#print axioms valid_flags
#print axioms overlap_labels

end ThreeCubesResearch.MeshIncidence
