import Dec29FXMeshCells
import Dec29FXMeshSimplex

/-! Subdivision of a chain map at a prescribed scale. -/
namespace ThreeCubesResearch.MeshIncidence
open Finset

variable {I V : Type*}

/-- A chain is carried on A if every vertex of every surviving basis
element can be supplied by that original face. -/
def onFace {E : Type*} (blocks : V → Finset (Finset I)) (A : Finset I)
    (nodes : E → Finset V) (u : E → ℤ) : Prop :=
  ∀ e, u e ≠ 0 → ∀ v ∈ nodes e, A ∈ blocks v

variable {blocks : V → Finset (Finset I)} {A : Finset I}

theorem onFace.sub {E : Type*} {nodes : E → Finset V} {u v : E → ℤ}
    (p : onFace blocks A nodes u) (q : onFace blocks A nodes v) :
    onFace blocks A nodes (u - v) := by
  intro e h a ha
  by_cases hu : u e = 0
  · exact q e (by simpa [hu] using h) a ha
  · exact p e hu a ha

theorem onFace.add {E : Type*} {nodes : E → Finset V} {u v : E → ℤ}
    (p : onFace blocks A nodes u) (q : onFace blocks A nodes v) :
    onFace blocks A nodes (u + v) := by
  intro e h a ha
  by_cases hu : u e = 0
  · exact q e (by simpa [hu] using h) a ha
  · exact p e hu a ha

structure GridMap (I V : Type*) where
  pt : Coord I → V → ℤ
  line : Coord I → Coord I → Pair V → ℤ
  face : Coord I → Coord I → Coord I → Triple V → ℤ

variable [Fintype I] [DecidableEq V] [Fintype V]

structure Valid (blocks : V → Finset (Finset I)) (r : ℝ)
    (g : GridMap I V) : Prop where
  aug : ∀ x, ∑ v, g.pt x v = 1
  b1 : ∀ x y, bd pairBd (g.line x y) = g.pt y - g.pt x
  b2 : ∀ x y z, bd tripleBd (g.face x y z) = g.line y z - g.line x z + g.line x y
  b3 : ∀ {A : Finset I}, A.card ≤ 4 →
    ∀ {x y z w}, Weights A x → Weights A y → Weights A z → Weights A w →
      small4 r x y z w → g.face y z w - g.face x z w + g.face x y w - g.face x y z = 0
  c0 : ∀ {A : Finset I}, A.card ≤ 3 → ∀ {x}, Weights A x →
    ∀ v, g.pt x v ≠ 0 → A ∈ blocks v
  c1 : ∀ {A : Finset I}, A.card ≤ 3 →
    ∀ {x y}, Weights A x → Weights A y → near r x y →
      onFace blocks A edgeNodes (g.line x y)
  c2 : ∀ {A : Finset I}, A.card ≤ 3 →
    ∀ {x y z}, Weights A x → Weights A y → Weights A z → small3 r x y z →
      onFace blocks A triNodes (g.face x y z)

variable (g : GridMap I V)

noncomputable def joinEdge (x y z : Coord I) : Triple V → ℤ :=
  g.face x (mid x y) z - g.face y (mid x y) z

noncomputable def joinBoundary (x y z h : Coord I) : Triple V → ℤ :=
  joinEdge g y z h - joinEdge g x z h + joinEdge g x y h

noncomputable def divide : GridMap I V where
  pt := g.pt
  line x y := g.line x (mid x y) - g.line y (mid x y)
  face x y z := joinBoundary g x y z (centre x y z)

variable {g} {r : ℝ} {x y z w : Coord I}

theorem Valid.open_join (h : Valid blocks (3*r/4) g) (ha : A.card ≤ 4)
    (hx : Weights A x) (hy : Weights A y) (hz : Weights A z) (hw : Weights A w)
    (sm : small3 r x y z) (xn : near (3*r/4) x w)
    (yn : near (3*r/4) y w) (zn : near (3*r/4) z w) :
    joinEdge g x y (centre x y z) = joinEdge g x y w -
      g.face x (centre x y z) w + g.face y (centre x y z) w := by
  have h1 := sub_eq_zero.mp (h.b3 ha hx (hx.midpoint hy) (hx.centre hy hz) hw
    (sm.tip_left xn yn zn))
  have h2 := sub_eq_zero.mp (h.b3 ha hy (hx.midpoint hy) (hx.centre hy hz) hw
    (sm.tip_right xn yn zn))
  rw [joinEdge, ← h1, ← h2, joinEdge]
  abel

theorem Valid.open_face (h : Valid blocks (3*r/4) g) (ha : A.card ≤ 4)
    (hx : Weights A x) (hy : Weights A y) (hz : Weights A z) (hw : Weights A w)
    (sm : small3 r x y z) (xn : near (3*r/4) x w)
    (yn : near (3*r/4) y w) (zn : near (3*r/4) z w) :
    (divide g).face x y z = joinBoundary g x y z w := by
  have p := h.open_join ha hy hz hx hw sm.turn yn zn xn
  have q := h.open_join ha hx hz hy hw sm.swap.turn xn zn yn
  rw [centre_turn] at p
  rw [centre_turn,centre_swap] at q
  simp only [divide,joinBoundary]
  rw [p,q,h.open_join ha hx hy hz hw sm xn yn zn]
  abel

theorem Valid.join_carried (h : Valid blocks (3*r/4) g) (ha : A.card ≤ 3)
    (hx : Weights A x) (hy : Weights A y) (hz : Weights A z)
    (sm : small3 r x y z) :
    onFace blocks A triNodes (joinEdge g x y (centre x y z)) :=
  (h.c2 ha hx (hx.midpoint hy) (hx.centre hy hz) sm.left).sub
    (h.c2 ha hy (hx.midpoint hy) (hx.centre hy hz) sm.right)

theorem Valid.divide_step (h : Valid blocks (3*r/4) g) :
    Valid blocks r (divide g) := by
  refine ⟨h.aug, ?_, ?_, ?_, h.c0, ?_, ?_⟩
  · intro x y
    simp only [divide,bd_sub,h.b1]
    abel
  · intro x y z
    simp only [divide,joinBoundary,joinEdge,bd_sub,bd_add,h.b2]
    abel
  · intro A ha x y z w hx hy hz hw sm
    obtain ⟨a,b,c,d⟩ := sm.tips
    obtain ⟨abc,abd,acd,bcd⟩ := sm.faces
    have topw := hx.top hy hz hw
    rw [h.open_face ha hy hz hw topw abc b c d,
        h.open_face ha hx hz hw topw abd a c d,
        h.open_face ha hx hy hw topw acd a b d,
        h.open_face ha hx hy hz topw bcd a b c]
    simp only [joinBoundary]
    abel
  · intro A ha x y hx hy sm
    have s := sm.flip.shrink
    rw [mid_swap] at s
    exact (h.c1 ha hx (hx.midpoint hy) sm.shrink).sub (h.c1 ha hy (hx.midpoint hy) s)
  · intro A ha x y z hx hy hz sm
    have p := h.join_carried ha hy hz hx sm.turn
    have q := h.join_carried ha hx hz hy sm.swap.turn
    rw [centre_turn] at p
    rw [centre_turn,centre_swap] at q
    exact (p.sub q).add (h.join_carried ha hx hy hz sm)

theorem refine_scales (g : GridMap I V) (n : ℕ)
    (h : Valid blocks (r*(3/4)^n) g) :
    ∃ g' : GridMap I V, Valid blocks r g' := by
  induction n generalizing r with
  | zero =>
      exact ⟨g, by simpa using h⟩
  | succ n ih =>
      have cut : r * (3/4)^(n+1) = 3*r/4 * (3/4)^n := by ring
      rw [cut] at h
      obtain ⟨g',hg'⟩ := ih h
      exact ⟨divide g',hg'.divide_step⟩

variable [DecidableEq I]

def Valid.simplex (h : Valid blocks 1 g) : SimplexMap I (labels V) where
  vert i := g.pt (vertex i)
  edge i j := g.line (vertex i) (vertex j)
  tri i j k := g.face (vertex i) (vertex j) (vertex k)
  aug _ := h.aug _
  b₁ _ _ := h.b1 _ _
  b₂ _ _ _ := h.b2 _ _ _
  b₃ i j k l := by
    apply h.b3 (A := {i,j,k,l})
    · apply le_trans (card_insert_le _ _)
      apply Nat.add_le_add_right
      apply le_trans (card_insert_le _ _)
      apply Nat.add_le_add_right
      exact le_trans (card_insert_le _ _) (by simp)
    · exact vertex_weight (by simp)
    · exact vertex_weight (by simp)
    · exact vertex_weight (by simp)
    · exact vertex_weight (by simp)
    · exact ⟨⟨vertex_near _ _,vertex_near _ _,vertex_near _ _⟩,
        vertex_near _ _,vertex_near _ _,vertex_near _ _⟩

theorem Valid.to_carrier (h : Valid blocks 1 g)
    (sizes : ∀ v A, A ∈ blocks v → 0 < A.card ∧ A.card ≤ 3) :
    Carries h.simplex blocks := by
  refine ⟨sizes,?_,?_,?_⟩
  · intro i v hv
    exact h.c0 (A := {i}) (by simp) (vertex_weight (by simp)) _ hv
  · intro i j e he v hv
    have n : ({i,j} : Finset I).card ≤ 3 := le_trans (card_insert_le _ _) (by simp)
    exact h.c1 n (vertex_weight (by simp)) (vertex_weight (by simp))
      (vertex_near i j) e he v hv
  · intro i j k t ht v hv
    have n : ({i,j,k} : Finset I).card ≤ 3 := le_trans (card_insert_le _ _)
      (Nat.add_le_add_right (le_trans (card_insert_le _ _) (by simp)) 1)
    exact h.c2 n (vertex_weight (by simp)) (vertex_weight (by simp)) (vertex_weight (by simp))
      ⟨vertex_near i j,vertex_near i k,vertex_near j k⟩ t ht v hv

#print axioms Valid.divide_step
#print axioms refine_scales
#print axioms Valid.simplex
#print axioms Valid.to_carrier

end ThreeCubesResearch.MeshIncidence
