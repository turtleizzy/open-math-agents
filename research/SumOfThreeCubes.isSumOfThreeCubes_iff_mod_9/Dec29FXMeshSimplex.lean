import Mathlib

/-! Barycentric subdivision in at most three dimensions. -/
namespace ThreeCubesResearch.MeshIncidence

abbrev Coord (I : Type*) := I → ℝ

variable {I : Type*}

noncomputable def mid (x y : Coord I) : Coord I := fun i => (x i + y i) / 2
noncomputable def centre (x y z : Coord I) : Coord I := fun i => (x i + y i + z i) / 3
noncomputable def top (x y z w : Coord I) : Coord I := fun i => (x i + y i + z i + w i) / 4

def near (r : ℝ) (x y : Coord I) : Prop := ∀ i, |x i - y i| ≤ r

structure small3 (r : ℝ) (x y z : Coord I) : Prop where
  xy : near r x y
  xz : near r x z
  yz : near r y z

structure small4 (r : ℝ) (x y z w : Coord I) : Prop where
  tri : small3 r x y z
  xw : near r x w
  yw : near r y w
  zw : near r z w

variable {r : ℝ} {x y z w : Coord I}

theorem near.flip (h : near r x y) : near r y x :=
  fun i => by rw [abs_sub_comm]; exact h i

theorem near.same (hx : 0 ≤ r) (x : Coord I) : near r x x :=
  fun _ => by simpa using hx

theorem near.mid_left (p : near r x w) (q : near r y w) : near r (mid x y) w := by
  intro i
  have u := abs_le.mp (p i)
  have v := abs_le.mp (q i)
  simp only [mid, abs_le]
  constructor <;> linarith

theorem near.centre_left (p : near r x w) (q : near r y w) (s : near r z w) :
    near r (centre x y z) w := by
  intro i
  have u := abs_le.mp (p i)
  have v := abs_le.mp (q i)
  have t := abs_le.mp (s i)
  simp only [centre, abs_le]
  constructor <;> linarith

theorem near.shrink (h : near r x y) : near (3*r/4) x (mid x y) := by
  intro i
  have u := abs_le.mp (h i)
  simp only [mid, abs_le]
  constructor <;> linarith

theorem small3.swap (h : small3 r x y z) : small3 r y x z :=
  ⟨h.xy.flip, h.yz, h.xz⟩

theorem small3.turn (h : small3 r x y z) : small3 r y z x :=
  ⟨h.yz, h.xy.flip, h.xz.flip⟩

theorem small3.tip (h : small3 r x y z) : near (3*r/4) x (centre x y z) := by
  intro i
  have u := abs_le.mp (h.xy i)
  have v := abs_le.mp (h.xz i)
  simp only [centre, abs_le]
  constructor <;> linarith

theorem mid_swap (x y : Coord I) : mid y x = mid x y := by
  ext
  simp only [mid, add_comm]

theorem centre_swap (x y z : Coord I) : centre y x z = centre x y z := by
  ext
  simp only [centre]
  ring

theorem centre_turn (x y z : Coord I) : centre y z x = centre x y z := by
  ext
  simp only [centre]
  ring

theorem small3.left (h : small3 r x y z) :
    small3 (3*r/4) x (mid x y) (centre x y z) := by
  refine ⟨h.xy.shrink,h.tip,near.mid_left h.tip ?_⟩
  rw [← centre_swap]
  exact h.swap.tip

theorem small3.right (h : small3 r x y z) :
    small3 (3*r/4) y (mid x y) (centre x y z) := by
  rw [← mid_swap, ← centre_swap]
  exact h.swap.left

theorem small4.faces (h : small4 r x y z w) :
    small3 r y z w ∧ small3 r x z w ∧ small3 r x y w ∧ small3 r x y z :=
  ⟨⟨h.tri.yz,h.yw,h.zw⟩,⟨h.tri.xz,h.xw,h.zw⟩,⟨h.tri.xy,h.xw,h.yw⟩,h.tri⟩

theorem small4.tips (h : small4 r x y z w) :
    near (3*r/4) x (top x y z w) ∧ near (3*r/4) y (top x y z w) ∧
    near (3*r/4) z (top x y z w) ∧ near (3*r/4) w (top x y z w) := by
  refine ⟨?_,?_,?_,?_⟩ <;> intro i <;>
    have a := abs_le.mp (h.tri.xy i) <;>
    have b := abs_le.mp (h.tri.xz i) <;>
    have c := abs_le.mp (h.tri.yz i) <;>
    have d := abs_le.mp (h.xw i) <;>
    have e := abs_le.mp (h.yw i) <;>
    have f := abs_le.mp (h.zw i) <;>
    simp only [top, abs_le] <;> constructor <;> linarith

theorem small3.tip_left (h : small3 r x y z)
    (hx : near (3*r/4) x w) (hy : near (3*r/4) y w) (hz : near (3*r/4) z w) :
    small4 (3*r/4) x (mid x y) (centre x y z) w :=
  ⟨h.left,hx,hx.mid_left hy,hx.centre_left hy hz⟩

theorem small3.tip_right (h : small3 r x y z)
    (hx : near (3*r/4) x w) (hy : near (3*r/4) y w) (hz : near (3*r/4) z w) :
    small4 (3*r/4) y (mid x y) (centre x y z) w :=
  ⟨h.right,hy,hx.mid_left hy,hx.centre_left hy hz⟩

variable [Fintype I]

structure Weights (A : Finset I) (x : Coord I) : Prop where
  pos : ∀ i, 0 ≤ x i
  mass : ∑ i, x i = 1
  support : ∀ i, i ∉ A → x i = 0

variable {A : Finset I}

theorem Weights.midpoint (hx : Weights A x) (hy : Weights A y) :
    Weights A (mid x y) := by
  refine ⟨fun i => div_nonneg (add_nonneg (hx.pos i) (hy.pos i)) (by norm_num),?_,?_⟩
  · rw [show (∑ i, mid x y i) = ∑ i, (x i + y i) / 2 from rfl,
        ← Finset.sum_div, Finset.sum_add_distrib, hx.mass, hy.mass]
    norm_num
  · intro i hi
    simp [mid,hx.support i hi,hy.support i hi]

theorem Weights.centre (hx : Weights A x) (hy : Weights A y) (hz : Weights A z) :
    Weights A (centre x y z) := by
  refine ⟨fun i => div_nonneg
    (add_nonneg (add_nonneg (hx.pos i) (hy.pos i)) (hz.pos i)) (by norm_num),?_,?_⟩
  · simp only [MeshIncidence.centre, ← Finset.sum_div, Finset.sum_add_distrib,
      hx.mass, hy.mass, hz.mass]
    norm_num
  · intro i hi
    simp [MeshIncidence.centre,hx.support i hi,hy.support i hi,hz.support i hi]

theorem Weights.top (hx : Weights A x) (hy : Weights A y)
    (hz : Weights A z) (hw : Weights A w) :
    Weights A (top x y z w) := by
  refine ⟨fun i => div_nonneg
    (add_nonneg (add_nonneg (add_nonneg (hx.pos i) (hy.pos i)) (hz.pos i))
      (hw.pos i)) (by norm_num),?_,?_⟩
  · simp only [MeshIncidence.top, ← Finset.sum_div, Finset.sum_add_distrib,
      hx.mass, hy.mass, hz.mass, hw.mass]
    norm_num
  · intro i hi
    simp [MeshIncidence.top,hx.support i hi,hy.support i hi,hz.support i hi,hw.support i hi]

theorem Weights.le_one (hx : Weights A x) (i : I) : x i ≤ 1 :=
  hx.mass ▸ Finset.single_le_sum (f := x) (fun j _ => hx.pos j) (Finset.mem_univ i)

theorem Weights.close (hx : Weights A x) (hy : Weights A y) : near 1 x y := by
  intro i
  rw [abs_le]
  constructor <;> linarith [hx.pos i, hy.pos i, hx.le_one i, hy.le_one i]

variable [DecidableEq I]

def vertex (i : I) : Coord I := fun j => if i = j then 1 else 0

theorem vertex_weight {i : I} (hi : i ∈ A) : Weights A (vertex i) := by
  refine ⟨fun j => by unfold vertex; split <;> norm_num, by simp [vertex], ?_⟩
  intro j hj
  exact if_neg (fun h : i = j => hj (h ▸ hi))

theorem vertex_near (i j : I) : near 1 (vertex i) (vertex j) :=
  (vertex_weight (A := Finset.univ) (Finset.mem_univ i)).close
    (vertex_weight (Finset.mem_univ j))

#print axioms small4.tips
#print axioms small3.tip_left
#print axioms Weights.top
#print axioms vertex_near

end ThreeCubesResearch.MeshIncidence
