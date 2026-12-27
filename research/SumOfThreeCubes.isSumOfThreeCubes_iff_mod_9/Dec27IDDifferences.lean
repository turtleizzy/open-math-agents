import Dec27IDPowers

/-! Closed periodic subsets of ℝ model closed subsets of the circle.
This is the difference-set step of the topological Furstenberg theorem. -/

namespace ThreeCubesResearch.ID
open Set Filter Topology

variable {p q : ℕ} {E : Set ℝ}

structure CircleSet (p q : ℕ) (E : Set ℝ) : Prop where
  closed : IsClosed E
  period : ∀ x ∈ E, ∀ z : ℤ, x+z ∈ E
  fst : Stable p E
  snd : Stable q E

def Torsion (x : ℝ) : Prop := ∃ d : ℕ, 0<d ∧ ∃ z : ℤ, (d:ℝ)*x=z

def Diffs (E : Set ℝ) := {d : ℝ | ∃ x ∈ E, x+d ∈ E}

theorem CircleSet.fract (h : CircleSet p q E) {x : ℝ} (hx : x ∈ E) :
    Int.fract x ∈ E := by
  simpa only [Int.fract,Int.cast_neg,sub_eq_add_neg] using h.period x hx (-⌊x⌋)

private theorem CircleSet.diffsClosed (h : CircleSet p q E) :
    IsClosed (Diffs E) := by
  apply IsSeqClosed.isClosed
  intro u d hu hd
  have ht (i : ℕ) : ∃ x ∈ E, x+u i ∈ E := hu i
  choose x hx hy using ht
  let v (i : ℕ) := Int.fract (x i)
  have hv (i : ℕ) : v i ∈ Icc (0:ℝ) 1 :=
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  obtain ⟨a,_,φ,hφ,ha⟩ := isCompact_Icc.tendsto_subseq hv
  have hw (i : ℕ) : v i+u i ∈ E := by
    have hh := h.period _ (hy i) (-⌊x i⌋)
    rw [Int.cast_neg,add_right_comm] at hh
    exact hh
  refine ⟨a,h.closed.mem_of_tendsto ha (Eventually.of_forall
    (fun i => h.fract (hx (φ i)))),?_⟩
  exact h.closed.mem_of_tendsto (ha.add (hd.comp hφ.tendsto_atTop))
    (Eventually.of_forall (fun i => hw (φ i)))

private theorem stable_diffs {a : ℝ} (h : Stable a E) : Stable a (Diffs E) := by
  rintro d ⟨x,hx,hx'⟩
  exact ⟨a*x,h _ hx,by rw [←mul_add];exact h _ hx'⟩

private theorem fract_unique (hp : 1<p) {x : ℝ} (hx : ¬Torsion x) :
    Function.Injective (fun i : ℕ => Int.fract ((p:ℝ)^i*x)) := by
  intro i j he
  have hd (i j : ℕ) (hij : i<j)
      (hij' : Int.fract ((p:ℝ)^i*x) = Int.fract ((p:ℝ)^j*x)) : False := by
    have hg := pow_lt_pow_right₀ hp hij
    apply hx
    refine ⟨p^j-p^i,Nat.sub_pos_of_lt hg,⌊(p:ℝ)^j*x⌋-⌊(p:ℝ)^i*x⌋,?_⟩
    rw [Nat.cast_sub hg.le,Nat.cast_pow,Nat.cast_pow,Int.cast_sub]
    unfold Int.fract at hij'
    linarith only [hij']
  exact le_antisymm (le_of_not_gt fun ht => hd j i ht he.symm)
    (le_of_not_gt fun ht => hd i j ht he)

theorem CircleSet.shift (h : CircleSet p q E) (hb : Bases p q)
    {x : ℝ} (hx : x ∈ E) (hn : ¬Torsion x) {a : ℝ} (ha : 0 < a) :
    ∃ z ∈ E, z+a ∈ E := by
  have hnear : ∀ δ : ℝ, 0 < δ → ∃ y ∈ Diffs E, 0 < y ∧ y < δ := by
    intro δ hδ
    let f (i : ℕ) := Int.fract ((p:ℝ)^i*x)
    have hf (i : ℕ) : f i ∈ E := h.fract (h.fst.pow i _ hx)
    obtain ⟨i,j,hij,hij'⟩ := real_bins (fract_unique hb.pgt hn)
      (C:=1) (fun _ => ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩) hδ
    change f j < f i at hij
    change f i < f j+δ at hij'
    exact ⟨f i-f j,⟨f j,hf j,by rw [add_sub_cancel];exact hf i⟩,
      sub_pos.mpr hij,by linarith⟩
  have := hb.fill (stable_diffs h.fst) (stable_diffs h.snd) hnear ha
  rw [h.diffsClosed.closure_eq] at this
  exact this

#print axioms CircleSet.shift
end ThreeCubesResearch.ID
