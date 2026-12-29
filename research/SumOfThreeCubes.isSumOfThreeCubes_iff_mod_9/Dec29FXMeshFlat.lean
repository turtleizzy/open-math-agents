import Dec29FXMeshCompress
import Dec29FXMeshFlags

/-! Record an affine span by all its integral linear equations. -/
namespace ThreeCubesResearch.MeshSharp
open Stride MeshContact MeshIncidence

abbrev Equations := Set (Vec × ℤ)

def normals (L : Equations) (a : Vec) := ∃ k : ℤ, (a,k) ∈ L
def allNormals (L : Equations) := ∀ a, normals L a
def twoNormals (L : Equations) :=
  ∃ a b, normals L a ∧ normals L b ∧ cross a b ≠ 0
def proper (L : Equations) := ∃ a, normals L a ∧ a ≠ 0
def Direction (L : Equations) (v : Vec) :=
  ∀ a, normals L a → dot v a = 0

noncomputable def rank (L : Equations) : ℕ := by
  classical
  exact if allNormals L then 0 else if twoNormals L then 1 else 2

theorem rank_bound (L : Equations) : rank L ≤ 2 := by
  unfold rank
  split_ifs <;> decide

/-- A base value and a set of scaled directions. -/
structure Model (L : Equations) where
  base : Vec
  rows : Set Vec
  iff_mem : ∀ a k, (a,k) ∈ L ↔ dot base a = k ∧ ∀ v ∈ rows, dot v a = 0

variable {L P : Equations} {v w a b : Vec}

theorem flip_cross (h : cross a b = 0) : cross b a = 0 := by
  rw [cross_swap,h,neg_zero]

theorem dot_shift (h : cross a b = 0) (ne : b ≠ 0) (z : dot v b = 0) :
    dot v a = 0 := by
  obtain ⟨i,hi⟩ := exists_coord ne
  apply mul_left_cancel₀ hi
  unfold dot at z ⊢
  linear_combination a i*z + v 0*cross_coord h 0 i +
    v 1*cross_coord h 1 i + v 2*cross_coord h 2 i

theorem dot_shift_left (h : cross a b = 0) (ne : b ≠ 0) (z : dot b v = 0) :
    dot a v = 0 := by
  have eq (u w : Vec) : dot u w = dot w u := by unfold dot; ring
  rw [eq] at z ⊢
  exact dot_shift h ne z

theorem cross_zero_of_independent (n : cross a b ≠ 0)
    (va : dot v a = 0) (vb : dot v b = 0) (wa : dot w a = 0) (wb : dot w b = 0) :
    cross v w = 0 := by
  have xa : cross (cross v w) a = 0 := by rw [cross_nested,va,wa]; simp
  have xb : cross (cross v w) b = 0 := by rw [cross_nested,vb,wb]; simp
  by_contra ne
  exact n (parallel_trans (flip_cross xa) (flip_cross xb) ne)

theorem Direction.mono (h : Direction L v) (sub : P ⊆ L) : Direction P v := by
  intro a ha
  obtain ⟨k,hk⟩ := ha
  exact h a ⟨k,sub hk⟩

theorem Direction.parallel (a : Direction L v) (b : Direction L w) (pair : twoNormals L) :
    cross v w = 0 := by
  obtain ⟨u,t,hu,ht,n⟩ := pair
  exact cross_zero_of_independent n (a u hu) (a t ht) (b u hu) (b t ht)

theorem Direction.null (h : Direction L v) (all : allNormals L) : v = 0 := by
  ext i
  have eq := h (fun k => if k=i then 1 else 0) (all _)
  rw [coordinate_test] at eq
  exact eq

theorem Model.dir (u : Model L) (h : v ∈ u.rows) : Direction L v := by
  intro a ha
  obtain ⟨k,hk⟩ := ha
  exact ((u.iff_mem a k).mp hk).2 v h

theorem Model.between (u : Model L) (t : Model P) (sub : P ⊆ L) :
    Direction P (t.base-u.base) := by
  intro a ha
  obtain ⟨k,hk⟩ := ha
  rw [dot_sub,((t.iff_mem a k).mp hk).1,((u.iff_mem a k).mp (sub hk)).1,sub_self]

theorem Model.varies (u : Model L) (h : ¬allNormals L) :
    ∃ v ∈ u.rows, v ≠ 0 := by
  by_contra! flat
  apply h
  intro a
  refine ⟨_,(u.iff_mem a (dot u.base a)).mpr ⟨rfl,?_⟩⟩
  intro v hv
  simp [flat v hv,dot]

theorem Model.strange (u : Model L) (t : Model P) (sub : P ⊆ L)
    {k : ℤ} (yes : (a,k) ∈ L) (no : (a,k) ∉ P) :
    ∃ v, Direction P v ∧ dot v a ≠ 0 := by
  by_contra! stop
  have d := stop _ (u.between t sub)
  rw [dot_sub,sub_eq_zero] at d
  exact no ((t.iff_mem a k).mpr ⟨d.trans ((u.iff_mem a k).mp yes).1,
    fun v hv => stop _ (t.dir hv)⟩)

/-- Restricting the system of affine equations strictly increases rank
whenever the larger carrier still has a nonzero normal. -/
theorem Model.nested (u : Model L) (t : Model P) (sub : P ⊆ L) (pr : proper P) :
    L = P ∨ rank L < rank P := by
  classical
  by_cases eq : L = P
  · exact Or.inl eq
  apply Or.inr
  obtain ⟨⟨a,k⟩,yes,no⟩ := Set.not_subset.mp
    (show ¬ L ⊆ P from fun h => eq (Set.Subset.antisymm h sub))
  obtain ⟨v,dv,bad⟩ := u.strange t sub yes no
  have notAll : ¬allNormals P := fun h => bad (dv a (h a))
  have pair : twoNormals L := by
    obtain ⟨b,hb,bn⟩ := pr
    refine ⟨a,b,⟨k,yes⟩,?_,?_⟩
    · obtain ⟨l,h⟩ := hb
      exact ⟨l,sub h⟩
    · intro par
      exact bad (dot_shift par bn (dv b hb))
  have small : twoNormals P → allNormals L := by
    intro p
    by_contra h
    obtain ⟨w,hw,nw⟩ := u.varies h
    have dw := u.dir hw
    exact bad (dot_shift_left (dv.parallel (dw.mono sub) p) nw (dw a ⟨k,yes⟩))
  unfold rank
  split_ifs <;> first | decide | contradiction | tauto

theorem Model.singleton (u t : Model L) (h : allNormals L) :
    t.base = u.base :=
  sub_eq_zero.mp ((u.between t (Set.Subset.refl _)).null h)

theorem Model.transfer (u : Model L) (par : ∀ w ∈ u.rows, cross v w = 0)
    (dir : Direction L a) : cross v a = 0 := by
  ext i
  let Z : Vec := cross (fun k => if k=i then (1:ℤ) else 0) v
  have nz : normals L Z := by
    refine ⟨dot u.base Z,(u.iff_mem _ _).mpr ⟨rfl,?_⟩⟩
    intro w hw
    unfold Z
    rw [cross_test,par w hw]
    rfl
  have e := dir Z nz
  unfold Z at e
  rw [cross_test] at e
  exact e

theorem Model.full_transfer (u t : Model L)
    (ind : ∃ v ∈ u.rows, ∃ w ∈ u.rows, cross v w ≠ 0) :
    ∃ v ∈ t.rows, ∃ w ∈ t.rows, cross v w ≠ 0 := by
  obtain ⟨a,ha,b,hb,n⟩ := ind
  have all : ¬allNormals L := by
    intro h
    apply n
    rw [(u.dir ha).null h,cross_zero]
  obtain ⟨v,hv,nv⟩ := t.varies all
  by_contra! low
  have par := low v hv
  exact n (parallel_trans (flip_cross (t.transfer par (u.dir ha)))
    (flip_cross (t.transfer par (u.dir hb))) nv)

theorem normal_of_pair {N : Vec} {k : ℤ} (nz : k ≠ 0) (e : cross v w = k • N)
    (x : Vec) (h : det v w x = 0) : dot x N = 0 := by
  rw [det,e] at h
  apply mul_left_cancel₀ nz
  simp only [dot,Pi.smul_apply,smul_eq_mul] at h ⊢
  linear_combination h

#print axioms Model.nested
#print axioms Model.transfer
#print axioms Model.full_transfer
#print axioms normal_of_pair

end ThreeCubesResearch.MeshSharp
