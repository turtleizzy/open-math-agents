import Mathlib

/-! Packing disjoint original faces from an augmented chain map.
Only the source through the 3-skeleton is used. -/
namespace ThreeCubesResearch.MeshIncidence

open Finset

section Packing

variable {I : Type*} [Fintype I]

omit [Fintype I] in
theorem small_cover (F : Finset (Finset I))
    (sizes : ∀ A ∈ F, 0 < A.card ∧ A.card ≤ 3) (r : ℕ)
    (short : ∀ G : Finset (Finset I), G ⊆ F →
      (G : Set (Finset I)).PairwiseDisjoint id → G.card < r) :
    ∃ S : Finset I, S.card ≤ 3 * (r - 1) ∧
      ∀ A ∈ F, ∃ i ∈ A, i ∈ S := by
  classical
  let B := F.powerset.filter fun (G : Finset (Finset I)) => (G : Set (Finset I)).PairwiseDisjoint id
  have ne : B.Nonempty := by
    refine ⟨∅, ?_⟩
    simp [B]
  obtain ⟨G, hG, best⟩ := B.exists_max_image card ne
  have sub : G ⊆ F := mem_powerset.mp (mem_filter.mp hG).1
  have disj : (G : Set (Finset I)).PairwiseDisjoint id := (mem_filter.mp hG).2
  have len := short G sub disj
  refine ⟨G.biUnion id, ?_, ?_⟩
  · calc
      _ ≤ ∑ A ∈ G, (id A).card := card_biUnion_le
      _ ≤ ∑ _A ∈ G, 3 := sum_le_sum fun A hA => (sizes A (sub hA)).2
      _ = G.card * 3 := by simp
      _ ≤ 3 * (r - 1) := by omega
  · intro A hA
    by_contra h
    have cut : ∀ j ∈ G, Disjoint A j := by
      intro j hj
      exact Finset.disjoint_left.mpr fun {a} ha hja =>
        h ⟨a, ha, mem_biUnion.mpr ⟨j,hj,hja⟩⟩
    have out : A ∉ G := by
      intro hG'
      obtain ⟨i, hi⟩ := card_pos.mp (sizes A hA).1
      exact Finset.disjoint_left.mp (cut A hG') hi hi
    have more : insert A G ∈ B := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hA sub), ?_⟩
      rw [coe_insert]
      exact disj.insert fun j hj _ => cut j hj
    have hbest := best _ more
    rw [card_insert_of_notMem out] at hbest
    omega

theorem outside {V : Type*} (S : V → Finset I) {r : ℕ}
    (small : ∀ v, (S v).card ≤ 3 * (r - 1))
    (many : 9 * (r - 1) < Fintype.card I)
    (A : Finset V) (len : A.card ≤ 3) :
    ∃ i, ∀ v ∈ A, i ∉ S v := by
  classical
  have less : (A.biUnion S).card < (univ : Finset I).card := by
    calc
      _ ≤ ∑ v ∈ A, (S v).card := card_biUnion_le
      _ ≤ ∑ _v ∈ A, 3 * (r - 1) := sum_le_sum fun v _ => small v
      _ = A.card * (3 * (r - 1)) := by simp
      _ ≤ 3 * (3 * (r - 1)) := Nat.mul_le_mul_right _ len
      _ < _ := by simp only [card_univ]; omega
  obtain ⟨i,_,nout⟩ := exists_mem_notMem_of_card_lt_card less
  exact ⟨i, fun v hv h => nout (mem_biUnion.mpr ⟨v,hv,h⟩)⟩

end Packing

section Chains

variable {R I V E T : Type*} [CommRing R] [Fintype V] [Fintype E] [Fintype T]

/-- Evaluate a linear boundary map specified on a basis. -/
def bd {A B : Type*} [Fintype A] (f : A → B → R) (x : A → R) (b : B) : R :=
  ∑ a, x a * f a b

@[simp] theorem bd_sub {A B : Type*} [Fintype A] (f : A → B → R) (x y : A → R) :
    bd f (x - y) = bd f x - bd f y := by
  ext b
  simp only [bd, Pi.sub_apply, sub_mul, sum_sub_distrib]

omit [Fintype V] in
theorem bd_comp (d₁ : E → V → R) (d₂ : T → E → R)
    (zero : ∀ t v, bd d₁ (d₂ t) v = 0) (x : T → R) :
    bd d₁ (bd d₂ x) = 0 := by
  ext v
  simp only [bd, sum_mul, Pi.zero_apply]
  rw [sum_comm]
  exact sum_eq_zero fun t _ => by
    simp_rw [mul_assoc]
    rw [← mul_sum]
    exact mul_eq_zero_of_right _ (zero t v)

theorem bd_aug (d₁ : E → V → R) (zero : ∀ e, ∑ v, d₁ e v = 0) (x : E → R) :
    ∑ v, bd d₁ x v = 0 := by
  simp only [bd]
  rw [sum_comm]
  exact sum_eq_zero fun e _ => by rw [← mul_sum, zero, mul_zero]

/-- Boundary data on a complex with no simplices above dimension two,
including the vertices of each basis edge and triangle. -/
structure Target (R V E T : Type*) [CommRing R] [Fintype V] [Fintype E] where
  d₁ : E → V → R
  d₂ : T → E → R
  edge : E → Finset V
  tri : T → Finset V
  aug : ∀ e, ∑ v, d₁ e v = 0
  comp : ∀ t v, bd d₁ (d₂ t) v = 0
  edgeSize : ∀ e, (edge e).card ≤ 3
  triSize : ∀ t, (tri t).card ≤ 3
  edgeMem : ∀ e v, d₁ e v ≠ 0 → v ∈ edge e
  triMem : ∀ t e, d₂ t e ≠ 0 → edge e ⊆ tri t

/-- An augmented chain map from the simplex on I, through degree three.
Indices are ordered. The alternating equations include repeated indices. -/
structure SimplexMap (I : Type*) (K : Target R V E T) where
  vert : I → V → R
  edge : I → I → E → R
  tri : I → I → I → T → R
  aug : ∀ i, ∑ v, vert i v = 1
  b₁ : ∀ i j, bd K.d₁ (edge i j) = vert j - vert i
  b₂ : ∀ i j k, bd K.d₂ (tri i j k) = edge j k - edge i k + edge i j
  b₃ : ∀ i j k l, tri j k l - tri i k l + tri i j l - tri i j k = 0

variable {K : Target R V E T} (f : SimplexMap I K)

def cone (s : T → I) (i j : I) (t : T) : R := f.tri (s t) i j t

theorem cone_eq (s : T → I) (i j k : I) :
    cone f s j k - cone f s i k + cone f s i j = f.tri i j k := by
  ext t
  have h := congrFun (f.b₃ (s t) i j k) t
  simp only [cone, Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at *
  linear_combination -h

def residual (s : T → I) (i j : I) : E → R :=
  f.edge i j - bd K.d₂ (cone f s i j)

theorem residual_triangle (s : T → I) (i j k : I) :
    residual f s j k - residual f s i k + residual f s i j = 0 := by
  have h := f.b₂ i j k
  rw [← cone_eq f s i j k] at h
  simp only [residual, ← sub_neg_eq_add, bd_sub] at *
  ext e
  have he := congrFun h e
  simp only [Pi.sub_apply, Pi.neg_apply, Pi.zero_apply, bd, neg_mul, sum_neg_distrib] at *
  linear_combination -he

def cut (s : T → I) (u : E → I) (i : I) (e : E) : R :=
  residual f s (u e) i e

theorem cut_eq (s : T → I) (u : E → I) (i j : I) :
    cut f s u j - cut f s u i = residual f s i j := by
  ext e
  have h := congrFun (residual_triangle f s (u e) i j) e
  simp only [cut, Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at *
  linear_combination -h

def fixed (s : T → I) (u : E → I) (i : I) : V → R :=
  f.vert i - bd K.d₁ (cut f s u i)

theorem fixed_eq (s : T → I) (u : E → I) (i j : I) :
    fixed f s u i = fixed f s u j := by
  have h := congrArg (bd K.d₁) (cut_eq f s u i j)
  rw [bd_sub, residual, bd_sub, f.b₁, bd_comp _ _ K.comp, sub_zero] at h
  ext v
  have hv := congrFun h v
  simp only [fixed, Pi.sub_apply] at *
  linear_combination hv

theorem fixed_aug (s : T → I) (u : E → I) (i : I) :
    ∑ v, fixed f s u i v = 1 := by
  simp only [fixed, Pi.sub_apply, sum_sub_distrib, f.aug, bd_aug _ K.aug, sub_zero]

variable [DecidableEq I]

/-- Original faces that can produce each label. Extra original faces
can be included, provided they too have size between one and three. -/
structure Carries (blocks : V → Finset (Finset I)) : Prop where
  size : ∀ v A, A ∈ blocks v → 0 < A.card ∧ A.card ≤ 3
  vert : ∀ i v, f.vert i v ≠ 0 → {i} ∈ blocks v
  edge : ∀ i j e, f.edge i j e ≠ 0 → ∀ v ∈ K.edge e, {i,j} ∈ blocks v
  tri : ∀ i j k t, f.tri i j k t ≠ 0 → ∀ v ∈ K.tri t, {i,j,k} ∈ blocks v

variable {f} {blocks : V → Finset (Finset I)}
  (carry : Carries f blocks)
  {S : V → Finset I} (hit : ∀ v A, A ∈ blocks v → ∃ i ∈ A, i ∈ S v)
  {s : T → I} (hs : ∀ t v, v ∈ K.tri t → s t ∉ S v)
  {u : E → I} (hu : ∀ e v, v ∈ K.edge e → u e ∉ S v)

include carry hit hs in
theorem residual_zero (i j : I) (e : E) (v : V) (hv : v ∈ K.edge e)
    (hi : i ∉ S v) (hj : j ∉ S v) : residual f s i j e = 0 := by
  have ef : f.edge i j e = 0 := by
    by_contra h
    obtain ⟨a,ha,habs⟩ := hit v _ (carry.edge i j e h v hv)
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact hi habs
    · exact hj habs
  rw [residual, Pi.sub_apply, ef, bd, sum_eq_zero, sub_zero]
  intro t _
  by_cases hte : K.d₂ t e = 0
  · rw [hte,mul_zero]
  have tv := K.triMem t e hte hv
  refine mul_eq_zero_of_left ?_ _
  by_contra h
  obtain ⟨a,ha,habs⟩ := hit v _ (carry.tri (s t) i j t h v tv)
  simp only [mem_insert, mem_singleton] at ha
  rcases ha with rfl | rfl | rfl
  · exact hs t v tv habs
  · exact hi habs
  · exact hj habs

include carry hit hs hu in
theorem fixed_zero (i : I) (v : V) (hi : i ∉ S v) :
    fixed f s u i v = 0 := by
  have ef : f.vert i v = 0 := by
    by_contra h
    obtain ⟨a,ha,habs⟩ := hit v _ (carry.vert i v h)
    rw [mem_singleton] at ha
    exact hi (ha ▸ habs)
  rw [fixed, Pi.sub_apply, ef, bd, sum_eq_zero, sub_zero]
  intro e _
  by_cases hev : K.d₁ e v = 0
  · rw [hev,mul_zero]
  have ev := K.edgeMem e v hev
  exact mul_eq_zero_of_left (residual_zero carry hit hs (u e) i e v ev (hu e v ev) hi) _

include carry in
/-- Some label meets at least r pairwise disjoint original faces.
The chain equations suffice without assumptions on a geometric realization. -/
theorem overlap [Fintype I] [Nontrivial R] {r : ℕ}
    (many : 9 * (r - 1) < Fintype.card I) :
    ∃ (v : V) (G : Finset (Finset I)), G ⊆ blocks v ∧
      (G : Set (Finset I)).PairwiseDisjoint id ∧ r ≤ G.card := by
  classical
  by_contra hnone
  have cover : ∀ v, ∃ S : Finset I, S.card ≤ 3 * (r - 1) ∧
        ∀ A ∈ blocks v, ∃ i ∈ A, i ∈ S := by
    intro v
    exact small_cover (blocks v) (carry.size v) r fun G sub disj =>
      lt_of_not_ge fun len => hnone ⟨v,G,sub,disj,len⟩
  choose S small cuts using cover
  choose s ts using fun t => outside S small many (K.tri t) (K.triSize t)
  choose u eu using fun e => outside S small many (K.edge e) (K.edgeSize e)
  obtain ⟨i,_⟩ := outside S small many ∅ (by simp)
  have zero : ∑ v, fixed f s u i v = 0 := by
    refine sum_eq_zero fun v _ => ?_
    obtain ⟨j,hj⟩ := outside S small many {v} (by simp)
    rw [fixed_eq f s u i j]
    exact fixed_zero carry cuts ts eu j v (hj v (mem_singleton_self _))
  exact one_ne_zero ((fixed_aug f s u i).symm.trans zero)

#print axioms small_cover
#print axioms residual_triangle
#print axioms fixed_eq
#print axioms overlap

end Chains

end ThreeCubesResearch.MeshIncidence
