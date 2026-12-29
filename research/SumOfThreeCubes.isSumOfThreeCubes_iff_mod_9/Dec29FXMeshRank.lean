import Dec29FXMeshLattice

/-! Counting short line vectors in full rank, and detecting full rank modulo a prime. -/
namespace ThreeCubesResearch.FX.Mesh

open ThreeCubesResearch.Stride

variable {A : Type*} [Fintype A]

theorem box_bound (x : A → Vec) (inj : Function.Injective x) {R : ℤ} (hR : 0 ≤ R)
    (bd : ∀ i, sz (x i) ≤ R) :
    (Fintype.card A:ℤ) ≤ (2*R+1)^3 := by
  let f : A → Fin 3 → Fin (2*R+1).toNat :=
    fun i j => ⟨(x i j + R).toNat,by have := abs_le.mp ((coord _ j).trans (bd i));omega⟩
  have hf : Function.Injective f := by
    intro i k h
    apply inj
    ext j
    have g : (x i j+R).toNat=(x k j+R).toNat := congrArg Fin.val (congrFun h j)
    have a := abs_le.mp ((coord _ j).trans (bd i))
    have b := abs_le.mp ((coord _ j).trans (bd k))
    omega
  have l := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at l
  exact_mod_cast (show (Fintype.card A:ℤ) ≤ (2*R+1)^3 by
    have c := Int.ofNat_le.mpr l
    rw [Nat.cast_pow,Int.toNat_of_nonneg (by omega)] at c
    exact c)

theorem full_bound {q : ℕ} [NeZero q] {a b : ℤ}
    (x : A → Vec) (inj : Function.Injective x)
    (mem : ∀ i, line q a b (x i)) {R : ℤ} (bd : ∀ i, sz (x i) ≤ R)
    {i j k : A} (rank : det (x i) (x j) (x k) ≠ 0) :
    (Fintype.card A:ℤ)*(q:ℤ)^2 ≤ (8*R+1)^3 := by
  have hR := (sz_nonneg _).trans (bd i)
  have rep (y : ZMod q × ZMod q) : ∃ v, sz v ≤ 3*R ∧ tag q a b v = y := by
    let u : Vec := ![y.1.val,y.2.val,0]
    obtain ⟨c,d,e,h⟩ := reduce _ _ _ rank (bd i) (bd j) (bd k) u
    refine ⟨_,h,?_⟩
    rw [tag_reduced _ _ _ _ _ _ _ (mem i) (mem j) (mem k)]
    simp [u,tag]
  choose v hv tv using rep
  let f : A × ZMod q × ZMod q → Vec := fun y => x y.1 + v y.2
  have hf : Function.Injective f := by
    rintro ⟨u,y⟩ ⟨w,z⟩ h
    change x u+v y=x w+v z at h
    have t := congrArg (tag q a b) h
    rw [tag_add,tag_add,mem u,mem w,tv,tv,zero_add,zero_add] at t
    subst z
    rw [inj (add_right_cancel h)]
  have h := box_bound f hf (R:=4*R) (by omega) fun y =>
    (add_sz _ _).trans (by have := bd y.1;have := hv y.2;omega)
  rw [Fintype.card_prod,Fintype.card_prod,ZMod.card] at h
  push_cast at h
  linarith

abbrev Dig (p : ℕ) := ZMod p × ZMod p

def ray {p : ℕ} (d : Dig p) (v : Vec) : Prop :=
  (v 2 : ZMod p) ≠ 0 ∧ (v 0 : ZMod p) = d.1*(v 2:ZMod p) ∧
    (v 1 : ZMod p) = d.2*(v 2:ZMod p)

variable {p : ℕ} [Fact p.Prime] {S : Finset (Dig p)}

theorem ray.inj {x : S → Vec} (h : ∀ i, ray i.val (x i)) : Function.Injective x := by
  intro i j e
  have a := h i
  rw [e] at a
  apply Subtype.ext
  exact Prod.ext (mul_right_cancel₀ a.1 (a.2.1.symm.trans (h j).2.1))
    (mul_right_cancel₀ a.1 (a.2.2.symm.trans (h j).2.2))

theorem ray.collinear {i j k : Dig p} {x y z : Vec} (a : ray i x) (b : ray j y)
    (c : ray k z) (e : det x y z = 0) :
    (j.1-i.1)*(k.2-i.2)=(j.2-i.2)*(k.1-i.1) := by
  have t := congrArg (Int.castRingHom (ZMod p)) e
  simp [det,dot,cross,a.2.1,a.2.2,b.2.1,b.2.2,c.2.1,c.2.2] at t
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero a.1 b.1) c.1)
  linear_combination t

theorem ray.rank (big : p < S.card) {x : S → Vec} (h : ∀ i, ray i.val (x i)) :
    ∃ i j k, det (x i) (x j) (x k) ≠ 0 := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have c : p < Fintype.card S := by simpa
  obtain ⟨i,hi,j,hj,d⟩ := Finset.one_lt_card.mp (hp.trans big)
  by_contra! bad
  have line (k : S) := ray.collinear (h ⟨i,hi⟩) (h ⟨j,hj⟩) (h k) (bad _ _ _)
  have limit (f : S → ZMod p) (hf : Function.Injective f) : False := by
    have l := Fintype.card_le_of_injective f hf
    rw [ZMod.card] at l
    exact c.not_ge l
  by_cases s : j.1=i.1
  · apply limit fun k => k.val.2
    intro k l eq
    apply Subtype.ext
    have e : j.2-i.2 ≠ 0 := sub_ne_zero.mpr fun t => d (Prod.ext s t).symm
    refine Prod.ext (mul_left_cancel₀ e ?_) eq
    change k.val.2=l.val.2 at eq
    linear_combination -(line k) + (line l) + (j.1-i.1)*eq
  · apply limit fun k => k.val.1
    intro k l eq
    apply Subtype.ext
    refine Prod.ext eq (mul_left_cancel₀ (sub_ne_zero.mpr s) ?_)
    change k.val.1=l.val.1 at eq
    linear_combination (line k) - (line l) + (j.2-i.2)*eq

#print axioms full_bound
#print axioms ray.rank

end ThreeCubesResearch.FX.Mesh
