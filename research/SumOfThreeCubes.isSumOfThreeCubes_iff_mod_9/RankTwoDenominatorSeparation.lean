import Mathlib

/-! Group and combinatorial ingredients for obtaining arbitrarily many
pairwise coprime point denominators on one of the marked rank-two planes. -/
namespace ThreeCubesResearch.RankTwoDenominatorSeparation

/-- In the quotient by the stabilizer of the boundary, a common boundary
specialization forces the original point onto the boundary as well. -/
theorem quotient_collision {G : Type*} [AddCommGroup G] {a x : G} {i j : ℤ}
    (divides : (i-j)∣i) (left : a+i•x=0) (right : a+j•x=0) : a=0 := by
  have eq : i•x=j•x := add_left_cancel (left.trans right.symm)
  have diff : (i-j)•x=0 := by simp [sub_zsmul, eq]
  obtain ⟨k,hk⟩ := divides
  have iz : i•x=0 := by
    rw [hk,mul_comm,mul_zsmul,diff,zsmul_zero]
  simpa [iz] using left

def DividingDifferences (s : Finset ℕ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x<y → y-x∣x

theorem arbitrarily_many_indices (N : ℕ) : ∃ s : Finset ℕ,
    s.card=N ∧ (∀ x ∈ s, 0<x) ∧ DividingDifferences s := by
  induction N with
  | zero => exact ⟨∅,by simp,by simp,by simp [DividingDifferences]⟩
  | succ N ih =>
    obtain ⟨s,card,pos,good⟩ := ih
    let m := (s.sup id+1).factorial
    have hm : 0 < m := Nat.factorial_pos _
    have divides (x : ℕ) (hx : x∈s) : x∣m := by
      apply Nat.dvd_factorial (pos x hx)
      have := Finset.le_sup (f:=id) hx
      change x ≤ s.sup id at this
      omega
    let t := s.image (m+·)
    have missing : m∉t := by
      intro h
      obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp h
      have := pos x hx
      omega
    refine ⟨insert m t,?_,?_,?_⟩
    · rw [Finset.card_insert_of_notMem missing,Finset.card_image_of_injective _ (by intro a b h; exact Nat.add_left_cancel h),card]
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact hm
      · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
        omega
    · intro x hx y hy hlt
      rcases Finset.mem_insert.mp hx with rfl|hx
      · rcases Finset.mem_insert.mp hy with rfl|hy
        · omega
        · obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
          simpa using divides b hb
      · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
        rcases Finset.mem_insert.mp hy with rfl|hy
        · omega
        · obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
          have hba := good a ha b hb (by omega)
          have d : m + b - (m + a) = b - a := by omega
          rw [d]
          exact dvd_add (hba.trans (divides a ha)) hba

/-- The Hessian at the prescribed point cannot vanish in all radial planes
when two of its numerator coordinates are nonzero. -/
theorem fixed_source_hessian {K : Type*} [Field K] [CharZero K]
    (a b c : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ v w : K, (a^3+b^3+c^3)*(a*v^2+b*w^2) - (a^2*v+b^2*w)^2 ≠ 0 := by
  by_contra! h
  have z : 2*a^2*b^2 = 0 := by
    linear_combination h 1 0 + h 0 1 - h 1 1
  exact (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 ha))
    (pow_ne_zero 2 hb)) z

theorem boundary_witness {R : Type*} [CommRing R] (u v : R) :
    (u+v)^3+u^3+(2*u-v)^3=10*u^3-9*u^2*v+9*u*v^2 := by ring

theorem mordell_map {K : Type*} [Field K] (u v w : K) (hu : u≠0)
    (h : 10*u^3-9*u^2*v+9*u*v^2=10*w^3) :
    (40*(6*v/u-3))^2=(40*w/u)^3-49600 := by
  field_simp
  linear_combination 6400*h

theorem nontorsion_arithmetic :
    ((-120:ℤ)^2=40^3-49600) ∧
    (((3:ℚ)*40^2/(2*(-120)))^2-2*40=320) ∧
    ((3:ℚ)*40^2/(2*(-120))*(40-320)+120=5720) ∧
    ((((5720:ℚ)+120)/(320-40))^2-40-320=3676/49) ∧ ¬(49:ℤ)∣3676 := by
  norm_num

#print axioms quotient_collision
#print axioms arbitrarily_many_indices
#print axioms fixed_source_hessian
#print axioms boundary_witness
#print axioms mordell_map
#print axioms nontorsion_arithmetic
end ThreeCubesResearch.RankTwoDenominatorSeparation
