import Dec30NXSyncFamily

/-! Unit division and multiplication in the Eisenstein congruence ring. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne Solid

set_option maxHeartbeats 2000000

namespace Sync

variable {m n B : ℤ} {X Y Z : Eis}

theorem divide (u : IsCoprime X.norm m) (Y : Eis) :
    ∃ U : Eis, EqE m (X*U) Y := by
  obtain ⟨s,e⟩ := inverse u
  have t : (X.norm:Eis) = X*star X := by
    simpa using algebraMap_norm_eq_mul_star X
  have g := EqE.cast e
  rw [Int.cast_mul,Int.cast_one,t] at g
  exact ⟨star X*s*Y,by simpa only [mul_assoc,one_mul] using g.mul_right Y⟩

theorem quotient (u : IsCoprime X.norm m) (v : IsCoprime Y.norm m) :
    ∃ U : Eis, EqE m (X*U) Y ∧ IsCoprime U.norm m := by
  obtain ⟨U,i⟩ := divide u Y
  have j := transfer v i.symm
  rw [map_mul] at j
  exact ⟨U,i,j.of_mul_left_right⟩

theorem unique (u : IsCoprime X.norm m) (e : EqE m (X*Y) (X*Z)) : EqE m Y Z := by
  obtain ⟨A,i⟩ := divide u 1
  have q : EqE m (X*A*Y) (X*A*Z) := by
    rw [mul_right_comm X A Y,mul_right_comm X A Z]
    exact e.mul_right A
  simpa using ((i.mul_right Y).symm.trans q).trans (i.mul_right Z)

theorem eq_prod {ι : Type*} (s : Finset ι) (R : ι → Eis) (h : ∀ i, EqE m 1 (R i)) :
    EqE m 1 (∏ i ∈ s, R i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using EqE.refl m 1
  | @insert i s v ih => rw [Finset.prod_insert v]; simpa using (h i).mul ih

theorem accepts_prod {ι : Type*} (s : Finset ι) (R : ι → Eis)
    (h : ∀ i, Admits n (R i).norm) : Admits n (∏ i ∈ s, R i).norm := by
  intro p hp a
  rw [map_prod] at a
  obtain ⟨i,_,v⟩ := ((Nat.prime_iff_prime_int.mp hp).dvd_finsetProd_iff _).mp a
  exact h i p hp v

#print axioms unique
#print axioms accepts_prod

end Sync

end ThreeCubesResearch.NX
