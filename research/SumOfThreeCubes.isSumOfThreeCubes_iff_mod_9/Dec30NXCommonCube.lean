import Dec30NXCommonIncrement

/-! Every Eisenstein unit congruent to one modulo the prime cubed lifts to a cube at all powers. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne Solid

set_option maxHeartbeats 2000000

namespace Common

variable {m p : ℤ} {X Y T : Eis}

theorem improve (h : Prime p) (t : EqE p 1 T)
    (v : EqE (m*p^3) (T^3) X) :
    ∃ U : Eis, EqE p 1 U ∧ EqE (m*p^4) (U^3) X := by
  obtain ⟨l,r,q⟩ := third h
  have a : 3*(l:Eis)=p+(p:Eis)^2*r := by exact_mod_cast q
  obtain ⟨A,i⟩ := eq_dvd.mp t
  obtain ⟨D,j⟩ := eq_dvd.mp v
  push_cast at j
  refine ⟨T+(m:Eis)*p^2*l*D,t.trans (eq_dvd.mpr ⟨(m:Eis)*p*l*D,by ring⟩),?_⟩
  rw [j,i]
  apply EqE.symm
  apply eq_dvd.mpr
  rw [Int.cast_mul,Int.cast_pow]
  exact ⟨_,step_identity (u:=(m:Eis)) a A D⟩

theorem near_cube (h : Prime p) (v : EqE (p^3) 1 X) (k : ℕ) :
    ∃ U : Eis, EqE (p^k) X (U^3) := by
  have g : ∀ j : ℕ, ∃ U : Eis, EqE p 1 U ∧ EqE (p^(j+3)) (U^3) X := by
    intro j
    induction j with
    | zero => exact ⟨1,EqE.refl _ _,by simpa using v⟩
    | succ j ih =>
      obtain ⟨T,i,q⟩ := ih
      rw [pow_add] at q
      rw [show p^(j+1+3)=p^j*p^4 by rw [←pow_add]]
      exact improve h i q
  obtain ⟨U,_,i⟩ := g k
  exact ⟨U,i.symm.of_dvd (pow_dvd_pow _ (by omega))⟩

theorem image_cube_mul {n : ℤ} (i : Image m n X) (v : EqE m Y (T^3)) : Image m n (X*Y) := by
  obtain ⟨A,B,C,e⟩ := i
  refine ⟨A*T,B*T,C*T,?_⟩
  rw [←mul_assoc,show norm3 (n:Eis) (A*T) (B*T) (C*T) =
    norm3 (n:Eis) A B C*T^3 by unfold norm3;ring]
  exact e.mul v

#print axioms near_cube
#print axioms image_cube_mul

end Common

end ThreeCubesResearch.NX
