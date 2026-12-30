import Dec30NXCommonLarge

/-! Plain integer rows and their rescaling to exact norm equations. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne Solid

set_option maxHeartbeats 2000000

namespace Common

def Joint (n m : ℤ) {ι : Type*} (h : ι → ℤ) : Prop :=
  ∀ L : ℤ, ∃ z : ℤ, L < |z| ∧ ∀ i, ∃ a b : ℤ,
    m∣a+b-1 ∧ z^3+(h i)^3*(a^2-a*b+b^2)=n

theorem Rows.joint {n m : ℤ} {ι : Type*} {h : ι → ℤ} (r : Rows n m h) : Joint n m h := by
  intro L
  obtain ⟨z,w,g⟩ := r L
  refine ⟨z,w,fun i => ?_⟩
  obtain ⟨X,s,t⟩ := g i
  exact ⟨X.re,X.im,s.dvd,by rw [norm_formula] at t;exact t⟩

theorem Joint.scaled {n m : ℤ} {ι : Type*} {h : ι → ℤ} (r : Joint n m h) (L : ℤ) :
    ∃ z : ℤ, L < |z| ∧ ∀ i, ∃ x y : ℤ, h i ∣ x ∧ h i ∣ y ∧ h i*m∣x+y-h i ∧
      z^3+h i*(x^2-x*y+y^2)=n := by
  obtain ⟨z,w,g⟩ := r L
  refine ⟨z,w,fun i => ?_⟩
  obtain ⟨a,b,⟨k,l⟩,t⟩ := g i
  exact ⟨h i*a,h i*b,dvd_mul_right _ _,dvd_mul_right _ _,
    ⟨k,by linear_combination (h i)*l⟩,by linear_combination t⟩

theorem Joint.admissible {n : ℤ} {ι : Type*} {h : ι → ℤ} (r : Joint n 9 h) (i : ι) :
    n%9≠4 ∧ n%9≠5 := by
  obtain ⟨z,_,v⟩ := r.scaled 0
  obtain ⟨x,y,_,_,d,f⟩ := v i
  exact residue_obstruction (Int.modEq_iff_dvd.mpr ((dvd_mul_left _ _).trans d)) f

#print axioms Joint.scaled
#print axioms Joint.admissible

end Common

end ThreeCubesResearch.NX
