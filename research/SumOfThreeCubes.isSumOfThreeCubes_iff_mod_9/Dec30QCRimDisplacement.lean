import Dec30QCRimFactor

/-! Two tangent congruences force a third-power divisibility on the content of the difference. -/
namespace ThreeCubesResearch.QC

namespace Rim
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band
variable {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem moments (e : W=A-D • X) (a : cube A=n*D^3) (b : polar W A=0)
    (c : (q:ℤ) ∣ cube X-n) (d : (q:ℤ) ∣ x*polar W X) :
    (q:ℤ) ∣ x*polar A W ∧ (q:ℤ) ∣ x*cube W := by
  obtain ⟨j,k⟩ := Block.polar_identity D n A X W e a b
  constructor
  · rw [j,mul_add,mul_left_comm x (D^2)]
    exact dvd_add (dvd_mul_of_dvd_right d _) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right c _) _)
  rw [k,mul_add,mul_left_comm x (3*D^2)]
  exact dvd_add (dvd_mul_of_dvd_right d _) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right c _) _)

theorem displacement (a : cube A=n*D^3) (b : polar (A-D • X) A=0)
    (c : (q:ℤ) ∣ cube X-n) (d : (q:ℤ) ∣ x*polar (A-D • X) X) :
    ∃ m V, A-D • X=m • V ∧ (q:ℤ) ∣ x*m^3*coeffs A := by
  by_cases z : A-D • X=0
  · exact ⟨0,0,by rw [z,zero_smul],by simp⟩
  obtain ⟨m,V,R,p,w,r⟩ := MeshSharp.primitive z
  obtain ⟨u,t⟩ := moments rfl a b c d
  rw [w,Stride.polar_scale,← mul_assoc] at u
  rw [w,Stride.cube_scale,← mul_assoc] at t
  have y : polar V A=0 := by
    apply (mul_eq_zero.mp (show m*polar V A=0 from ?_)).resolve_left p.ne'
    rw [w] at b
    simp only [polar,Pi.smul_apply,smul_eq_mul] at b ⊢
    linear_combination b
  refine ⟨m,V,w,primitive_remove r y ?_ t⟩
  rw [show x*m^3*polar A V=m*(x*m^2*polar A V) by ring]
  exact dvd_mul_of_dvd_right u _

#print axioms moments
#print axioms displacement
end
end Rim

end ThreeCubesResearch.QC
