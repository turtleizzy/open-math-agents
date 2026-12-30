import Dec30QCLeapLinear

/-! Using the full second-order level and the primitive tangent direction saves one more power of the displacement. -/
namespace ThreeCubesResearch.QC

namespace Leap
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band Rim
variable {δ : ℤ} {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem square_step (u : (q:ℤ)^2 ∣ m^2*(3*y-m*z)) (w : (q:ℤ) ∣ x*(m*(-2*y+m*z))) :
    (q:ℤ) ∣ x*m^2*y ∧ (q:ℤ) ∣ x*m^2*z := by
  have v : (q:ℤ) ∣ m*(3*y-m*z) := by
    apply (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : (2:ℕ) ≠ 0)).mp
    rw [mul_pow,sq (3*y-m*z),← mul_assoc]
    exact dvd_mul_of_dvd_left u _
  have c : (q:ℤ) ∣ x*m*y := by
    rw [show x*m*y=x*(m*(3*y-m*z))+x*(m*(-2*y+m*z)) by ring]
    exact dvd_add (dvd_mul_of_dvd_right v _) w
  constructor
  · rw [show x*m^2*y=m*(x*m*y) by ring]
    exact dvd_mul_of_dvd_right c _
  rw [show x*m^2*z=x*(m*(-2*y+m*z))+2*(x*m*y) by ring]
  exact dvd_add w (dvd_mul_of_dvd_right c _)

theorem square_data (a : cube A=n*D^3) (b : polar V A=0) (e : A-D • X=m • V)
    (c : (q:ℤ)^2 ∣ cube X-n) (d : (q:ℤ) ∣ x*polar V X) :
    (q:ℤ) ∣ x*m^2*polar A V ∧ (q:ℤ) ∣ x*m^2*cube V := by
  have h : D • X=A-m • V := by rw [← e,sub_sub_cancel]
  have k : D^3*(cube X-n)=m^2*(3*polar A V-m*cube V) := by
    rw [mul_sub,← Stride.cube_scale,h,mul_comm (D^3) n,← a]
    simp only [cube,polar,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at b ⊢
    linear_combination -3*m*b
  have y : D^2*polar V X=m*(-2*polar A V+m*cube V) := by
    rw [← Stride.polar_scale,h]
    simp only [cube,polar,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at b ⊢
    linear_combination b
  apply square_step
  · rw [← k];exact dvd_mul_of_dvd_right c _
  rw [← y,mul_left_comm]
  exact dvd_mul_of_dvd_right d _

#print axioms square_step
#print axioms square_data
end
end Leap

end ThreeCubesResearch.QC
