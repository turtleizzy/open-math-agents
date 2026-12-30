import Dec30QCLeapRatio

/-! Contracting the common tangent normal against the chord cancels the second denominator. -/
namespace ThreeCubesResearch.QC

namespace Leap
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band Rim
variable {δ : ℤ} {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem contraction (ch : Chord n D E z A P v) (p : dot V P=E*w)
    (h : dot W v=0) (f : m • cross (cross W V) A=l • normal A v) :
    m*dot W A*(D*w-dot V A)=3*l*cube A*polar A v^2 := by
  have e : z*dot V v=E*(D*w-dot V A) := by
    have b := congrArg (dot V) ch.along
    rw [MeshContact.dot_scale,p] at b
    simp only [dot,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at b ⊢
    linear_combination -b
  have y := congrArg (dot v) f
  rw [MeshContact.dot_scale,MeshContact.dot_scale,(normal_dot A v ch.tangent).2,
    MeshContact.cross_nested,swap_dot v,MeshContact.dot_sub,swap_dot _ v,swap_dot _ v,
    MeshContact.dot_scale,MeshContact.dot_scale,swap_dot v V,swap_dot v W,h,mul_zero,
    sub_zero] at y
  apply mul_left_cancel₀ ch.en
  linear_combination z*y - m*dot W A*e - l*cube A*polar A v*ch.step

theorem nonzero_product (ch : Chord n D E z A P v) (nc : ∀ z : ℤ, z^3 ≠ n)
    (v0 : v ≠ 0) (l0 : l ≠ 0)
    (q : m*x*δ=3*l*cube A*polar A v^2) :
    m ≠ 0 ∧ x ≠ 0 ∧ δ ≠ 0 := by
  have nz : cube A ≠ 0 := by simpa [ch.first,eq_comm] using Rotor.nocube_scale nc ch.dn 0
  have c := ch.off (ch.good nc) v0
  have h : m*x*δ ≠ 0 := q.symm ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) l0) nz)
    (pow_ne_zero 2 c)
  exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul h),right_ne_zero_of_mul (left_ne_zero_of_mul h),
    right_ne_zero_of_mul h⟩

#print axioms contraction
#print axioms nonzero_product
end
end Leap

end ThreeCubesResearch.QC
