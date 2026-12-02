import CubicPath

/-! A tangent plane at any primitive three-pole can contain a point integral
at three only when its target is a cube modulo nine. This includes the
two unit classes ±2 as well as the earlier classes ±3. -/
namespace ThreeCubesResearch.TangentThreeCubeNecessity
def red : ZMod 27 →+* ZMod 9 := ZMod.castHom (by decide : 9 ∣ 27) (ZMod 9)

def red3 : ZMod 9 →+* ZMod 3 := ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)

theorem shape : ∀ a b c : ZMod 9,
    a^3+b^3+c^3=0 → (red3 a≠0 ∨ red3 b≠0 ∨ red3 c≠0) →
    (red3 a≠0 ∧ red3 b≠0 ∧ red3 c=0) ∨ (red3 b≠0 ∧ red3 c≠0 ∧ red3 a=0) ∨
    (red3 c≠0 ∧ red3 a≠0 ∧ red3 b=0) := by decide +kernel

theorem opposite : ∀ a b : ZMod 27, a^3+b^3=0 → IsUnit a → (red a)^2=(red b)^2 := by decide +kernel

theorem target (n a b c d A B C D : ℤ)
    (source : a^3+b^3+(3*c)^3=n*(3*d)^3) (ua : IsUnit (a:ZMod 27))
    (output : A^3+B^3+C^3=n*D^3) (uD : IsUnit (D:ZMod 9))
    (tangent : a^2*A+b^2*B+(3*c)^2*C=n*(3*d)^2*D) :
    ∃ t : ZMod 9, (n:ZMod 9)=t^3 := by
  have s : (27:ℤ) ∣ a^3+b^3 := ⟨n*d^3-c^3,by linear_combination source⟩
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).2 s
  push_cast at h
  have os := opposite _ _ h ua
  simp only [map_intCast] at os
  have t : (9:ℤ) ∣ a^2*A+b^2*B := ⟨n*d^2*D-c^2*C,by linear_combination tangent⟩
  have t9 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).2 t
  push_cast at t9
  rw [←os,←mul_add] at t9
  have u9 : IsUnit (a:ZMod 9) := by simpa using ua.map red
  have z : (A:ZMod 9)+(B:ZMod 9)=0 := (u9.pow 2).mul_right_inj.mp (by simpa using t9)
  have Bm : (B:ZMod 9)= -(A:ZMod 9) := by linear_combination z
  have eqn := congrArg (fun t:ℤ => (t:ZMod 9)) output
  push_cast at eqn
  rw [Bm] at eqn
  have cube : (C:ZMod 9)^3=(n:ZMod 9)*(D:ZMod 9)^3 := by linear_combination eqn
  obtain ⟨u,hu⟩ := uD
  refine ⟨(C:ZMod 9)*(↑u⁻¹:ZMod 9),?_⟩
  rw [mul_pow,cube,←hu,mul_assoc]
  simp [←mul_pow]

theorem excluded : ∀ n : ZMod 9, (∃ t : ZMod 9, n=t^3) → n=0 ∨ n=1 ∨ n=8 := by decide +kernel

#print axioms shape
#print axioms opposite
#print axioms target
#print axioms excluded
end ThreeCubesResearch.TangentThreeCubeNecessity
