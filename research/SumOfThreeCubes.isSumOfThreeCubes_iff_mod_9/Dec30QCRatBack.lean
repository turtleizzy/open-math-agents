import Dec30QCRatData
import Dec30QCRatHit

/-! The reduced integral equations give a valid secant and the prescribed sum of three cubes. -/
namespace ThreeCubesResearch.QC

namespace Center

set_option maxHeartbeats 740000

variable {n p b c d k v w y u : ℤ}

theorem Data.output (hi : Data n p b c d k v w y u) :
    (d^2*w-y)^3+y^3+u^3=n := by
  obtain ⟨he,hw,hu,hy⟩ := hi.equations
  let a := b*c*k
  let r := d*c
  let q := d*b
  let s := d^2*w
  have hr : r ≠ 0 := mul_ne_zero hi.dp.ne' hi.cp.ne'
  have hq : q ≠ 0 := mul_ne_zero hi.dp.ne' hi.bp
  have hv : q^3=GURotateSecant.V (n*r^3) p a := by
    unfold GURotateSecant.V q a r
    linear_combination he
  have ht : q^2*(r*u)=n*r^3-GURotateSecant.B p a*(r*s) := by
    unfold GURotateSecant.B q a r s
    linear_combination d*c*hu
  have hl : 3*q^3*(r*(s-2*y))=GURotateSecant.Q (n*r^3) p a*(r*s)+
      GURotateSecant.P (n*r^3) p a := by
    unfold GURotateSecant.Q GURotateSecant.P q a r s
    linear_combination 3*(d*c)*(d^2*w)*he-2*hy
  have h := GURotateSecant.level (s:=r*s) (l:=r*(s-2*y)) hq hv hw ht hl
  apply mul_left_cancel₀ (mul_ne_zero (by decide : (4:ℤ) ≠ 0) (pow_ne_zero 3 hr))
  unfold s at h
  linear_combination h

theorem Data.hit (hi : Data n p b c d k v w y u) :
    Hit n (d^2*w-y) y u ((p:ℚ)/↑(d*c)) ((b:ℚ)/c) (↑(b*c*k)/(↑(d*c):ℚ)^2) := by
  obtain ⟨he,hw,hu,hy⟩ := hi.equations
  have hd : (d:ℚ) ≠ 0 := by exact_mod_cast hi.dp.ne'
  have hc : (c:ℚ) ≠ 0 := by exact_mod_cast hi.cp.ne'
  have he' := congrArg (Int.cast : ℤ → ℚ) he
  have hw' := congrArg (Int.cast : ℤ → ℚ) hw
  have hu' := congrArg (Int.cast : ℤ → ℚ) hu
  have hy' := congrArg (Int.cast : ℤ → ℚ) hy
  unfold W at hw'
  push_cast at he' hw' hu' hy'
  refine ⟨hi.output,?_,?_,?_,?_⟩
  · unfold GURotateSecant.V
    push_cast
    field_simp
    linear_combination he'
  · unfold GURotateSecant.W
    push_cast
    field_simp
    apply mul_left_cancel₀ (mul_ne_zero hd (pow_ne_zero 3 hc))
    linear_combination hw'
  · unfold GURotateSecant.B
    push_cast
    field_simp
    linear_combination hu'
  · unfold GURotateSecant.Q GURotateSecant.P
    push_cast
    field_simp
    apply mul_left_cancel₀ hc
    linear_combination 3*(d:ℚ)*c*(d^2*w:ℚ)*he'-2*hy'

#print axioms Data.output
#print axioms Data.hit

end Center

end ThreeCubesResearch.QC
