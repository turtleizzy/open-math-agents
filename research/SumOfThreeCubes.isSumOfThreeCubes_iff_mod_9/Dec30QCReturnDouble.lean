import Dec30QCReturnLeading

/-! Rational recovery from a congruence to a double root, including the triple root case. -/
namespace ThreeCubesResearch.QC

namespace Return
noncomputable section
open Stride FX.Mesh DyadicCount
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

open FX.Plane

theorem double (a : Fit p h l) (b : Fit p h x) (c : Fit p h y) (d : Fit p h z)
    (nl : l ≠ 0) (s : 4+j*2 ≤ i) (e : (p:ℤ)^i ∣ value l x y z t)
    (f : (p:ℤ)^i ∣ slope l x y t) :
    ∃ D E : ℤ, D ≠ 0 ∧ Fit p (2*h+10) D ∧ Fit p (2*h+10) E ∧ (p:ℤ)^j ∣ E-D*t := by
  have u := Fit.lit a.prime (show |(2:ℤ)| ≤ 16 by decide)
  have v := Fit.lit a.prime (show |(3:ℤ)| ≤ 16 by decide)
  have w := Fit.lit a.prime (show |(9:ℤ)| ≤ 16 by decide)
  obtain ⟨g,r⟩ := recover e f
  by_cases q : denom l x y=0
  · rw [q,zero_sub,dvd_neg] at r
    have m := u.cancel (by decide) s r
    rw [pow_mul,IsIntegrallyClosed.pow_dvd_pow_iff (by decide : (2:ℕ) ≠ 0)] at m
    refine ⟨3*l,-x,mul_ne_zero (by decide) nl,(v.mul a).mono (by omega),b.neg.mono (by omega),?_⟩
    rw [show -x-3*l*t= -(x+3*l*t) by ring,dvd_neg]
    exact m
  refine ⟨_,_,q,?_,?_,(pow_dvd_pow _ (show j ≤ i by omega)).trans g⟩
  · exact (u.mul ((b.pow 2).sub ((v.mul a).mul c))).mono (by omega)
  · exact (((w.mul a).mul d).sub (b.mul c)).mono (by omega)

theorem double_slope (A v : Vec) (t : ℤ) :
    slope (cube v) (3*polar A v) (3*polar v A) t=3*polar v (A+t • v) := by
  simp only [FX.Plane.slope,cube,polar,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem double_value (A v : Vec) (n t : ℤ) :
    value (cube v) (3*polar A v) (3*polar v A) (cube A-n) t=cube (A+t • v)-n := by
  simp only [value,cube,polar,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

#print axioms double
#print axioms double_value

end
end Return

end ThreeCubesResearch.QC
