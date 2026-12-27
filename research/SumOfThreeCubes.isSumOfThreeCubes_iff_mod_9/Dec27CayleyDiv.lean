import Dec27CayleyBoundary
import Mathlib.RingTheory.Coprime.Basic

/-! Square divisors of the three opposite sums on an integral plane. -/
namespace ThreeCubesResearch.Cayley

variable {x y z d e f X Y Z n : ℤ}

theorem diff_dvd (x y z : ℤ) : x^2 ∣ integralN y z x-integralN z x y := by
  let s := y+z
  let p := y*z
  refine ⟨-(x^3*(s^2-2*p)+x^2*(-3*s^3+10*p*s)+x*(3*s^4-12*p*s^2+2*p^2)
    -s^5+4*p*s^3),?_⟩
  unfold integralN s p
  ring

theorem opposite_dvd (hd : d ∣ x) (hc : IsCoprime (d^2) (integralN y z x))
    (h : integralN x y z*X+integralN y z x*Y+integralN z x y*Z=0) :
    d^2 ∣ Y+Z := by
  apply hc.dvd_of_dvd_mul_left
  apply (pow_dvd_pow_of_dvd hd 2).trans
  have ha : x^2 ∣ integralN x y z := by
    unfold integralN
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  rw [show integralN y z x*(Y+Z) =
      (integralN y z x-integralN z x y)*Z-integralN x y z*X by linear_combination h]
  exact dvd_sub (dvd_mul_of_dvd_left (diff_dvd x y z) _)
    (dvd_mul_of_dvd_left ha _)

theorem level_dvd (hd : d ∣ x) (he : e ∣ y) (hf : f ∣ z)
    (hc : IsCoprime (d^2) (integralN y z x))
    (hk : IsCoprime (e^2) (integralN z x y))
    (hr : IsCoprime (f^2) (integralN x y z))
    (h : integralN x y z*X+integralN y z x*Y+integralN z x y*Z=0)
    (hn : X^3+Y^3+Z^3=n) : (d*e*f)^2 ∣ (X+Y+Z)^3-n := by
  have a := opposite_dvd hd hc h
  have b : e^2 ∣ Z+X := opposite_dvd (X:=Y) he hk (by linear_combination h)
  have c : f^2 ∣ X+Y := opposite_dvd (X:=Z) hf hr (by linear_combination h)
  rw [show (X+Y+Z)^3-n=(Y+Z)*(Z+X)*(X+Y)*3 by linear_combination hn,
    mul_pow, mul_pow]
  exact dvd_mul_of_dvd_left (mul_dvd_mul (mul_dvd_mul a b) c) _

#print axioms opposite_dvd
#print axioms level_dvd

end ThreeCubesResearch.Cayley
