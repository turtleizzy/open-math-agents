import Dec28TriDyadic

/-! Multipliers can cover the missing prime powers in the quadratic divisors. -/
namespace ThreeCubesResearch.ThreeNorms

open Compress

variable {a b c x y z n r : ℤ} {k : ℕ}

theorem miss (h : a∣b*r) : a∣b*(Int.gcd a r : ℤ) := by
  rw [Int.gcd_eq_gcd_ab,mul_add,mul_left_comm b a,←mul_assoc b r]
  exact dvd_add (dvd_mul_right ..) (dvd_mul_of_dvd_left h _)

structure Weighted (n x y z a b c : ℤ) : Prop where
  xy : Q x y ∣ a*(z^3-n)
  yz : Q y z ∣ b*(x^3-n)
  zx : Q z x ∣ c*(y^3-n)

theorem Weighted.product (pr : Primitive x y z) (h : Weighted n x y z a b c)
    (d : 2^k∣R n x y z) :
    2^k*W x y z ∣ a*b*c*R n x y z ^ 2 := by
  let t := R n x y z
  have dx : Q x y ∣ a*t := by
    rw [show a*t=a*(z^3-n)+a*(x^3+y^3) by unfold t R;ring]
    exact dvd_add h.xy (dvd_mul_of_dvd_right (divides x y) a)
  have dy : Q y z ∣ b*t := by
    rw [show b*t=b*(x^3-n)+b*(y^3+z^3) by unfold t R;ring]
    exact dvd_add h.yz (dvd_mul_of_dvd_right (divides y z) b)
  have dz : Q z x ∣ c*t := by
    rw [show c*t=c*(y^3-n)+c*(z^3+x^3) by unfold t R;ring]
    exact dvd_add h.zx (dvd_mul_of_dvd_right (divides z x) c)
  have e := expand pr (Int.gcd_dvd_left _ t) (Int.gcd_dvd_left _ t)
    (Int.gcd_dvd_left _ t) (Int.gcd_dvd_right ..) (Int.gcd_dvd_right ..)
    (Int.gcd_dvd_right ..) d
  apply dvd_trans _ (mul_dvd_mul_left (a*b*c) e)
  rw [mul_left_comm (a*b*c) (2^k)]
  apply mul_dvd_mul (dvd_refl _)
  convert mul_dvd_mul (mul_dvd_mul (miss dx) (miss dy)) (miss dz) using 1
  · rfl
  ring

theorem Tests.unit (h : Tests n x y z) : Weighted n x y z 1 1 1 :=
  ⟨by simpa using h.xy,by simpa using h.yz,by simpa using h.zx⟩

#print axioms Weighted.product

end ThreeCubesResearch.ThreeNorms
