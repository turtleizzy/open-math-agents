import Mathlib

/-! Dividing the truncated monomial vector by a common factor preserves
the local order in triangular coordinates. -/
namespace ThreeCubesResearch.ICN.Algebraic

variable {B G x y z t s : ℤ} {k m j d : ℕ}

theorem common_factor (gx : G ∣ x) (gy : G ∣ y) (km : k ≤ m) (jm : j ≤ m) :
    G^k ∣ x^(m-j)*y^j*z^(d-m) := by
  apply dvd_mul_of_dvd_left
  apply dvd_trans (pow_dvd_pow G km)
  have b := mul_dvd_mul (pow_dvd_pow_of_dvd gx (m-j)) (pow_dvd_pow_of_dvd gy j)
  rwa [←pow_add,Nat.sub_add_cancel jm] at b

theorem retain_order (gx : G ∣ x) (gy : G ∣ y) (km : k ≤ m) (jm : j ≤ m)
    (co : IsCoprime G B) (a : B ∣ y-t*x) (b : B ∣ z-s*x) :
    G^k * B^(j+(d-m)) ∣ x^(m-j)*(y-t*x)^j*(z-s*x)^(d-m) := by
  apply IsCoprime.mul_dvd (co.pow_left.pow_right)
  · exact common_factor gx (dvd_sub gy (dvd_mul_of_dvd_right gx _)) km jm
  · rw [pow_add,mul_assoc]
    exact dvd_mul_of_dvd_right
      (mul_dvd_mul (pow_dvd_pow_of_dvd a j) (pow_dvd_pow_of_dvd b (d-m))) _

#print axioms common_factor
#print axioms retain_order

end ThreeCubesResearch.ICN.Algebraic
