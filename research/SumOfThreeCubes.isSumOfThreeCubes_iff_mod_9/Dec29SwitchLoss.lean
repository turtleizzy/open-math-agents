import Dec29SwitchGrowth

/-! A nonzero projection forces a power lower bound at a small multiple. -/
namespace ThreeCubesResearch.Switch

open Stride FX.Mesh

variable {q r X V Z C : ℤ} {a b : ℕ}

theorem first_loss (qp : 0< q) (u : V^500≤ Z*q^307) (s : q^2≤18*V*X) :
    q^693≤(18^500*Z)*X^500 := by
  have d := pow_le_pow_left₀ (by positivity) s 500
  rw [mul_pow,mul_pow] at d
  apply le_of_mul_le_mul_right _ (by positivity : 0< q^307)
  calc
    _ = (q^2)^500 := by ring
    _ ≤ 18^500*V^500*X^500 := d
    _ ≤ 18^500*(Z*q^307)*X^500 := by gcongr
    _ = _ := by rw [←mul_assoc,mul_right_comm _ (q^307)]

theorem second_loss (qp : 0< q) (px : 0≤ X) (pz : 0≤ Z) (rate : 500*a<193*b)
    (s : q^693 ≤ Z*X^500) (x : X^b≤ C*(q*r)^(a+b)) :
    q≤ Z^b*C^500*r^(500*(a+b)) := by
  have d := pow_le_pow_left₀ (by positivity) s b
  rw [mul_pow,←pow_mul,←pow_mul,mul_comm 500 b,pow_mul X] at d
  have u := d.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) x 500) (by positivity))
  have f : 1≤ q := by omega
  apply le_of_mul_le_mul_right _ (by positivity : 0< q^(500*(a+b)))
  calc
    _ = q^(500*(a+b)+1) := by rw [pow_succ,mul_comm]
    _ ≤ q^(693*b) := pow_le_pow_right₀ f (by omega)
    _ ≤ Z^b*(C*(q*r)^(a+b))^500 := u
    _ = _ := by rw [mul_pow,←pow_mul,mul_comm (a+b) 500,mul_pow];ring

theorem cheap (p : 0< q) (k : C≤ q) (d : 0< b) (e : a<2*b)
    (s : X^b≤ C*q^a) : X≤ q^2 := by
  apply le_of_pow_le_pow_left₀ d.ne' (by positivity)
  rw [←pow_mul]
  calc
    _ ≤ C*q^a := s
    _ ≤ q*q^a := mul_le_mul_of_nonneg_right k (by positivity)
    _ = q^(a+1) := by rw [pow_succ,mul_comm]
    _ ≤ _ := pow_le_pow_right₀ (by omega) e

#print axioms first_loss
#print axioms second_loss
#print axioms cheap

end ThreeCubesResearch.Switch
