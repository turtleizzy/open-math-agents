import Dec29SwitchPlane
import Dec29SwitchSmall

/-! A variable exponent version of the short gradient bound. -/
namespace ThreeCubesResearch.Ladder

open Stride Seven FX.Mesh RootBarrier Switch

variable {q r X V Z C : ℤ} {a b : ℕ}

/-- A rational gap below two fifths pays for a logarithmic search. -/
theorem power_loss (qp : 0< q) (px : 0≤ X) (pz : 0≤ Z)
    (rate : 5*a<2*b) (v : V^(10*b)≤ Z*q^(6*b+1))
    (u : q^2≤18*V*X) (x : X^b≤ C*(q*r)^(a+b)) :
    q≤ (18^(10*b)*Z)^b*C^(10*b)*r^(10*b*(a+b)) := by
  have h : q^(14*b-1)≤(18^(10*b)*Z)*X^(10*b) := by
    have d := pow_le_pow_left₀ (by positivity) u (10*b)
    rw [mul_pow,mul_pow] at d
    apply le_of_mul_le_mul_right _ (by positivity : 0< q^(6*b+1))
    calc
      _ = (q^2)^(10*b) := by rw [←pow_add,←pow_mul];congr 1;omega
      _ ≤ 18^(10*b)*V^(10*b)*X^(10*b) := d
      _ ≤ 18^(10*b)*(Z*q^(6*b+1))*X^(10*b) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left v (by positivity)) (by positivity)
      _ = _ := by rw [←mul_assoc,mul_right_comm _ (q^(6*b+1))]
  have d := pow_le_pow_left₀ (by positivity) h b
  rw [mul_pow,←pow_mul,←pow_mul,mul_comm (10*b) b,pow_mul X] at d
  have w := d.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) x (10*b)) (by positivity))
  have e : 10*b*(a+b)+1≤(14*b-1)*b := by
    rw [mul_right_comm 10 b,mul_comm 10 (a+b)]
    exact Nat.succ_le_of_lt (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
  apply le_of_mul_le_mul_right _ (by positivity : 0< q^(10*b*(a+b)))
  calc
    _ = q^(10*b*(a+b)+1) := by rw [pow_succ,mul_comm]
    _ ≤ q^((14*b-1)*b) := pow_le_pow_right₀ (by omega) e
    _ ≤ (18^(10*b)*Z)^b*(C*(q*r)^(a+b))^(10*b) := w
    _ = _ := by rw [mul_pow C,←pow_mul (q*r),mul_comm (a+b) (10*b),mul_pow];ring

#print axioms power_loss

end ThreeCubesResearch.Ladder
