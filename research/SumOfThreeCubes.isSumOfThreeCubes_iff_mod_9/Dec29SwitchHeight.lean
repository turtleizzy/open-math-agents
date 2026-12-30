import Dec29SwitchPrice
import Dec29SwitchCombine

/-! Elementary power comparisons for lifting the one-dimensional approximations. -/
namespace ThreeCubesResearch.Switch

open Stride RootBarrier Block

variable {X K G V M R U : ℤ} {a b : ℕ}

theorem cancel_scale (x : 0< X) (h : X^a*V≤ M*X^(a+b)) :
    V≤ M*X^b := by
  rw [pow_add,mul_left_comm M] at h
  exact le_of_mul_le_mul_left h (by positivity)

theorem times_scale (x : 0< X) (u : G≤ U*X^a) (w : |V|≤ M*X^b)
    (g : 0≤ G) (l : U*M≤ K) : G*|V|≤ K*X^(a+b) := by
  calc
      _ ≤ U*X^a*(M*X^b) := mul_le_mul u w (abs_nonneg _) (g.trans u)
      _ = U*M*X^(a+b) := by rw [pow_add,mul_mul_mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right l (by positivity)

theorem step_coprime (r E : ℕ) : E.Coprime (1+E*r) := by
  rw [mul_comm E,Nat.coprime_add_mul_right_right]
  exact Nat.coprime_one_right _

theorem step_height (x : 0< X) (e : 0< U) (l : X^a≤ R) (h : R≤2*X^a) :
    X^a≤1+U*R ∧ 1+U*R≤(1+2*U)*X^a := by
  have r := (pow_pos x a).le.trans l
  constructor
  · linarith [le_mul_of_one_le_left r (show 1≤ U by omega)]
  · linarith [mul_le_mul_of_nonneg_left h e.le,one_le_pow₀ (show 1≤ X by omega) (n:=a)]

#print axioms times_scale
#print axioms step_coprime
#print axioms step_height

end ThreeCubesResearch.Switch
