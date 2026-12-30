import Mathlib

/-! A degree-thirteen interpolation preserving the quadratic family and a large cube divisor. -/
namespace ThreeCubesResearch.IX.Rank

section
variable {F : Type*} [CommRing F]

def q (s : F) := 7*s^2 - 26*s + 91

def res (s : F) :=
  117649*s^10 - 2268945*s^9 + 26362980*s^8 - 204980916*s^7 +
  1203816222*s^6 - 5379543918*s^5 + 18943148820*s^4 -
  51047983620*s^3 + 105766807257*s^2 - 149927043529*s + 139314069504

theorem factor (s : F) : 72^6 - s*q s^6 = (1-s)^3*res s := by
  unfold q res
  ring

theorem simple (s : F) :
    q s^6 + s*(6*q s^5*(14*s-26)) = 91*(1-s)^2*q s^5 := by
  unfold q
  ring

theorem simple_zero [IsDomain F] (s : F) (h : res s = 0)
    (h₁ : (72:F) ≠ 0) (h₂ : (91:F) ≠ 0) (h₃ : s ≠ 1) :
    q s^6 + s*(6*q s^5*(14*s-26)) ≠ 0 := by
  have hu : q s ≠ 0 := by
    intro hh
    have hf := factor s
    rw [hh,h, mul_zero, zero_pow (by decide : 6 ≠ 0), mul_zero, sub_zero] at hf
    exact pow_ne_zero _ h₁ hf
  rw [simple]
  exact mul_ne_zero (mul_ne_zero h₂ (pow_ne_zero 2 (sub_ne_zero.mpr h₃.symm)))
    (pow_ne_zero 5 hu)

def S (n t : F) := -27*n^2*t^6

def Input (n t G z : F) : Prop := 36*G=t*q (S n t) ∧ 4*z= -3*n*G^2

end

variable {n t G z : ℤ}

theorem norm (h : Input n t G z) :
    64*(n-z^3) = n*(64+3*(3*n*G^3)^2) := by
  have hz := congrArg (fun x : ℤ => x^3) h.2
  linear_combination -hz

theorem lift (h : Input n t G z) :
    72^6*(n-z^3) = n*(1-S n t)^3*res (S n t) := by
  rw [mul_assoc n, ←factor]
  have ht := congrArg (fun x : ℤ => x^6) h.1
  have hh := norm h
  unfold S at *
  linear_combination 36^6*hh + 27*n^3*ht

theorem cube_divisor (h : Input n t G z) {D P : ℤ}
    (hd : D ∣ 1-S n t) (hp : P^3 ∣ res (S n t)) (hc : IsCoprime (D*P) 72) :
    (D*P)^3 ∣ n-z^3 := by
  apply (show IsCoprime ((D*P)^3) (72^6) from hc.pow).dvd_of_dvd_mul_left
  rw [lift h,mul_pow,mul_assoc n]
  apply dvd_mul_of_dvd_right
  exact mul_dvd_mul (pow_dvd_pow_of_dvd hd 3) hp

theorem inert {F : Type*} [Field F] (h₂ : (2:F) ≠ 0)
    (hi : Function.Injective (fun x : F => x^3)) (Y : F) :
    64+3*Y^2 ≠ 0 := by
  intro h
  have e : (Y+8)^3 = (Y-8)^3 := by linear_combination 16*h
  have u : (2:F)^4 = 0 := by linear_combination hi e
  exact pow_ne_zero 4 h₂ u

theorem exponents (a : ℤ) :
    (a^3)^26 = a^78 ∧ (a^3)^6*a = a^19 ∧
    ((a^78)^3 = (a^19)^3*a^177) := by
  constructor
  · ring
  constructor <;> ring

#print axioms factor
#print axioms simple
#print axioms simple_zero
#print axioms norm
#print axioms lift
#print axioms cube_divisor
#print axioms inert
#print axioms exponents

end ThreeCubesResearch.IX.Rank
