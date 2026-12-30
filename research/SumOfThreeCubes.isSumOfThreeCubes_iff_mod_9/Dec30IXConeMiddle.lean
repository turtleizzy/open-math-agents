import Mathlib

/-! The middle coefficient of the axial cubic power, and the first cone evaluation. -/
namespace ThreeCubesResearch.IX.Cone

open Polynomial

variable {K : Type*} [Field K] [CharZero K]

/-- After dehomogenizing and rescaling the third root, every coefficient
between the two extreme indices of the pure cubic power survives. -/
theorem middle {e a : ℕ} {r u : K} (hu : u ≠ 0) (hr : r ≠ 0)
    (he : e ≤ a) (ha : a ≤ 2*e) :
    (C u*(X^e*(X+C r)^e)).coeff a ≠ 0 := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le he
  have hke : k ≤ e := by omega
  rw [hk, Nat.add_comm e, coeff_C_mul, coeff_X_pow_mul, coeff_X_add_C_pow]
  have hpos := Nat.choose_pos hke
  exact mul_ne_zero hu (mul_ne_zero (pow_ne_zero _ hr) (by exact_mod_cast hpos.ne'))

theorem missing {e a : ℕ} {r u : K} {A B : K[X]}
    (hu : u ≠ 0) (hr : r ≠ 0)
    (he : e ≤ a) (ha : a ≤ 2*e)
    (hA : X^(a+1) ∣ A) (hB : B.natDegree < a) :
    A-B ≠ C u*(X^e*(X+C r)^e) := by
  intro h
  have hm := middle hu hr he ha
  apply hm
  rw [← h, coeff_sub, coeff_eq_zero_of_natDegree_lt hB]
  obtain ⟨L,rfl⟩ := hA
  simp [coeff_X_pow_mul']

/-- Shifting from the middle to the left rational direction rules out
the product involving the left residual and the right denominator. -/
theorem product {a e l w y t c c₀ cθ d dθ M Mθ : ℝ}
    (he : a = e+l) (hl : 1 ≤ l) (hw : y < w) (ht : 0 ≤ t)
    (hc : cθ ≤ c₀+(w+t-y))
    (hM : Mθ = M+c+d+e*y+l*(t-y)-cθ-dθ) :
    M+e*(w+y) < a*w+c₀-c + (dθ-d+Mθ+(w+t-y)) := by
  have hp := mul_le_mul_of_nonneg_right hl (show 0 ≤ w+t-y by linarith)
  rw [he]
  linarith

theorem valuation {a e l w c d₁ d₂ M y z : ℝ}
    (ha : a = e+l)
    (hM : 2*l*w+d₂-c-e*y ≤ M) (hd : d₁ ≤ d₂)
    (hz : (a+1)*w+z-c+d₁ = M+e*(w+y)) :
    z = M+c+e*y-(l+1)*w-d₁ ∧ (l-1)*w ≤ z := by
  rw [ha] at hz
  constructor <;> linarith

#print axioms middle
#print axioms missing
#print axioms product
#print axioms valuation

end ThreeCubesResearch.IX.Cone
