import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Tactic.LinearCombination

/-! Compression of the cubic identity at precision three times the discarded gap. -/
namespace ThreeCubesResearch.QC

namespace Jet

open Polynomial

variable {R : Type*} [CommRing R]

noncomputable def rest (u v : R[X]) : R[X] :=
  X * expand R 3 u + X^2 * expand R 3 v

theorem separate (p u v : R[X]) (he : expand R 3 p + rest u v = 0) : p = 0 := by
  ext n
  have h := congrArg (fun z : R[X] => z.coeff (3*n)) he
  have hp : 0 < 3 := by decide
  cases n with
  | zero =>
    simpa [rest,pow_two,mul_assoc,coeff_expand hp] using h
  | succ i =>
    have h1 : ¬ 3 ∣ (3*i+2) := by omega
    have h2 : ¬ 3 ∣ (3*i+1) := by omega
    have h4 : 3 * (i+1) / 3 = i+1 := by omega
    simp only [rest,coeff_add,coeff_zero,coeff_expand hp,dvd_mul_right,
      ↓reduceIte,h4] at h
    simpa [pow_two,mul_assoc,show 3 * i.succ = 3 * i + 2 + 1 by omega,
      coeff_X_mul,coeff_expand hp,h1,h2] using h

theorem average (s a b d m u v u₁ v₁ u₂ v₂ u₃ v₃ t : R[X])
    (hs : rest u v ^ 3 = 0) (hss : 3 * rest u v ^ 2 = 0)
    (h₁₂ : 3 * rest u₁ v₁ * rest u₂ v₂ = 0)
    (h₁₃ : 3 * rest u₁ v₁ * rest u₃ v₃ = 0)
    (h₂₃ : 3 * rest u₂ v₂ * rest u₃ v₃ = 0)
    (he : (expand R 3 s + rest u v)^3 - 3 *
        (expand R 3 a + rest u₁ v₁) * (expand R 3 b + rest u₂ v₂) *
        (expand R 3 d + rest u₃ v₃) = expand R 3 m + X * expand R 3 t) :
    s^3 - 3*a*b*d = m := by
  rw [← sub_eq_zero]
  apply separate _ (3*s^2*u - 3*(u₁*b*d+a*u₂*d+a*b*u₃) - t)
                   (3*s^2*v - 3*(v₁*b*d+a*v₂*d+a*b*v₃))
  simp only [rest,map_mul,map_pow,map_sub,map_add,map_ofNat] at *
  linear_combination he - hs - expand R 3 s * hss +
    (expand R 3 d + (X * expand R 3 u₃ + X^2 * expand R 3 v₃)) * h₁₂ +
    expand R 3 b * h₁₃ + expand R 3 a * h₂₃

#print axioms separate
#print axioms average

end Jet

end ThreeCubesResearch.QC
