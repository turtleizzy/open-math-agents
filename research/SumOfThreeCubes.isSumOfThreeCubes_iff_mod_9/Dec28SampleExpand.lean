import Dec28SampleRegular
import Mathlib.LinearAlgebra.Vandermonde

/-! Nine distinct zeros recover the coefficients of an arbitrary quadratic relation. -/
namespace ThreeCubesResearch.SampleHeight

open Matrix CubicBalance.SkewAlgebra

abbrev Q := Fin 3 → ℚ

def pairing (x z : ℚ) (c : Q) : ℚ :=
  evalG x (z^2)*c 0+evalE x (z^2)*c 1+z*evalI x (z^2)*c 2

def coeffs (x : ℚ) (c l q : Q) : Fin 9 → ℚ :=
  ![G₀ x*c 0+E₀ x*c 1,
    G₀ x*l 0+E₀ x*l 1+I₀ x*c 2,
    G₁ x*c 0+E₁ x*c 1+G₀ x*q 0+E₀ x*q 1+I₀ x*l 2,
    G₁ x*l 0+E₁ x*l 1+I₁ x*c 2+I₀ x*q 2,
    G₂ x*c 0+E₂ x*c 1+G₁ x*q 0+E₁ x*q 1+I₁ x*l 2,
    G₂ x*l 0+E₂ x*l 1+I₂ x*c 2+I₁ x*q 2,
    G₃ x*c 0+E₃ x*c 1+G₂ x*q 0+E₂ x*q 1+I₂ x*l 2,
    G₃ x*l 0+E₃ x*l 1+I₂ x*q 2,
    G₃ x*q 0+E₃ x*q 1]

theorem expand (x z : ℚ) (c l q : Q) :
    ∑ i : Fin 9, z^(i:ℕ)*coeffs x c l q i =
    pairing x z c+z*pairing x z l+z^2*pairing x z q := by
  simp [Fin.sum_univ_succ,coeffs,pairing,evalG,evalE,evalI]
  ring

theorem vanish {x : ℚ} {c l q : Q} {z : Fin 9 → ℚ} (inj : Function.Injective z)
    (eq : ∀ j, pairing x (z j) c+z j*pairing x (z j) l+(z j)^2*pairing x (z j) q=0) :
    coeffs x c l q=0 := by
  apply eq_zero_of_forall_index_sum_pow_mul_eq_zero inj
  intro i
  rw [expand,eq]

#print axioms vanish

end ThreeCubesResearch.SampleHeight
