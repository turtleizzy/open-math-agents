import Mathlib

/-! The archimedean contribution and the resulting degree bounds at a rational direction. -/
namespace ThreeCubesResearch.IX.JetWeights

variable {n a L β M A B Q α u r Δ c w s X : ℝ}

/-- The contribution of a coefficient bound for the normalized real
numerator of degree at most a, after scaling by weight β/n. -/
theorem arch_charge
    (hn : 0 ≤ n)
    (prod : n * β ≤ n * s + a * β)
    (hc : s ≤ B - u) :
    (n - a) * β ≤ n * (B - u) := by
  nlinarith [mul_le_mul_of_nonneg_left hc hn]

/-- Combine the truncated divisibilities away from p with the bound at
infinity, both for the same nonzero coefficient. -/
theorem all_places
    (hQ : M + L + β = A + B + Q)
    (hn : 0 ≤ n)
    (hfinite : (n - a) * L ≤ n * (u - α))
    (hreal : (n - a) * β ≤ n * (B - u))
    (hp : M - α ≤ X) :
    n * (Q + A - X) ≤ a * (L + β) := by
  nlinarith [congrArg (n * ·) hQ, mul_le_mul_of_nonneg_left hp hn]

/-- Use an independent real gain r - Δ instead of the degree bound. -/
theorem rational_value
    (hQ : M + L + β = A + B + Q)
    (hn : 0 ≤ n)
    (hfinite : (n - a) * L ≤ n * (u - α))
    (hreal : u ≤ B - r + Δ)
    (hp : M - α ≤ X) :
    n * (Q - Δ + A - X + r - β) ≤ a * L := by
  nlinarith [congrArg (n * ·) hQ, mul_le_mul_of_nonneg_left hp hn,
    mul_le_mul_of_nonneg_left hreal hn]

/-- Eliminate the auxiliary multiplicity with a positive lower bound
on the factor that it multiplies. -/
theorem eliminate
    {R T F : ℝ}
    (hn : 0 ≤ n) (hw : 0 ≤ w)
    (hR : R ≤ n * w)
    (hF : 0 ≤ F) (hF' : F ≤ Q + A - X)
    (hT : n * (Q + A - X) ≤ T) :
    R * F ≤ T * w := by
  calc
    R * F ≤ n * w * F := mul_le_mul_of_nonneg_right hR hF
    _ = n * F * w := by ring
    _ ≤ T * w := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hF' hn).trans hT) hw

/-- A transparent form of the lower bound used before elimination. -/
theorem lower
    {x I ξ d O : ℝ}
    (hm : I = a * w + c - x)
    (hq : Q + A ≤ a * w - x + s)
    (hjet : I + ξ - d - A ≤ n * w)
    (hp : M - ξ ≤ A + d + O) :
    Q - s + c + M - A - 2 * d - O ≤ n * w := by
  linarith

#print axioms arch_charge
#print axioms all_places
#print axioms rational_value
#print axioms eliminate
#print axioms lower

end ThreeCubesResearch.IX.JetWeights
