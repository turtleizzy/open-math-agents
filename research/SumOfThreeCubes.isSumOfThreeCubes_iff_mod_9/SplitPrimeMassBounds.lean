import Mathlib.Tactic

/-! Numerical ingredients for the elementary split-prime mass estimate. -/
namespace ThreeCubesResearch.SplitPrimeMassBounds

/-- Direct count of triples of standard representatives modulo p. -/
def residueCount (p s : ℕ) : ℕ :=
  ((List.range p).map fun x =>
    ((List.range p).map fun y =>
      (List.range p).countP (fun z => (x^3+y^3+z^3)%p == s)).sum).sum

theorem seven :
    (List.range 7).map (residueCount 7) = [55,90,27,27,27,27,90] := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem thirteen :
    (List.range 13).map (residueCount 13) =
      [109,252,135,135,135,252,135,135,252,135,135,135,252] := by
  decide +kernel

/-- Bound on the product of the three real cubic exponential sums,
using their elementary symmetric polynomials. -/
theorem discriminant_bound (a b c p : ℝ)
    (hs : a+b+c=0) (he : a*b+b*c+c*a = -3*p) : (a*b*c)^2 ≤ 4*p^3 := by
  have ident : (a-b)^2*(b-c)^2*(c-a)^2 =
      (a+b+c)^2*(a*b+b*c+c*a)^2 - 4*(a*b+b*c+c*a)^3
      - 4*(a+b+c)^3*(a*b*c) - 27*(a*b*c)^2
      + 18*(a+b+c)*(a*b+b*c+c*a)*(a*b*c) := by ring
  rw [hs,he] at ident
  have pos : 0 ≤ (a-b)^2*(b-c)^2*(c-a)^2 := by positivity
  linarith [show 4*(-3*p)^3 = -108*p^3 by ring]

/-- Here d = D/p and r is the number of cube roots of the nonzero residue. -/
theorem large_prime_bound {p d r : ℝ} (hp : 19 ≤ p)
    (hd : d^2 ≤ 4*p) (hr : 0 ≤ r) :
    p^2-1+(p-1)*d < 2*(p^2+3*p*(r-1)-d) := by
  have cap : d ≤ p/2 := by
    by_contra! h
    have hplus : 0 < d+p/2 := by linarith
    nlinarith [mul_pos (sub_pos.mpr h) hplus,
      mul_nonneg (show 0 ≤ p-16 by linarith) (show 0 ≤ p by linarith)]
  nlinarith [mul_nonneg (show 0 ≤ p+1 by linarith) (sub_nonneg.mpr cap),
    mul_nonneg (show 0 ≤ p-13 by linarith) (show 0 ≤ p by linarith),
    mul_nonneg (show 0 ≤ p by linarith) hr]

#print axioms seven
#print axioms thirteen
#print axioms discriminant_bound
#print axioms large_prime_bound
end ThreeCubesResearch.SplitPrimeMassBounds
