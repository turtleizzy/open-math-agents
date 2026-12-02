import AffineCongruenceLattice

/-! Exact identities for a simple moving elliptic pole, and the integer
divisibility used after specialization of a one-parameter resultant. -/
namespace ThreeCubesResearch.QuarticMovingPole
open AffineCongruenceLattice

def denom {K : Type*} [CommRing K] (t u : K) := 1 + 3*t^2 - 4*u^3

def boundary {K : Type*} [CommRing K] (t u : K) : Vec K := ![1+t, 1-t, -2*u]

theorem boundary_level {K : Type*} [CommRing K] (t u : K) :
    F (boundary t u) = 2 * denom t u := by
  simp [F, boundary, denom]
  ring

/-- Shifting a polynomial representative of the residue changes the
normalization expression by exactly four times the denominator. -/
theorem shift {K : Type*} [CommRing K] (t u g l : K) (H : Vec K) :
    2*(g-l*denom t u)+3*polar (boundary t u) (step H (boundary t u) l) =
    2*g+3*polar (boundary t u) H+4*l*denom t u := by
  have h := boundary_level t u
  simp only [F] at h
  dsimp [polar,step]
  linear_combination 3*l*h

/-- The canonical residue lift is an exact equivalence at every point
away from the candidate divisor, in any characteristic-zero field. -/
theorem lift_iff {K : Type*} [Field K] [CharZero K] (t u : K)
    (hD : denom t u ≠ 0) (H : Vec K) :
    F (step H (boundary t u) (-(3*polar (boundary t u) H)/(2*denom t u))) = t ↔
      2*denom t u*(F H-t) = 9*polar (boundary t u) H*polar H (boundary t u) := by
  rw [coefficients, boundary_level]
  field_simp [hD]
  constructor <;> intro h
  · apply mul_left_cancel₀ (show (2:K)*denom t u≠0 from mul_ne_zero (by norm_num) hD)
    linear_combination h
  · linear_combination (2*denom t u)*h

theorem specialized_resultant_dvd {A B U V R z : ℤ}
    (hval : A=B*z) (hbez : U*A+V*B=R) : B∣R :=
  ⟨U*z+V, by rw [←hbez,hval]; ring⟩

#print axioms boundary_level
#print axioms shift
#print axioms lift_iff
#print axioms specialized_resultant_dvd
end ThreeCubesResearch.QuarticMovingPole
