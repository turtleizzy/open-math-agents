import AffineTargetSections

/-! Boundary quotient and line comparisons for the moving total pencil. -/
namespace ThreeCubesResearch.AffineTotalBoundary
open Polynomial

def rhs {R : Type*} [CommRing R] (x : R) := x^3-4320*x-109296
def division {R : Type*} [CommRing R] (x : R) :=
  3*x^4+6*(-4320)*x^2+12*(-109296)*x-4320^2

theorem cyclic_invariants {K : Type*} [Field K] {a b c : K}
    (sum : a+b+c=1) (cubes : a^3+b^3+c^3=0) :
    let u := a*b+b*c+c*a
    let v := (a-b)*(b-c)*(c-a)
    (108*v)^2=rhs (-36*u-24) := by
  have ec : c=1-a-b := by linear_combination sum
  subst c
  dsimp [rhs]
  linear_combination (3888*(27*a^2*b+9*a^2+27*a*b^2-18*a*b-9*a+9*b^2-9*b+5))*cubes

private theorem no_cubic_root (x : ℚ) : x^3-36*x^2-7344*x-172800≠0 := by
  intro eq
  let P : ℤ[X] := X^3-C 36*X^2-C 7344*X-C 172800
  have mon : P.Monic := by dsimp [P]; monicity!
  have root : aeval x P=0 := by simpa [P,aeval_def] using eq
  obtain ⟨z,hz,_⟩ := exists_integer_of_is_root_of_monic mon root
  change x=(z:ℚ) at hz
  rw [hz] at eq
  have iz : z^3-36*z^2-7344*z-172800=0 := by exact_mod_cast eq
  have red := congrArg (Int.castRingHom (ZMod 7)) iz
  have all : ∀ t : ZMod 7, t^3-36*t^2-7344*t-172800≠0 := by decide
  exact all z (by simpa using red)

theorem no_rational_three_torsion {x y : ℚ} (eq : y^2=rhs x) : division x≠0 := by
  intro zero
  have factor : 3*(x+36)*(x^3-36*x^2-7344*x-172800)=0 := by
    unfold division at zero
    linear_combination zero
  have ax : x+36=0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp factor).resolve_right (no_cubic_root x))).resolve_left (by norm_num)
  have hx : x= -36 := by linarith
  rw [hx] at eq
  norm_num [rhs] at eq
  nlinarith [sq_nonneg y]

theorem boundary_orders :
    ((Finset.univ : Finset (ZMod 5 × ZMod 5)).filter (fun p => p.2^2=rhs p.1)).card+1=6 ∧
    ((Finset.univ : Finset (ZMod 7 × ZMod 7)).filter (fun p => p.2^2=rhs p.1)).card+1=9 := by decide

/-- Two proportional intercepts at a common boundary direction agree if
both the slope and the intercept of the target are nonzero. -/
theorem line_scale {K : Type*} [Field K] {c d t : K} (hc : c≠0) (hd : d≠0)
    (quad : t^2*c=c) (cub : t^3*d=d) : t=1 := by
  have sq : t^2=1 := by apply mul_right_cancel₀ hc; simpa using quad
  have cube : t^3=1 := by apply mul_right_cancel₀ hd; simpa using cub
  linear_combination cube-t*sq

#print axioms cyclic_invariants
#print axioms no_rational_three_torsion
#print axioms boundary_orders
end ThreeCubesResearch.AffineTotalBoundary
