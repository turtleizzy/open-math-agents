import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic

/-! Finite residue calculations in the all-degree flex-ratio norm obstruction.
The function-field norm argument and local/global class field theory are in the companion note. -/
namespace ThreeCubesResearch.TwoPoleNormObstruction

/-- Products of paired flex values agree with a cube up to their common factor 3. -/
theorem conjugate_z_product {K : Type*} [CommRing K] (x y t ρ : K)
    (hs : x+y=1) (hk : 3*x*y=1+t^3) (hr : ρ^3=1) :
    3*(x+ρ*t)*(y+ρ*t)=(1+ρ*t)^3 := by
  linear_combination hk + 3*ρ*t*hs - t^3*hr

theorem conjugate_xy_product {K : Type*} [CommRing K] (x y t ρ : K)
    (hs : x+y=1) (hk : 3*x*y=1+t^3) (hr : ρ^2+ρ+1=0) :
    (x+ρ*y)*(y+ρ*x) = -ρ*t^3 := by
  linear_combination ρ*(x+y+1)*hs - ρ*hk + x*y*hr

abbrev F4 := QuadraticAlgebra (ZMod 2) 1 1
private def root4 : F4 := ⟨0,1⟩
private instance : Fintype F4 := Fintype.ofEquiv (ZMod 2 × ZMod 2) (QuadraticAlgebra.equivProd 1 1).symm

/-- The reductions at 2 of h(P)/h(P') cannot be cubes when t is integral. -/
theorem integral_slope_at_two : ∀ a b z : F4, (z=0 ∨ z=1) → a+b=1 → a^3+b^3+z^3=0 →
    (a+root4*z ≠ 0 ∧ b+root4*z ≠ 0 ∧
     ∀ c : F4, (a+root4*z)^2 ≠ c^3*(b+root4*z)^2) := by decide +kernel

abbrev F19 := ZMod 19
private def separates (a b : F19) : Prop := a≠0 ∧ b≠0 ∧ ∀ c : F19, a≠c^3*b
private instance (a b : F19) : Decidable (separates a b) := by unfold separates; infer_instance

/-- All nonzero residues with rational endpoints are excluded by one of three flex forms. -/
theorem split_slope_at_nineteen : ∀ a t : F19, t ≠ 0 → a^3+(1-a)^3+t^3=0 →
    separates (a+7*(1-a)) (1-a+7*a) ∨
    separates (a+t) (1-a+t) ∨ separates (a+7*t) (1-a+7*t) := by decide +kernel

/-- A rational integral point in the norm class of O must have z divisible by 19.
An affine boundary reduction with z≠0 scales to (a,b,1). -/
theorem integral_numerator_at_nineteen : ∀ a b : F19, a^3+b^3+1=0 →
    separates (b+11) (b+7) ∨
    separates ((b+11)*(1-11)) (-(a+11*b)) ∨
    separates (b+7) (-(a+11)) := by decide +kernel

abbrev F361 := QuadraticAlgebra F19 2 0

/-- Values of ℓ(P)/m(P) divided by ℓ(O)/m(O), with the x+y form
regularized via the cubic norm. Coordinates are in F19(√2). -/
def checkValue (A B M N expected : F361) : Prop :=
  A*N=expected*(B*M) ∧ B*M ≠ 0 ∧ expected^120=1

private instance (A B M N expected : F361) : Decidable (checkValue A B M N expected) := by
  unfold checkValue
  infer_instance

/-- At slope −7/2, all nine local cube tests hold at 19 against the same base point O. -/
theorem viable_slope_at_nineteen :
    let a : F361 := ⟨10,6⟩
    let b : F361 := ⟨10,13⟩
    let t : F361 := 6
    let m := a+t
    a+b=1 ∧ a^3+b^3+t^3=0 ∧
    checkValue (m^2) ((a+7*b)*(a+11*b)) 1 ((1-7)*(1-11)) ⟨6,10⟩ ∧
    checkValue (a+7*b) m (1-7) 1 ⟨18,15⟩ ∧
    checkValue (a+11*b) m (1-11) 1 ⟨6,10⟩ ∧
    checkValue (a+t) m 1 1 ⟨1,0⟩ ∧
    checkValue (a+7*t) m 1 1 ⟨0,17⟩ ∧
    checkValue (a+11*t) m 1 1 ⟨12,3⟩ ∧
    checkValue (b+t) m (-1) 1 ⟨4,6⟩ ∧
    checkValue (b+7*t) m (-1) 1 ⟨5,8⟩ ∧
    checkValue (b+11*t) m (-1) 1 ⟨12,3⟩ := by decide +kernel

/-- The slope −3/4 over the smaller real quadratic field Q(√33) also passes at 19. -/
theorem small_slope_at_nineteen :
    let a : F361 := ⟨10,6⟩
    let b : F361 := ⟨10,13⟩
    let t : F361 := 4
    let m := a+t
    a+b=1 ∧ a^3+b^3+t^3=0 ∧
    checkValue (m^2) ((a+7*b)*(a+11*b)) 1 ((1-7)*(1-11)) ⟨10,4⟩ ∧
    checkValue (a+7*b) m (1-7) 1 ⟨2,5⟩ ∧
    checkValue (a+11*b) m (1-11) 1 ⟨14,8⟩ ∧
    checkValue (a+t) m 1 1 ⟨1,0⟩ ∧
    checkValue (a+7*t) m 1 1 ⟨8,16⟩ ∧
    checkValue (a+11*t) m 1 1 ⟨0,14⟩ ∧
    checkValue (b+t) m (-1) 1 ⟨15,13⟩ ∧
    checkValue (b+7*t) m (-1) 1 ⟨8,16⟩ ∧
    checkValue (b+11*t) m (-1) 1 ⟨16,18⟩ := by decide +kernel

abbrev ZetaNine := QuadraticAlgebra (ZMod 9) (-1) (-1)

/-- Unit norm values for 1+bθ+cθ², modulo 9. Here θ³=−(1+2ζ)/38. -/
def wildNorm (b c : ZetaNine) : ZetaNine :=
  let d : ZetaNine := ⟨4,8⟩
  1+d*b^3+d^2*c^3-3*d*b*c

theorem small_slope_wild_units :
    wildNorm 0 0=1 ∧ -wildNorm 0 0=⟨8,0⟩ ∧
    -wildNorm ⟨0,1⟩ ⟨0,2⟩=⟨7,4⟩ ∧ -wildNorm ⟨0,2⟩ ⟨0,2⟩=⟨3,5⟩ := by
  decide +kernel

theorem common_affine_base : (54899 : ℤ)^3+(-53873)^3+(-11970)^3=114*4017^3 := by norm_num

#print axioms conjugate_z_product
#print axioms conjugate_xy_product
#print axioms integral_numerator_at_nineteen
#print axioms integral_slope_at_two
#print axioms split_slope_at_nineteen
#print axioms viable_slope_at_nineteen
#print axioms small_slope_at_nineteen
#print axioms small_slope_wild_units
#print axioms common_affine_base
end ThreeCubesResearch.TwoPoleNormObstruction
