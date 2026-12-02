module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Algebraic ingredients for denominator descent on a radial plane at primes
where its boundary cubic has a simple root. -/
namespace ThreeCubesResearch.RadialSmoothDescent

/-- The change of projective coordinates at a simple boundary root. -/
public theorem simple_root_model {R : Type*} [CommRing R] (f g h n u v w : R)
    (hc : f*u^2*v+g*u*v^2+h*v^3=n*w^3) :
    let c := 4*f*n
    (c*(2*f*u+g*v))^2*v=(c*w)^3+c^2*(g^2-4*f*h)*v^3 := by
  dsimp
  linear_combination 64*f^3*n^2*hc

/-- Rescaled inverse matrix. Its factor is a unit away from 2fn. -/
public theorem recover_coordinates {R : Type*} [CommRing R] (c f g u v w : R) :
    let X := c*w
    let Y := c*(2*f*u+g*v)
    let Z := v
    (Y-c*g*Z,2*c*f*Z,2*f*X)=(2*c*f*u,2*c*f*v,2*c*f*w) := by
  dsimp
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ring

/-- The projective Mordell equation on Jz=I(x+y), with x+y=Jh.
The integral pair (x,h) gives an integral triple and conversely whenever
I,J are coprime integers. -/
public theorem flex_plane_model {R : Type*} [CommRing R] (I J n x h w : R)
    (hc : x^3+(J*h-x)^3+(I*h)^3=n*w^3) :
    let X := 12*J*n*w
    let Y := 36*J^2*n*(2*x-J*h)
    Y^2*h=X^3-432*J^3*n^2*(J^3+4*I^3)*h^3 := by
  dsimp
  linear_combination 1728*J^3*n^2*hc

/-- Valuations of (h, x-Jh/2) can be read from the two monomials on
the good twist once the coefficients are specified. -/
public theorem good_twist_inverse {R : Type*} [CommRing R] [IsDomain R]
    (J n x h t X Y : R) (hn : h*t^2≠0)
    (hx : h*t^2*X=12*J*n) (hy : h*t^3*Y=36*J^2*n*(2*x-J*h)) :
    3*J*X*(2*x-J*h)=t*Y := by
  apply mul_left_cancel₀ hn
  linear_combination 3*J*(2*x-J*h)*hx-hy

/-- Cleared duplication and translation numerators on the good curve. -/
public theorem good_twist_poles {R : Type*} [CommRing R] (X Y s : R)
    (h : Y^2=X^3+1) (hs : s^2=1) :
    (3*X^2)^2-2*X*(2*Y)^2=X^4-8*X ∧
    (Y+s)^2-X^3=2+2*s*Y := by
  constructor
  · linear_combination -8*X*h
  · linear_combination h+hs

/-- A triple intersection with the Fermat boundary forces the indicated
products to vanish; in particular a plane with all normal entries nonzero
cannot have triple contact. -/
public theorem triple_contacts {R : Type*} [CommRing R] (a b c d e f : R)
    (h₀ : a^3+b^3+c^3=0) (h₁ : a^2*d+b^2*e+c^2*f=0)
    (h₂ : a*d^2+b*e^2+c*f^2=0) :
    b*c*(b*f-c*e)^2=0 ∧ c*a*(c*d-a*f)^2=0 ∧ a*b*(a*e-b*d)^2=0 := by
  refine ⟨?_,?_,?_⟩
  · linear_combination (b*e^2+c*f^2)*h₀+(a^2*d-b^2*e-c^2*f)*h₁-a^3*h₂
  · linear_combination (c*f^2+a*d^2)*h₀+(b^2*e-c^2*f-a^2*d)*h₁-b^3*h₂
  · linear_combination (a*d^2+b*e^2)*h₀+(c^2*f-a^2*d-b^2*e)*h₁-c^3*h₂

/-- Two coprime multiples in the smooth subgroup put their common divisor
there. One affine smooth multiple excludes the formal subgroup. -/
public theorem coprime_smooth {G : Type*} [AddCommGroup G] (E₀ E₁ : AddSubgroup G)
    (H : G) (m k : ℤ) (hcop : m.gcd k = 1)
    (hm : m • H ∈ E₀) (hk : k • H ∈ E₀) (ha : k • H ∉ E₁) :
    H ∈ E₀ ∧ H ∉ E₁ := by
  have he : m.gcdA k*m + m.gcdB k*k = 1 := by
    rw [mul_comm (m.gcdA k),mul_comm (m.gcdB k),← Int.gcd_eq_gcd_ab,hcop]
    rfl
  constructor
  · have hb := E₀.add_mem (E₀.zsmul_mem hm (m.gcdA k)) (E₀.zsmul_mem hk (m.gcdB k))
    rwa [smul_smul,smul_smul,← add_smul,he,one_smul] at hb
  · exact fun h => ha (E₁.zsmul_mem h k)

public def addWithSlope (s : ℚ) (P Q : ℚ × ℚ) : ℚ × ℚ :=
  let X := s^2-P.1-Q.1
  (X,s*(P.1-X)-P.2)

public def tripleOnEleven (P : ℚ × ℚ) : ℚ × ℚ × ℚ :=
  let h := 18000/P.1
  let x := h*(P.2/18000+3)/6
  (x,h-x,11*h)

/-- Distinct nonintegral multiples with coprime denominators give an
integral common divisor at a target divisible by the sole square-dividing
prime of the plane discriminant. -/
public theorem example_1500 :
    let H : ℚ × ℚ := (18000,-810000)
    let slope := 3*H.1^2/(2*H.2)
    let P := addWithSlope slope H H
    let Q := addWithSlope ((P.2-H.2)/(P.1-H.1)) H P
    H.2^2=H.1^3-432*1500^2*(1+4*11^3) ∧
    tripleOnEleven H=(-7,8,11) ∧
    tripleOnEleven P=(1708/18,-1707/18,11/18) ∧
    tripleOnEleven Q=(-2727955/133093,2826215/133093,1080860/133093) ∧
    Nat.gcd 18 133093=1 ∧ Nat.gcd (18*133093) 5=1 ∧
    1+4*11^3=3*5^2*(71:ℕ) := by
  norm_num [addWithSlope,tripleOnEleven]
  decide

end ThreeCubesResearch.RadialSmoothDescent

#print axioms ThreeCubesResearch.RadialSmoothDescent.simple_root_model
#print axioms ThreeCubesResearch.RadialSmoothDescent.recover_coordinates
#print axioms ThreeCubesResearch.RadialSmoothDescent.flex_plane_model
#print axioms ThreeCubesResearch.RadialSmoothDescent.good_twist_inverse
#print axioms ThreeCubesResearch.RadialSmoothDescent.good_twist_poles
#print axioms ThreeCubesResearch.RadialSmoothDescent.triple_contacts
#print axioms ThreeCubesResearch.RadialSmoothDescent.coprime_smooth
#print axioms ThreeCubesResearch.RadialSmoothDescent.example_1500
