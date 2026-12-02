import Mathlib.Tactic.Ring

/-! Exact integer polynomial formulas for the moving exceptional conics of
a rational nodal cubic in coordinates with node quadratic x²−δy². -/
namespace ThreeCubesResearch.CubicGapExceptionalContraction

variable {K : Type*} [CommRing K]

def cubic (a b c d s t : K) := a*s^3+b*s^2*t+c*s*t^2+d*t^3
def polar (a b c d s t x y : K) :=
  (3*a*s+b*t)*x^2+2*(b*s+c*t)*x*y+(c*s+3*d*t)*y^2

def level (a b c d k s t : K) := polar a b c d s t (k*t) s
def mixed (a b c d k s t : K) := polar a b c d (k*t) s s t
def exceptional (a b c d k x y s t : K) :=
  k*polar a b c d s t x y-level a b c d k s t

/-- The line spanned by X and its rational involution intersects the two
conjugate node lines and has one residual intersection with the cubic. -/
theorem connector (a b c d k x y s t z w : K) :
    k*exceptional a b c d k (z*x+w*k*t) (z*y+w*s) (z*s+w*k*y) (z*t+w*x) =
      (z^2-k*w^2)*(k*z*exceptional a b c d k x y s t-w*exceptional a b c d k (k*t) s (k*y) x) := by
  unfold exceptional level polar; ring

def linear₁ (a b c d k s t x y : K) :=
  (-3*a*k*s^2+b*k*s*t+2*c*k*t^2+c*s^2+3*d*s*t)*x-
  k*(3*a*k*s*t+b*k*t^2+2*b*s^2+c*s*t-3*d*t^2)*y

def linear₂ (a b c d k s t x y : K) :=
  -2*k*t*(3*a*s+b*t)*x+2*s*(c*s+3*d*t)*y

/-- Both ordinary product coordinates on an exceptional conic reduce to
a fixed pair of linear functions of the midpoint, quadratic in the shift. -/
theorem product_coordinates (a b c d k x y s t r : K) :
    let C := level a b c d k s t
    let E := k*polar a b c d s t x y-C*r^2
    C*(x^2+k*y^2-r^2*(s^2+k*t^2)) =
      (s*x-k*t*y)*linear₁ a b c d k s t x y +(s^2+k*t^2)*E ∧
    C*(2*x*y-2*r^2*s*t) =
      (s*x-k*t*y)*linear₂ a b c d k s t x y +2*s*t*E := by
  dsimp only; unfold level polar linear₁ linear₂; constructor <;> ring

def slope (a b c d k s t : K) := 3*a*k*s+b*k*t-c*s-3*d*t

theorem determinant (a b c d k s t : K) :
    linear₁ a b c d k s t 1 0 * linear₂ a b c d k s t 0 1 -
    linear₁ a b c d k s t 0 1 * linear₂ a b c d k s t 1 0 =
    -2*slope a b c d k s t*level a b c d k s t := by
  unfold linear₁ linear₂ slope level polar; ring

theorem bad_input (a b c d k s t : K) :
    level a b c d k s t-3*k*cubic a b c d s t =
      -(s^2-k*t^2)*slope a b c d k s t := by
  unfold level cubic polar slope; ring

/-- An explicit point of the matrix kernel modulo the cubic level factor.
Its conic equation and both coordinates are controlled to the full power. -/
theorem kernel_seed (a b c d k s t : K) :
    let A := cubic a b c d s t
    let B := mixed a b c d k s t
    let C := level a b c d k s t
    let N := s^2-k*t^2
    let x := 2*B*s-3*A*k*t
    let y := 2*B*t-3*A*s
    polar a b c d s t x y = 9*A^2*C ∧
    N*linear₁ a b c d k s t x y = C*((s^2+k*t^2)*2*B-12*A*k*s*t) ∧
    N*linear₂ a b c d k s t x y = C*(4*s*t*B-6*A*(s^2+k*t^2)) := by
  dsimp only; unfold cubic mixed level polar linear₁ linear₂; constructor
  · ring
  · constructor <;> ring

/-- The primitive balanced line is the Hessian matrix applied to the shift.
Its image is a fixed output, and its conic level is a constant square class. -/
theorem balanced (a b c d k s t : K) :
    let A := b^2-3*a*c
    let B := b*c-9*a*d
    let D := c^2-3*b*d
    let x := -2*D*s-k*B*t
    let y := B*s+2*k*A*t
    let C := level a b c d k s t
    linear₁ a b c d k s t x y= -2*(D+k*A)*C ∧
    linear₂ a b c d k s t x y=2*B*C ∧
    polar a b c d s t x y=C*(B^2-4*A*D) := by
  dsimp only; unfold linear₁ linear₂ level polar; constructor
  · ring
  · constructor <;> ring

def fiber (a b c d k m l s t : K) :=
  let A := 3*a*s+b*t
  let B := b*s+c*t
  let D := c*s+3*d*t
  4*A*D*m^2+4*B*(k*A+D)*m*l+((k*A-D)^2+4*k*B^2)*l^2

/-- Every prescribed residual product has an inverse conic in the shift.
Here the midpoint is the adjugate matrix applied to the desired output. -/
theorem inverse_conic (a b c d k m l s t : K) :
    let u := linear₂ a b c d k s t 0 1*m-linear₁ a b c d k s t 0 1*l
    let v := -linear₂ a b c d k s t 1 0*m+linear₁ a b c d k s t 1 0*l
    polar a b c d s t u v = level a b c d k s t*fiber a b c d k m l s t := by
  dsimp only; unfold fiber linear₁ linear₂ level polar; ring

theorem inverse_discriminant (a b c d k m l : K) :
    let Q := fiber a b c d k m l
    let B := b*c-9*a*d
    let D := c^2-3*b*d
    let A := b^2-3*a*c
    (Q 1 1-Q 1 0-Q 0 1)^2-4*Q 1 0*Q 0 1 =
      16*(m^2-k*l^2)*(B*m+(D+k*A)*l)^2 := by
  dsimp only; unfold fiber; ring

/-- Affine-center version of the balanced square class. The infinity
directions of its tangent plane are (z²u,z²v,-x²u−y²v). -/
theorem center_square_class (x y z : K) :
    let n := x^3+y^3+z^3
    let q₀ := x*z^4+z*x^4
    let q₁ := 2*z*x^2*y^2
    let q₂ := y*z^4+z*y^4
    let a := z^6-x^6
    let b := -3*x^4*y^2
    let c := -3*x^2*y^4
    let d := z^6-y^6
    (q₁^2-4*q₀*q₂)*((b*c-9*a*d)^2-4*(b^2-3*a*c)*(c^2-3*b*d)) =
    (18*z^8*n)^2*(x*y*z*(n-2*x^3)*(n-2*y^3)*(n-2*z^3)) := by
  dsimp only; ring

/-- Center-specific resultant nonvanishing follows from these two mixed
invariants of the node quadratic and the ordinary Hessian cubic covariant. -/
theorem center_apolar (x y z : K) :
    let n := x^3+y^3+z^3
    let q₀ := x*z^4+z*x^4
    let q₁ := 2*z*x^2*y^2
    let q₂ := y*z^4+z*y^4
    let a := z^6-x^6
    let b := -3*x^4*y^2
    let c := -3*x^2*y^4
    let d := z^6-y^6
    let h₀ := b^2-3*a*c
    let h₁ := b*c-9*a*d
    let h₂ := c^2-3*b*d
    q₁*h₁-2*q₀*h₂-2*q₂*h₀ = -18*x^2*y^2*z^10*n ∧
    q₀*h₂-q₂*h₀=9*x^2*y^2*z^7*(x^3-y^3)*n := by
  dsimp only; constructor <;> ring

/-- Distinct fixed directions of two inputs exclude only finitely many
shift directions: the substituted cubic is nonzero already at either
old pole for which the level cubic does not vanish. -/
theorem displaced (a b c d k x y : K) :
    exceptional a b c d k x y x y=3*k*cubic a b c d x y-level a b c d k x y ∧
    exceptional a b c d k x y (-x) (-y)= -(3*k*cubic a b c d x y-level a b c d k x y) := by
  unfold exceptional level cubic polar; constructor <;> ring

#print axioms center_apolar
#print axioms displaced
#print axioms balanced
#print axioms inverse_conic
#print axioms inverse_discriminant
#print axioms center_square_class
#print axioms connector
#print axioms product_coordinates
#print axioms determinant
#print axioms kernel_seed
end ThreeCubesResearch.CubicGapExceptionalContraction
