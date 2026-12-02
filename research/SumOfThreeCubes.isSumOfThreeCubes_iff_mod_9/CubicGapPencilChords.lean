import Mathlib.Tactic

/-! Chords between the two shifted parameters on an ordinary rational nodal
cubic, and the second lift on their parameter conic. -/
namespace ThreeCubesResearch.CubicGapPencilChords

section PolynomialIdentities
variable {R : Type*} [CommRing R]

def form (a b c d J w : R) := a*J^3+b*J^2*w+c*J*w^2+d*w^3
def node (δ J w : R) := J^2-δ*w^2
def point (a b c d δ J w : R) : Fin 3 → R :=
  ![form a b c d J w,J*node δ J w,w*node δ J w]

def bracket (J w K v : R) := J*v-K*w

def det (P Q T : Fin 3 → R) :=
  P 0*(Q 1*T 2-Q 2*T 1) - P 1*(Q 0*T 2-Q 2*T 0) + P 2*(Q 0*T 1-Q 1*T 0)

/-- The explicit trilinear equation of three collinear parameter values. -/
theorem collinearity_factor (a b c d δ J w K v L z : R) :
    let u := b*δ+d
    let t := a*δ+c
    let m := J*K+δ*w*v
    let l := J*v+K*w
    det (point a b c d δ J w) (point a b c d δ K v) (point a b c d δ L z) =
      -bracket J w K v*bracket K v L z*bracket L z J w*
        ((t*m+u*l)*L+(u*m+δ*t*l)*z) := by
  dsimp [det,point,form,node,bracket]
  ring

theorem shifted_product (δ J w : R) :
    (J+1)*(J-1)+δ*w*w = J^2+δ*w^2-1 ∧ (J+1)*w+(J-1)*w=2*J*w := by
  constructor <;> ring

/-- In the exceptional nonconstant case, both residual coordinates have the
same linear factor on the conic. The remaining two coordinates are linear. -/
theorem exceptional_factor {a b c δ J w : R} (level : δ*(3*a*J^2+2*b*J*w+c*w^2)=c) :
    c*(J^2+δ*w^2-1)=J*((c-3*a*δ)*J-2*b*δ*w) ∧ c*(2*J*w)=J*(2*c*w) := by
  constructor
  · linear_combination level
  · ring

/-- An explicit Bézout-type bound for the two chord coordinates at an
integer point of the Pell conic. -/
theorem chord_content {a b c δ h J w k : ℤ} (level : 3*a*J^2+2*b*J*w+c*w^2=h)
    (km : k∣J^2+δ*w^2-1) (kl : k∣2*J*w) : k∣4*(c-δ*h)*(h-3*a) := by
  obtain ⟨i,ei⟩ := km
  obtain ⟨j,ej⟩ := kl
  let A := c-3*a*δ
  let z := c*i+b*δ*j
  let t := -3*a*i-b*j
  have e₁ : A*J^2-(c-δ*h)=k*z := by
    dsimp [A,z]
    linear_combination c*ei+b*δ*ej-δ*level
  have e₂ : A*w^2-(h-3*a)=k*t := by
    dsimp [A,t]
    linear_combination level-3*a*ei-b*ej
  exact ⟨A^2*(2*J*w)*j-4*z*(h-3*a)-4*A*J^2*t,by
    linear_combination A^2*(2*J*w)*ej-4*(h-3*a)*e₁-4*A*J^2*e₂⟩

def quadratic (a b c x y : R) := a*x^2+b*x*y+c*y^2

/-- The other central projection lift of A=U+V is rA−V. -/
theorem lift_factors {a b c x y s t h r : R} (first : quadratic a b c (x-s) (y-t)=h) :
    quadratic a b c (r*x-s) (r*y-t)-h =
      (r-1)*(r*quadratic a b c x y-(quadratic a b c s t-h)) := by
  dsimp [quadratic] at *
  linear_combination r*first

/-- An integral lift distinct from the first forces the quadratic value to
divide the fixed level difference. Primitivity is only needed if the lift's
scalar is initially rational. -/
theorem integral_second_lift {a b c x y s t h r : ℤ}
    (first : quadratic a b c (x-s) (y-t)=h) (second : quadratic a b c (r*x-s) (r*y-t)=h)
    (diff : r≠1) : quadratic a b c x y∣quadratic a b c s t-h := by
  have hp := lift_factors (r:=r) first
  rw [second,sub_self] at hp
  have hv := (mul_eq_zero.mp hp.symm).resolve_left (sub_ne_zero.mpr diff)
  exact ⟨r, by linear_combination -hv⟩

theorem affine_secondary {a b c x y s t h : R} (first : quadratic a b c (x-s) (y-t)=h) :
    quadratic a b c x y=h-quadratic a b c s t+2*a*x*s+b*(x*t+s*y)+2*c*y*t := by
  dsimp [quadratic] at *
  linear_combination first

end PolynomialIdentities

#print axioms collinearity_factor
#print axioms exceptional_factor
#print axioms chord_content
#print axioms integral_second_lift
#print axioms affine_secondary

end ThreeCubesResearch.CubicGapPencilChords
