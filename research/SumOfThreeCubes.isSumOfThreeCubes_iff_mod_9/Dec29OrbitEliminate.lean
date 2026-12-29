import Dec29OrbitDivisor
import Dec29OrbitBound

/-! For each projected line, an equation of degree at most two in either multiplier. -/
namespace ThreeCubesResearch.FOrbit

open EisensteinResidual QuadraticAlgebra
namespace Line

variable {a b c : Eis} {m L : ℤ}

variable {s D n : ℤ}

def quadCoeff (u p y k m D : ℤ) : ℤ :=
  let r := p-2*y
  3*u*m^2*D*(D*k+r)-3*m*k*(p*D*k+r*(p-y))+u^2*(r^2+k^3)

def target (u p y k m D : ℤ) : ℤ :=
  3*(p-2*y)*(u*m*D^2-y*k*D-p*(p-2*y))

def out (u p y k m D s : ℤ) : ℤ :=
  let r := p-2*y
  r*(D^3+(m*s)^3)+3*s*(r*u^2+(D-m*s)*(u^2*k-(p+y)*m*D)-r*m*D^2)

theorem Reduced.bound (v : Reduced n m a c s D) (ns : s≠0) :
    D=0 ∨ H a c^2≤180*a.norm^3 := by
  by_cases nd : D=0
  · exact Or.inl nd
  have nz : d a c≠0 := by rw [v.factor]; exact mul_ne_zero v.ne nd
  exact Or.inr (plane_bound ns v.pos (EisensteinResidual.norm_nonneg c)
    nz v.factor (d_norm a c) (h_norm a c) (P_norm a) v.plane)

theorem Reduced.eliminate (v : Reduced n m a c s D) :
    s*quadCoeff a.norm (P a) (Y a) (H a c) m D =
      target a.norm (P a) (Y a) (H a c) m D := by
  have e := d_eq a c
  have t := c_eq a c
  rw [v.factor] at e t
  have z := v.plane
  have j : g a c=H a c-h a c := by unfold H;ring
  rw [j] at z
  unfold quadCoeff target
  unfold R at e t
  dsimp only
  linear_combination (P a-2*Y a)^2*z - s*H a c*t +
    3*(P a-2*Y a)*(m*s-D)*e

theorem Reduced.value (v : Reduced n m a c s D) :
    R a*a.norm^3*n=out a.norm (P a) (Y a) (H a c) m D s := by
  have e := f_eq a c
  rw [v.factor] at e
  dsimp only [R,out] at e ⊢
  linear_combination (P a-2*Y a)*v.level + 3*s*(D-m*s)*e

#print axioms Reduced.bound
#print axioms Reduced.eliminate
#print axioms Reduced.value

end Line

end ThreeCubesResearch.FOrbit
