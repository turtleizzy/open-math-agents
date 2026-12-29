import Dec29OrbitPoint

/-! Integer projections of the first and third Eisenstein factors. -/
namespace ThreeCubesResearch.FOrbit

open EisensteinResidual QuadraticAlgebra
namespace Line

def direct (m r : ℤ) : Eis := ⟨m-r,2*m-r⟩

variable (a c : Eis)

def d := step (a^2*c)
def f := (a^2*c).im
def g := -(a*star c).im
def h := -(a*star c).re
def P := (a^3).re
def Y := (a^3).im
def R := P a-2*Y a
def H := h a c+g a c

theorem d_f : a^2*c=(⟨f a c-d a c,f a c⟩ : Eis) := by
  ext <;> simp [f,d,step]
  ring

theorem d_norm : d a c^2-d a c*f a c+f a c^2=a.norm^2*c.norm := by
  have e : (a^2*c).norm=a.norm^2*c.norm := by rw [map_mul,map_pow]
  rw [d_f,norm_formula] at e
  dsimp only at e
  linear_combination e

theorem h_norm : h a c^2-h a c*g a c+g a c^2=a.norm*c.norm := by
  have e : (a*star c).norm=a.norm*c.norm := by rw [map_mul,QuadraticAlgebra.norm_star]
  rw [norm_formula] at e
  unfold h g
  linear_combination e

theorem P_norm : P a^2-P a*Y a+Y a^2=a.norm^3 := by
  rw [←map_pow,norm_formula]
  rfl

theorem d_eq : a.norm*d a c=R a*h a c+Y a*H a c := by
  simp [d,step,R,P,Y,H,h,g,norm_formula,pow_succ]
  ring

theorem f_eq : R a*f a c=a.norm^2*H a c-(P a+Y a)*d a c := by
  simp [d,step,R,P,Y,H,h,g,f,norm_formula,pow_succ]
  ring

theorem c_eq : R a^2*c.norm=3*a.norm*d a c^2-3*P a*d a c*H a c+a.norm^2*H a c^2 := by
  simp [d,step,R,P,Y,H,h,g,norm_formula,pow_succ]
  ring

#print axioms d_eq
#print axioms f_eq
#print axioms c_eq

end Line

end ThreeCubesResearch.FOrbit
