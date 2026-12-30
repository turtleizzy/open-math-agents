import Dec26GridLift

/-! Two nonzero divisor equations for the third column of the unitary similitude. -/
namespace ThreeCubesResearch.QC

namespace Flag
open EisensteinResidual QuadraticAlgebra

def F (v : Eis) : ℤ := v.re + v.im
def Tr (v : Eis) : ℤ := 2*v.re - v.im

structure Key where
  q : Eis
  a : Eis
  c : Eis
  B : ℤ

namespace Key
variable (k : Key)

def T := k.c.norm
def M := k.a.norm
def A := -k.M-k.B
def R := (star k.a*k.c).re
def S := (star k.a*k.c).im
def U := (star k.q*k.c^3).re
def V := (star k.q*k.c^3).im
def H := Tr (star k.q*k.a*k.c^2)
def D := F (star k.q*k.a*k.c^2)
def P := k.T^2-(k.R+k.S)*k.M-3*k.R*k.B
def W := k.U+k.V-F (star k.q*k.a^3)
def Y (L e : ℤ) := k.U-(k.R+k.S)*L-((k.A-k.B)*k.R+k.B*k.S)*e
def Z (L e : ℤ) := k.V-(-k.R+2*k.S)*L-(k.A*k.S-k.B*k.R)*e
def level (L e : ℤ) :=
  L^3-k.B^3*e^3+e*(k.q.norm*k.T^2+(k.D-k.H)*L+k.D*k.B*e)

theorem norm_RS : k.R^2-k.R*k.S+k.S^2=k.M*k.T := by
  have h := norm_formula (star k.a*k.c)
  rw [map_mul,norm_star] at h
  exact h.symm

theorem norm_UV : k.U^2-k.U*k.V+k.V^2=k.q.norm*k.T^3 := by
  have h := norm_formula (star k.q*k.c^3)
  rw [map_mul,norm_star,map_pow] at h
  exact h.symm

theorem product :
    (star k.q*k.c^3)*star (star k.a*k.c) = (k.T:Eis)*(star k.q*k.a*k.c^2) := by
  rw [star_mul,star_star,T,NormGrid.norm_eis]
  ring

theorem bilinear :
    (2*k.R-k.S)*k.U+(2*k.S-k.R)*k.V=k.T*k.H ∧
    (k.R-2*k.S)*k.U+(k.R+k.S)*k.V=k.T*k.D := by
  suffices ∀ r s t : Eis, r * star s = (k.T:Eis) * t →
      (2*s.re-s.im)*r.re+(2*s.im-s.re)*r.im=k.T*Tr t ∧
      (s.re-2*s.im)*r.re+(s.re+s.im)*r.im=k.T*F t from
    this _ _ _ k.product
  rintro r ⟨i,j⟩ t h
  have h₁ := congrArg re h
  have h₂ := congrArg im h
  simp only [star_mk,re_mul,im_mul,re_intCast,im_intCast,Int.cast_id] at h₁ h₂
  unfold Tr F
  exact ⟨by linear_combination 2*h₁-h₂, by linear_combination h₁+h₂⟩

theorem balance (L e : ℤ) :
    k.Y L e+k.Z L e=k.U+k.V-3*k.S*L-(k.P-k.T^2)*e := by
  unfold Y Z P A
  ring

end Key

#print axioms Key.bilinear
#print axioms Key.balance

end Flag

end ThreeCubesResearch.QC
