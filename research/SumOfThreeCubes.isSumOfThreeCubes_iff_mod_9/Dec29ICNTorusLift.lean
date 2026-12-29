import Mathlib

/-! The cubic norm lift for the degree-three quotient of the Fermat elliptic curve. -/
namespace ThreeCubesResearch.ICN.Torus.Lift

variable {R : Type*} [CommRing R]

def nm (a b c d : R) : R := a^3+d*b^3+d^2*c^3-3*d*a*b*c
def D (u : R) : R := u^3+3*u^2-3*u+1
def x (l : R) : R := l^3+3*l^2-6*l+1
def z (u : R) : R := -3*u*(u^3+1)

theorem lift {l u : R} (h : l*(l-1)=u^3) :
    nm (l-u) u 0 (3*u)=l*D u ∧ nm (1+u) 1 1 (3*u)=D u := by
  unfold nm D
  constructor
  · linear_combination (l-3*u+1)*h
  · ring

theorem conjugate {l u : R} (h : l*(l-1)=u^3) : (1-l)*(1-l-1)=u^3 := by
  linear_combination h

theorem boundary {l u : R} (h : l*(l-1)=u^3) :
    x l+x (1-l)=9*u^3 ∧ (x l)^3+(x (1-l))^3+(z u)^3=0 := by
  unfold x z
  constructor
  · linear_combination 9*h
  · have part : (l^3+3*l^2-6*l+1)^3+((1-l)^3+3*(1-l)^2-6*(1-l)+1)^3=
        27*(l*(l-1))*(l*(l-1)+1)^3 := by ring
    rw [part,h]
    ring

theorem swap_ratio {l ρ : R} (hr : ρ^2+ρ+1=0) :
    x l+ρ*x (1-l)=(1-ρ)*(l+ρ)^3 := by
  unfold x
  linear_combination (3*l^2+3*l*ρ-6*l+ρ^2-2*ρ+1)*hr

theorem pair_ratio {l u : R} (h : l*(l-1)=u^3) :
    l*(x l+z u)=(u^2-u-l)^3 := by
  unfold x z
  linear_combination (l^2+5*l+u^3-3*u^2+3*u-1)*h

theorem all_pairs {l u ρ : R} (h : l*(l-1)=u^3) (hr : ρ^3=1) :
    l*(x l+ρ*z u)=((ρ*u)^2-ρ*u-l)^3 ∧
    (1-l)*(x (1-l)+ρ*z u)=((ρ*u)^2-ρ*u-(1-l))^3 := by
  have he : l*(l-1)=(ρ*u)^3 := by rw [mul_pow,hr,one_mul,h]
  have e : ρ*z u=z (ρ*u) := by unfold z; rw [mul_pow,hr]; ring
  rw [e]
  exact ⟨pair_ratio he,pair_ratio (conjugate he)⟩

theorem isogeny_parameter {l u : R} (h : l*(l-1)=u^3) :
    (2*l-1)^2=1+4*u^3 ∧ x l-x (1-l)=(u^3-2)*(2*l-1) := by
  unfold x
  constructor
  · linear_combination 4*h
  · linear_combination (2*l-1)*h

#print axioms lift
#print axioms boundary
#print axioms swap_ratio
#print axioms all_pairs
#print axioms isogeny_parameter
end ThreeCubesResearch.ICN.Torus.Lift
