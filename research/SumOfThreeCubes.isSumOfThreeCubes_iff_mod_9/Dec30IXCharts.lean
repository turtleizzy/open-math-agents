import Mathlib

/-! Algebraic charts for the pinched pair of roots and the three points at infinity. -/
namespace ThreeCubesResearch.IX.PC

open Polynomial

set_option maxHeartbeats 3000000 in
theorem count :
    ∑ x : ZMod 37, ∑ y : ZMod 37, (if x^3+y^3=1 then 1 else 0 : ℕ) = 24 := by
  decide +kernel

section
variable {K : Type*} [Field K] (A B T q t δ : K)

theorem scaling (u : K) :
    u^3*T - (u^3*T*(B+A*(u^3*T)))^3 =
    u^3*(T - (T*(B*u^2+A*u^5*T))^3) := by ring

theorem derivative_identity :
    derivative (1-X^2*(C B+C A*X)^3) =
    -(X*(C B+C A*X)^2*(2*C B+5*C A*X)) := by
  simp only [derivative_sub, derivative_one, derivative_pow, derivative_X, derivative_add,
    derivative_C, derivative_mul]
  simp only [C_eq_natCast]
  norm_num
  ring

theorem critical_node (h : q*t = δ) (L v : K) (hv : v^2 = 1+t^6) :
    (q^2*L)^3 = ((q^3*v)^2 - δ^6)*L^3 := by
  rw [← h, mul_pow _ _ 2, hv]
  ring

theorem critical_target (κ ρ R V : K)
    (hκ : 2*κ^3 = -1) (hρ : 6*κ*ρ^2 = 1) (h : V^3 = R^2-1) :
    (κ+ρ*R)^3 + (κ-ρ*R)^3 = V^3 := by
  linear_combination hκ + R^2*hρ - h

theorem critical_derivative (κ ρ R V : K)
    (hκ : 2*κ^3 = -1) (hρ : 6*κ*ρ^2 = 1) (h : V^3 = R^2-1) :
    ρ*(ρ*3*V^3 - 2*R*(κ+ρ*R)) = (κ-ρ*R)^2 := by
  linear_combination 3*ρ^2*h - 3*ρ^2*hκ + κ^2*hρ

theorem outer_node (h : q*t=δ^5) :
    (q+δ^3)^5 =
    q^3*(q^2 + 5*δ^3*q + 10*δ^6 + 10*δ^4*t + 5*δ^2*t^2 + t^3) := by
  linear_combination -(10*q^2*δ^4 + 5*δ^2*q*(q*t+δ^5) +
    ((q*t)^2+(q*t)*δ^5+δ^10))*h

theorem outer_change (s : K) (h : s=q+δ^3) (h₁ : s ≠ 0) (h₂ : δ ≠ 0) :
    δ * (B*q/s^2) = B*(δ^3/s)*(1-δ^3/s)/δ^2 := by
  field_simp
  rw [h]
  ring

theorem outer_parameter (s : K) (h : s=q+δ^3) (h₁ : t ≠ 0) (h₂ : δ ≠ 0)
    (h₃ : q*t=δ^5) (hs : s ≠ 0) :
    (δ^3/s)/(δ * (B*q/s^2))^3 = (t/B)^3*(1+δ^2/t)^5 := by
  by_cases hb : B = 0
  · simp [hb]
  have hq : q ≠ 0 := by
    intro hq
    rw [hq,zero_mul] at h₃
    exact pow_ne_zero 5 h₂ h₃.symm
  field_simp
  rw [h]
  grind

theorem outer_target (U W : K) (h : U^3+W^3=1) :
    (-U)^3+1^3 = W^3 := by linear_combination -h

end

#print axioms count
#print axioms scaling
#print axioms derivative_identity
#print axioms critical_node
#print axioms critical_target
#print axioms critical_derivative
#print axioms outer_node
#print axioms outer_change
#print axioms outer_parameter
#print axioms outer_target

end ThreeCubesResearch.IX.PC
