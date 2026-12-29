import EisensteinResidual

/-! A scalar factorization for the cubic characteristic equation. -/
namespace ThreeCubesResearch.FOrbit

open EisensteinResidual QuadraticAlgebra
def tr (w : Eis) : ℤ := 2*w.re-w.im
def step (w : Eis) : ℤ := w.im-w.re
def tangent (L : ℤ) (q g : Eis) : Eis := (⟨L,-L⟩ : Eis)*q+g
def level (L t : ℤ) (g : Eis) : ℤ := L^3+3*t*L+tr g
def last (L t : ℤ) (g : Eis) : ℤ := t*L+g.re

private theorem n_step (w : Eis) : w=(⟨w.re,step w+w.re⟩ : Eis) := by
  ext <;> simp [step]

set_option maxHeartbeats 2500000 in
private theorem expand (m t L : ℤ) (g : Eis)
    (hg : g.norm=m^3-t^3) :
    let q : Eis := ⟨t,m+t⟩
    let T := tangent L q g
    q.norm*(3*(m^3*level L t g-last L t g^3)) =
    (q.norm*L+(q*g).im)*((m-t)*T.norm+q.norm^2-tr (T*star q*g)) := by
  simp [level,last,tr,tangent,norm_formula,re_mul,im_mul]
  rw [norm_formula] at hg
  linear_combination (L*m^3-6*L*m^2*t-3*L*m*t^2-L*t^3-
    5*g.re*m^2-3*g.re*m*t-g.re*t^2+2*g.im*m^2+g.im*m*t)*hg

theorem factor (q g : Eis) (L : ℤ)
    (hg : g.norm=(step q)^3-q.re^3) :
    let T := tangent L q g
    q.norm*(3*((step q)^3*level L q.re g-last L q.re g^3)) =
    (q.norm*L+(q*g).im)*((step q-q.re)*T.norm+q.norm^2-tr (T*star q*g)) := by
  have h := expand (step q) q.re L g hg
  rw [←n_step q] at h
  exact h

#print axioms factor

end ThreeCubesResearch.FOrbit
