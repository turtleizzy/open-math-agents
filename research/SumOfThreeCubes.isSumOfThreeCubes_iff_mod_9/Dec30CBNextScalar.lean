import Dec30CBNextStrip

/-! Local cubes at primes away from three survive stripping a cubed quadratic norm. -/

namespace ThreeCubesResearch.Bridge

open NX.Toric NX.Toric.Six

set_option maxHeartbeats 2500000

namespace Extract

variable {a b u v x y w s t : ℤ}

def factor (u v x y : ℤ) := u*y+v*x

theorem Break.scalar (p : Break a b u v x y) (e : N x y = 3*w) :
    w ∣ factor u v x y^3*x - y^3*a ∧ w ∣ factor u v x y^3*y - y^3*b := by
  unfold N at e
  constructor
  · refine ⟨3*(3*u^2*v*y^2+3*u*v^2*x*y+v^3*(x^2+6*y^2)),?_⟩
    rw [p.re]
    unfold factor realCube imagCube
    linear_combination (3*u^2*v*y^2+3*u*v^2*x*y+v^3*(x^2+6*y^2))*e
  refine ⟨3*(3*u*v^2*y^2+v^3*x*y),?_⟩
  rw [p.im]
  unfold factor realCube imagCube
  linear_combination (3*u*v^2*y^2+v^3*x*y)*e

theorem Break.unit (p : Break a b u v x y) (e : N x y=3*w)
    (c : IsCoprime b w) : IsCoprime y w := by
  have j : IsCoprime (b^2-3*(imagCube u v)^2*w) w := by
    rw [sub_eq_add_neg,← neg_mul]
    exact c.pow_left.add_mul_right_left _
  apply j.of_isCoprime_of_dvd_left
  refine ⟨((realCube u v)^2+6*(imagCube u v)^2)*y+2*realCube u v*imagCube u v*x,?_⟩
  rw [p.im]
  unfold N at e
  linear_combination (imagCube u v)^2*e

theorem scaled (p : IsCoprime 3 w) (q : IsCoprime t w)
    (e : w ∣ s^3*x-t^3) : Local w x ∧ IsCoprime x w := by
  have h : IsCoprime (s^3*x) w := by
    obtain ⟨a,b⟩ := e
    rw [show s^3*x=t^3+a*w by linear_combination b]
    exact q.pow_left.add_mul_right_left _
  have h' : IsCoprime s w :=
    h.of_mul_left_left.of_isCoprime_of_dvd_left (dvd_pow_self _ (by decide))
  exact ⟨(away_cube e q p).unscale h',h.of_mul_left_right⟩

/-- Cubing the quadratic multiplier turns its eigenvalue into an ordinary cube
modulo the residual norm, including at primes shared with the extracted factor. -/
theorem Break.away (h : Break (s^3-4*t^3) (2*t^3) u v x y)
    (e : N x y=3*w) (p : IsCoprime 3 w)
    (cs : IsCoprime s w) (ct : IsCoprime (2*t^3) w) :
    IsCoprime (A x y) w ∧ Local w (A x y) ∧ Local w (B y) ∧ Local w (C x y) := by
  have cy := h.unit e ct
  have c2 := ct.of_mul_left_left
  have t' : IsCoprime t w :=
    ct.of_mul_left_right.of_isCoprime_of_dvd_left (dvd_pow_self _ (by decide))
  obtain ⟨⟨i,j⟩,k,l⟩ := h.scalar e
  obtain ⟨f,g⟩ := scaled (s:=factor u v x y) (x:=x+2*y) p (cy.mul_left cs)
    ⟨i+2*k,by linear_combination j+2*l⟩
  have b := (scaled (s:=factor u v x y) (x:=4*y) p ((c2.mul_left cy).mul_left t')
    ⟨4*k,by linear_combination 4*l⟩).1
  exact ⟨g.pow_left,by unfold A;rw [sq];exact f.mul f,
    Local.unscale (s:=2) (by
      rw [show 2^3*B y= -(4*y*(4*y)) by unfold B;ring]
      exact (b.mul b).neg) c2,
    by rw [show C x y= -((x+2*y)*(4*y)) by unfold C;ring];exact (f.mul b).neg⟩

#print axioms Break.scalar
#print axioms Break.away

end Extract

end ThreeCubesResearch.Bridge
