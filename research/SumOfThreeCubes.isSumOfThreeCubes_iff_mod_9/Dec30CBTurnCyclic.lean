import Dec30CBTurnBase

/-! A single fundamental Pell solution detects the test on the entire unit group. -/

namespace ThreeCubesResearch.Bridge

open NX.Toric

set_option maxHeartbeats 2500000

namespace Turn

namespace Anchor

variable {w : ℤ} {p : Anchor w} {e f : p.Sol}

theorem Test.inv (t : p.Test e) : p.Test (e⁻¹) := by
  exact ⟨by rw [Pell.Solution₁.y_inv,dvd_neg];exact t.1,
    t.2.invert (p.scalar_inv e)⟩

theorem Test.neg (t : p.Test e) : p.Test (-e) := by
  refine ⟨by rw [Pell.Solution₁.y_neg,dvd_neg];exact t.1,?_⟩
  rw [show p.scalar (-e)= -(p.scalar e) by simp [scalar,add_comm]]
  exact t.2.minus

theorem cube_y (e : p.Sol) : 3 ∣ (e^3).y := by
  obtain ⟨k,j⟩ := p.ramified.1
  refine ⟨e.x^2*e.y+k*e.y^3,?_⟩
  rw [show e^3=e*e*e by rw [pow_succ,sq],Pell.Solution₁.y_mul,Pell.Solution₁.y_mul,
    Pell.Solution₁.x_mul]
  linear_combination e.y^3*j

theorem real_unit (e : p.Sol) : ¬3∣e.x := by
  rintro ⟨k,j⟩
  obtain ⟨a,b⟩ := p.ramified.1
  have i : 3∣(1:ℤ) := ⟨k*e.x-a*e.y^2,by linear_combination -e.prop+e.x*j-e.y^2*b⟩
  omega

theorem cube_scalar (e : p.Sol) : CubeMod w (p.scalar (e^3)) := by
  refine ⟨p.scalar e,?_⟩
  rw [show e^3=e*e*e by rw [pow_succ,sq],show (p.scalar e)^3=p.scalar e*p.scalar e*p.scalar e by ring]
  exact (((p.scalar_mul e e).symm).mul_right _).trans (p.scalar_mul _ _).symm

theorem Test.advance (t : p.Test e) (f : p.Sol) : p.Test (e*f^3) := by
  refine ⟨?_,(t.2.times (cube_scalar _)).change (p.scalar_mul _ _).symm⟩
  rw [Pell.Solution₁.y_mul]
  intro z
  have q : 3 ∣ e.y*(f^3).x := by
    simpa using dvd_sub z (dvd_mul_of_dvd_right (cube_y f) e.x)
  exact (Int.prime_three.dvd_mul.mp q).elim t.1 (real_unit (f^3))

theorem Test.reduce {k : ℤ} (t : p.Test (e^k)) : p.Test e := by
  let j := (k+1)/3
  have h := t.advance (e^(-j))
  rw [← zpow_natCast,← zpow_mul,← zpow_add] at h
  rcases show k+ -j*↑(3:ℕ)=1 ∨ k+ -j*↑(3:ℕ)= -1 ∨ k+ -j*↑(3:ℕ)=0 by
      unfold j;omega with u|u|u
  · rw [u,zpow_one] at h
    exact h
  · rw [u,zpow_neg_one] at h
    simpa using h.inv
  rw [u,zpow_zero] at h
  exact False.elim (h.1 (by simp))

/-- Every unit can be reduced modulo cubes and a sign to one of the two
orientations of the fundamental solution, or to the identity. -/
theorem Test.generator (h : Pell.IsFundamental e) (t : p.Test f) : p.Test e := by
  obtain ⟨k,rfl|rfl⟩ := h.eq_zpow_or_neg_zpow f
  · exact t.reduce
  have u : p.Test (e^k) := by simpa using t.neg
  exact u.reduce

#print axioms Test.generator

end Anchor

end Turn

end ThreeCubesResearch.Bridge
