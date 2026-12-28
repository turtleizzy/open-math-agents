import Dec28BalancePosition

/-! Clearing both denominators of the given norm factorization. -/
namespace ThreeCubesResearch.CubicBalance

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer

variable {n C D r m M : ℤ} {U : Vec ℤ}

theorem psi_quotient (h : (A n C D)^2*M∣r) (U : Vec ℤ) :
    ∃ V : Eis, psi n C D r U = ((A n C D:Eis)^2)*V ∧ Rel M 1 V := by
  obtain ⟨T,e⟩ := rel_dvd.mp (move_psi (n:=n) (C:=C) (D:=D) h U)
  rw [Int.cast_mul,Int.cast_pow] at e
  refine ⟨1+(M:Eis)*T,?_,rel_dvd.mpr (by simp)⟩
  linear_combination e

theorem norm_initial (n C D : ℤ) :
    N n (G n C D 0) = A n C D ^ 2 * W n C D := by
  simp only [N,G,A,W]
  ring

theorem norm_change (h : m∣r) (n C D : ℤ) :
    A n C D ^ 2 * W n C D ≡ N n (G n C D r) [ZMOD m] := by
  rw [←norm_initial]
  have e : (0:ℤ) ≡ r [ZMOD m] := Int.modEq_iff_dvd.mpr (by simpa using h)
  have u := ((e.pow 2).mul_left (3*C^2)).add_left (W n C D)
  exact ((((u.pow 3).add_right _).add_right _).sub
    (((u.mul_left (3*n)).mul_right _).mul_right _))

theorem norm_D (n : ℤ) (h : D∣C+3*r^2) : D^3∣N n (G n C D r) := by
  obtain ⟨z,hz⟩ := h
  have e : G n C D r = sc D ⟨C^2*z-D^2*n,C^2,-D*C⟩ := by
    apply Vec.ext <;> simp only [G,W,sc]
    · linear_combination C^2*hz
    all_goals ring
  rw [e,norm_sc]
  exact dvd_mul_right ..

#print axioms psi_quotient
#print axioms norm_change
#print axioms norm_D

end ThreeCubesResearch.CubicBalance
