import Dec28SinglePair

/-! Integrality and congruences for the moving divisor after one cancellation. -/
namespace ThreeCubesResearch.CubicBalance

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer

variable {n C D t m Y g d : ℤ} {U : Vec ℤ} {V T : Eis}

theorem change_square (n C D r : ℤ) :
    A n C D^2*W n C D ≡ N n (G n C D r) [ZMOD r^2] := by
  rw [←norm_initial]
  have e : (0:ℤ)^2 ≡ r^2 [ZMOD r^2] := Int.modEq_iff_dvd.mpr (by simp)
  have u := (e.mul_left (3*C^2)).add_left (W n C D)
  exact ((((u.pow 3).add_right _).add_right _).sub
    (((u.mul_left (3*n)).mul_right _).mul_right _))

theorem Data.single_factor (h : Data n C D U) (root : D∣C+3*(A n C D*t)^2) :
    ∃ g : ℤ, N n (G n C D (A n C D*t)) = A n C D^2*(D^3*g) ∧
      W n C D ≡ D^3*g [ZMOD t^2] := by
  obtain ⟨u,hu⟩ := (change_square n C D (A n C D*t)).dvd
  have e : N n (G n C D (A n C D*t))=A n C D^2*(W n C D+t^2*u) := by
    linear_combination hu
  have q := norm_D n root
  rw [e] at q
  obtain ⟨g,eg⟩ := (h.coprime_A.pow_right.pow_left).dvd_of_dvd_mul_left q
  exact ⟨g,by rw [e,eg],Int.modEq_iff_dvd.mpr ⟨u,by rw [←eg];ring⟩⟩

theorem Data.single_row (h : Data n C D U) (root : D∣C+3*(A n C D*t)^2) :
    ∃ Y g : ℤ, Row n C D (A n C D*t) Y g 1 (single n C D t U) U ∧
      C ≡ D*Y [ZMOD t] ∧ W n C D ≡ D^3*g [ZMOD t^2] := by
  obtain ⟨Y,hy,ey⟩ := select_Y (M:=t) dvd_rfl root
  obtain ⟨g,hg,eg⟩ := h.single_factor root
  exact ⟨Y,g,row_of_equations h hy (by simpa using hg) (psi_single h.anonzero t U),ey,eg⟩

#print axioms Data.single_row

end ThreeCubesResearch.CubicBalance
