import Dec28OrientFactor
import Dec28OrientRecover

/-! Simultaneously choosing orientation, coefficient sum and real direction on a single norm. -/
namespace ThreeCubesResearch.ResidualTransfer

open EisensteinResidual QuadraticAlgebra

variable {P M j k : ℕ} {b Y d T H : ℤ} {A B V : Eis}

def Fan (b : ℤ) (P M j k : ℕ) (Y d T H : ℤ) :=
  ∀ (D : Eis) (t : ℤ), IsCoprime (j:ℤ) t → ∀ U : Eis,
    ∃ C : Eis, Clean b P M Y d C ∧ C.norm=H ∧ Aligned j D C ∧
      ell C ≡ t [ZMOD (j:ℤ)^(k+1)] ∧ T^2*ell (C*U)^2≤H*U.norm

theorem ActiveFactor.fan (a : ActiveFactor M j A) (w : Aim M j k T B)
    (bd : IsCoprime B.norm A.norm) (cv : IsCoprime (B*A).norm V.norm)
    (c : Clean b P M Y d (B*A*V)) :
    Fan b P M j k Y d T (B*A*V).norm := by
  intro D t ct U
  obtain ⟨W,e,g⟩ := a.choose D
  have cp : IsCoprime B.norm (A*V).norm := by
    rw [map_mul]
    rw [map_mul] at cv
    exact bd.mul_right cv.of_mul_left_left
  have cp' : IsCoprime B.norm (W*V).norm := by rw [map_mul,e.norm,←map_mul];exact cp
  have bpr : Primitive B := by
    have h := c.primitive
    rw [mul_assoc] at h
    unfold Primitive at h
    rw [star_mul] at h
    exact (h.of_isCoprime_of_dvd_left (dvd_mul_right _ _)).of_isCoprime_of_dvd_right
      (dvd_mul_left _ _)
  have c' := c.change cv ((Exchange.refl M bpr).mul e bd)
  rw [mul_assoc] at c'
  have dv : (j:ℤ)∣(B*(W*V)).norm := by
    rw [map_mul,map_mul,e.norm]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left a.dvd _) _
  obtain ⟨R,ex,f,h⟩ := w _ c'.primitive dv t ct U
  have nr : (R*(W*V)).norm=(B*A*V).norm := by simp only [map_mul,e.norm,ex.norm,mul_assoc]
  refine ⟨R*(W*V),c'.change cp' ex,nr,(g.extend V).left R,f,?_⟩
  simpa only [map_mul,e.norm,mul_assoc] using h

#print axioms ActiveFactor.fan

end ThreeCubesResearch.ResidualTransfer
