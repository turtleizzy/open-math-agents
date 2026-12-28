import Dec28SampleUniform

/-! Compare the actual height of a row to the sixth power of its argument. -/
namespace ThreeCubesResearch.SampleHeight

open NormGrid CubicBalance EisensteinResidual QuadraticAlgebra

def factorSize (n C D : ℤ) := |2*C^3-n*D^3| +3*C^2

theorem base_term (n C D t : ℤ) :
    t^2*(B n C D t)^2≤(factorSize n C D)^2*t^6 := by
  by_cases e : t=0
  · simp [e]
  have p : 1≤t^2 := by have := sq_pos_of_ne_zero e;omega
  have a := le_mul_of_one_le_right (abs_nonneg (2*C^3-n*D^3)) p
  have l : |B n C D t|≤factorSize n C D*t^2 := by
    unfold B factorSize
    refine (abs_add_le ..).trans ?_
    rw [abs_of_nonneg (by positivity : 0≤3*C^2*t^2)]
    linarith
  have z := pow_le_pow_left₀ (abs_nonneg _) l 2
  rw [sq_abs] at z
  exact (mul_le_mul_of_nonneg_left z (sq_nonneg t)).trans_eq (by ring)

variable {n k C D Y t : ℤ} {U : Vec ℤ} {β γ X : Eis} {P : ℕ}

theorem Return.base_bound (p : Return n C D t Y U β γ X) :
    0<Y ∧ Y≤C*A n C D^2+3*factorSize n C D^2*t^6 := by
  have c := p.data.cpos
  have d := p.data.dpos
  have a := sq_pos_of_ne_zero p.data.anonzero
  have g : 0<D*A n C D^2*Y := by rw [←p.base];positivity
  have h := pos_of_mul_pos_right g (by positivity)
  have m := le_mul_of_one_le_left h.le (show 1≤D*A n C D^2 by
    have := mul_pos d a;omega)
  exact ⟨h,m.trans (by rw [←p.base];linarith only [base_term n C D t])⟩

#print axioms Return.base_bound

end ThreeCubesResearch.SampleHeight
