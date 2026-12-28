import Dec28SampleBase

/-! An exact point with a bounded fractional multiplier needs denominator norm at least of fourth-root size. -/
namespace ThreeCubesResearch.SampleHeight

open NormGrid CubicBalance EisensteinResidual QuadraticAlgebra ResidualTransfer

variable {n k C D : ℤ} {U : Vec ℤ} {P : ℕ}

theorem height_bound (s : Seed n P k C D U) (ne : n≠0) :
    ∃ L : ℤ, 0<L ∧ ∀ {t Y : ℤ} {β γ X : Eis}, Return n C D t Y U β γ X →
      Y≤L*cost D β γ := by
  obtain ⟨L,l,h⟩ := uniform s ne
  have c := s.data.cpos
  have a := sq_pos_of_ne_zero s.data.anonzero
  refine ⟨C*A n C D^2+3*factorSize n C D^2*L,by positivity,?_⟩
  intro t Y β γ X p
  have w := le_mul_of_one_le_right (mul_pos c a).le (cost_one D β γ p.den)
  have z := mul_le_mul_of_nonneg_left (h p) (show 0≤3*factorSize n C D^2 by positivity)
  exact p.base_bound.2.trans (by linarith only [w,z])

theorem denominator_bound (s : Seed n P k C D U) (ne : n≠0) (R : ℤ) (hr : 0<R) :
    ∃ L : ℤ, 0<L ∧ ∀ (t Y X Z : ℤ) (β γ : Eis),
      β.norm≠0 → γ.norm≤R*β.norm →
      C*A n C D^2+3*t^2*(B n C D t)^2=D*A n C D^2*Y →
      (A n C D:Eis)^2*β*(⟨X,Z⟩:Eis)=γ*psi n C D t U →
      Y^3≠n → Y^3-X^3-Z^3=n → Y≤L*β.norm^4 := by
  obtain ⟨L,l,h⟩ := height_bound s ne
  refine ⟨L*(1+4*D^6*R^3),by positivity,?_⟩
  intro t Y X Z β γ den bd e b ny z
  have p : Return n C D t Y U β γ ⟨X,Z⟩ := by
    refine ⟨s.data,e,b,?_,sub_ne_zero.mpr ny,den⟩
    rw [norm_formula]
    simp [ell]
    linear_combination z
  refine (h p).trans ?_
  rw [mul_assoc L]
  apply mul_le_mul_of_nonneg_left _ l.le
  have g := pow_le_pow_left₀ (EisensteinResidual.norm_nonneg γ) bd 3
  have q := mul_le_mul_of_nonneg_right g (EisensteinResidual.norm_nonneg β)
  unfold cost
  linarith only [mul_le_mul_of_nonneg_left q (show 0≤4*D^6 by positivity)]

#print axioms height_bound
#print axioms denominator_bound

end ThreeCubesResearch.SampleHeight
