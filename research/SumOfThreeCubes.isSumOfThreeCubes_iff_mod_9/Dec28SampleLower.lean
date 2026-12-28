import Dec28SampleExact

/-! Every exact return meeting the rank test requires a large denominator or a large numerator. -/
namespace ThreeCubesResearch.SampleHeight

open NormGrid CubicBalance EisensteinResidual QuadraticAlgebra ResidualTransfer Matrix Finset
variable {n C D t Y L : ℤ} {β γ X : Eis} {U : Vec ℤ} {r : W}

theorem Return.lower (p : Return n C D t Y U β γ X)
    (b : Bound r (values r (system n C D U)) L)
    (d : (sample r (values r (system n C D U))).det≠0) (l : 2*L≤|t|) :
    t^6 ≤ (54*L^4)^2*(β.norm^4+4*D^6*γ.norm^3*β.norm) := by
  let q := weights D β γ
  have ne : q≠0 := by
    intro e
    exact pow_ne_zero 2 p.den (congrFun e 0)
  obtain ⟨j,_,m⟩ := exists_max_image univ (fun i => |q i|) univ_nonempty
  have a := Compatible.height (system_compatible n C D U) b d ne p.relation
    (fun i => m i (mem_univ i)) l
  have c := pow_le_pow_left₀ (by positivity) a 2
  rw [mul_pow,← pow_mul,sq_abs] at c
  rw [show t^6=|t|^(3*2) by rw [pow_mul,← abs_pow,sq_abs];ring]
  exact c.trans (mul_le_mul_of_nonneg_left (heights D β γ j) (sq_nonneg _))

#print axioms Return.lower

end ThreeCubesResearch.SampleHeight
