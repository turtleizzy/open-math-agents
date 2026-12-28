import Dec28SampleFamily

/-! An exact fractional return forces an integral relation of controlled height. -/
namespace ThreeCubesResearch.SampleHeight

open NormGrid CubicBalance EisensteinResidual QuadraticAlgebra ResidualTransfer Matrix
variable {n C D t Y : ℤ} {β γ X : Eis} {U : Vec ℤ}

structure Return (n C D t Y : ℤ) (U : Vec ℤ) (β γ X : Eis) : Prop where
  data : Data n C D U
  base : C*A n C D^2+3*t^2*(B n C D t)^2=D*A n C D^2*Y
  fraction : (A n C D:Eis)^2*β*X=γ*psi n C D t U
  sum : Y^3-n=ell X*X.norm
  ne : Y^3-n≠0
  den : β.norm≠0

theorem Return.relation (p : Return n C D t Y U β γ X) :
    system n C D U t ⬝ᵥ weights D β γ=0 := by
  have h := factor p.data.square p.base
  have v : (psi n C D t U).norm≠0 := by
    intro z
    rw [z,mul_zero] at h
    exact mul_ne_zero (pow_ne_zero 3 (mul_ne_zero p.data.dpos.ne'
      (pow_ne_zero 2 p.data.anonzero))) p.ne h.symm
  have e := scalar p.fraction p.sum v h
  rw [product_split] at e
  simp [system,weights,dotProduct,Fin.sum_univ_three] at e ⊢
  linear_combination e

theorem heights (d : ℤ) (β γ : Eis) (j : Fin 3) :
    (weights d β γ j)^2≤β.norm^4+4*d^6*γ.norm^3*β.norm := by
  let H := γ*star β
  have u : (ell H)^2≤4*H.norm := by
    rw [norm_formula]
    unfold ell
    nlinarith [sq_nonneg (H.re-H.im)]
  have v : (H.re-2*H.im)^2≤4*H.norm := by
    rw [norm_formula]
    nlinarith [sq_nonneg H.re]
  have a := mul_le_mul_of_nonneg_left u (sq_nonneg (d^3*γ.norm))
  have b := mul_le_mul_of_nonneg_left v (sq_nonneg (d^3*γ.norm))
  have g : H.norm=γ.norm*β.norm := by rw [show H=γ*star β by rfl,map_mul,QuadraticAlgebra.norm_star]
  rw [g] at a b
  have q := sq_nonneg (β.norm^2)
  have z := sq_nonneg (d^3*γ.norm*ell H)
  fin_cases j <;> simp [weights,show γ*star β=H from rfl] <;> linarith only [a,b,q,z]

#print axioms Return.relation
#print axioms heights

end ThreeCubesResearch.SampleHeight
