import Dec28MarkedDeliver
import Dec28MarkedDilate

/-! Choose the sign and coprime dilation to fit the coefficient of the rotated pair. -/
namespace ThreeCubesResearch.CubicBalance

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer

variable {n k C D t Y d β : ℤ} {P M : ℕ} {U : Vec ℤ} {T : Eis}
variable {a b c i v L : ℤ} {S : Eis}

theorem signed_factor (r : Range n P M) (s : Setup n P M a b c β S) :
    ∃ v : ℤ, 4*(M:ℤ)*S.norm∣v ∧ v≠0 ∧ 0<9*n*difference S*v^3 := by
  let x := 4*(M:ℤ)*S.norm
  have pm := r.pos
  have ps := s.good.pos
  have px : 0<x := by unfold x;positivity
  have z : 9*n*difference S ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by decide) r.ne) s.off
  rcases lt_or_gt_of_ne z with h|h
  · exact ⟨-x,dvd_neg.mpr dvd_rfl,neg_ne_zero.mpr px.ne',by
      rw [show (-x)^3= -(x^3) by ring]
      exact mul_pos_of_neg_of_neg h (by simpa using pow_pos px 3)⟩
  exact ⟨x,dvd_rfl,px.ne',mul_pos h (pow_pos px 3)⟩

theorem tune (s : Setup n P M a b c β S) (r : Range n P M)
    (p : 0<L) (pv : v≠0) (ev : 0<9*n*difference S*v^3) :
    ∃ u w J : ℤ, 0<u ∧ 0<w ∧ J≠0 ∧
      Near (L+1) (64*(S.norm*(27*n^2*v^6*w^12))*(9*n*difference S*v^3*w^6)) ((a*u^6)^3) ∧
      ∀ i : ℤ, J∣i → IsCoprime (normSix n (v*(w*i)^2))
        (rawGuard n (curve a b c ((u*i)^3))) := by
  have pn := r.ne
  have ps := s.good.pos
  have hp : 0<27*n^2*v^6 := by positivity
  obtain ⟨u,w,J,pu,pw,nj,e,h⟩ := guard_dilate n a b c (27*n^2*v^6)
    (64*(S.norm*(27*n^2*v^6))*(9*n*difference S*v^3)) (L+1) s.start hp.ne'
    (by omega) (mul_pos (by positivity) ev) s.pos
  refine ⟨u,w,J,pu,pw,nj,?_,?_⟩
  · rw [show 64*(S.norm*(27*n^2*v^6*w^12))*(9*n*difference S*v^3*w^6) =
      64*(S.norm*(27*n^2*v^6))*(9*n*difference S*v^3)*w^18 by ring]
    exact e
  intro i d
  rw [show normSix n (v*(w*i)^2)=1+27*n^2*v^6*(w*i)^12 by unfold normSix;ring]
  exact h i d

#print axioms signed_factor
#print axioms tune

end ThreeCubesResearch.CubicBalance
