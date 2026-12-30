import Dec30NXArc

/-! Signs of the leading coefficients of B, t and B³n−Pt. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace SplitShift.Run

variable {n M σ : ℤ} (r : Run n M σ)

theorem signs : 0<r.bb ∧ r.tt<0 ∧ 0<σ*r.ll := by
  have ha : (n:ℝ)*r.α<0 := by exact_mod_cast r.ha
  have nd : (0:ℝ)<σ*n*r.D := by exact_mod_cast r.hd
  have hg : (0:ℝ)<r.g := by exact_mod_cast r.hg
  have hc : (0:ℝ)<r.C₀ := by exact_mod_cast r.hc
  have hn : (n:ℝ) ≠ 0 := left_ne_zero_of_mul ha.ne
  have hα : (r.α:ℝ) ≠ 0 := right_ne_zero_of_mul ha.ne
  have b : 0<r.bb := by unfold bb; positivity
  have a : 0< -(n:ℝ)*r.α := by rw [neg_mul]; exact neg_pos.mpr ha
  have d : 0 < σ*(-(r.D:ℝ)*r.α) := by
    have e := mul_pos nd a
    rw [show (σ:ℝ)*n*r.D*(-(n:ℝ)*r.α)=σ*(-(r.D:ℝ)*r.α)*(n:ℝ)^2 by ring] at e
    exact pos_of_mul_pos_left e (sq_nonneg _)
  refine ⟨b,?_,?_⟩
  · have u : 0< -r.uu := by
      rw [uu,←neg_div,show -((n:ℝ)^3*r.g^12*r.α^5) =
        (-(n:ℝ)*r.α)^3*(r.g:ℝ)^12*(r.α:ℝ)^2 by ring]
      positivity
    unfold tt
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_pos.mp u) (by positivity)) (by positivity)
  rw [ll,←mul_div_assoc,←mul_assoc]
  positivity

#print axioms signs
end SplitShift.Run

end ThreeCubesResearch.NX
