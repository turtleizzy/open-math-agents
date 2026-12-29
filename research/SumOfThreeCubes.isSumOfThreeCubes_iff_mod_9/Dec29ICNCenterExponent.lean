import Mathlib

/-! Exact exponent arithmetic. -/
namespace ThreeCubesResearch.ICN.Center

noncomputable def ell (e : ℝ) := (1/2-e)/e
noncomputable def alpha (e : ℝ) := 1/2 - ell e
noncomputable def ups (e : ℝ) := (e-ell e)/(1-e)
noncomputable def height (e : ℝ) := 1 - ell e

theorem cutoff (e : ℝ) (e₀ : 385/1000 < e) (e₁ : e < (Real.sqrt 73 - 7)/4) :
    0 < ups e ∧ ups e < alpha e ∧ alpha e < ell e ∧ ell e < 1/2 ∧
    2*ups e < ell e ∧ (11/10)*alpha e < 1-2*e ∧
    height e = alpha e+1/2 ∧ height e = (1+ups e)*(1-e) ∧
    1-alpha e = (1+ell e)*(1-e) := by
  have e₂ : e < 387/1000 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 73 by norm_num)]
  have e₃ : 0 < e := by linarith
  have e₄ : e < 1 := by linarith
  have e₅ : 0 < 1-e := by linarith
  have e₆ : 2*e^2+7*e-3 < 0 := by
    have p : (4*e+7)^2 < (Real.sqrt 73)^2 :=
      pow_lt_pow_left₀ (by linarith) (by linarith) (by decide)
    rw [Real.sq_sqrt (by norm_num)] at p
    nlinarith
  have e₇ : e < 3861/10000 := by nlinarith
  have e₈ : e^2 < (3861/10000)^2 := pow_lt_pow_left₀ e₇ e₃.le (by decide)
  unfold height alpha ups ell
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    field_simp <;> nlinarith

#print axioms cutoff

end ThreeCubesResearch.ICN.Center
