import Dec29MapThreeCosts

/-! The residue characteristic divides the multiplier exactly on the branch with zero first derivative. -/
namespace ThreeCubesResearch.MapThree

open Polynomial

variable {K : Type*} [Field K] [CharP K 3]
noncomputable section
local notation "R" => Polynomial (K[X])

variable {A B V U W H : Polynomial (K[X])}

omit [CharP K 3] in
theorem eval_dv (P : R) : eval 0 (dv P) = derivative (eval 0 P) := by
  rw [← coeff_zero_eq_eval_zero,← coeff_zero_eq_eval_zero]
  rfl

omit [CharP K 3] in
theorem jac_axis (A V : R) :
    eval 0 (jac (X*A) V) = eval 0 A * derivative (eval 0 V) := by
  simp [jac,eval_dv,derivative_mul]

theorem Residue.multiplier {c : K} (h : Residue A B V)
    (hj : jac (X*A) V = C (C c)*A^2) (ha : eval 0 A ≠ 0) :
    c=1 ∨ c= -1 := by
  obtain ⟨h1,_,hv⟩ := h.good ha
  have he := congrArg (eval (0:K[X])) hj
  rw [jac_axis,eval_mul,eval_C,eval_pow] at he
  have e := congrArg (eval (0:K)) he
  rcases hv with hv|hv
  · left
    simpa [hv,h1,derivative_mul] using e.symm
  · right
    simpa [hv,h1,derivative_mul] using e.symm

theorem Residue.zero_axis {c : K} (h : Residue A B V)
    (hj : jac (X*A) V = C (C c)*A^2) (ha : A ≠ 0) (hc : c≠0) :
    eval 0 A ≠ 0 := by
  intro hz
  have hv : V≠0 := by
    intro e
    simp [e,jac,ha,hc] at hj
  obtain ⟨a,hA⟩ := exists_order ha
  obtain ⟨b,hV⟩ := exists_order hv
  have h2 := hA.bound (h.bad hz).2
  have hu := order_X.mul hA
  have hd : Vanish (area (X*A) V) (1+2*a) := by
    have hs : Vanish (C (C c)) 0 := order_zero (by simp [hc])
    unfold area
    rw [hj]
    simpa only [zero_add] using order_X.mul (hs.mul hA.sq)
  have hh : X^1 ∣ (X^2+X*(C X)^2 : R) := ⟨X+(C X)^2,by ring⟩
  rcases le_or_gt (2*b) (1+a) with l|g
  · exact h.chart.small hA hu hV hh hd (by omega) h2 l
  · exact h.chart.large hA hu hV hh hd (by omega) h2 g

theorem Residue.tame {c : K} (h : Residue A B V)
    (hj : jac (X*A) V = C (C c)*A^2) (ha : A≠0) :
    c≠0 ↔ eval 0 (eval 0 B)=0 := by
  constructor
  · intro hc
    exact (h.good (h.zero_axis hj ha hc)).2.1
  intro hb
  have hh : eval 0 A ≠ 0 := by
    intro hn
    rw [(h.bad hn).1,eval_one] at hb
    exact one_ne_zero hb
  rcases h.multiplier hj hh with e|e <;> simp [e]

#print axioms eval_dv
#print axioms jac_axis
#print axioms Residue.multiplier
#print axioms Residue.zero_axis
#print axioms Residue.tame
end

end ThreeCubesResearch.MapThree
