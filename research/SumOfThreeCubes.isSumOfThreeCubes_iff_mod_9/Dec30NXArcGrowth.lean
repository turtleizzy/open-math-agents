import Dec30NXArcWeights

/-! All three relevant leading coefficients have prescribed nonzero signs. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace SplitShift.Run

variable {n M σ : ℤ} (r : Run n M σ)

theorem positive : 0<r.hh ∧ 0<(σ:ℝ)*r.jj ∧ 0<r.bb^2*r.vv := by
  obtain ⟨b,t,l⟩ := r.signs
  have g : (0:ℝ)<r.g := by exact_mod_cast r.hg
  have v : 0<r.vv := by
    rw [vv,←(show Odd 3 by decide).neg_pow]
    have t' := neg_pos.mpr t
    positivity
  have a : 0< -r.aa := by
    have nt : r.tt ≠ 0 := t.ne
    rw [aa,←neg_div,neg_neg]
    positivity
  refine ⟨?_,?_,by positivity⟩
  · rw [hh,←neg_div,←neg_mul,←mul_neg]
    have nz := neg_ne_zero.mp a.ne'
    positivity
  rw [jj,←mul_div_assoc,←mul_assoc (σ:ℝ)]
  positivity

theorem lc : Leading 63 (fun i => c (r.B i) (r.v i)) (r.bb^2*r.vv) :=
  (r.lB.pow 2).mul r.lv

theorem lsj : Leading 70 (fun i => σ*r.j i) ((σ:ℝ)*r.jj) := r.lj.scale σ

#print axioms positive
#print axioms lc
#print axioms lsj
end SplitShift.Run

end ThreeCubesResearch.NX
