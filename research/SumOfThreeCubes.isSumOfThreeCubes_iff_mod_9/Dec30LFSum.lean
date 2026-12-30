import Dec30LFCross

/-! An exact sum over the solutions of one linear congruence in three variables. -/
namespace ThreeCubesResearch.LF

open Finset AddChar ZMod ComplexConjugate
open scoped Classical
set_option maxHeartbeats 1400000

noncomputable section

variable {q : ℕ} [NeZero q] {a b d t : ZMod q} {x y z r : ℤ} {v w u : Point q}

theorem detect (v u : Point q) (a : ZMod q) :
    (if pair v u = a then (q:ℂ) else 0) =
      ∑ k : ZMod q, stdAddChar (-(k*a))*char u (k • v) := by
  have t (k : ZMod q) : stdAddChar (-(k*a))*char u (k • v) =
      stdAddChar (k*(pair v u-a)) := by
    rw [char,pair_scale,←map_add_eq_mul]
    congr 1
    ring
  simp_rw [t,SplitPrimeFourier.orth,sub_eq_zero]

theorem linear_sum (f g : Point q → ℝ) (v : Point q) (a : ZMod q) :
    (∑ u, (if pair v u = a then (q:ℂ) else 0) * (wave f u * conj (wave g u))) =
    ∑ k : ZMod q, stdAddChar (-(k*a)) * ((q:ℂ)^3 * cross f g (k • v)) := by
  simp_rw [detect,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [←correlation,mul_sum]
  exact sum_congr rfl fun _ _ => mul_assoc _ _ _

theorem detect_real (r : ℤ) (v : Point q) (a : ZMod q) :
    (∑ u, (if pair v u = a then (q:ℝ) else 0) *
      (factor r u * ‖wave (base r) u‖^2)) =
    ∑ k : ZMod q, (stdAddChar (k*a)).re *
      ((q:ℝ)^3 * cross (weight r) (base r) (k • v)) := by
  have y := congrArg Complex.re (linear_sum (weight r) (base r) v a)
  rw [Complex.re_sum,Complex.re_sum] at y
  trans ∑ u, ((if pair v u = a then (q:ℂ) else 0) *
    (wave (weight r) u * conj (wave (base r) u))).re
  · apply sum_congr rfl
    intro u _
    rw [wave_weight,mul_assoc (↑(factor r u):ℂ),Complex.mul_conj,Complex.normSq_eq_norm_sq]
    split_ifs <;> simp [Complex.mul_re,Complex.mul_im,pow_succ]
  rw [y]
  apply sum_congr rfl
  intro k _
  rw [chi_neg]
  simp [Complex.mul_re,Complex.mul_im,pow_succ]

#print axioms detect_real

end
end ThreeCubesResearch.LF
