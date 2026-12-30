import Dec30LFArc
import Dec30LFSum

/-! A short representative of a linear congruence from scalar phase tests on small dual residues. -/
namespace ThreeCubesResearch.LF

open Finset AddChar ZMod ComplexConjugate
open scoped Classical
set_option maxHeartbeats 1400000

noncomputable section

variable {q : ℕ} [NeZero q] {a b d t : ZMod q} {x y z r : ℤ} {v w u : Point q}

def Arc (r : ℤ) (v : Point q) (a : ZMod q) : Prop :=
  ∀ k : ZMod q, Within (2*r) (k • v) → 4*|(k*a).valMinAbs| ≤ q

theorem factor_small (h : 0 < factor r u) (i : Fin 3) :
    r*|(u i).valMinAbs| < q := by
  have j : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  have f (a : ZMod q) : 0 ≤ penalty a :=
    nonneg_of_mul_nonneg_left (le_trans (by positivity) (penalty_bound a)) (by positivity)
  have k := single_le_sum (f:=fun x => penalty (u x)) (fun x _ => f _) (mem_univ i)
  have t := mul_le_mul_of_nonneg_left k (sq_nonneg (r:ℝ))
  unfold factor at h
  have s : (r:ℝ)^2 * penalty (u i) < 13 := by linarith
  have b := mul_lt_mul_of_pos_right s (sq_pos_of_pos j)
  have c := mul_le_mul_of_nonneg_left (penalty_bound (u i)) (sq_nonneg (r:ℝ))
  have y : ((r:ℝ)*|((u i).valMinAbs:ℝ)|)^2 < (q:ℝ)^2 := by
    rw [mul_pow,sq_abs]
    nlinarith only [b,c,sq_pos_of_pos j]
  have z : (r:ℝ)*|((u i).valMinAbs:ℝ)| < q := by
    by_contra! e
    exact y.not_ge (pow_le_pow_left₀ j.le e 2)
  exact_mod_cast z

theorem Arc.short (p : 0 < r) (h : Arc r v a) :
    ∃ u : Point q, pair v u = a ∧ ∀ i, r*|(u i).valMinAbs| < q := by
  have z : 0 < ∑ k : ZMod q, (stdAddChar (k*a)).re *
      ((q:ℝ)^3 * cross (weight r) (base r) (k • v)) := by
    have pq : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
    refine sum_pos' (fun k _ => ?_) ⟨0,mem_univ _,?_⟩
    · by_cases e : cross (weight r) (base r) (k • v) = 0
      · simp [e]
      exact mul_nonneg (phase_nn _ (h k (cross_support p e)))
        (mul_nonneg (by positivity) (cross_nonneg p _))
    simp only [zero_mul,zero_smul,map_zero_eq_one,Complex.one_re,one_mul]
    exact mul_pos (by positivity) (cross_positive p)
  rw [←detect_real] at z
  by_contra! bad
  apply z.not_ge
  apply sum_nonpos
  intro u _
  split_ifs with y
  · have t : factor r u ≤ 0 := by
      by_contra! e
      obtain ⟨i,m⟩ := bad u y
      exact (factor_small e i).not_ge m
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonpos_of_nonneg t (sq_nonneg _))
  simp

#print axioms factor_small
#print axioms Arc.short

end
end ThreeCubesResearch.LF
