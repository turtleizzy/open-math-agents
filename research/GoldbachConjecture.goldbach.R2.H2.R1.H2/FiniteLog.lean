import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

namespace GoldbachFinite

def logIndex (p : ℕ) := (p^16).log2
def scale : ℕ := 160000
def logLo (p : ℕ) := 6931 * logIndex p
def logHi (p : ℕ) := 6932 * (logIndex p+1)

/-- A dyadic interval for the natural logarithm. Both endpoints are computed
with integer arithmetic, using the bit length of the sixteenth power. -/
theorem log_bounds {p : ℕ} (hp : 0<p) :
    (logLo p : ℝ) ≤ scale * Real.log p ∧ scale * Real.log p ≤ (logHi p : ℝ) := by
  have hp' : (0:ℝ)<p := by exact_mod_cast hp
  have hl : (2:ℝ)^logIndex p ≤ (p:ℝ)^16 := by
    exact_mod_cast Nat.log2_self_le (pow_ne_zero 16 hp.ne')
  have hu : (p:ℝ)^16 < (2:ℝ)^(logIndex p+1) := by exact_mod_cast (Nat.lt_log2_self (n := p^16))
  have h1 := Real.log_le_log (by positivity) hl
  have h2 := Real.log_lt_log (by positivity) hu
  rw [Real.log_pow, Real.log_pow] at h1 h2
  dsimp [logLo, logHi, scale]
  push_cast at *
  constructor
  · have := mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9] : (0.6931:ℝ) ≤ Real.log 2)
      (by positivity : (0:ℝ) ≤ logIndex p)
    nlinarith
  · have := mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9] : Real.log 2 ≤ (0.6932:ℝ))
      (by positivity : (0:ℝ) ≤ (logIndex p:ℝ)+1)
    nlinarith

#print axioms GoldbachFinite.log_bounds
end GoldbachFinite
