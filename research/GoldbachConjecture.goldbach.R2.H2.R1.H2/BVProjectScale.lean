import Mathlib

namespace OMA.GoldbachProgression.BV

open Filter
open scoped Topology

/-- Allow for both integer square roots, with enough power saving for the
prime-power term after summing over every modulus. -/
theorem cutoff_le_rpow {n : ℕ} (hn : 256 ≤ n) :
    ((Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) : ℕ) : ℝ) ≤ (n:ℝ)^(7/16:ℝ) := by
  let t := Nat.sqrt (Nat.sqrt n)
  let D := Nat.sqrt (n/t)
  have ht : 1 ≤ t := by
    dsimp [t]; rw [Nat.le_sqrt', Nat.le_sqrt']; norm_num; omega
  have hsmall : D^2 * t ≤ n :=
    (Nat.mul_le_mul_right t (Nat.sqrt_le' (n/t))).trans (Nat.div_mul_le_self _ _)
  have hfour : n ≤ 16*t^4 := by
    have h₁ : n < ((t+1)^2)^2 := Nat.sqrt_lt'.mp (Nat.sqrt_lt'.mp (Nat.lt_succ_self t))
    calc
      n ≤ ((t+1)^2)^2 := h₁.le
      _ ≤ ((2*t)^2)^2 := by gcongr; omega
      _ = _ := by ring
  have h8 : D^8 ≤ 16*n^3 := by
    refine Nat.le_of_mul_le_mul_right ?_ (show 0<n by omega)
    calc
      D^8*n ≤ D^8*(16*t^4) := Nat.mul_le_mul_left _ hfour
      _ = 16*(D^2*t)^4 := by ring
      _ ≤ 16*n^4 := by gcongr
      _ = 16*n^3*n := by ring
  have h16 : D^16 ≤ n^7 := calc
    _ = (D^8)^2 := by ring
    _ ≤ (16*n^3)^2 := by gcongr
    _ = 256*n^6 := by ring
    _ ≤ n*n^6 := Nat.mul_le_mul_right _ hn
    _ = _ := by ring
  have hR : (D:ℝ)^16 ≤ (n:ℝ)^7 := by exact_mod_cast h16
  change (D:ℝ) ≤ _
  apply (Real.rpow_le_rpow_iff (by positivity) (by positivity) (by norm_num : (0:ℝ)<16)).mp
  rw [← Real.rpow_mul (by positivity)]
  norm_num at *
  exact hR

theorem log_power_le_rpow_eventually (k : ℕ) {b : ℝ} (hb : 0<b) :
    ∀ᶠ n : ℕ in atTop, (Real.log n)^k ≤ (n:ℝ)^b := by
  have h := ((isLittleO_log_rpow_rpow_atTop (k:ℝ) hb).comp_tendsto
      tendsto_natCast_atTop_atTop).bound (by norm_num : (0:ℝ)<1)
  filter_upwards [h, eventually_ge_atTop 1] with n hn hn1
  have hl : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  simpa [Function.comp_def, Real.norm_eq_abs, abs_of_nonneg hl, abs_of_nonneg (pow_nonneg hl _),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] using hn

/-- A medium prime-number theorem saves arbitrarily many powers of log. -/
theorem exp_log_tenth_saves {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Tendsto (fun n : ℕ => (Real.log n)^k * Real.exp (-c * (Real.log n)^(1/10:ℝ)))
      atTop (𝓝 0) := by
  have hL := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/10)).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (10*(k:ℝ)) c hc).comp hL
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hpos : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  dsimp [Function.comp_def]
  rw [← Real.rpow_mul hpos, show (1/10:ℝ)*(10*(k:ℝ))=(k:ℝ) by ring, Real.rpow_natCast]

#print axioms cutoff_le_rpow
#print axioms exp_log_tenth_saves

end OMA.GoldbachProgression.BV
