import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Transfer of prime-window estimates to arbitrary cutoffs

The exponents in the hypotheses are evaluated at the integer scale. The
multiplicity threshold in the conclusion has an absolute coefficient, while the
exponent in the error term can depend on the chosen window exponent.
-/

open Filter Topology

namespace SomuTran.Density

private theorem eventually_succ_pow_le_double (K : ℕ) :
    ∀ᶠ j : ℕ in atTop, (j+1)^K ≤ 2*j^K := by
  have hi : Tendsto (fun j : ℕ => (j:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun j : ℕ => 1 + (j:ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add hi
  have hp : Tendsto (fun j : ℕ => (1+(j:ℝ)⁻¹)^K) atTop (𝓝 1) := by simpa using hs.pow K
  filter_upwards [hp.eventually_le_const (by norm_num : (1:ℝ) < 2), eventually_ge_atTop 1]
    with j h hj
  have hjr : 0 < (j:ℝ) := by exact_mod_cast hj
  have hid : (j:ℝ) + 1 = j*(1+(j:ℝ)⁻¹) := by field_simp
  have hbound : ((j:ℝ)+1)^K ≤ 2*(j:ℝ)^K := by
    rw [hid, mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  exact_mod_cast hbound

private theorem log_two_bounds : 1/2 ≤ Real.log 2 ∧ Real.log 2 ≤ 1 := by
  have hlo := Real.log_le_sub_one_of_pos (x := (2:ℝ)⁻¹) (by norm_num)
  rw [Real.log_inv] at hlo
  norm_num at hlo
  exact ⟨by linarith, by linarith [Real.log_le_sub_one_of_pos (x := 2) (by norm_num)]⟩

private theorem log_1024_bounds : 5 ≤ Real.log 1024 ∧ Real.log 1024 ≤ 10 := by
  rw [show (1024:ℝ) = 2^10 by norm_num, Real.log_pow]
  norm_num
  constructor <;> linarith [log_two_bounds.1, log_two_bounds.2]

/-- Elementary bound ensuring floor rounding costs at most half the exponent. -/
private theorem large_log_bound {y : ℝ} (hy : 1000000 ≤ y) : 192 * Real.log y ≤ y := by
  have hd := Real.log_le_sub_one_of_pos (x := y / 512) (by linarith)
  rw [Real.log_div (by linarith) (by norm_num)] at hd
  have hb := Real.log_le_sub_one_of_pos (x := 512) (by norm_num)
  linarith

private theorem scale_multiplicity_lower {y X : ℝ} (hy : 1000000 ≤ y)
    (hlo : y ≤ Real.log X) (hhi : Real.log X ≤ 20*y) :
    Real.exp ((1/10000)*Real.log X / Real.log (Real.log X)) ≤
      (2:ℝ)^⌊y / (8*Real.log y) /12⌋₊ := by
  let q := y / (8*Real.log y) /12
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have hll : 0 < Real.log (Real.log X) := Real.log_pos (by linarith)
  have hle := Real.log_le_log (by linarith : 0 < y) hlo
  have hq : 2 ≤ q := by
    dsimp [q]
    rw [le_div_iff₀ (by norm_num), le_div_iff₀ (by positivity)]
    linarith [large_log_bound hy]
  have hfloor : q/2 ≤ (⌊q⌋₊:ℝ) := by linarith [Nat.lt_floor_add_one q]
  have hqval : q*(96*Real.log y) = y := by dsimp [q]; field_simp; norm_num
  have hfrac : (1/10000)*Real.log X / Real.log (Real.log X) ≤ q/4 := by
    rw [div_le_iff₀ hll]
    have hqpos : 0 ≤ q/4 := by linarith
    have hmon := mul_le_mul_of_nonneg_left hle hqpos
    linarith
  rw [← Real.exp_log (by norm_num : (0:ℝ) < 2), ← Real.exp_nat_mul, Real.exp_le_exp]
  change _ ≤ (⌊q⌋₊:ℝ) * Real.log 2
  have hlog := mul_le_mul_of_nonneg_left log_two_bounds.1 (Nat.cast_nonneg (α:=ℝ) ⌊q⌋₊)
  linarith

/-- For every sufficiently large cutoff one can choose an arbitrarily large
integer window start whose error exponent and multiplicity threshold both dominate
their counterparts at that cutoff. -/
theorem exists_power_window_scale {K : ℕ} (hK : 2 ≤ K) (B : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∃ j : ℕ, B ≤ j ∧ 1024^(j^K) ≤ X ∧
      Real.log X ≤ 20*((j^K:ℕ):ℝ) ∧
      (Real.log X)^(1/(2*(K:ℝ))) ≤ (j:ℝ) ∧ (j:ℝ) ≤ Real.log X / 2 ∧
      Real.exp ((1/10000)*Real.log X / Real.log (Real.log X)) ≤
        (2:ℝ)^⌊((j^K:ℕ):ℝ) / (8*Real.log ((j^K:ℕ):ℝ)) /12⌋₊ := by
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (eventually_succ_pow_le_double K)
  let A := max 1000000 (max B J)
  let F := fun j : ℕ => 1024^(j^K)
  have hKpos : 0 < K := by omega
  have hf (j : ℕ) : j < F j := (Nat.le_pow hKpos).trans_lt (Nat.lt_pow_self (by norm_num))
  filter_upwards [eventually_ge_atTop (F A)] with X hX
  let j := Nat.findGreatest (fun m => F m ≤ X) X
  have hAX := (hf A).le.trans hX
  have hAj : A ≤ j := Nat.le_findGreatest hAX hX
  have hF : F j ≤ X := Nat.findGreatest_spec (P := fun m => F m ≤ X) hAX hX
  have hjX : j+1 ≤ X := (hf j).trans_le hF
  have hF' : X < F (j+1) := lt_of_not_ge (Nat.findGreatest_is_greatest (P := fun m => F m ≤ X) (by omega : j < j+1) hjX)
  have hjbig : 1000000 ≤ j := (le_max_left _ _).trans hAj
  have hjB : B ≤ j := (le_max_left B J).trans ((le_max_right _ _).trans hAj)
  have hjJ : J ≤ j := (le_max_right B J).trans ((le_max_right _ _).trans hAj)
  have hjy : j ≤ j^K := Nat.le_pow hKpos
  have hy : (1000000:ℝ) ≤ ((j^K:ℕ):ℝ) := by exact_mod_cast hjbig.trans hjy
  have hjyr : (j:ℝ) ≤ ((j^K:ℕ):ℝ) := by exact_mod_cast hjy
  have hXp : 0 < (X:ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlo := Real.log_le_log (show 0 < ((1024:ℝ)^(j^K)) by positivity)
    (show (1024:ℝ)^(j^K) ≤ X by exact_mod_cast hF)
  have hhi := Real.log_le_log hXp (show (X:ℝ) ≤ 1024^((j+1)^K) by exact_mod_cast hF'.le)
  rw [Real.log_pow] at hlo hhi
  have hratio : (((j+1)^K:ℕ):ℝ) ≤ 2*((j^K:ℕ):ℝ) := by exact_mod_cast hJ j hjJ
  have hl : 5*((j^K:ℕ):ℝ) ≤ Real.log X :=
    (show 5*((j^K:ℕ):ℝ) ≤ ((j^K:ℕ):ℝ)*Real.log 1024 by
      nlinarith [mul_le_mul_of_nonneg_left log_1024_bounds.1 (Nat.cast_nonneg (α:=ℝ) (j^K))]).trans hlo
  have hu : Real.log X ≤ 20*((j^K:ℕ):ℝ) := hhi.trans (by
    nlinarith [mul_le_mul_of_nonneg_left log_1024_bounds.2 (Nat.cast_nonneg (α:=ℝ) ((j+1)^K))])
  have hJr : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
  have hxpow : Real.log X ≤ (j:ℝ)^(2*K) := by
    rw [mul_comm 2 K, pow_mul]
    have hr : (20:ℝ) ≤ (j:ℝ)^K := by push_cast at hy; linarith
    push_cast at hu
    exact hu.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hr) (pow_nonneg hJr K)])
  have hkreal : 0 < (K:ℝ) := by exact_mod_cast hKpos
  have chexp := Real.rpow_le_rpow (by linarith : 0 ≤ Real.log X) hxpow
    (show 0 ≤ 1/(2*(K:ℝ)) by positivity)
  rw [← Real.rpow_natCast_mul hJr, Nat.cast_mul, Nat.cast_ofNat,
    show (2*(K:ℝ))*(1/(2*(K:ℝ))) = 1 by field_simp, Real.rpow_one] at chexp
  exact ⟨j, hjB, hF, hu, chexp, by linarith, scale_multiplicity_lower hy (by linarith) hu⟩


/-- An exceptional-count estimate at all sufficiently large windows yields one
for every sufficiently large cutoff. The function `bad X t` counts inputs below
`X` having fewer than `t` representations. -/
theorem power_window_rate_transfer {K : ℕ} (hK : 2 ≤ K) (bad : ℕ → ℝ → ℝ)
    (hmono : ∀ X, Monotone (bad X))
    (hwindow : ∀ᶠ j : ℕ in atTop, ∀ X : ℕ, 1024^(j^K) ≤ X →
      bad X ((2:ℝ)^⌊((j^K:ℕ):ℝ)/(8*Real.log ((j^K:ℕ):ℝ))/12⌋₊) ≤
        (X:ℝ)*4*Real.exp (-(j:ℝ)) + Real.sqrt X) :
    ∀ᶠ X : ℕ in atTop,
      bad X (Real.exp ((1/10000)*Real.log X / Real.log (Real.log X))) ≤
        5*(X:ℝ)*Real.exp (-((Real.log X)^(1/(2*(K:ℝ))))) := by
  obtain ⟨B, hB⟩ := eventually_atTop.1 hwindow
  filter_upwards [exists_power_window_scale hK B, eventually_ge_atTop 1] with X hX hX1
  obtain ⟨j, hjB, hF, _, hrate, hjlog, hmult⟩ := hX
  have hXp : 0 < (X:ℝ) := by exact_mod_cast hX1
  have hsqrt : Real.sqrt (X:ℝ) ≤ (X:ℝ) * Real.exp (-(j:ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hXp,
      ← Real.exp_log hXp, ← Real.exp_add, Real.log_exp, Real.exp_le_exp]
    linarith
  calc
    _ ≤ bad X ((2:ℝ)^⌊((j^K:ℕ):ℝ)/(8*Real.log ((j^K:ℕ):ℝ))/12⌋₊) := hmono X hmult
    _ ≤ _ := hB _ hjB _ hF
    _ ≤ 5*(X:ℝ)*Real.exp (-(j:ℝ)) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg hrate)) (by positivity)

end SomuTran.Density

#print axioms SomuTran.Density.exists_power_window_scale
#print axioms SomuTran.Density.power_window_rate_transfer
