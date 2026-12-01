import BVProjectScale
import BombieriVinogradov.Assembly.WeightedBombieriVinogradov.Main
import BombieriVinogradov.Proof.PrimeCountingConversion.PrimePowerError
import PrimeNumberTheoremAnd.MediumPNT

namespace OMA.GoldbachProgression.BV

open Filter BombieriVinogradov.WeightedBombieriVinogradov
open BombieriVinogradov.PrimeCountingConversion
open scoped Topology

/-- The positive exponent and inclusive modulus cutoff are precisely those
of the globally centered weighted Bombieri–Vinogradov theorem. -/
theorem verified_center (k : ℕ) : ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop,
    averageWeightedDiscrepancy n ⌊(n:ℝ)^(7/16:ℝ)⌋₊ * (Real.log n)^(k+1) ≤ C*n := by
  obtain ⟨C, hC, h⟩ := weighted_bombieri_vinogradov (7/16) (by norm_num) (↑(k+1):ℝ)
    (by exact_mod_cast (show 1 ≤ k+1 by omega))
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hN : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hL : 0 < Real.log (n:ℝ) := Real.log_pos (by linarith)
  have hv := h hN
  rw [Real.rpow_natCast] at hv
  calc
    _ ≤ (C*((n:ℝ)/(Real.log n)^(k+1)))*(Real.log n)^(k+1) := mul_le_mul_of_nonneg_right hv (by positivity)
    _ = _ := by field_simp

/-- The PNT+ medium error with exponent 1/10 suffices for every fixed
logarithmic saving in the re-centering at the integer endpoint. -/
theorem verified_global (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, |psiGlobal n - (n:ℝ)| * (Real.log n)^k ≤ n := by
  obtain ⟨c, hc, hbig⟩ := MediumPNT
  obtain ⟨M,hM,hbound⟩ := hbig.exists_pos
  have hbn := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hbound.bound
  have hs : Tendsto (fun n : ℕ => M * ((Real.log n)^k *
      Real.exp (-c * (Real.log n)^(1/10:ℝ)))) atTop (𝓝 0) := by
    simpa using (exp_log_tenth_saves hc k).const_mul M
  filter_upwards [hbn, hs.eventually_le_const (by norm_num : (0:ℝ)<1), eventually_ge_atTop 1]
    with n hb hsmall hn
  have hL : 0≤Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hpos : 0 ≤ (n:ℝ)*Real.exp (-c*(Real.log n)^(1/10:ℝ)) := by positivity
  change ‖Chebyshev.psi (n:ℝ) - (n:ℝ)‖ ≤ M*‖(n:ℝ)*Real.exp (-c*(Real.log n)^(1/10:ℝ))‖ at hb
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hpos] at hb
  rw [psiGlobal_eq_chebyshevPsi]
  calc
    _ ≤ (M*((n:ℝ)*Real.exp (-c*(Real.log n)^(1/10:ℝ))))*(Real.log n)^k :=
      mul_le_mul_of_nonneg_right hb (pow_nonneg hL k)
    _ = (n:ℝ)*(M*((Real.log n)^k * Real.exp (-c*(Real.log n)^(1/10:ℝ)))) := by ring
    _ ≤ (n:ℝ)*1 := mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg n)
    _ = _ := mul_one _

#print axioms verified_center
#print axioms verified_global

end OMA.GoldbachProgression.BV
