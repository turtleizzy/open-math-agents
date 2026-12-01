import MoebiusBandSum
import MoebiusTransfer
import HarmonicMangoldtPNT
import PrimeNumberTheoremAnd.Consequences

namespace OMA.GoldbachMainTerm

open Filter Finset
open scoped Topology ArithmeticFunction.Moebius

private noncomputable def a (n : ℕ) : ℝ := (ArithmeticFunction.moebius n : ℝ)/n

private theorem range_mu_zero : Tendsto (fun N => ∑ d ∈ range N, a d) atTop (𝓝 0) := by
  have h := mu_pnt_alt.tendsto_zero_of_tendsto (show Tendsto (fun _ : ℝ => (1:ℝ)) atTop (𝓝 1) from tendsto_const_nhds)
  simpa [a, Function.comp_def] using h.comp (tendsto_natCast_atTop_atTop (R:=ℝ))

theorem ordinaryMu_tends_zero : Tendsto ordinaryMu atTop (𝓝 0) := by
  have h := range_mu_zero.comp (tendsto_add_atTop_nat 1)
  apply h.congr'
  filter_upwards with N
  unfold ordinaryMu
  rw [← Ico_add_one_add_one_eq_Ioc, sum_Ico_eq_sub _ (by omega)]
  simp [a]

private theorem convolution_limit (W : ℕ → ℝ) (hW : Monotone W) (hW0 : ∀ x, 0≤W x)
    (he : ∃ C B : ℝ, 0≤B ∧ ∀ y, 1≤y → |Real.log y-W ⌊y⌋₊-C| ≤ B/(1+Real.log y)^2) :
    Tendsto (fun N : ℕ => ∑ d ∈ Ioc 0 N, a d*(Real.log ((N:ℝ)/d)-W (N/d))) atTop (𝓝 0) := by
  obtain ⟨C,B,hB,herr⟩ := he
  have hab (d : ℕ) : |a d| ≤ 1/(d:ℝ) := by
    rw [a,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) d)]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=d)
  have h := Dilation.convolution_tends_zero a range_mu_zero hab Real.log (fun y => W ⌊y⌋₊)
    (fun _ hx _ _ hxy => Real.log_le_log (lt_of_lt_of_le (by norm_num) hx) hxy)
    (fun _ _ _ _ hxy => hW (Nat.floor_mono hxy)) (fun _ => Real.log_nonneg)
    (fun y _ => hW0 _) C B hB herr
  have hc := h.add (ordinaryMu_tends_zero.mul_const C)
  simp only [zero_mul, zero_add, Nat.floor_div_eq_div] at hc
  apply hc.congr'
  filter_upwards with N
  unfold ordinaryMu
  rw [sum_mul, ← sum_add_distrib]
  apply sum_congr rfl; intro d _
  dsimp only [a]; ring

private theorem harmonic_eq (m : ℕ) : harmonicWeight m = (harmonic m : ℝ) := by
  rw [harmonic_eq_sum_Icc]
  simp [harmonicWeight, ← Icc_succ_left_eq_Ioc, Rat.cast_sum, one_div]

/-- The harmonic floor error after subtracting its Euler constant has the
same summable dyadic envelope needed for the Mangoldt convolution. -/
private theorem harmonic_floor_envelope :
    ∃ C B : ℝ, 0≤B ∧ ∀ y : ℝ, 1≤y →
      |Real.log y - harmonicWeight ⌊y⌋₊-C| ≤ B/(1+Real.log y)^2 := by
  refine ⟨-Real.eulerMascheroniConstant, 8, by norm_num, ?_⟩
  intro y hy
  let m := ⌊y⌋₊
  have hm : 1 ≤ m := Nat.le_floor (by simpa using hy)
  have hm1 : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hm0 : (0:ℝ) < (m:ℝ) := by linarith
  have hmy : (m:ℝ)≤y := Nat.floor_le (by linarith)
  have hym : y < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have hmon := Real.log_le_log hm0 hmy
  have hmon' := Real.log_le_log (by linarith : 0<y) hym.le
  have hleft := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant m
  have hright := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' m
  simp [Real.eulerMascheroniSeq, Real.eulerMascheroniSeq', show m≠0 by omega] at hleft hright
  have hstep : Real.log ((m:ℝ)+1)-Real.log m ≤ 1/(m:ℝ) := by
    rw [← Real.log_div (by positivity) hm0.ne']
    have h := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0:ℝ) < (m:ℝ)+1) hm0)
    calc
      _ ≤ ((m:ℝ)+1)/m-1 := h
      _ = _ := by field_simp; ring
  rw [harmonic_eq]
  change |Real.log y - (harmonic m:ℝ) - -Real.eulerMascheroniConstant| ≤ _
  apply (show |Real.log y - (harmonic m:ℝ) - -Real.eulerMascheroniConstant| ≤ 1/(m:ℝ) from
    abs_le.mpr ⟨by linarith, by linarith⟩).trans
  have hL := Real.log_nonneg hy
  have hlog : Real.log y ≤ 2*(Real.sqrt y-1) := by
    have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith : 0<y))
    rw [Real.log_sqrt (by linarith)] at h
    linarith
  have hsquare : (1+Real.log y)^2 ≤ 4*y := by
    have h := sq_le_sq' (by nlinarith [Real.sqrt_nonneg y] : -(2*Real.sqrt y)≤1+Real.log y)
      (by linarith : 1+Real.log y≤2*Real.sqrt y)
    nlinarith [Real.sq_sqrt (by linarith : 0≤y)]
  rw [div_le_div_iff₀ hm0 (by positivity)]
  nlinarith

private theorem prefix_mono (w : ℕ → ℝ) (h : ∀ n, 0≤w n) :
    Monotone (fun n : ℕ => ∑ d ∈ Ioc 0 n,w d) := fun _ _ hab =>
  sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right hab) (fun d _ _ => h d)

theorem log_mul_ordinaryMu_tends_zero :
    Tendsto (fun n : ℕ => Real.log n * ordinaryMu n) atTop (𝓝 0) := by
  have hp (n : ℕ) : 0 ≤ ArithmeticFunction.vonMangoldt n / (n:ℝ) := div_nonneg
    ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg n)
  have h := convolution_limit harmonicMangoldt (prefix_mono _ hp)
    (fun n => sum_nonneg (fun d _ => hp d)) HarmonicPNT.harmonic_error_uniform
  exact h.congr fun n => (log_mul_ordinaryMu n).symm

theorem ordinaryMuLog_tends_one : Tendsto ordinaryMuLog atTop (𝓝 1) := by
  have hp (n : ℕ) : 0≤1/(n:ℝ) := by positivity
  have h := convolution_limit harmonicWeight (prefix_mono _ hp)
    (fun n => sum_nonneg (fun d _ => hp d)) harmonic_floor_envelope
  have hh : Tendsto (fun n : ℕ => Real.log n * ordinaryMu n + ordinaryMuLog n - 1) atTop (𝓝 0) := by
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn using (smoothed_ordinaryMu_error hn).symm
  have hfinal := (hh.sub log_mul_ordinaryMu_tends_zero).add_const 1
  simpa only [zero_sub, sub_zero, zero_add, sub_add_cancel, add_sub_cancel_left,
    show (fun n : ℕ => Real.log n * ordinaryMu n + ordinaryMuLog n - 1 - Real.log n * ordinaryMu n + 1) =
      ordinaryMuLog by funext; ring] using hfinal

#print axioms ordinaryMu_tends_zero
#print axioms log_mul_ordinaryMu_tends_zero
#print axioms ordinaryMuLog_tends_one

end OMA.GoldbachMainTerm
