import MoebiusBaseLimits

namespace OMA.GoldbachMainTerm

open Filter Finset ArithmeticFunction
open scoped Topology

theorem coefficientSum_convolution (b D : ℕ) :
    coefficientSum b D = ∑ r ∈ Ioc 0 D, tailKernel b r * ordinaryMu (D/r) := by
  unfold coefficientSum ordinaryMu
  rw [coefficient_tail_convolution b, mul_comm harmonicMoebius]
  simp only [mul_apply, mul_sum, ← harmonicMoebius_apply]
  exact sum_factor_pairs D (fun r j => tailKernel b r * harmonicMoebius j)

private theorem ordinaryMu_zero : ordinaryMu 0 = 0 := by simp [ordinaryMu]

private theorem log_shift_bound {r D : ℕ} (hr : 0<r) :
    |Real.log D * ordinaryMu (D/r)| ≤
      |Real.log (D/r:ℕ) * ordinaryMu (D/r)| + (1+Real.log r)*|ordinaryMu (D/r)| := by
  by_cases hD : D<r
  · simp [Nat.div_eq_of_lt hD,ordinaryMu_zero]
  let q := D/r
  have hq : 1≤q := Nat.div_pos (by omega) hr
  have hqr : q≤D := Nat.div_le_self _ _
  have hu : D < (q+1)*r := (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_self q)
  have hu' : D ≤ 2*q*r := hu.le.trans (Nat.mul_le_mul_right _ (by omega : q+1 ≤ 2*q))
  have hqR : 0<(q:ℝ) := by exact_mod_cast (by omega : 0<q)
  have hrR : 0<(r:ℝ) := by exact_mod_cast hr
  have hD0 : 0<(D:ℝ) := by exact_mod_cast (by omega : 0<D)
  have hll := Real.log_le_log hqR (by exact_mod_cast hqr : (q:ℝ)≤D)
  have hlu := Real.log_le_log hD0 (by exact_mod_cast hu' : (D:ℝ)≤2*q*r)
  rw [Real.log_mul (by positivity) hrR.ne', Real.log_mul (by norm_num) hqR.ne'] at hlu
  have hld : |Real.log D-Real.log q| ≤ 1+Real.log r := by
    rw [abs_of_nonneg (sub_nonneg.mpr hll)]; linarith [Real.log_two_lt_d9]
  change |Real.log D*ordinaryMu q| ≤ _
  calc
    _ = |Real.log q*ordinaryMu q + (Real.log D-Real.log q)*ordinaryMu q| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by rw [abs_mul (Real.log D-Real.log q)]; gcongr

private theorem seq_bound {u : ℕ → ℝ} (h : Tendsto u atTop (𝓝 0)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k, |u k|≤B := by
  obtain ⟨B,hB⟩ := (Metric.isBounded_range_of_tendsto _ h).exists_norm_le
  have hb (k : ℕ) : |u k|≤B := hB _ (Set.mem_range_self k)
  exact ⟨B,(abs_nonneg _).trans (hb 0),hb⟩

/-- A finite logarithmic moment of the correction kernel allows the factor
log D to be pulled through the convolution with the ordinary Möbius sum. -/
theorem fixed_coefficient_limit
    (hs : Summable (fun r : ℕ => |tailKernel 2 r| * (1+Real.log r))) :
    Tendsto (fun D : ℕ => Real.log D * coefficientSum 2 D) atTop (𝓝 0) := by
  obtain ⟨B,hB,hb⟩ := seq_bound log_mul_ordinaryMu_tends_zero
  obtain ⟨K,hK,hk⟩ := seq_bound ordinaryMu_tends_zero
  let f (D r : ℕ) := tailKernel 2 r * (Real.log D * ordinaryMu (D/r))
  have hlim (r : ℕ) : Tendsto (fun D => f D r) atTop (𝓝 0) := by
    by_cases hr : r=0
    · subst r; simp [f, ordinaryMu_zero]
    have hr' := Nat.pos_of_ne_zero hr
    have hdiv : Tendsto (fun D : ℕ => D/r) atTop atTop := by
      refine tendsto_atTop.mpr fun k => ?_
      filter_upwards [eventually_ge_atTop (k*r)] with D hD using (Nat.le_div_iff_mul_le hr').mpr hD
    have h1 := (log_mul_ordinaryMu_tends_zero.comp hdiv).abs
    have h2 := (ordinaryMu_tends_zero.comp hdiv).abs.const_mul (1+Real.log r)
    have hcon : Tendsto (fun D : ℕ => Real.log D*ordinaryMu (D/r)) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      apply squeeze_zero (fun _ => norm_nonneg _) (fun D => log_shift_bound (D:=D) hr')
      simpa only [Function.comp_def, abs_zero, mul_zero, add_zero] using h1.add h2
    simpa [f] using hcon.const_mul (tailKernel 2 r)
  have hbnd (D r : ℕ) : ‖f D r‖ ≤ (B+K)*(|tailKernel 2 r| *(1+Real.log r)) := by
    by_cases hr : r=0
    · subst r; simp [f,ordinaryMu_zero]
    have hr' := Nat.pos_of_ne_zero hr
    have hL := Real.log_nonneg (by exact_mod_cast (show 1≤r by omega) : (1:ℝ)≤r)
    have hl := log_shift_bound (D:=D) hr'
    have hh : |Real.log D*ordinaryMu (D/r)| ≤ (B+K)*(1+Real.log r) := by
      apply hl.trans
      have hm := mul_le_mul_of_nonneg_left (hk (D/r)) (by linarith : 0≤1+Real.log r)
      have hb' := hb (D/r)
      nlinarith [mul_nonneg hB hL]
    dsimp [f]
    rw [abs_mul]
    simpa [mul_assoc, mul_left_comm, mul_comm] using mul_le_mul_of_nonneg_left hh (abs_nonneg (tailKernel 2 r))
  have h := tendsto_tsum_of_dominated_convergence (hs.mul_left (B+K)) hlim (Eventually.of_forall hbnd)
  simp only [tsum_zero] at h
  apply h.congr'
  filter_upwards with D
  rw [coefficientSum_convolution, mul_sum, tsum_eq_sum (s:=Ioc 0 D)]
  · apply sum_congr rfl; intro i _; dsimp [f]; ring
  · intro r hr
    by_cases h0 : r=0
    · simp [h0, f]
    · have hgt : D<r := by simpa [mem_Ioc, Nat.pos_of_ne_zero h0] using hr
      simp [f, Nat.div_eq_of_lt hgt, ordinaryMu_zero]

#print axioms coefficientSum_convolution
#print axioms fixed_coefficient_limit

end OMA.GoldbachMainTerm
