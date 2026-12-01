import BVProjectFinite
import BVProjectScale

namespace OMA.GoldbachProgression.BV

open Filter
open BombieriVinogradov.WeightedBombieriVinogradov

/-- Each power of logarithmic saving in the exact project sum follows from
globally centered BV and the quantitative ordinary prime number theorem. -/
theorem project_error_log_saving
    (hBV : ∀ k : ℕ, ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop,
      averageWeightedDiscrepancy n ⌊(n:ℝ)^(7/16:ℝ)⌋₊ * (Real.log n)^(k+1) ≤ C*n)
    (hPNT : ∀ k : ℕ, ∀ᶠ n : ℕ in atTop, |psiGlobal n - (n:ℝ)| * (Real.log n)^k ≤ n)
    (k : ℕ) : ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop, Even n →
      projectError n * (Real.log n)^k ≤ C*n := by
  obtain ⟨C, hC, hcenter⟩ := hBV k
  refine ⟨C+7, by linarith, ?_⟩
  have hlogs := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1
  filter_upwards [hcenter, hPNT (k+3), log_power_le_rpow_eventually (k+2) (b:=1/16) (by norm_num),
      hlogs, eventually_ge_atTop 256] with n hb hg hpow hL hn he
  let N : ℝ := n
  let L := Real.log N
  let D := cutoff n
  have hN : 1 ≤ N := by dsimp [N]; exact_mod_cast (show 1 ≤ n by omega)
  have hN0 := (show 0 ≤ (1:ℝ) by norm_num).trans hN
  have hL' : 1 ≤ L := hL
  have hL0 : 0 ≤ L := by linarith
  have hD : (D:ℝ) ≤ N^(7/16:ℝ) := cutoff_le_rpow hn
  have hm := averageWeightedDiscrepancy_mono (X:=(n:ℝ)) (M:=(n:ℝ)) (le_refl _)
    (Nat.le_floor hD)
  have h1 : averageWeightedDiscrepancy N D * L^(k+1) ≤ C*N :=
    (mul_le_mul_of_nonneg_right hm (pow_nonneg hL0 _)).trans hb
  have hs1 : 1 ≤ Real.sqrt N := Real.one_le_sqrt.mpr hN
  have hp : (D:ℝ)*(2*Real.sqrt N+1)*L^(k+2) ≤ 3*N := calc
    _ ≤ N^(7/16:ℝ)*(3*Real.sqrt N)*N^(1/16:ℝ) := by
      gcongr
      linarith
    _ = 3*(N^(7/16:ℝ)*N^(1/2:ℝ)*N^(1/16:ℝ)) := by rw [Real.sqrt_eq_rpow]; ring
    _ = 3*N := by
      rw [← Real.rpow_add (by linarith : 0<N), ← Real.rpow_add (by linarith : 0<N)]
      norm_num
  have hgl : (1+L)^2 ≤ 4*L^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hL') (by linarith : 0≤3*L+1)]
  have hG : |psiGlobal n-N| * (1+L)^2 * L^(k+1) ≤ 4*N := calc
    _ ≤ |psiGlobal n-N| * (4*L^2) * L^(k+1) := by gcongr
    _ = 4*(|psiGlobal n-N| *L^(k+3)) := by ring
    _ ≤ 4*N := by gcongr
  have hfinite := mul_le_mul_of_nonneg_right (project_error_le (by omega : 4≤n) he) (pow_nonneg hL0 k)
  calc
    _ ≤ _ := hfinite
    _ = averageWeightedDiscrepancy N D * L^(k+1) +
        (D:ℝ)*(2*Real.sqrt N+1)*L^(k+2) +
        |psiGlobal n-N| *(1+L)^2*L^(k+1) := by dsimp only [N, D, L]; ring
    _ ≤ (C+7)*N := by linarith

theorem eventually_project_fifth
    (h : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, Even n →
      projectError n * (Real.log n)^1 ≤ C*n) :
    ∀ᶠ n : ℕ in atTop, Even n → projectError n ≤ (1:ℝ)/5*n := by
  obtain ⟨C, hC, he⟩ := h
  have hlogs := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (5*C)
  filter_upwards [he, hlogs] with n hn hl hen
  have hlog : 0 < Real.log (n:ℝ) := by dsimp at hl; linarith
  apply le_of_mul_le_mul_right (a:=Real.log (n:ℝ)) _ hlog
  calc
    _ ≤ C*n := by simpa only [pow_one] using hn hen
    _ ≤ ((1:ℝ)/5*n)*Real.log n := by
      dsimp at hl
      nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sub_nonneg.mpr hl)]

#print axioms project_error_log_saving
#print axioms eventually_project_fifth

end OMA.GoldbachProgression.BV
