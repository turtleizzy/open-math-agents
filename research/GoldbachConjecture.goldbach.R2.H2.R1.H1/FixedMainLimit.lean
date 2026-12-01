import MoebiusBaseLimits
import Mathlib.Analysis.Normed.Group.Tannery

/-! Pass the two ordinary Möbius limits through the signed convolution
at the fixed even base 2. -/
namespace OMA.GoldbachMainTerm
open Finset Filter Real
open scoped Topology

private lemma bounded_scalar {u : ℕ → ℝ} {c : ℝ} (h : Tendsto u atTop (𝓝 c)) :
    ∃ A : ℝ, 0≤A ∧ ∀ n, |u n| ≤ A := by
  obtain ⟨A,hA⟩ := (Nat.cofinite_eq_atTop.symm ▸ h.abs).bddAbove_range_of_cofinite
  refine ⟨max 0 A,le_max_left ..,fun n => ?_⟩
  exact (hA (Set.mem_range_self n)).trans (le_max_right ..)

theorem fixed_main_limit (hw : Summable (fun r : ℕ => |tailKernel 2 r| * (1+log r))) :
    Tendsto (mainTerm 2) atTop (𝓝 (∑' r : ℕ, tailKernel 2 r)) := by
  let f (D r : ℕ) := tailKernel 2 r * (ordinaryMuLog (D/r)-log r*ordinaryMu (D/r))
  have heq (D : ℕ) : ∑' r, f D r = mainTerm 2 D := by
    rw [tsum_eq_sum (s:=Ioc 0 D)]
    · rw [mainTerm_tail_convolution]
      apply sum_congr rfl
      intro r _
      simp only [f, ordinaryMuLog, ordinaryMu, mul_neg, sum_neg_distrib]
    · intro r hr
      by_cases hz : r=0
      · subst r; simp [f]
      · have hD : D<r := by simpa [mem_Ioc, Nat.pos_of_ne_zero hz] using hr
        simp [f,Nat.div_eq_of_lt hD,ordinaryMuLog,ordinaryMu]
  obtain ⟨A,hA,ha⟩ := bounded_scalar ordinaryMu_tends_zero
  obtain ⟨B,hB,hb⟩ := bounded_scalar ordinaryMuLog_tends_one
  have point (r : ℕ) : Tendsto (fun D => f D r) atTop (𝓝 (tailKernel 2 r)) := by
    by_cases hz : r=0
    · subst r; simp [f]
    · have ht := Nat.tendsto_div_const_atTop hz
      have h := ((ordinaryMuLog_tends_one.comp ht).sub
        ((ordinaryMu_tends_zero.comp ht).const_mul (log r))).const_mul (tailKernel 2 r)
      simpa [f,Function.comp_def] using h
  have hdom (D r : ℕ) : ‖f D r‖ ≤ (A+B)*(|tailKernel 2 r| *(1+log r)) := by
    dsimp only [f]
    rw [Real.norm_eq_abs,abs_mul]
    have hl := log_natCast_nonneg r
    have ht := abs_sub_le (ordinaryMuLog (D/r)) 0 (log r*ordinaryMu (D/r))
    simp only [sub_zero,zero_sub,abs_neg,abs_mul,abs_of_nonneg hl] at ht
    have hbd : |ordinaryMuLog (D/r)-log r*ordinaryMu (D/r)| ≤ (A+B)*(1+log r) := by
      calc
        _ ≤ B + log r*A := ht.trans (add_le_add (hb _) (mul_le_mul_of_nonneg_left (ha _) hl))
        _ ≤ _ := by nlinarith [mul_nonneg hB hl]
    calc
      _ ≤ |tailKernel 2 r| *((A+B)*(1+log r)) := mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
      _ = _ := by ring
  have T := tendsto_tsum_of_dominated_convergence (hw.mul_left (A+B)) point
    (Filter.Eventually.of_forall hdom)
  exact T.congr (fun D => heq D)

end OMA.GoldbachMainTerm

#print axioms OMA.GoldbachMainTerm.fixed_main_limit
