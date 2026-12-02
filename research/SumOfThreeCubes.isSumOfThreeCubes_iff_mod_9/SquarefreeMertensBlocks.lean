import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! Implications of the classical prime-reciprocal estimate for dyadic logarithmic blocks. -/
namespace ThreeCubesResearch.SquarefreeMertensBlocks
open Finset Real

noncomputable def primesTo (x : ℝ) := (Ioc 0 ⌊x⌋₊).filter Nat.Prime
noncomputable def harmonic (x : ℝ) := ∑p∈primesTo x,(1:ℝ)/p

def MertensInput : Prop := ∃ M C : ℝ, 0≤C ∧ ∀x:ℝ, 2≤x → |harmonic x-log (log x)-M|≤C/log x

private theorem primesTo_mono {x y : ℝ} (le : x≤y) : primesTo x⊆primesTo y := by
  intro p h
  simp only [primesTo,mem_filter,mem_Ioc] at h ⊢
  exact ⟨⟨h.1.1,h.1.2.trans (Nat.floor_mono le)⟩,h.2⟩

theorem block_mass (mertens : MertensInput) : ∃K:ℕ, 633≤K ∧ ∀x:ℝ, (K:ℝ)≤x →
    ∀ (S : Finset ℕ), S⊆primesTo (x^2) \ primesTo x → ∀g:ℕ→ℝ,
      (∀p∈S,g p≤3/(p:ℝ)) → (∑p∈S,g p)≤21/10 := by
  obtain ⟨M,C,hC,estimate⟩ := mertens
  obtain ⟨k,hk⟩ := exists_nat_ge (exp (1000*(C+1)))
  refine ⟨max 633 k,le_max_left _ _,?_⟩
  intro x hx S hS g hg
  have hx2 : 2≤x := by
    exact (show (2:ℝ)≤(max 633 k:ℕ) by exact_mod_cast (show 2≤max 633 k by omega)).trans hx
  have h1 : 1<x := by linarith
  have hxpos := lt_trans zero_lt_one h1
  have pos := log_pos h1
  have grow : 1000*(C+1)≤log x := by
    apply (le_log_iff_exp_le hxpos).mpr
    exact (hk.trans (by exact_mod_cast le_max_right 633 k)).trans hx
  have sq : x≤x^2 := by nlinarith [mul_nonneg hxpos.le (sub_nonneg.mpr h1.le)]
  have small (t : ℝ) (ht:x≤t) : |harmonic t-log (log t)-M|≤1/1000 := by
    have lg : log x≤log t := log_le_log hxpos ht
    apply (estimate t (hx2.trans ht)).trans
    apply (div_le_iff₀ (lt_of_lt_of_le pos lg)).mpr
    linarith
  have hs := small x le_rfl
  have ht := small (x^2) sq
  have diff : log (log (x^2))=log 2+log (log x) := by
    rw [log_pow];norm_num;rw [log_mul (by norm_num) pos.ne']
  have bound : harmonic (x^2)-harmonic x≤7/10 := by
    rw [diff,abs_le] at ht
    have hn := (abs_le.mp hs).1
    linarith [log_two_lt_d9]
  have split := sum_sdiff (f:=fun p:ℕ => (1:ℝ)/p) (primesTo_mono sq)
  change _+harmonic x=harmonic (x^2) at split
  have H := sum_le_sum_of_subset_of_nonneg hS (f:=fun p:ℕ => (1:ℝ)/p) (fun _ _ _ => by positivity)
  calc
    _ ≤ ∑p∈S,3/(p:ℝ) := sum_le_sum hg
    _ = 3*(∑p∈S,(1:ℝ)/p) := by simp [mul_sum,div_eq_mul_inv]
    _ ≤ _ := by linarith

#print axioms block_mass
end ThreeCubesResearch.SquarefreeMertensBlocks
