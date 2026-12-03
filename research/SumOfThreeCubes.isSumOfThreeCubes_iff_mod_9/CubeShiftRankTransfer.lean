import HBMTranslatedGridParseval

/-! Finite Fourier comparison for counts of cubic shifts and the numerical
two-Selmer localization estimate used in the density argument. -/

noncomputable section
namespace ThreeCubesResearch.CubeShiftRankTransfer
open Finset HBMTranslatedGridParseval

variable {S m : ℕ} [NeZero S]

def transform (f : Grid S m → ℂ) (g : Grid S m) : ℂ := ∑ x, f x * base g x

def convolve (k f : Grid S m → ℂ) (x : Grid S m) : ℂ := ∑ t, k t * f (x-t)

private theorem base_add (g x y : Grid S m) : base g (x+y) = base g x * base g y := by
  simp only [base,Pi.add_apply,mul_add,AddChar.map_add_eq_mul,prod_mul_distrib]

theorem transform_convolve (k f : Grid S m → ℂ) (g : Grid S m) :
    transform (convolve k f) g = transform k g * transform f g := by
  unfold transform convolve
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  have shift := Equiv.sum_comp (Equiv.addRight t) (fun x : Grid S m => k t*f (x-t)*base g x)
  rw [← shift,mul_sum]
  apply sum_congr rfl
  intro x _
  change k t * f (x+t-t) * base g (x+t) = (k t * base g t) * (f x * base g x)
  rw [add_sub_cancel_right,base_add]
  ring

/-- Embed an integer interval into a cyclic group longer than all supports.
A uniform Fourier error gives this mean-square error for every test array. -/
theorem convolution_error (k l f : Grid S m → ℂ) (ε : ℝ)
    (cl : ∀ g, ‖transform k g-transform l g‖ ≤ ε) :
    (∑ x, ‖convolve k f x-convolve l f x‖^2) ≤ ε^2 * ∑ x, ‖f x‖^2 := by
  have pp : 0 < (S:ℝ)^m := pow_pos (by exact_mod_cast NeZero.pos S) m
  apply le_of_mul_le_mul_left _ pp
  rw [← parseval (fun x => convolve k f x-convolve l f x),mul_left_comm,← parseval f]
  rw [mul_sum]
  apply sum_le_sum
  intro g _
  have eq : (∑ x, (convolve k f x-convolve l f x)*base g x) =
      (transform k g-transform l g)*transform f g := by
    simp_rw [sub_mul,sum_sub_distrib]
    exact congrArg₂ (·-·) (transform_convolve k f g) (transform_convolve l f g)
  rw [eq,norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (cl g) 2) (sq_nonneg _)

/-- If the full and strict local group sizes are s and t, the successful
dimension-one, nontrivially localized case is (2,1). Summing this estimate
and applying the respective averages 3 and 2 gives a proportion at least 1/3. -/
theorem selmer_indicator (s t : ℤ) (small_or_large : s=2 ∨ 8≤s)
    (index : t=s ∨ 2*t=s) :
    4+s ≤ 3*t + 3*(if s=2 ∧ t=1 then 1 else 0) := by
  split_ifs <;> omega

end ThreeCubesResearch.CubeShiftRankTransfer
#print axioms ThreeCubesResearch.CubeShiftRankTransfer.transform_convolve
#print axioms ThreeCubesResearch.CubeShiftRankTransfer.convolution_error
#print axioms ThreeCubesResearch.CubeShiftRankTransfer.selmer_indicator
