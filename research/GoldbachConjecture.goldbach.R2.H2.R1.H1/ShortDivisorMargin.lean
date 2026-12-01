import UniformMargin
import BVProjectConclusion

/-! Uniform asymptotic lower constants for the signed short-divisor sum. -/
namespace OMA.GoldbachMainTerm
open Filter Finset Real
open OMA.GoldbachProgression.BV

noncomputable def shortSum (n : ℕ) : ℝ :=
  -(∑ d ∈ (Icc 1 (mainCut n)).filter (fun d => d.Coprime n),
      (ArithmeticFunction.moebius d : ℝ)*Real.log d *
      ∑ x ∈ (Icc 1 (n-2)).filter (fun x => x.Prime ∧ x.Coprime n ∧ d∣n-x), Real.log x)

private theorem short_lower (n : ℕ) :
    (n:ℝ)*mainTerm n (mainCut n) - projectError n ≤ shortSum n := by
  let S := (Icc 1 (mainCut n)).filter (fun d => d.Coprime n)
  let w (d : ℕ) : ℝ := (ArithmeticFunction.moebius d : ℝ)*Real.log d
  let f (d : ℕ) : ℝ := ∑ x ∈ (Icc 1 (n-2)).filter (fun x => x.Prime ∧ x.Coprime n ∧ d∣n-x), Real.log x
  have hstep : (∑ d ∈ S, w d*f d) - (n:ℝ)*(∑ d ∈ S, w d/d.totient) ≤
      ∑ d ∈ S, |(ArithmeticFunction.moebius d : ℝ)| * Real.log d * |f d - n/d.totient| := by
    rw [mul_sum,← sum_sub_distrib]
    apply sum_le_sum
    intro d _
    calc
      _ = w d*(f d-n/d.totient) := by ring
      _ ≤ |w d*(f d-n/d.totient)| := le_abs_self _
      _ = _ := by simp only [w,abs_mul, abs_of_nonneg (Real.log_natCast_nonneg d)]
  rw [mainTerm_eq_project]
  change (n:ℝ)*(-(∑ d ∈ S, w d/d.totient)) -
    (∑ d ∈ S, |(ArithmeticFunction.moebius d : ℝ)| * Real.log d * |f d-n/d.totient|) ≤ -(∑ d ∈ S,w d*f d)
  linarith

private theorem error_below {δ : ℝ} (hd : 0<δ) :
    ∀ᶠ n : ℕ in atTop, Even n → projectError n ≤ δ*n := by
  obtain ⟨C,_,hC⟩ := weighted_error_log_saving 1
  have ht := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (C/δ)
  filter_upwards [ht,hC,eventually_ge_atTop 2] with n hl hn hn2 he
  have hp : 0<log (n:ℝ) := log_pos (by exact_mod_cast (show 1<n by omega))
  have h : C ≤ log n * δ := (div_le_iff₀ hd).mp hl
  apply le_of_mul_le_mul_right _ hp
  calc
    _ ≤ C*n := by simpa using hn he
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) n)]

/-- Every constant below the mass of the base Euler kernel works throughout
the even tail for the short-divisor sum. -/
theorem eventual_short_above_mass {c : ℝ} (hc : c < ∑' r : ℕ, tailKernel 2 r) :
    ∀ᶠ n : ℕ in atTop, Even n → c*n < shortSum n := by
  let G := ∑' r : ℕ, tailKernel 2 r
  have hg : c<G := hc
  let δ := (G-c)/2
  have hd : 0<δ := by dsimp [δ]; linarith
  have hmain := eventual_above_base_floor (show c+δ<G by dsimp [δ]; linarith)
  filter_upwards [hmain,error_below hd,eventually_gt_atTop 0] with n hm he hn hEven
  have hh := mul_lt_mul_of_pos_right (hm hEven) (by exact_mod_cast hn : (0:ℝ)<n)
  nlinarith [short_lower n,he hEven]

theorem eventual_short_nine_eighths {c : ℝ} (hc : c<9/8) :
    ∀ᶠ n : ℕ in atTop, Even n → c*n < shortSum n :=
  eventual_short_above_mass (hc.trans_le base_kernel_mass_margin)

end OMA.GoldbachMainTerm
#print axioms OMA.GoldbachMainTerm.eventual_short_above_mass
#print axioms OMA.GoldbachMainTerm.eventual_short_nine_eighths
