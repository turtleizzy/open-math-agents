import HBMTranslatedHeckeRadialDilation
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The exact Mellin multiplier of a logarithmic tent has a uniform
quadratic vertical decay estimate, so its inversion is unconditional. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeTentInversion
open Complex MeasureTheory Set HBMTranslatedHeckeTentMellin
  HBMTranslatedHeckeRadialDilation HBMTranslatedHeckeUnitWindow HBMTranslatedHeckeTentCutoff
open scoped Classical

def cap := 4*(2*Real.exp 2+2)

theorem factor_bound (s : ℂ) (lo : 1/2 ≤ s.re) (hi : s.re≤2) :
    ‖factor s‖≤cap/(1+s.im^2) := by
  have a : ‖Complex.exp s‖≤Real.exp 2 := by rw [Complex.norm_exp];exact Real.exp_le_exp.2 hi
  have b : ‖Complex.exp (-s)‖≤Real.exp 2 := by rw [Complex.norm_exp,Complex.neg_re];apply Real.exp_le_exp.2;linarith
  have num : ‖Complex.exp s+Complex.exp (-s)-2‖≤2*Real.exp 2+2 := by
    have h:=norm_sub_le (Complex.exp s+Complex.exp (-s)) (2:ℂ)
    rw [Complex.norm_ofNat] at h;linarith [norm_add_le (Complex.exp s) (Complex.exp (-s))]
  have den : (1+s.im^2)/4≤‖s‖^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    nlinarith [sq_nonneg s.im,mul_nonneg (sub_nonneg.2 lo) (show 0 ≤ s.re+1/2 by linarith)]
  have dp : 0<(1+s.im^2)/4 := by positivity
  rw [factor,norm_div,norm_pow]
  calc
    _ ≤ (2*Real.exp 2+2)/((1+s.im^2)/4) := div_le_div₀ (by positivity) num dp den
    _ = _ := by unfold cap;field_simp [show 1+s.im^2≠0 by positivity]<;>ring

theorem vertical {σ : ℝ} (lo : 1/2≤σ) (hi : σ≤2) : VerticalIntegrable (mellin kernel) σ := by
  let z (y : ℝ) : ℂ:=σ+y*I
  have nz (y : ℝ) : z y≠0 := by
    intro h;have e:=congrArg Complex.re h;dsimp [z] at e;simp at e;linarith
  have cont : Continuous (fun y => factor (z y)) := by
    unfold factor z
    fun_prop (disch := exact fun y => pow_ne_zero 2 (nz y))
  have eq (y : ℝ) : mellin kernel (z y)=factor (z y) := HBMTranslatedHeckeTentMellin.exact _ (nz y)
  have h : Integrable (fun y => factor (z y)) := by
    apply (integrable_inv_one_add_sq.const_mul cap).mono' cont.aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro y
    simpa [z,div_eq_mul_inv] using factor_bound (z y) (by simpa [z] using lo) (by simpa [z] using hi)
  exact h.congr (Filter.Eventually.of_forall (fun y => (eq y).symm))

theorem inversion {σ x : ℝ} (lo : 1/2≤σ) (hi : σ≤2) (xp : 0<x) :
    mellinInv σ (mellin kernel) x=kernel x := by
  apply mellinInv_mellin_eq σ kernel xp (kernel_converges _) (vertical lo hi)
  exact Complex.continuous_ofReal.continuousAt.comp (tent_lip.continuous.continuousAt.comp
    (Real.continuousAt_log xp.ne'))

#print axioms factor_bound
#print axioms inversion
end ThreeCubesResearch.HBMTranslatedHeckeTentInversion
