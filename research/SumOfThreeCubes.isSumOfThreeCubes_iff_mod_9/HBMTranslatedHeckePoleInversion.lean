import HBMTranslatedHeckePoleRamp

/-! Exact evaluation of the pole integral on the right Perron line
for every shrinking ramp. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckePoleInversion
open Complex Set MeasureTheory Filter HBMTranslatedHeckeSharpWeight HBMTranslatedHeckePoleRamp
  HBMTranslatedHeckePerronTest HBMTranslatedHeckeTentInversion HBMTranslatedHeckeSmoothedPerron
open scoped Classical
theorem inversion {b X σ : ℝ} (bp : 0<b) (b1 : b≤1) (x1 : 1≤X) (sp : 1<σ) (sh : σ≤2) :
    ((1/(2*Real.pi):ℝ):ℂ)*(∫ y : ℝ,(line σ y-1)⁻¹*((X:ℂ)^(line σ y)*factor b (line σ y))) =
      ((b*((1+b/2)*X-1):ℝ):ℂ) := by
  let G:=primitive b
  let T:=test b bp b1
  have xp:=zero_lt_one.trans_le x1
  have cs : MellinConvergent G (σ:ℂ) := (HBMTranslatedHeckePoleRamp.transform bp (σ:ℂ) sp).1
  have cin : ContinuousAt G X⁻¹ := by
    change ContinuousAt (fun x : ℝ => single (1+b) x-single 1 x) X⁻¹
    simp only [single,HBMTranslatedHeckeRampMellin.ramp,Complex.cpow_neg_one,smul_eq_mul]
    fun_prop (disch := exact Complex.ofReal_ne_zero.2 (inv_ne_zero xp.ne'))
  have src:=vertical T (show 1/2≤σ by linarith) sh
  have vert : VerticalIntegrable (mellin G) σ := by
    let mf (y : ℝ):=T.multiplier (line σ y)/(line σ y-1)
    have cont : Continuous mf := by
      apply continuous_iff_continuousAt.2;intro y
      have re : (line σ y).re=σ := by simp [line]
      have nz : line σ y-1≠0 := sub_ne_zero.2 (fun e => by rw [e,Complex.one_re] at re;linarith)
      exact ((T.regular _ (by rw [re];linarith)).continuousAt.comp (f:=fun v => line σ v) (by unfold line;fun_prop)).div
        (by unfold line;fun_prop) nz
    have integ : Integrable mf := by
      apply (src.norm.const_mul ((σ-1)⁻¹)).mono' cont.aestronglyMeasurable
      apply Eventually.of_forall;intro y
      have re : (line σ y).re=σ := by simp [line]
      have lo : σ-1≤‖line σ y-1‖ := by have:=Complex.re_le_norm (line σ y-1);simpa [line] using this
      change ‖T.multiplier (line σ y)/(line σ y-1)‖≤(σ-1)⁻¹*‖mellin T.weight (line σ y)‖
      rw [T.exact_mellin _ (by rw [re];linarith),norm_div,div_eq_mul_inv,mul_comm]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ (sub_pos.2 sp) lo) (norm_nonneg _)
    apply integ.congr
    apply Eventually.of_forall;intro y
    change T.multiplier (line σ y)/(line σ y-1)=mellin G (line σ y)
    exact (HBMTranslatedHeckePoleRamp.transform bp _ (by simp [line];exact sp)).2.symm
  have inv:=mellinInv_mellin_eq σ G (inv_pos.2 xp) cs vert cin
  rw [←value bp.le x1]
  change _=G X⁻¹
  rw [←inv,mellinInv,Complex.real_smul]
  congr 1
  apply integral_congr_ae;filter_upwards with y
  change (line σ y-1)⁻¹*((X:ℂ)^line σ y*factor b (line σ y))=
    ((X⁻¹:ℝ):ℂ)^(-line σ y)*mellin G (line σ y)
  rw [(HBMTranslatedHeckePoleRamp.transform bp _ (by simp [line];exact sp)).2,Complex.ofReal_inv,
    Complex.inv_cpow_ofReal_nonneg xp.le,Complex.cpow_neg,inv_inv]
  ring

#print axioms inversion
end ThreeCubesResearch.HBMTranslatedHeckePoleInversion
