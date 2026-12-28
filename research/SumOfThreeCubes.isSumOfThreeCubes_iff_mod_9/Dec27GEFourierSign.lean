import Mathlib.Analysis.Fourier.Inversion

/-!
A one-sided sign obstruction for radial Fourier profiles.

The argument requires integrability of the profile. No integrability assumption
on its transform is used. The first theorem with a vanishing Gaussian average
also allows a singular profile at the origin.
-/

namespace ThreeCubes.GE

open Filter MeasureTheory Complex Module Real
open scoped Topology FourierTransform RealInnerProductSpace

variable {f : ℝ → ℂ}

noncomputable def damp (c x : ℝ) : ℝ := Real.exp (- c⁻¹ * ‖x‖ ^ 2)

lemma damp_pos (c x : ℝ) : 0 < damp c x := Real.exp_pos _

lemma damp_mono {b c : ℝ} (hb : 0 < b) (h : b ≤ c) (x : ℝ) : damp b x ≤ damp c x :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (inv_anti₀ hb h)) (sq_nonneg _))

lemma damp_coe (c x : ℝ) :
    (damp c x : ℂ) = cexp (-(c : ℂ)⁻¹ * ‖x‖ ^ 2) := by
  simp only [damp, ofReal_exp, ofReal_mul, ofReal_neg, ofReal_inv, ofReal_pow]

lemma damp_integrable {c : ℝ} (hc : 0 < c) : Integrable (fun x ↦ (damp c x : ℂ)) := by
  simp_rw [damp_coe]
  have hp : 0 < ((c : ℂ)⁻¹).re := by simpa
  simpa using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hp 0 (0 : ℝ)

lemma ft_cont (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hf

lemma damp_mul_integrable (hf : Integrable f) {c : ℝ} (hc : 0 < c) :
    Integrable (fun x ↦ (damp c x : ℂ) * 𝓕 f x) := by
  apply (damp_integrable hc).mul_bdd (c := ∫ x, ‖f x‖) (ft_cont hf).aestronglyMeasurable
  exact ae_of_all _ (VectorFourier.norm_fourierIntegral_le_integral_norm
    Real.fourierChar volume (innerₗ ℝ) f)

lemma damp_re_integrable (hf : Integrable f) {c : ℝ} (hc : 0 < c) :
    Integrable (fun x ↦ damp c x * (𝓕 f x).re) := by
  simpa using (damp_mul_integrable hf hc).re

/-- The Gaussian means on the frequency side recover the value at zero. -/
lemma damp_re_tendsto (hf : Integrable f) (hc : ContinuousAt f 0) :
    Tendsto (fun c ↦ ∫ x, damp c x * (𝓕 f x).re) atTop (𝓝 (f 0).re) := by
  have hm : Tendsto (fun c ↦ ∫ x, (damp c x : ℂ) * 𝓕 f x)
      atTop (𝓝 (f 0)) := by
    apply (Real.tendsto_integral_gaussian_smul' hf hc).congr'
    filter_upwards [Ioi_mem_atTop 0] with c (hc' : 0 < c)
    have he : (∫ x, 𝓕 (fun x ↦ (damp c x : ℂ)) x • f x) =
        ∫ x, (damp c x : ℂ) * 𝓕 f x := by
      simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
        Real.continuous_fourierChar continuous_inner (damp_integrable hc') hf
    rw [← he]
    congr with x
    simp_rw [damp_coe]
    have hp : 0 < ((c : ℂ)⁻¹).re := by simpa
    rw [fourier_gaussian_innerProductSpace hp]
    simp [mul_assoc, mul_comm]
  apply (Complex.continuous_re.continuousAt.tendsto.comp hm).congr'
  filter_upwards [Ioi_mem_atTop 0] with c (hc' : 0 < c)
  simpa using (integral_re (damp_mul_integrable hf hc')).symm

/-- A nonnegative real transform and vanishing Gaussian mean force pointwise
vanishing, even if the original integrable function has a singularity. -/
theorem fourier_re_zero_of_damp (hf : Integrable f) (hs : ∀ x, 0 ≤ (𝓕 f x).re)
    (hm : Tendsto (fun c ↦ ∫ x, damp c x * (𝓕 f x).re) atTop (𝓝 0)) :
    ∀ x, (𝓕 f x).re = 0 := by
  have hp : 0 ≤ (fun x ↦ damp 1 x * (𝓕 f x).re) :=
    fun x ↦ mul_nonneg (damp_pos _ _).le (hs x)
  have hi := damp_re_integrable hf zero_lt_one
  have hz : ∫ x, damp 1 x * (𝓕 f x).re = 0 := by
    apply le_antisymm _ (integral_nonneg hp)
    apply ge_of_tendsto hm
    filter_upwards [Ici_mem_atTop 1] with c (hc : 1 ≤ c)
    apply integral_mono hi (damp_re_integrable hf (zero_lt_one.trans_le hc))
    exact fun x ↦ mul_le_mul_of_nonneg_right (damp_mono zero_lt_one hc x) (hs x)
  have he := (integral_eq_zero_iff_of_nonneg hp hi).mp hz
  have hd : Continuous (damp 1) := by unfold damp; fun_prop
  have he' := Measure.eq_of_ae_eq he (hd.mul (Complex.continuous_re.comp (ft_cont hf)))
    continuous_const
  intro x
  exact (mul_eq_zero.mp (congrFun he' x)).resolve_left (damp_pos _ _).ne'

theorem fourier_re_zero (hf : Integrable f) (hc : ContinuousAt f 0) (h0 : (f 0).re = 0)
    (hs : ∀ x, 0 ≤ (𝓕 f x).re) : ∀ x, (𝓕 f x).re = 0 :=
  fourier_re_zero_of_damp hf hs (by simpa [h0] using damp_re_tendsto hf hc)

#print axioms fourier_re_zero_of_damp
#print axioms fourier_re_zero

end ThreeCubes.GE
