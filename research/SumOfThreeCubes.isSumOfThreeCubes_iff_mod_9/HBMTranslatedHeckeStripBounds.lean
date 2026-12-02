import HBMTranslatedHeckeGlobalContinuation
import HBMTranslatedHeckeAllScaleBound
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Explicit vertical-strip majorants for the Mellin transform and the
inverse of its log-tent multiplier. The constants are uniform in the
imaginary part and in the finite residue character. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeStripBounds
open NumberField Complex Set MeasureTheory HBMTranslatedIdealCounting HBMTranslatedHeckeRadialContinuity
  HBMTranslatedHeckeTentMellin HBMTranslatedHeckeClassContinuation
open scoped Classical nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]

theorem mellin_bound (J : NZ K) (a : NZ K→ℂ) {B : ℝ} (bp : 0≤B)
    (h : ∀ Y : ℝ,0<Y → ‖count J a Y‖≤B*Y^2) (s : ℂ) (lo : 3/4 ≤ s.re) (hi : s.re≤2) :
    ‖mellin (count J a) (-3*s)‖≤B*(4*Real.exp 4) := by
  let p := -3*s.re+1
  let k := Real.exp (-1)
  have kp : 0<k := Real.exp_pos _
  have pp : p < -1 := by dsimp [p];linarith
  let f (Y : ℝ) := (Y:ℂ)^(-3*s-1)*count J a Y
  have trim : (∫ Y in Ioi (0:ℝ),f Y)=(∫ Y in Ioi k,f Y) :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (Ioi_subset_Ioi kp.le) (by
      intro Y y
      have z := at_zero J a (show 0<Y from y.1) (le_of_not_gt (show ¬k<Y from y.2))
      simp [f,z])
  change ‖∫ Y in Ioi (0:ℝ),f Y‖≤_
  rw [trim]
  have ig : IntegrableOn (fun Y : ℝ => B*Y^p) (Ioi k) :=
    (integrableOn_Ioi_rpow_of_lt pp kp).const_mul B
  have est : ‖∫ Y in Ioi k,f Y‖≤∫ Y in Ioi k,B*Y^p := by
    apply norm_integral_le_of_norm_le ig
    apply (ae_restrict_iff' measurableSet_Ioi).2
    filter_upwards with Y y
    have yp := kp.trans (show k<Y from y)
    change ‖(Y:ℂ)^(-3*s-1)*count J a Y‖≤_
    rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos yp,Complex.sub_re,Complex.one_re]
    have ex : (-3*s).re= -3*s.re := by simp
    rw [ex]
    calc
      _ ≤ Y^(-3*s.re-1)*(B*Y^2) := mul_le_mul_of_nonneg_left (h Y yp) (Real.rpow_nonneg yp.le _)
      _ = _ := by
        rw [show Y^2=Y^(2:ℝ) by norm_num,←mul_left_comm B,←Real.rpow_add yp]
        congr 2;dsimp [p];ring
  apply est.trans
  rw [integral_const_mul,integral_Ioi_rpow_of_lt pp kp]
  apply mul_le_mul_of_nonneg_left _ bp
  rw [show -(k^(p+1))/(p+1)=k^(p+1)/(-(p+1)) by rw [div_neg,neg_div],show k=Real.exp (-1) from rfl,←Real.exp_mul]
  apply (div_le_iff₀ (by linarith : 0 < -(p+1))).2
  have ex : Real.exp (-1*(p+1))≤Real.exp 4 := Real.exp_le_exp.2 (by dsimp [p];linarith)
  have gap : 1/4≤ -(p+1) := by dsimp [p];linarith
  nlinarith [Real.exp_pos 4, mul_nonneg (Real.exp_pos 4).le (sub_nonneg.2 gap)]

theorem multiplier_bound (z : ℂ) (hz : z.re≤ -2) :
    1≤4*‖factor z‖*‖z‖^2 := by
  have nz : z≠0 := by intro h;rw [h,Complex.zero_re] at hz;linarith
  have nr : ‖z‖≠0 := norm_ne_zero_iff.2 nz
  have ez : ‖Complex.exp z‖≤1/2 := by
    rw [Complex.norm_exp]
    have h : Real.exp z.re≤Real.exp (-2) := Real.exp_le_exp.2 hz
    rw [Real.exp_neg] at h
    apply h.trans
    rw [←one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    linarith [Real.add_one_le_exp 2]
  have big : 1≤‖Complex.exp (-z)‖ := by
    rw [Complex.norm_exp,Complex.neg_re,Real.one_le_exp_iff];linarith
  have delta : 1/2≤‖Complex.exp z-1‖ := by
    have b := norm_sub_norm_le (1:ℂ) (Complex.exp z)
    rw [norm_one,norm_sub_rev] at b;linarith
  have id : Complex.exp z+Complex.exp (-z)-2=Complex.exp (-z)*(Complex.exp z-1)^2 := by
    rw [Complex.exp_neg];field_simp [Complex.exp_ne_zero];ring
  rw [factor,norm_div,norm_pow,id,norm_mul,norm_pow]
  field_simp [nr]
  nlinarith [sq_nonneg (‖Complex.exp z-1‖-(1/2:ℝ)),mul_nonneg (sub_nonneg.2 big) (sq_nonneg ‖Complex.exp z-1‖)]

#print axioms mellin_bound
#print axioms multiplier_bound
end ThreeCubesResearch.HBMTranslatedHeckeStripBounds
