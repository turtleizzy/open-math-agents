import HBMTranslatedHeckeStripBounds

/-! A uniform bound for the Mellin transform of any quadratic
remainder vanishing below the common norm-annulus cutoff. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeMellinStripKernel
open Complex Set MeasureTheory
open scoped Classical
theorem bound (F : ℝ→ℂ) {B : ℝ} (bp : 0≤B)
    (zero : ∀ Y : ℝ,0<Y → Y≤Real.exp (-1) → F Y=0)
    (h : ∀ Y : ℝ,0<Y → ‖F Y‖≤B*Y^2) (s : ℂ) (lo : 3/4 ≤ s.re) (hi : s.re≤2) :
    ‖mellin F (-3*s)‖≤B*(4*Real.exp 4) := by
  let p := -3*s.re+1
  let k := Real.exp (-1)
  have kp : 0<k := Real.exp_pos _
  have pp : p < -1 := by dsimp [p];linarith
  let f (Y : ℝ) := (Y:ℂ)^(-3*s-1)*F Y
  have trim : (∫ Y in Ioi (0:ℝ),f Y)=(∫ Y in Ioi k,f Y) :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (Ioi_subset_Ioi kp.le) (by
      intro Y y
      have z := zero Y (show 0<Y from y.1) (le_of_not_gt (show ¬k<Y from y.2))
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
    change ‖(Y:ℂ)^(-3*s-1)*F Y‖≤_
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


#print axioms bound
end ThreeCubesResearch.HBMTranslatedHeckeMellinStripKernel
