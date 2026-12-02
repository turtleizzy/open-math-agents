import HBMTranslatedHeckeTentMellin
import HBMTranslatedHeckeWeight

/-! The logarithmic radius of an integral ideal translates to a positive
Mellin dilation with exactly its ideal norm Dirichlet coefficient. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeRadialDilation
open NumberField MeasureTheory HBMTranslatedClassRepresentatives HBMTranslatedIdealCounting
  HBMTranslatedHeckeUnitWindow HBMTranslatedHeckeTentCutoff HBMTranslatedHeckeTentMellin
  HBMTranslatedHeckeRadialNorm HBMTranslatedHeckeRadialUnfold HBMTranslatedHeckeRadialContinuity
  Finset Set Asymptotics Filter
open scoped Classical Topology nonZeroDivisors Asymptotics
variable {K : Type*} [Field K] [NumberField K] (J : NZ K)

theorem kernel_converges (s : ℂ) : MellinConvergent kernel s := by
  have cont : ContinuousOn kernel (Ioi 0) := by
    intro y yp
    exact (Complex.continuous_ofReal.continuousAt.comp (tent_lip.continuous.continuousAt.comp
      (Real.continuousAt_log (show y≠0 from ne_of_gt yp)))).continuousWithinAt
  apply mellinConvergent_of_isBigO_rpow (a:=s.re+1) (b:=s.re-1)
    (cont.locallyIntegrableOn measurableSet_Ioi) _ (by linarith) _ (by linarith)
  · apply Asymptotics.IsBigO.of_bound 0
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with y hy
    have l := Real.log_le_log (Real.exp_pos _) hy
    rw [Real.log_exp] at l
    have z : tent (Real.log y)=0 := max_eq_left (by linarith [le_abs_self (Real.log y)])
    simp [kernel,z]
  · apply Asymptotics.IsBigO.of_bound 0
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (Real.exp_pos (-1)))] with y yp hy
    have l := Real.log_le_log (show 0<y from yp) hy.le
    rw [Real.log_exp] at l
    have z : tent (Real.log y)=0 := max_eq_left (by linarith [neg_le_abs (Real.log y)])
    simp [kernel,z]

def size (I : NZ K) : ℝ := (norm K J:ℝ)*norm K I

def scale (I : NZ K) := Real.exp (-(Real.log (size J I)*(Module.finrank ℚ K:ℝ)⁻¹))

theorem size_pos (I : NZ K) : 0<size J I :=
  mul_pos (by exact_mod_cast positive J) (by exact_mod_cast positive I)

theorem scale_pos (I : NZ K) : 0<scale J I := Real.exp_pos _

theorem translate (I : NZ K) {Y : ℝ} (yp : 0<Y) :
    kernel (scale J I*Y)=(radial (J:=J) Y I:ℂ) := by
  rw [kernel,Real.log_mul (scale_pos J I).ne' yp.ne',scale,Real.log_exp,radial]
  unfold tent
  rw [show -(Real.log (size J I)*(Module.finrank ℚ K:ℝ)⁻¹)+Real.log Y=
    -(Real.log ((norm K J:ℝ)*norm K I)*(Module.finrank ℚ K:ℝ)⁻¹-Real.log Y) by dsimp [size];ring,abs_neg]

theorem cpow (I : NZ K) (s : ℂ) :
    (scale J I:ℂ)^((Module.finrank ℚ K:ℂ)*s)=(size J I:ℂ)^(-s) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 (scale_pos J I).ne'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 (size_pos J I).ne'),
      ←Complex.ofReal_log (scale_pos J I).le,←Complex.ofReal_log (size_pos J I).le,
      scale,Real.log_exp]
  apply congrArg Complex.exp
  push_cast
  have dp : (Module.finrank ℚ K:ℂ)≠0 := Nat.cast_ne_zero.2 (Module.finrank_pos (R:=ℚ) (M:=K)).ne'
  field_simp

theorem rpow (I : NZ K) (σ : ℝ) :
    (scale J I)^((Module.finrank ℚ K:ℝ)*σ)=(size J I)^(-σ) := by
  rw [Real.rpow_def_of_pos (scale_pos J I),Real.rpow_def_of_pos (size_pos J I),scale,Real.log_exp]
  apply congrArg Real.exp
  have dp : (Module.finrank ℚ K:ℝ)≠0 := Nat.cast_ne_zero.2 (Module.finrank_pos (R:=ℚ) (M:=K)).ne'
  field_simp

#print axioms kernel_converges
#print axioms translate
#print axioms cpow
end ThreeCubesResearch.HBMTranslatedHeckeRadialDilation
