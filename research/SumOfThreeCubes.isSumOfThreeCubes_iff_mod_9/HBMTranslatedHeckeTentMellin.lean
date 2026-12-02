import HBMTranslatedHeckeMellinRegularity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The Mellin transform of the unit log-tent has an exact elementary
nonzero multiplier at every complex argument with nonzero real part. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeTentMellin
open Complex MeasureTheory Set HBMTranslatedHeckeUnitWindow HBMTranslatedHeckeTentCutoff
open scoped Classical Topology Interval

def kernel (y : ℝ) : ℂ := tent (Real.log y)

def factor (s : ℂ) := (Complex.exp s+Complex.exp (-s)-2)/s^2

theorem scale_exp (x : ℝ) (s : ℂ) :
    (Real.exp x:ℂ)*(Real.exp x:ℂ)^(s-1)=Complex.exp (s*x) := by
  push_cast
  conv_lhs => lhs;rw [←Complex.cpow_one (Complex.exp x)]
  rw [←Complex.cpow_add _ _ (Complex.exp_ne_zero _),show 1+(s-1)=s by ring,
    Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
    Complex.log_exp (by simp [Real.pi_pos]) (by simpa using Real.pi_nonneg),mul_comm]

theorem logarithmic (f : ℝ→ℂ) (s : ℂ) :
    mellin f s=∫ x : ℝ,Complex.exp (s*x)*f (Real.exp x) := by
  have img : Real.exp '' univ=Ioi 0 := by rw [image_univ,Real.range_exp]
  rw [mellin,←img,integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn,MeasureTheory.setIntegral_univ]
  apply integral_congr_ae;filter_upwards with x
  rw [abs_of_pos (Real.exp_pos x)]
  change (Real.exp x:ℂ)*((Real.exp x:ℂ)^(s-1)*f (Real.exp x))=_
  rw [←mul_assoc,scale_exp]

def anti (s a b : ℂ) (x : ℝ) := Complex.exp (s*x)*((a+b*x)/s-b/s^2)

theorem derivative (s a b : ℂ) (hs : s≠0) (x : ℝ) :
    HasDerivAt (anti s a b) (Complex.exp (s*x)*(a+b*x)) x := by
  have dx : HasDerivAt (fun y : ℝ => (y:ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
  have ex : HasDerivAt (fun y : ℝ => Complex.exp (s*y)) (Complex.exp (s*x)*s) x := by
    simpa only [mul_one,Function.comp_def] using (Complex.hasDerivAt_exp (s*x)).comp x (dx.const_mul s)
  have lin := (((dx.const_mul b).const_add a).div_const s).sub_const (b/s^2)
  convert! ex.mul lin using 1
  field_simp [hs];ring

theorem affine (s a b : ℂ) (hs : s≠0) (l r : ℝ) :
    (∫ x in l..r,Complex.exp (s*x)*(a+b*x))=anti s a b r-anti s a b l := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => derivative s a b hs x)
  exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem left (x : ℝ) (h : x∈Icc (-1:ℝ) 0) : (tent x:ℂ)=1+x := by
  rw [tent,abs_of_nonpos h.2,max_eq_right (by linarith [h.1])];push_cast;ring

theorem right (x : ℝ) (h : x∈Icc (0:ℝ) 1) : (tent x:ℂ)=1-x := by
  rw [tent,abs_of_nonneg h.1,max_eq_right (by linarith [h.2])];push_cast;ring

theorem exact (s : ℂ) (hs : s≠0) : mellin kernel s=factor s := by
  rw [logarithmic]
  simp only [kernel,Real.log_exp]
  let f (x : ℝ) := Complex.exp (s*x)*(tent x:ℂ)
  have outside : ∀ x,x∉Ioc (-1:ℝ) 1 → f x=0 := by
    intro x off
    have h : 1≤|x| := by by_contra! hl;exact off ⟨(abs_lt.1 hl).1,(abs_lt.1 hl).2.le⟩
    have z : tent x=0 := max_eq_left (by linarith)
    simp [f,z]
  have cont : Continuous f := by
    exact (by fun_prop : Continuous (fun x : ℝ => Complex.exp (s*x))).mul
      (Complex.continuous_ofReal.comp tent_lip.continuous)
  change (∫ x,f x)=_
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero outside,←intervalIntegral.integral_of_le (by norm_num),
    ←intervalIntegral.integral_add_adjacent_intervals (cont.intervalIntegrable (-1) 0)
      (cont.intervalIntegrable 0 1)]
  have lo : (∫ x in (-1 : ℝ)..0,f x)=(∫ x in (-1:ℝ)..0,Complex.exp (s*x)*(1+1*x)) := by
    apply intervalIntegral.integral_congr;intro x hx
    rw [uIcc_of_le (by norm_num : (-1:ℝ)≤0)] at hx;simpa [f,left x hx]
  have hi : (∫ x in (0 : ℝ)..1,f x)=(∫ x in (0:ℝ)..1,Complex.exp (s*x)*(1+(-1)*x)) := by
    apply intervalIntegral.integral_congr;intro x hx
    rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)] at hx;change Complex.exp (s*x)*(tent x:ℂ)=_;rw [right x hx];ring
  rw [lo,hi,affine s 1 1 hs,affine s 1 (-1) hs]
  simp [anti,factor];ring

theorem nonzero {s : ℂ} (hs : s.re≠0) : factor s≠0 := by
  have sz : s≠0 := by intro eq;apply hs;rw [eq,Complex.zero_re]
  apply div_ne_zero _ (pow_ne_zero _ sz)
  intro z
  have r : Complex.exp s≠0 := Complex.exp_ne_zero _
  rw [Complex.exp_neg] at z
  field_simp [r] at z
  have one : Complex.exp s=1 := by
    apply sub_eq_zero.1
    apply sq_eq_zero_iff.1
    linear_combination z
  apply hs
  apply Real.exp_injective
  simpa only [←Complex.norm_exp,one,norm_one,Real.exp_zero]

#print axioms exact
#print axioms nonzero
end ThreeCubesResearch.HBMTranslatedHeckeTentMellin
