import HBMTranslatedHeckeTentMellin
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet

/-! A rigorous interchange of the Mellin integral with a countable
superposition of dilated kernels, with its exact absolute majorant. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeMellinDilation
open Complex MeasureTheory Set
open scoped Classical Topology

def mass (f : ℝ→ℂ) (s : ℂ) : ℝ := ∫ t in Ioi (0:ℝ),t^(s.re-1)*‖f t‖

theorem absolute (f : ℝ→ℂ) (s a : ℂ) {c : ℝ} (pc : 0<c) :
    (∫ t : ℝ in Ioi 0,‖(t:ℂ)^(s-1)*(a*f (c*t))‖)=
        (‖a‖*c^(-s.re))*mass f s := by
  let g (t : ℝ) := t^(s.re-1)*‖f t‖
  have eq : EqOn (fun t : ℝ => ‖(t:ℂ)^(s-1)*(a*f (c*t))‖)
      (fun t => (‖a‖*c^(1-s.re))*g (c*t)) (Ioi 0) := by
    intro t pt
    have tp : 0<t := pt
    dsimp only
    rw [norm_mul,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos tp,Complex.sub_re,Complex.one_re]
    change _=(_*c^(1-s.re))*((c*t)^(s.re-1)*_)
    rw [Real.mul_rpow pc.le tp.le]
    have cancel : c^(1-s.re)*c^(s.re-1)=1 := by rw [←Real.rpow_add pc,show 1-s.re+(s.re-1)=0 by ring,Real.rpow_zero]
    linear_combination -‖a‖*t^(s.re-1)*‖f (c*t)‖*(cancel)
  rw [setIntegral_congr_fun measurableSet_Ioi eq,integral_const_mul,
    integral_comp_mul_left_Ioi g 0 pc,mul_zero,smul_eq_mul]
  have ex : c^(1-s.re)*c⁻¹=c^(-s.re) := by
    rw [←Real.rpow_neg_one,←Real.rpow_add pc];congr 1;ring
  change _=(_*c^(-s.re))*(∫ x in Ioi (0:ℝ),g x)
  rw [←ex];ring

theorem interchange {ι : Type*} [Countable ι] (f F : ℝ→ℂ) (s : ℂ) (a : ι→ℂ) (c : ι→ℝ)
    (pos : ∀ i,0<c i) (conv : MellinConvergent f s)
    (repr : ∀ t,0<t → HasSum (fun i => a i*f (c i*t)) (F t))
    (ab : Summable (fun i => ‖a i‖*(c i)^(-s.re))) :
    HasSum (fun i => a i*(c i:ℂ)^(-s)*mellin f s) (mellin F s) := by
  let G (i : ι) (t : ℝ) := (t:ℂ)^(s-1)*(a i*f (c i*t))
  have ig (i : ι) : IntegrableOn (G i) (Ioi 0) := by
    exact (MellinConvergent.comp_mul_left (s:=s) (f:=f) (pos i)).2 conv |>.const_smul (a i)
  have sm : Summable (fun i => ∫ t in Ioi (0:ℝ),‖G i t‖) := by
    simpa only [G,absolute _ _ _ (pos _)] using ab.mul_right (mass f s)
  have h := hasSum_integral_of_summable_integral_norm ig sm
  have val (i : ι) : (∫ x in Ioi (0:ℝ),G i x)=a i*(c i:ℂ)^(-s)*mellin f s := by
    calc
      _ = a i * mellin (fun t => f (c i*t)) s := by
        rw [mellin,←integral_const_mul]
        apply setIntegral_congr_fun measurableSet_Ioi;intro t _
        change _=_*(_*_);unfold G;ring
      _ = _ := by rw [mellin_comp_mul_left _ _ (pos i),smul_eq_mul,mul_assoc]
  rw [show (fun i => ∫ t in Ioi (0:ℝ),G i t)=(fun i => a i*(c i:ℂ)^(-s)*mellin f s) from funext val] at h
  have endval : (∫ t in Ioi (0:ℝ),∑' i,G i t)=mellin F s := by
    rw [mellin]
    apply setIntegral_congr_fun measurableSet_Ioi;intro t pt
    exact ((repr t pt).mul_left ((t:ℂ)^(s-1))).tsum_eq
  rw [endval] at h;exact h

#print axioms interchange
end ThreeCubesResearch.HBMTranslatedHeckeMellinDilation
