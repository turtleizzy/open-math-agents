import HBMTranslatedHeckePerronTest
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The Mellin transform of the truncated affine ramp, from explicit
power integrals. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeRampMellin
open Complex MeasureTheory Set Filter intervalIntegral
open scoped Interval Classical

def ramp (b x : ℝ) : ℂ := ((max 0 (b-x):ℝ):ℂ)

theorem integral (b : ℝ) (bp : 0<b) (s : ℂ) (sp : 0<s.re) :
    MellinConvergent (ramp b) s ∧ mellin (ramp b) s=(b:ℂ)^(s+1)/(s*(s+1)) := by
  let F (x : ℝ) := (x:ℂ)^(s-1)*ramp b x
  let G (x : ℝ) := (b:ℂ)*(x:ℂ)^(s-1)-(x:ℂ)^s
  have me : -1<(s-1).re := by simp;linarith
  have se : -1<s.re := by linarith
  have ii : IntervalIntegrable G volume 0 b :=
    ((intervalIntegrable_cpow' me).const_mul (b:ℂ)).sub (intervalIntegrable_cpow' se)
  have id : (Ioi 0).indicator F=(Ioc 0 b).indicator G := by
    funext x
    by_cases xp : 0<x
    · rw [indicator_of_mem (show x∈Ioi 0 from xp)]
      by_cases xb : x≤b
      · rw [indicator_of_mem (show x∈Ioc 0 b from ⟨xp,xb⟩)]
        have x0 : (x:ℂ)≠0 := Complex.ofReal_ne_zero.2 xp.ne'
        have pe : (x:ℂ)^(s-1)*(x:ℂ)=(x:ℂ)^s := by
          calc
            _ = (x:ℂ)^(s-1)*(x:ℂ)^((1:ℂ)) := by rw [Complex.cpow_one]
            _ = _ := by rw [←Complex.cpow_add _ _ x0,sub_add_cancel]
        dsimp only [F,G,ramp]
        rw [max_eq_right (sub_nonneg.2 xb),Complex.ofReal_sub,mul_sub,pe];ring
      · rw [indicator_of_notMem (show x∉Ioc 0 b from fun h => xb h.2)]
        simp [F,ramp,max_eq_left (sub_nonpos.2 (le_of_not_ge xb))]
    · rw [indicator_of_notMem (show x∉Ioi 0 from xp),indicator_of_notMem (show x∉Ioc 0 b from fun h => xp h.1)]
  have iz : IntegrableOn F (Ioi 0) := by
    rw [←integrable_indicator_iff measurableSet_Ioi,id,integrable_indicator_iff measurableSet_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le bp.le).1 ii
  refine ⟨iz,?_⟩
  change (∫ x in Ioi (0:ℝ),F x)=_
  rw [←MeasureTheory.integral_indicator measurableSet_Ioi,id,MeasureTheory.integral_indicator measurableSet_Ioc,
    ←intervalIntegral.integral_of_le bp.le]
  have sn : s≠0 := by intro h;rw [h,Complex.zero_re] at sp;linarith
  have s1 : s+1≠0 := by intro h;have z:=congrArg Complex.re h;simp at z;linarith
  have b0 : (b:ℂ)≠0 := ofReal_ne_zero.2 bp.ne'
  rw [show (∫ x in 0..b,G x)=(b:ℂ)*(∫ x : ℝ in 0..b,(x:ℂ)^(s-1))-(∫ x : ℝ in 0..b,(x:ℂ)^s) by
      dsimp only [G];rw [intervalIntegral.integral_sub ((intervalIntegrable_cpow' me).const_mul _) (intervalIntegrable_cpow' se),
        intervalIntegral.integral_const_mul],
    integral_cpow (.inl me),integral_cpow (.inl se),sub_add_cancel,Complex.ofReal_zero,
    Complex.zero_cpow sn,Complex.zero_cpow s1,sub_zero,sub_zero,Complex.cpow_add _ _ b0,Complex.cpow_one]
  field_simp;ring

#print axioms integral
end ThreeCubesResearch.HBMTranslatedHeckeRampMellin
