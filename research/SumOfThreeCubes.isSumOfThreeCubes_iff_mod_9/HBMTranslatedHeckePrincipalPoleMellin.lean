import HBMTranslatedHeckePrincipalClassVolume
import HBMTranslatedHeckeMellinRegularity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Mellin pole subtraction for a cubic-volume term on the half-line. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckePrincipalPoleMellin
open Complex Set MeasureTheory Filter
open scoped Classical Topology Asymptotics

def tail (M : ℂ) : ℝ→ℂ := (Ioi (1:ℝ)).indicator (fun y => M*(y:ℂ)^3)

theorem local_tail (M : ℂ) : LocallyIntegrable (tail M) := by
  apply LocallyIntegrable.indicator _ measurableSet_Ioi
  apply Continuous.locallyIntegrable;fun_prop

theorem tail_mellin (M s : ℂ) (hs : s.re < -3) :
    MellinConvergent (tail M) s ∧ mellin (tail M) s= -M/(s+3) := by
  let f (y : ℝ) := (y:ℂ)^(s-1) • tail M y
  let g (y : ℝ) := M*(y:ℂ)^(s+2)
  have ls : (s+2).re < -1 := by simp;linarith
  have eq : (Ioi (0:ℝ)).indicator f=(Ioi (1:ℝ)).indicator g := by
    funext y;by_cases p : 1<y
    · have y0 : 0<y := by linarith
      have yn : (y:ℂ)≠0 := ofReal_ne_zero.2 y0.ne'
      rw [indicator_of_mem (show y∈Ioi 0 from y0),indicator_of_mem (show y∈Ioi 1 from p)]
      dsimp only [f,g,tail];rw [indicator_of_mem (show y∈Ioi 1 from p),smul_eq_mul]
      have e : (y:ℂ)^(s-1)*(y:ℂ)^3=(y:ℂ)^(s+2) := by
        rw [←Complex.cpow_natCast (y:ℂ) 3,←Complex.cpow_add _ _ yn]
        congr 1;ring
      linear_combination M*e
    · rw [indicator_of_notMem (show y∉Ioi 1 from p)]
      by_cases h : 0<y
      · rw [indicator_of_mem (show y∈Ioi 0 from h)];dsimp only [f,tail];rw [indicator_of_notMem (show y∉Ioi 1 from p),smul_zero]
      · rw [indicator_of_notMem (show y∉Ioi 0 from h)]
  have ig : IntegrableOn g (Ioi 1) := (integrableOn_Ioi_cpow_of_lt ls zero_lt_one).const_mul M
  constructor
  · change IntegrableOn f (Ioi 0)
    rw [←integrable_indicator_iff measurableSet_Ioi,eq,integrable_indicator_iff measurableSet_Ioi];exact ig
  · change (∫ y in Ioi (0:ℝ),f y)=_
    rw [←integral_indicator measurableSet_Ioi,eq,integral_indicator measurableSet_Ioi]
    dsimp only [g];rw [MeasureTheory.integral_const_mul,integral_Ioi_cpow_of_lt ls zero_lt_one,ofReal_one,one_cpow]
    ring_nf

def remainder (F : ℝ→ℂ) (M : ℂ) (y : ℝ) := F y-tail M y

theorem regular {F : ℝ→ℂ} {M : ℂ} (localF : LocallyIntegrableOn F (Ioi 0))
    {C u : ℝ} (up : 0<u) (small : ∀ y : ℝ,0<y → y≤u → F y=0)
    (err : ∀ y : ℝ,1≤y → ‖F y-M*(y:ℂ)^3‖≤C*y^2) (s : ℂ) (hs : s.re < -2) :
    MellinConvergent (remainder F M) s ∧ DifferentiableAt ℂ (mellin (remainder F M)) s := by
  let G:=remainder F M
  have loc : LocallyIntegrableOn G (Ioi 0) := localF.sub ((local_tail M).locallyIntegrableOn _)
  have high : G=O[atTop] (fun y : ℝ => y^(2:ℝ)) := by
    apply Asymptotics.IsBigO.of_bound C
    filter_upwards [eventually_ge_atTop (2:ℝ)] with y hy
    rw [show (2:ℝ)=((2:ℕ):ℝ) from rfl,Real.rpow_natCast,Real.norm_of_nonneg (sq_nonneg y)]
    dsimp only [G,remainder,tail];rw [indicator_of_mem (show y∈Ioi 1 by change 1<y;linarith)]
    exact err y (by linarith)
  have low (b : ℝ) : G=O[𝓝[>] 0] (fun y : ℝ => y^b) := by
    apply Asymptotics.IsBigO.of_bound 0
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds up),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ)<1))] with y yp yu y1
    dsimp only [G,remainder,tail];rw [indicator_of_notMem (show y∉Ioi 1 by exact not_lt_of_ge y1.le),small y yp yu.le];simp
  constructor
  · apply mellinConvergent_of_isBigO_rpow (a:= -2) (b:=s.re-1) loc _ hs (low _) (by linarith)
    simpa using high
  · apply mellin_differentiableAt_of_isBigO_rpow (a:= -2) (b:=s.re-1) loc _ hs (low _) (by linarith)
    simpa using high

theorem add_back (F : ℝ→ℂ) (M s : ℂ) (hs : s.re < -3) (hc : MellinConvergent (remainder F M) s) :
    mellin F s=mellin (remainder F M) s-M/(s+3) := by
  obtain ⟨tc,tm⟩:=tail_mellin M s hs
  have e (y : ℝ) : (y:ℂ)^(s-1) • F y=(y:ℂ)^(s-1) • remainder F M y+(y:ℂ)^(s-1) • tail M y := by
    rw [←smul_add,remainder,sub_add_cancel]
  unfold mellin;simp only [e];rw [integral_add hc tc]
  change mellin (remainder F M) s+mellin (tail M) s=mellin (remainder F M) s-M/(s+3)
  rw [tm];ring

#print axioms tail_mellin
#print axioms regular
#print axioms add_back
end ThreeCubesResearch.HBMTranslatedHeckePrincipalPoleMellin
