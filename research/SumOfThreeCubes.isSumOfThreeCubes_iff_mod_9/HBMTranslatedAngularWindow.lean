import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! Exact Fourier mass and individual coefficient estimates for the
autocorrelation of an interval. This is the angular triangle window
used in Heath-Brown (2001), §9, and Heath-Brown–Moroz (2002), §7. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedAngularWindow
open MeasureTheory Set Complex AddCircle

def arc (a b : ℝ) : ℝ→ℂ := (Ioc a b).indicator (fun _ => 1)

def coeff (a b : ℝ) (j : ℤ) : ℂ :=
  fourierCoeffOn (show (0:ℝ)<1 by norm_num) (arc a b) j

def weight (δ : ℝ) (j : ℤ) : ℝ := ‖coeff 0 δ j‖^2/δ

theorem restrict_arc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (a0 : 0≤a) (ab : a≤b) (b1 : b≤1) (f : ℝ→E) :
    (∫ x in 0..1,(Ioc a b).indicator f x)=∫ x in a..b,f x := by
  rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le ab,
      integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.2 (Ioc_subset_Ioc a0 b1)]

theorem coeff_formula {a b : ℝ} (a0 : 0≤a) (ab : a≤b) (b1 : b≤1) (j : ℤ) :
    coeff a b j=∫ x in a..b,fourier (-j) (x : AddCircle (1:ℝ)) := by
  rw [coeff,fourierCoeffOn_eq_integral]
  simp only [sub_zero,div_one,one_smul,smul_eq_mul]
  rw [←restrict_arc a0 ab b1]
  congr 1;funext x
  by_cases hx : x∈Ioc a b <;> simp [arc,hx]

theorem memLp_arc (a b : ℝ) : MemLp (arc a b) 2 (volume.restrict (Ioc 0 1)) :=
  memLp_indicator_const _ measurableSet_Ioc _ (Or.inr (measure_ne_top _ _))

theorem mass {δ : ℝ} (dp : 0<δ) (d1 : δ≤1) : HasSum (weight δ) 1 := by
  have h := hasSum_sq_fourierCoeffOn (show (0:ℝ)<1 by norm_num) (memLp_arc 0 δ)
  have eq : (fun x => ‖arc 0 δ x‖^2)=(Ioc 0 δ).indicator (fun _ : ℝ => (1:ℝ)) := by
    funext x;by_cases hx : x∈Ioc 0 δ <;> simp [arc,hx]
  rw [eq,restrict_arc (le_refl 0) dp.le d1,intervalIntegral.integral_const] at h
  have h' : HasSum (fun j : ℤ => ‖coeff 0 δ j‖^2) δ := by simpa [coeff] using h
  change HasSum (fun j : ℤ => ‖coeff 0 δ j‖^2/δ) 1
  simpa [dp.ne'] using h'.div_const δ

theorem coeff_decay {a b : ℝ} (a0 : 0≤a) (ab : a≤b) (b1 : b≤1) {j : ℤ} (jn : j≠0) :
    ‖coeff a b j‖≤1/(Real.pi*|(j:ℝ)|) := by
  rw [coeff_formula a0 ab b1]
  let f (x : ℝ) := fourier (-j) (x:AddCircle (1:ℝ))
  let c : ℂ := -2 * Real.pi * I * j
  have h (x : ℝ) : HasDerivAt (fun y : ℝ => (1/c)*f y) (f x) x :=
    has_antideriv_at_fourier_neg (T:=1) ⟨zero_lt_one⟩ jn x
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=a) (b:=b)
    (fun x _ => h x) (((map_continuous (fourier (-j))).comp (AddCircle.continuous_mk' 1)).intervalIntegrable a b)
  change ‖∫ x in a..b,f x‖≤_
  rw [eq,←mul_sub,norm_mul]
  have hu (x : ℝ) : ‖f x‖=1 := by dsimp only [f];rw [fourier_apply,Circle.norm_coe]
  have df : ‖f b-f a‖≤2 := (norm_sub_le _ _).trans (by rw [hu,hu];norm_num)
  have cb : ‖c‖=2*Real.pi*|(j:ℝ)| := by simp [c,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  calc
    ‖1/c‖*‖f b-f a‖≤‖1/c‖*2 := mul_le_mul_of_nonneg_left df (norm_nonneg _)
    _ = 1/(Real.pi*|(j:ℝ)|) := by rw [norm_div,norm_one,cb];ring

#print axioms coeff_formula
#print axioms mass
#print axioms coeff_decay
end ThreeCubesResearch.HBMTranslatedAngularWindow
