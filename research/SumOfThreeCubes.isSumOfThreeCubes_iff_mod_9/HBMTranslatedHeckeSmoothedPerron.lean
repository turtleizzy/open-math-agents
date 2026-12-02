import HBMTranslatedHeckeVonMangoldt
import HBMTranslatedHeckeWeight
import Mathlib.Analysis.MellinInversion
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Exact smoothed Perron inversion for general Dirichlet coefficients
and for the von Mangoldt coefficients of the actual prime-ideal Euler product. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeSmoothedPerron
open Complex MeasureTheory Filter Set NumberField HBMTranslatedIdealCounting
  HBMTranslatedHeckeAbsolute HBMTranslatedHeckeEuler HBMTranslatedHeckePositivity HBMTranslatedHeckeVonMangoldt
open scoped nonZeroDivisors Classical Topology

def line (σ y : ℝ) : ℂ := σ+y*I

theorem interchange {ι : Type*} [Countable ι] (c : ι→ℂ) (n : ι→ℝ) (np : ∀ i,0<n i)
    (V : ℝ→ℂ) {X σ : ℝ} (xp : 0<X)
    (sum : Summable (fun i => ‖c i‖*(n i)^(-σ)))
    (vint : MellinConvergent V σ) (hint : VerticalIntegrable (mellin V) σ)
    (vc : ∀ x : ℝ,0<x → ContinuousAt V x) :
    HasSum (fun i => c i*V (n i/X))
      (((1/(2*Real.pi):ℝ):ℂ)*∫ y : ℝ,
        (∑' i,c i*(n i:ℂ)^(-line σ y)) * ((X:ℂ)^(line σ y)*mellin V (line σ y))) := by
  let F (i : ι) (y : ℝ) := c i*(n i:ℂ)^(-line σ y)*((X:ℂ)^(line σ y)*mellin V (line σ y))
  let m (i : ι) := ‖c i‖*(n i)^(-σ)*X^σ
  have meas (i : ι) : AEStronglyMeasurable (F i) := by
    have ct : Continuous (fun y : ℝ => c i*(n i:ℂ)^(-line σ y)*(X:ℂ)^(line σ y)) := by
      unfold line
      simp only [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 (np i).ne'),Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 xp.ne')]
      fun_prop
    have hc := ct.aestronglyMeasurable.mul hint.1
    simpa only [F,line,Pi.mul_def,mul_assoc] using hc
  have norms (i : ι) (y : ℝ) : ‖F i y‖=m i*‖mellin V (line σ y)‖ := by
    unfold F m
    simp only [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos (np i),Complex.norm_cpow_eq_rpow_re_of_pos xp,
      Complex.neg_re]
    rw [show (line σ y).re=σ by simp [line]];ring
  have ig (i : ι) : Integrable (F i) := by
    apply (hint.norm.const_mul (m i)).mono' (meas i)
    exact Eventually.of_forall (fun y => (norms i y).le)
  have sm : Summable (fun i => ∫ y,‖F i y‖) := by
    simp_rw [norms,integral_const_mul]
    exact (sum.mul_right (X^σ)).mul_right _
  have hh := (hasSum_integral_of_summable_integral_norm ig sm).mul_left ((1/(2*Real.pi):ℝ):ℂ)
  have each (i : ι) : ((1/(2*Real.pi):ℝ):ℂ)*(∫ y,F i y)=c i*V (n i/X) := by
    let x:=n i/X
    have pos : 0<x := div_pos (np i) xp
    have inv := mellinInv_mellin_eq σ V pos vint hint (vc x pos)
    rw [←inv,mellinInv,Complex.real_smul]
    rw [←mul_assoc,mul_comm (c i) _,mul_assoc]
    congr 1
    rw [←integral_const_mul]
    apply integral_congr_ae;filter_upwards with y
    change F i y=c i*((((n i/X:ℝ):ℂ)^(-line σ y))*mellin V (line σ y))
    rw [Complex.ofReal_div,Complex.div_cpow_ofReal_nonneg (np i).le xp.le,Complex.cpow_neg (X:ℂ),div_inv_eq_mul]
    unfold F;ring
  have combined (y : ℝ) :
      (∑' i,F i y)=(∑' i,c i*(n i:ℂ)^(-line σ y))*((X:ℂ)^(line σ y)*mellin V (line σ y)) :=
    tsum_mul_right
  simp_rw [combined] at hh
  exact hh.congr_fun (fun i => (each i).symm)

variable {K : Type*} [Field K] [NumberField K]

theorem prime_ideals (a : PrimeIdeals K→ℂ) (un : ∀ P,‖a P‖≤1) (V : ℝ→ℂ) {X σ : ℝ}
    (xp : 0<X) (sp : 1<σ) (vint : MellinConvergent V σ) (hint : VerticalIntegrable (mellin V) σ)
    (vc : ∀ x : ℝ,0<x → ContinuousAt V x) :
    HasSum (fun v : Power K => coefficient a v*V (height v/X))
      (((1/(2*Real.pi):ℝ):ℂ)*∫ y : ℝ,
        (-logDeriv (productValue a) (line σ y))*((X:ℂ)^(line σ y)*mellin V (line σ y))) := by
  let index (I : NZ K) : Σ n : ℕ,↥(below K n) := ⟨norm K I,I,(mem_below I).2 le_rfl⟩
  letI : Countable (NZ K) := Function.Injective.countable (f:=index)
    (fun a b eq => congrArg (fun z : Σ n : ℕ,↥(below K n) => z.2.val) eq)
  have sm : Summable (fun v : Power K => ‖coefficient a v‖*(height v:ℝ)^(-σ)) := by
    have h := mass a un (s:=(σ:ℂ)) sp
    simpa only [value,norm_mul,Complex.norm_natCast_cpow_of_pos (height_pos _),Complex.neg_re,Complex.ofReal_re] using h
  have h := interchange (coefficient a) (fun v => (height v:ℝ)) (fun v => by exact_mod_cast height_pos v)
    V xp sm vint hint vc
  convert h using 1
  congr 1
  apply integral_congr_ae;filter_upwards with y
  rw [series a un (s:=line σ y) (by simpa [line] using sp)]
  simp only [value,Complex.ofReal_natCast]

#print axioms interchange
#print axioms prime_ideals
end ThreeCubesResearch.HBMTranslatedHeckeSmoothedPerron
