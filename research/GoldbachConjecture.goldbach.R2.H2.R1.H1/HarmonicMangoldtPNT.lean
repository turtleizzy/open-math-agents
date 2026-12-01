import PrimeNumberTheoremAnd.MediumPNT
import Mathlib.NumberTheory.AbelSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Abel summation of the quantitative prime number theorem for the
harmonically weighted von Mangoldt function. -/

namespace OMA.GoldbachMainTerm.HarmonicPNT
open Filter Real MeasureTheory
open scoped Topology Chebyshev
noncomputable section

def H (x : ℝ) : ℝ := ∑ d ∈ Finset.Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt d / d
def E (x : ℝ) : ℝ := (Chebyshev.psi x-x)/x^2

private theorem psi_saving (k : ℕ) : ∀ᶠ x : ℝ in atTop,
    |Chebyshev.psi x-x| *(log x)^k ≤ x := by
  obtain ⟨c,hc,hbig⟩ := MediumPNT
  obtain ⟨M,hM,hbound⟩ := hbig.exists_pos
  have hL := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/10)).comp tendsto_log_atTop
  have hl := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (10*(k:ℝ)) c hc).comp hL
  have hs : Tendsto (fun x : ℝ => (log x)^k * exp (-c*(log x)^(1/10:ℝ))) atTop (𝓝 0) := by
    refine hl.congr' ?_
    filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    dsimp [Function.comp_def]
    rw [← Real.rpow_mul (log_nonneg hx), show (1/10:ℝ)*(10*(k:ℝ))=(k:ℝ) by ring, Real.rpow_natCast]
  have hsM : Tendsto (fun x : ℝ => M*((log x)^k * exp (-c*(log x)^(1/10:ℝ)))) atTop (𝓝 0) := by simpa using hs.const_mul M
  have hm := hsM.eventually_le_const (by norm_num : (0:ℝ)<1)
  filter_upwards [hbound.bound,hm,eventually_ge_atTop (1:ℝ)] with x he ha hx
  have hx0 : 0≤x := by linarith
  have hpos : 0≤ x*exp (-c*(log x)^(1/10:ℝ)) := by positivity
  change ‖Chebyshev.psi x - x‖ ≤ M*‖x*exp (-c*(log x)^(1/10:ℝ))‖ at he
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hpos] at he
  calc
    _ ≤ M*(x*exp (-c*(log x)^(1/10:ℝ)))*(log x)^k :=
      mul_le_mul_of_nonneg_right he (pow_nonneg (log_nonneg hx) _)
    _ = x*(M*((log x)^k*exp (-c*(log x)^(1/10:ℝ)))) := by ring
    _ ≤ x*1 := mul_le_mul_of_nonneg_left ha hx0
    _ = x := mul_one x

private lemma meas_E : Measurable E :=
  (Chebyshev.psi_mono.measurable.sub measurable_id).div (measurable_id.pow_const 2)

private lemma abel {a x : ℝ} (ha : 0<a) (hx : a≤x) :
    H x - H a = Chebyshev.psi x/x - Chebyshev.psi a/a +
      ∫ t in Set.Ioc a x, Chebyshev.psi t/t^2 := by
  let f : ℝ → ℝ := fun t => t⁻¹
  have hd (t : ℝ) (ht : t ∈ Set.Icc a x) : HasDerivAt f (-(t^2)⁻¹) t := by
    simpa [f] using hasDerivAt_inv (ne_of_gt (ha.trans_le ht.1))
  have cont : ContinuousOn (fun t : ℝ => -(t^2)⁻¹) (Set.Icc a x) :=
    ((continuous_id.pow 2).continuousOn.inv₀ (fun t ht => pow_ne_zero _ (ne_of_gt (ha.trans_le ht.1)))).neg
  have hi : IntegrableOn (deriv f) (Set.Icc a x) :=
    (cont.congr (fun t ht => (hd t ht).deriv)).integrableOn_Icc
  have h := sum_mul_eq_sub_sub_integral_mul ArithmeticFunction.vonMangoldt ha.le hx
    (fun t ht => (hd t ht).differentiableAt) hi
  simp only [← Chebyshev.psi_eq_sum_Icc] at h
  have he : (∫ t in Set.Ioc a x, deriv f t * Chebyshev.psi t) =
      -(∫ t in Set.Ioc a x, Chebyshev.psi t/t^2) := by
    rw [← integral_neg]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    change deriv f t * Chebyshev.psi t = -(Chebyshev.psi t/t^2)
    rw [(hd t ⟨ht.1.le, ht.2⟩).deriv]
    ring
  rw [he] at h
  have sums := Finset.sum_Ioc_consecutive (fun d : ℕ => ArithmeticFunction.vonMangoldt d / d)
    (Nat.zero_le ⌊a⌋₊) (Nat.floor_mono hx)
  simp only [H]
  simp only [div_eq_mul_inv, mul_comm (ArithmeticFunction.vonMangoldt _)] at sums ⊢
  dsimp [f] at h
  rw [← sums, h]
  ring

private theorem error_tail {x : ℝ} (hx : 1< x) (hL : 1≤log x)
    (hs : ∀ t≥x, |Chebyshev.psi t-t| * (log t)^4 ≤ t) :
    IntegrableOn E (Set.Ioi x) ∧ |∫ t in Set.Ioi x, E t| ≤ 1/(log x)^2 := by
  let F (t : ℝ) := (1/(log x)^2) * (t⁻¹/(log t)^2)
  have hF : IntegrableOn F (Set.Ioi x) :=
    (integrableOn_inv_div_log_sq_Ioi hx).const_mul _
  have hdom (t : ℝ) (ht : x<t) : ‖E t‖ ≤ F t := by
    have hp : 0<t := by linarith
    have hlx : 0<log x := by linarith
    have hmono : log x ≤ log t := log_le_log (by linarith) ht.le
    have hlt : 0<log t := by linarith
    have hsq := pow_le_pow_left₀ hlx.le hmono 2
    have hprod := mul_le_mul_of_nonneg_left hsq (show 0≤|Chebyshev.psi t-t| *(log t)^2 by positivity)
    have hb := hs t ht.le
    simp only [E, F, Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg t)]
    field_simp [hp.ne',hlt.ne',hlx.ne']
    nlinarith [hs t ht.le, mul_nonneg (sub_nonneg.mpr hb) hp.le,
      mul_nonneg (sub_nonneg.mpr hprod) hp.le]
  have hE : IntegrableOn E (Set.Ioi x) := hF.mono' meas_E.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall hdom))
  refine ⟨hE,?_⟩
  calc
    _ = ‖∫ t in Set.Ioi x, E t‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ t in Set.Ioi x, ‖E t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in Set.Ioi x, F t := setIntegral_mono_on hE.norm hF measurableSet_Ioi hdom
    _ = (1/(log x)^2)*(log x)⁻¹ := by
      simp only [F,integral_const_mul,integral_inv_div_log_sq_Ioi hx]
    _ ≤ _ := by
      have hinv : (log x)⁻¹≤1 := inv_le_one_of_one_le₀ hL
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hinv (show 0≤1/(log x)^2 by positivity)

private theorem split_abel {a x : ℝ} (ha : 0<a) (hx : a≤x)
    (hEi : IntegrableOn E (Set.Ioc a x)) :
    H x - H a = Chebyshev.psi x/x - Chebyshev.psi a/a +
      (log x-log a) + ∫ t in Set.Ioc a x, E t := by
  have hxx : 0<x := ha.trans_le hx
  have hinv : IntegrableOn (fun t : ℝ => t⁻¹) (Set.Ioc a x) :=
    ((continuousOn_id.inv₀ (s:=Set.Icc a x) (fun t ht => ne_of_gt (ha.trans_le ht.1))).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hsum : (∫ t in Set.Ioc a x, Chebyshev.psi t/t^2) =
      (∫ t in Set.Ioc a x, t⁻¹) + ∫ t in Set.Ioc a x, E t := by
    rw [← integral_add hinv hEi]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    change Chebyshev.psi t/t^2 = t⁻¹ + (Chebyshev.psi t-t)/t^2
    field_simp [ne_of_gt (ha.trans ht.1)]
    <;> ring
  rw [abel ha hx,hsum,← intervalIntegral.integral_of_le hx,integral_inv_of_pos ha hxx,
    log_div hxx.ne' ha.ne']
  ring

/-- The harmonic von Mangoldt error has a limiting constant, with a
quadratic logarithmic saving at every sufficiently large real endpoint. -/
theorem harmonic_error : ∃ C : ℝ, ∀ᶠ x : ℝ in atTop,
    |log x-H x-C| ≤ 8/(1+log x)^2 := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp ((psi_saving 4).and
    (tendsto_log_atTop.eventually_ge_atTop 1))
  let A := max a 2
  have hAa : a≤A := le_max_left .. 
  have hA2 : (2:ℝ)≤A := le_max_right ..
  have hA : 1<A := by linarith
  have hiA := (error_tail hA (ha A hAa).2 (fun _ ht => (ha _ (hAa.trans ht)).1)).1
  refine ⟨log A-H A+Chebyshev.psi A/A-1-(∫ t in Set.Ioi A, E t),?_⟩
  filter_upwards [eventually_ge_atTop A] with x hx
  have h1 : 1<x := hA.trans_le hx
  have hx0 : 0<x := by linarith
  have hL := (ha x (hAa.trans hx)).2
  have hLp : 0<log x := by linarith
  obtain ⟨hiX,hbX⟩ := error_tail h1 hL (fun _ ht => (ha _ (hAa.trans (hx.trans ht))).1)
  have hI := hiA.mono_set (show Set.Ioc A x ⊆ Set.Ioi A from fun _ ht => ht.1)
  have split := split_abel (by linarith : 0<A) hx hI
  have htail := setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hI hiX
  rw [Set.Ioc_union_Ioi_eq_Ioi hx] at htail
  have hid : log x - H x - (log A - H A + Chebyshev.psi A/A - 1 - ∫ t in Set.Ioi A, E t) =
      -(Chebyshev.psi x-x)/x + ∫ t in Set.Ioi x, E t := by
    rw [neg_div,sub_div,div_self hx0.ne']
    linarith [split,htail]
  have herr : |-(Chebyshev.psi x-x)/x| ≤ 1/(log x)^2 := by
    rw [abs_div,abs_neg,abs_of_pos hx0]
    have hb := (ha x (hAa.trans hx)).1
    have hp : (log x)^2 ≤ (log x)^4 := by
      nlinarith [sq_nonneg (log x-1), mul_nonneg (sub_nonneg.mpr hL) (show 0≤log x+1 by positivity),
        mul_nonneg (show 0≤(log x)^2-1 by nlinarith [sq_nonneg (log x-1)]) (sq_nonneg (log x))]
    field_simp [hx0.ne',hLp.ne']
    nlinarith [mul_le_mul_of_nonneg_left hp (abs_nonneg (Chebyshev.psi x-x))]
  rw [hid]
  refine (abs_add_le ..).trans ((add_le_add herr hbX).trans ?_)
  have hk : (1+log x)^2 ≤ 4*(log x)^2 := by nlinarith [sq_nonneg (log x-1)]
  have hp : 0<1+log x := by linarith
  field_simp [hLp.ne',hp.ne']
  nlinarith

#print axioms harmonic_error

/-- The compact interval before the asymptotic estimate is absorbed into
one absolute constant. This form can be summed over dyadic intervals. -/
theorem harmonic_error_uniform : ∃ C B : ℝ, 0≤B ∧ ∀ x : ℝ, 1≤x →
    |log x-H x-C| ≤ B/(1+log x)^2 := by
  obtain ⟨C,hC⟩ := harmonic_error
  obtain ⟨a,ha⟩ := eventually_atTop.mp hC
  let A := max a 2
  have haA : a≤A := le_max_left .. 
  have hA2 : (2:ℝ)≤A := le_max_right ..
  have hLA : 0≤log A := log_nonneg (by linarith)
  have hH (t : ℝ) : 0≤H t := Finset.sum_nonneg (fun i _ => div_nonneg (ArithmeticFunction.vonMangoldt_nonneg) (Nat.cast_nonneg i))
  let K := log A + H A + |C|
  have hK : 0≤K := add_nonneg (add_nonneg hLA (hH A)) (abs_nonneg _)
  let B := max 8 (K*(1+log A)^2)
  have hB : (8:ℝ)≤B := le_max_left .. 
  refine ⟨C,B,by linarith,?_⟩
  intro x hx
  have hp : 0≤log x := log_nonneg hx
  have hd : 0<(1+log x)^2 := by positivity
  by_cases hax : A≤x
  · exact (ha x (haA.trans hax)).trans (div_le_div_of_nonneg_right hB hd.le)
  have hxa := le_of_not_ge hax
  have hL : log x ≤ log A := log_le_log (by linarith) hxa
  have hmon : H x ≤ H A := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right (Nat.floor_mono hxa))
    intro i _ _
    exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
  have hb : |log x-H x-C|≤K := by
    rw [abs_le]
    have hpx := hH x
    dsimp [K]
    constructor <;> linarith [neg_abs_le C, le_abs_self C, hH A]
  apply (le_div_iff₀ hd).mpr
  exact (mul_le_mul hb (pow_le_pow_left₀ (by linarith) (by linarith : 1+log x≤1+log A) 2)
    hd.le hK).trans (le_max_right ..)

#print axioms harmonic_error_uniform

end
end OMA.GoldbachMainTerm.HarmonicPNT
