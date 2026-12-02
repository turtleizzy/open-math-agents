import HBMTranslatedHeckeEuler
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! The de la Vallée Poussin 3-4-1 positivity inequality for Euler
products over prime ideals. The local Taylor-series argument follows
Mathlib's private local lemma in NumberTheory.LSeries.Nonvanishing,
where the global theorem is for Dirichlet characters over the rationals. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckePositivity
open Complex NumberField HBMTranslatedIdealCounting HBMTranslatedHeckeEuler
  HBMTranslatedHeckeUnitTwist HBMTranslatedHeckePhase
open scoped nonZeroDivisors Classical

theorem local_positive {a : ℝ} (an : 0≤a) (a1 : a<1) {z : ℂ} (hz : ‖z‖=1) :
    0≤3*(-log (1-a)).re+4*(-log (1-a*z)).re+(-log (1-a*z^2)).re := by
  have b0 : ‖(a:ℂ)‖<1 := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg an];exact a1
  have b1 : ‖(a:ℂ)*z‖<1 := by rwa [norm_mul,hz,mul_one]
  have b2 : ‖(a:ℂ)*z^2‖<1 := by rwa [norm_mul,norm_pow,hz,one_pow,mul_one]
  rw [←(((hasSum_re (hasSum_taylorSeries_neg_log b0)).mul_left 3).add
    ((hasSum_re (hasSum_taylorSeries_neg_log b1)).mul_left 4) |>.add
    (hasSum_re (hasSum_taylorSeries_neg_log b2))).tsum_eq]
  apply tsum_nonneg;intro n
  simp only [←ofReal_pow,div_natCast_re,ofReal_re,mul_pow,mul_re,ofReal_im,zero_mul,sub_zero,
    ←mul_div_assoc,←add_div]
  apply div_nonneg _ n.cast_nonneg
  rw [←pow_mul,pow_mul',sq,mul_re,←sq,←sq,←sq_norm_sub_sq_re,norm_pow,hz,one_pow]
  nlinarith [mul_nonneg (pow_nonneg an n) (sq_nonneg ((z^n).re+1))]

variable {K : Type*} [Field K] [NumberField K]
def productValue (a : PrimeIdeals K→ℂ) (s : ℂ) : ℂ := ∏' P,(1-localTerm a s P)⁻¹

def imprimitive (Q : Ideal (𝓞 K)) (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase) (P : PrimeIdeals K) : ℂ :=
  if P.val.val⊔Q=⊤ then ((unitCircle (ν (FractionalIdeal.mk0 K P.val)):Circle):ℂ) else 0

theorem omitted_norm (Q : Ideal (𝓞 K)) (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase) (P : PrimeIdeals K) :
    ‖imprimitive Q ν P‖≤1 := by unfold imprimitive;split;exact (Circle.norm_coe _).le;norm_num

theorem logs (a : PrimeIdeals K→ℂ) (unit : ∀ P,‖a P‖≤1) {s : ℂ} (hs : 1<s.re) :
    Summable fun P => -log (1-localTerm a s P) := (local_sum a unit hs).of_norm.clog_one_sub.neg

theorem local_three (Q : Ideal (𝓞 K)) (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase)
    {x : ℝ} (hx : 1<x) (y : ℝ) (P : PrimeIdeals K) :
    0≤3*(-log (1-localTerm (imprimitive Q 1) x P)).re+
      4*(-log (1-localTerm (imprimitive Q ν) (x+I*y) P)).re+
        (-log (1-localTerm (imprimitive Q (ν^2)) (x+2*I*y) P)).re := by
  by_cases good : P.val.val⊔Q=⊤
  · let n := norm K P.val
    let u : ℂ := (unitCircle (ν (FractionalIdeal.mk0 K P.val)):Circle)
    have np : 0<n := positive P.val
    have n1 : 1<n := norm_gt_one P
    have rlt : (n:ℝ)^(-x)<1 := by
      rw [←Real.rpow_zero (n:ℝ)]
      exact Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast n1) (by linarith)
    have unit : ‖u*(n:ℂ)^(-(I*y))‖=1 := by
      rw [norm_mul,show ‖u‖=1 from Circle.norm_coe _,norm_natCast_cpow_of_pos np]
      simp
    have h := local_positive (Real.rpow_nonneg (Nat.cast_nonneg n) (-x)) rlt unit
    have norm0 : (((n:ℝ)^(-x):ℝ):ℂ)=(n:ℂ)^(-(x:ℂ)) := by rw [ofReal_cpow n.cast_nonneg,ofReal_natCast,ofReal_neg]
    have n0 : (n:ℂ)≠0 := by exact_mod_cast np.ne'
    have e1 : (((n:ℝ)^(-x):ℝ):ℂ)*(u*(n:ℂ)^(-(I*y)))=u*(n:ℂ)^(-(x+I*y)) := by
      rw [norm0,neg_add,cpow_add _ _ n0];ring
    have e2 : (((n:ℝ)^(-x):ℝ):ℂ)*(u*(n:ℂ)^(-(I*y)))^2=u^2*(n:ℂ)^(-(x+2*I*y)) := by
      rw [norm0,neg_add,cpow_add _ _ n0,show -(2*I*y)=(2:ℕ)*(-(I*y)) by ring,cpow_nat_mul,mul_pow];ring
    have h0 : imprimitive Q 1 P=1 := by simp [imprimitive,good]
    have h1 : imprimitive Q ν P=u := if_pos good
    have h2 : imprimitive Q (ν^2) P=u^2 := by
      simp only [imprimitive,if_pos good,MonoidHom.pow_apply,map_pow,Circle.coe_pow];rfl
    rw [e1,e2,norm0] at h
    simpa only [localTerm,h0,h1,h2,one_mul] using h
  · simp [localTerm,imprimitive,good]

theorem product_three (Q : Ideal (𝓞 K)) (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase)
    {x : ℝ} (hx : 1<x) (y : ℝ) :
    1≤‖productValue (imprimitive Q 1) x^3 * productValue (imprimitive Q ν) (x+I*y)^4 *
      productValue (imprimitive Q (ν^2)) (x+2*I*y)‖ := by
  have h0 : 1<(x:ℂ).re := hx
  have h1 : 1<((x:ℂ)+I*y).re := by simpa using hx
  have h2 : 1<((x:ℂ)+2*I*y).re := by simpa using hx
  have s0 := logs _ (omitted_norm Q 1) h0
  have s1 := logs _ (omitted_norm Q ν) h1
  have s2 := logs _ (omitted_norm Q (ν^2)) h2
  have c0 := (hasSum_re s0.hasSum).summable.mul_left 3
  have c1 := (hasSum_re s1.hasSum).summable.mul_left 4
  have c2 := (hasSum_re s2.hasSum).summable
  unfold productValue
  rw [(euler _ (omitted_norm Q 1) h0).1.tprod_eq,(euler _ (omitted_norm Q ν) h1).1.tprod_eq,
      (euler _ (omitted_norm Q (ν^2)) h2).1.tprod_eq]
  simp only [←exp_nat_mul,Nat.cast_ofNat,←exp_add,norm_exp,add_re,mul_re,re_ofNat,im_ofNat,
    zero_mul,sub_zero,Real.one_le_exp_iff]
  rw [re_tsum s0,re_tsum s1,re_tsum s2,←tsum_mul_left,←tsum_mul_left,
    ←c0.tsum_add c1,←(c0.add c1).tsum_add c2]
  exact tsum_nonneg (local_three Q ν hx y)

#print axioms local_positive
#print axioms product_three
end ThreeCubesResearch.HBMTranslatedHeckePositivity
