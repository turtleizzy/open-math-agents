import HBMTranslatedHeckePositivity

/-! A comparison at two points to the right of one. Using finite differences
avoids taking the logarithmic derivative of an infinite prime-ideal product. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeEulerTwoPoint
open Complex NumberField HBMTranslatedIdealCounting HBMTranslatedHeckeEuler
  HBMTranslatedHeckeUnitTwist HBMTranslatedHeckePhase HBMTranslatedHeckePositivity
open scoped nonZeroDivisors Classical

def kernel (a : ℝ) (z : ℂ) :=
  3*(-log (1-a)).re+4*(-log (1-a*z)).re+(-log (1-a*z^2)).re

theorem series {a : ℝ} (an : 0≤a) (a1 : a<1) {z : ℂ} (hz : ‖z‖=1) :
    HasSum (fun n : ℕ => (a^n*(2*((z^n).re+1)^2))/(n:ℝ)) (kernel a z) := by
  have b0 : ‖(a:ℂ)‖<1 := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg an];exact a1
  have b1 : ‖(a:ℂ)*z‖<1 := by rwa [norm_mul,hz,mul_one]
  have b2 : ‖(a:ℂ)*z^2‖<1 := by rwa [norm_mul,norm_pow,hz,one_pow,mul_one]
  apply ((((hasSum_re (hasSum_taylorSeries_neg_log b0)).mul_left 3).add
    ((hasSum_re (hasSum_taylorSeries_neg_log b1)).mul_left 4) |>.add
    (hasSum_re (hasSum_taylorSeries_neg_log b2)))).congr_fun
  intro n
  simp only [←ofReal_pow,div_natCast_re,ofReal_re,mul_pow,mul_re,ofReal_im,zero_mul,sub_zero,
    ←mul_div_assoc,←add_div]
  rw [←pow_mul,pow_mul',sq (z^n),mul_re,←sq,←sq,←sq_norm_sub_sq_re,norm_pow,hz,one_pow]
  ring

theorem kernel_mono {a b : ℝ} (an : 0≤a) (ab : a≤b) (bl : b<1) {z : ℂ} (hz : ‖z‖=1) :
    kernel a z≤kernel b z := by
  have sa := series an (ab.trans_lt bl) hz
  have sb := series (an.trans ab) bl hz
  rw [←sa.tsum_eq,←sb.tsum_eq]
  apply sa.summable.tsum_le_tsum _ sb.summable
  intro n
  gcongr

variable {K : Type*} [Field K] [NumberField K]

def score (Q : Ideal (𝓞 K)) (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase)
    (x y : ℝ) (P : PrimeIdeals K) :=
  3*(-log (1-localTerm (imprimitive Q 1) x P)).re+
    4*(-log (1-localTerm (imprimitive Q ν) (x+I*y) P)).re+
      (-log (1-localTerm (imprimitive Q (ν^2)) (x+2*I*y) P)).re

theorem good_score (Q : Ideal (𝓞 K)) (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase)
    (x y : ℝ) (P : PrimeIdeals K) (good : P.val.val⊔Q=⊤) :
    let n:=norm K P.val
    let u : ℂ:=(unitCircle (ν (FractionalIdeal.mk0 K P.val)):Circle)
    score Q ν x y P=kernel ((n:ℝ)^(-x)) (u*(n:ℂ)^(-(I*y))) := by
  intro n u
  have np : 0<n := positive P.val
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
  unfold kernel
  rw [e1,e2,norm0]
  simp only [score,localTerm,h0,h1,h2,one_mul]
  rfl

theorem score_anti (Q : Ideal (𝓞 K)) (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase)
    {x x' : ℝ} (hx : 1<x) (xx : x≤x') (y : ℝ) (P : PrimeIdeals K) :
    score Q ν x' y P ≤ score Q ν x y P := by
  by_cases good : P.val.val⊔Q=⊤
  · rw [good_score Q ν x y P good,good_score Q ν x' y P good]
    let n:=norm K P.val
    have n1 : (1:ℝ)<n := by exact_mod_cast norm_gt_one P
    apply kernel_mono (Real.rpow_nonneg (Nat.cast_nonneg n) _) (Real.rpow_le_rpow_of_exponent_le n1.le (neg_le_neg xx))
    · rw [←Real.rpow_zero (n:ℝ)]
      exact Real.rpow_lt_rpow_of_exponent_lt n1 (by linarith)
    · rw [norm_mul,Circle.norm_coe,norm_natCast_cpow_of_pos (positive P.val)];simp
  · simp [score,localTerm,imprimitive,good]

def weighted (Q : Ideal (𝓞 K)) (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase) (x y : ℝ) : ℝ :=
  ‖productValue (imprimitive Q 1) x^3 * productValue (imprimitive Q ν) (x+I*y)^4 *
    productValue (imprimitive Q (ν^2)) (x+2*I*y)‖

theorem weighted_eq (Q : Ideal (𝓞 K)) (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase)
    {x : ℝ} (hx : 1<x) (y : ℝ) : Summable (score Q ν x y) ∧
    weighted Q ν x y=Real.exp (∑' P,score Q ν x y P) := by
  have h0 : 1<(x:ℂ).re := hx
  have h1 : 1<((x:ℂ)+I*y).re := by simpa using hx
  have h2 : 1<((x:ℂ)+2*I*y).re := by simpa using hx
  have s0 := logs _ (omitted_norm Q 1) h0
  have s1 := logs _ (omitted_norm Q ν) h1
  have s2 := logs _ (omitted_norm Q (ν^2)) h2
  have c0 := (hasSum_re s0.hasSum).summable.mul_left 3
  have c1 := (hasSum_re s1.hasSum).summable.mul_left 4
  have c2 := (hasSum_re s2.hasSum).summable
  refine ⟨(c0.add c1).add c2,?_⟩
  unfold weighted productValue
  rw [(euler _ (omitted_norm Q 1) h0).1.tprod_eq,(euler _ (omitted_norm Q ν) h1).1.tprod_eq,
      (euler _ (omitted_norm Q (ν^2)) h2).1.tprod_eq]
  simp only [←exp_nat_mul,Nat.cast_ofNat,←exp_add,norm_exp,add_re,mul_re,re_ofNat,im_ofNat,
    zero_mul,sub_zero]
  rw [re_tsum s0,re_tsum s1,re_tsum s2,←tsum_mul_left,←tsum_mul_left,
    ←c0.tsum_add c1,←(c0.add c1).tsum_add c2]
  rfl

theorem comparison (Q : Ideal (𝓞 K)) (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase)
    {x x' : ℝ} (hx : 1<x) (xx : x≤x') (y : ℝ) :
    weighted Q ν x' y≤weighted Q ν x y := by
  obtain ⟨sa,ea⟩ := weighted_eq Q ν hx y
  obtain ⟨sb,eb⟩ := weighted_eq Q ν (hx.trans_le xx) y
  rw [ea,eb,Real.exp_le_exp]
  exact sb.tsum_le_tsum (score_anti Q ν hx xx y) sa

#print axioms series
#print axioms comparison
end ThreeCubesResearch.HBMTranslatedHeckeEulerTwoPoint
