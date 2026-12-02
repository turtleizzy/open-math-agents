import HBMTranslatedHeckePrimeDivergence
import Mathlib.Analysis.Normed.Group.Tannery

/-! The logarithmic singularity of the unweighted prime-ideal series
on the real Euler half-line, including its finite limiting constant.
This is an Abelian estimate for the principal character. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeMertens
open Complex NumberField HBMTranslatedIdealCounting HBMTranslatedHeckeAbsolute
  HBMTranslatedHeckeEuler HBMTranslatedHeckePositivity HBMTranslatedHeckePrimeDivergence
  Filter Topology
open scoped nonZeroDivisors Classical
variable {K : Type*} [Field K] [NumberField K]

def power (x : ℝ) (P : PrimeIdeals K) := (norm K P.val:ℝ)^(-x)

def remainder (x : ℝ) (P : PrimeIdeals K) := -Real.log (1-power x P)-power x P

theorem control (P : PrimeIdeals K) {x : ℝ} (hx : 1≤x) :
    0≤power x P ∧ power x P≤(norm K P.val:ℝ)⁻¹ ∧ (norm K P.val:ℝ)⁻¹≤1/2 := by
  have n2 : (2:ℝ)≤norm K P.val := by exact_mod_cast norm_gt_one P
  refine ⟨Real.rpow_nonneg (Nat.cast_nonneg _) _,?_,?_⟩
  · rw [power,←Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  · rw [←one_div];exact one_div_le_one_div_of_le (by norm_num) n2

theorem bound (P : PrimeIdeals K) {x : ℝ} (hx : 1≤x) :
    ‖remainder x P‖≤2*(norm K P.val:ℝ)^(- (2:ℝ)) := by
  let r := power x P
  obtain ⟨rn,ub,small⟩ := control P hx
  have rp : 0<1-r := by dsimp [r];linarith
  have lo := Real.log_le_sub_one_of_pos rp
  have hi := Real.one_sub_inv_le_log_of_pos rp
  change ‖-Real.log (1-r)-r‖≤_
  rw [Real.norm_eq_abs,abs_of_nonneg (by linarith)]
  calc
    _ ≤ (1-r)⁻¹-1-r := by linarith
    _ = r^2/(1-r) := by field_simp;ring
    _ ≤ 2*r^2 := by
      rw [div_le_iff₀ rp];nlinarith [mul_nonneg (sq_nonneg r) (show 0≤1-2*r by dsimp [r];linarith)]
    _ ≤ 2*(norm K P.val:ℝ)^(- (2:ℝ)) := by
      rw [Real.rpow_neg (Nat.cast_nonneg _),Real.rpow_two,←inv_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ rn ub 2) (by norm_num)

theorem remainder_limit (K : Type*) [Field K] [NumberField K] :
    Tendsto (fun x : ℝ => ∑' P : PrimeIdeals K,remainder x P) (𝓝[>] 1)
      (𝓝 (∑' P : PrimeIdeals K,remainder 1 P)) := by
  have z := (summable_ideals K (σ:=2) (by norm_num)).subtype (fun I : NZ K => I.val.IsMaximal)
  apply tendsto_tsum_of_dominated_convergence (z.mul_left 2)
  · intro P
    have n : 0<(norm K P.val:ℝ) := by exact_mod_cast positive P.val
    have cp : Continuous (fun x : ℝ => power x P) := by unfold power;fun_prop (disch:=positivity)
    have cn : 1-power 1 P≠0 := by
      obtain ⟨_,ub,sm⟩ := control P (x:=1) le_rfl;linarith
    apply tendsto_nhdsWithin_of_tendsto_nhds
    change ContinuousAt (fun x : ℝ => -Real.log (1-power x P)-power x P) 1
    fun_prop (disch:=assumption)
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact fun P => bound P (show 1<x from hx).le

theorem log_principal {x : ℝ} (hx : 1<x) :
    Real.log ‖dedekindZeta K (x:ℂ)‖=∑' P : PrimeIdeals K,-Real.log (1-power x P) := by
  let a := imprimitive (⊤ : Ideal (𝓞 K)) 1
  have u : ∀ P,‖a P‖≤1 := omitted_norm _ _
  have xr : 1<(x:ℂ).re := hx
  rw [←HBMTranslatedHeckePrimeDivergence.principal hx,productValue,(euler a u xr).1.tprod_eq,norm_exp,Real.log_exp,re_tsum (logs a u xr)]
  apply tsum_congr;intro P
  have eq : localTerm a (x:ℂ) P=(power x P:ℂ) := by
    simp [localTerm,a,imprimitive,power,Complex.ofReal_cpow (Nat.cast_nonneg (norm K P.val))]
  have pos : 0<1-power x P := by
    obtain ⟨_,u,s⟩ := control P hx.le;linarith
  rw [eq,neg_re,Complex.log_re,←ofReal_one,←ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos]

theorem asymptotic (K : Type*) [Field K] [NumberField K] :
    Tendsto (fun x : ℝ => (∑' P : PrimeIdeals K,power x P)+Real.log (x-1)) (𝓝[>] 1)
      (𝓝 (Real.log (dedekindZeta_residue K)-∑' P : PrimeIdeals K,remainder 1 P)) := by
  have base := (tendsto_sub_one_mul_dedekindZeta_nhdsGT K).norm
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (dedekindZeta_residue_pos K)] at base
  have lim := ((Real.continuousAt_log (dedekindZeta_residue_pos K).ne').tendsto.comp base).sub (remainder_limit K)
  apply lim.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have h1 : 1<x := hx
  have xx : 0<x-1 := by linarith
  have nz : dedekindZeta K (x:ℂ)≠0 := by rw [←HBMTranslatedHeckePrimeDivergence.principal h1];exact (euler _ (omitted_norm _ _) (show 1<(x:ℂ).re from h1)).2
  have ps := (summable_ideals K h1).subtype (fun I : NZ K => I.val.IsMaximal)
  have rs : Summable (fun P : PrimeIdeals K => remainder x P) :=
    (((summable_ideals K (σ:=2) (by norm_num)).subtype (fun I : NZ K => I.val.IsMaximal)).mul_left 2).of_norm_bounded (fun P => bound P h1.le)
  have sm : (∑' P : PrimeIdeals K,-Real.log (1-power x P))=(∑' P : PrimeIdeals K,remainder x P)+(∑' P : PrimeIdeals K,power x P) := by
    rw [←rs.tsum_add (show Summable (power x : PrimeIdeals K→ℝ) from ps)]
    apply tsum_congr;intro P;unfold remainder;ring
  simp only [Function.comp_apply,norm_mul,←ofReal_one,←ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_pos xx,
    Real.log_mul xx.ne' (norm_ne_zero_iff.2 nz),log_principal h1,sm]
  ring

#print axioms asymptotic
end ThreeCubesResearch.HBMTranslatedHeckeMertens
