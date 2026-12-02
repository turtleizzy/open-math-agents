import HBMTranslatedHeckePositivity
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! The logarithmic derivative of a prime-ideal Euler product equals its
absolutely convergent von Mangoldt series on the Euler half-plane. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckePrimeLogDerivative
open NumberField Complex Filter Set HBMTranslatedIdealCounting HBMTranslatedHeckeAbsolute
  HBMTranslatedHeckeEuler HBMTranslatedHeckePositivity
open scoped Classical Topology nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]

def term (a : PrimeIdeals K→ℂ) (s : ℂ) (P : PrimeIdeals K) :=
  (Real.log (norm K P.val):ℂ)*localTerm a s P/(1-localTerm a s P)

theorem half (a : PrimeIdeals K→ℂ) (un : ∀ P,‖a P‖≤1) {s : ℂ} (hs : 1 ≤ s.re) (P : PrimeIdeals K) :
    ‖localTerm a s P‖≤1/2 := by
  have n1 : 1<(norm K P.val:ℝ) := by exact_mod_cast norm_gt_one P
  have n2 : (2:ℝ)≤norm K P.val := by exact_mod_cast norm_gt_one P
  apply (factor_bound a un s P).trans
  calc
    _ ≤ (norm K P.val:ℝ)^(-(1:ℝ)) := Real.rpow_le_rpow_of_exponent_le n1.le (neg_le_neg hs)
    _ = (norm K P.val:ℝ)⁻¹ := Real.rpow_neg_one _
    _ ≤ _ := by rw [←one_div];gcongr

theorem local_derivative (a : PrimeIdeals K→ℂ) (un : ∀ P,‖a P‖≤1) (P : PrimeIdeals K)
    {s : ℂ} (hs : 1 ≤ s.re) :
    HasDerivAt (fun w => -Complex.log (1-localTerm a w P)) (-term a s P) s := by
  let n:=norm K P.val
  have n0 : (n:ℂ)≠0 := by exact_mod_cast (positive P.val).ne'
  have z : 1-localTerm a s P∈slitPlane := by
    rw [sub_eq_add_neg];apply mem_slitPlane_of_norm_lt_one
    rw [norm_neg];linarith [half a un hs P]
  have dn := ((hasDerivAt_id s).neg.const_cpow (c:=(n:ℂ)) (.inl n0)).const_mul (a P)
  have ds := (((hasDerivAt_const s (1:ℂ)).sub dn).clog z).neg
  apply ds.congr_deriv
  unfold term localTerm
  rw [show ((Real.log (norm K P.val:ℝ)):ℂ)=Complex.log (n:ℂ) by
    rw [ofReal_log (Nat.cast_nonneg _),ofReal_natCast]]
  simp only [Pi.neg_apply,id_eq,Pi.sub_apply]
  dsimp only [n];ring

theorem term_bound (a : PrimeIdeals K→ℂ) (un : ∀ P,‖a P‖≤1) {u δ : ℝ} (up : 1<u) (dp : 0<δ)
    {s : ℂ} (hs : u+δ ≤ s.re) (P : PrimeIdeals K) :
    ‖term a s P‖≤(2/δ)*(norm K P.val:ℝ)^(-u) := by
  let n:=norm K P.val
  have n1 : (1:ℝ)<n := by exact_mod_cast norm_gt_one P
  have np : 0<(n:ℝ) := zero_lt_one.trans n1
  have den : 1/2≤‖1-localTerm a s P‖ := by
    have h:= norm_sub_norm_le (1:ℂ) (localTerm a s P)
    rw [norm_one] at h;linarith [half a un (show 1 ≤ s.re by linarith) P]
  have raw := (factor_bound a un s P).trans (Real.rpow_le_rpow_of_exponent_le n1.le (neg_le_neg hs))
  have logb := Real.log_natCast_le_rpow_div n dp
  unfold term;rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg n1.le)]
  apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) den)).2
  calc
    _ ≤ ((n:ℝ)^δ/δ)*(n:ℝ)^(-(u+δ)) := mul_le_mul logb raw (norm_nonneg _) (by positivity)
    _ = (2/δ)*(n:ℝ)^(-u)*(1/2) := by
      rw [div_mul_eq_mul_div,←Real.rpow_add np];ring_nf
    _ ≤ _ := by gcongr

theorem derivative (a : PrimeIdeals K→ℂ) (un : ∀ P,‖a P‖≤1) {s : ℂ} (hs : 1<s.re) :
    Summable (term a s) ∧ -logDeriv (productValue a) s=∑' P,term a s P := by
  let δ:=(s.re-1)/4
  let u:=1+δ
  have dp : 0<δ := by dsimp [δ];linarith
  have up : 1<u := by dsimp [u];linarith
  let V:=Metric.ball s δ
  have inner {w : ℂ} (hw : w∈V) : u+δ≤w.re := by
    have n : ‖w-s‖<δ := by simpa only [V,Metric.mem_ball,dist_eq_norm] using hw
    have re := (Complex.abs_re_le_norm (w-s)).trans n.le
    rw [Complex.sub_re,abs_le] at re
    dsimp [u,δ] at *;linarith [re.1]
  have ss : s∈V := Metric.mem_ball_self dp
  let b (P : PrimeIdeals K) := (2/δ)*(norm K P.val:ℝ)^(-u)
  have sm : Summable b := ((summable_ideals K up).subtype (fun I : NZ K => I.val.IsMaximal)).mul_left _
  let h (w : ℂ) := ∑' P,-Complex.log (1-localTerm a w P)
  have hu : Summable (term a s) := .of_norm_bounded sm (term_bound a un up dp (inner ss))
  refine ⟨hu,?_⟩
  have hd : HasDerivAt h (∑' P,-term a s P) s := by
    apply hasDerivAt_tsum_of_isPreconnected sm Metric.isOpen_ball (convex_ball s δ).isPreconnected
      (fun P w hw => local_derivative a un P (by linarith [inner hw]))
      (fun P w hw => ?_) ss (logs a un hs) ss
    rw [norm_neg];exact term_bound a un up dp (inner hw) P
  have eq : productValue a =ᶠ[𝓝 s] fun z => Complex.exp (h z) := by
    filter_upwards [Metric.ball_mem_nhds s dp] with z hz
    exact (euler a un (show 1<z.re by linarith [inner hz])).1.tprod_eq
  rw [(logDeriv_congr_nhds eq).eq_of_nhds,logDeriv_apply,hd.cexp.deriv,tsum_neg]
  field_simp

#print axioms term_bound
#print axioms derivative
end ThreeCubesResearch.HBMTranslatedHeckePrimeLogDerivative
