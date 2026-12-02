import HBMTranslatedHeckeFrequencyGrowth
import HBMTranslatedHeckeIntegerHarmonics
import Mathlib.Analysis.Complex.Schwarz

/-! Elementary quantitative 3-4-1 zero repulsion with polynomial loss
in the joint finite, archimedean and vertical parameters. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckePolynomialWidth
open NumberField NumberField.Units Complex Filter Set Metric Finset HBMTranslatedIdealCounting
  HBMTranslatedHeckeEvenLift HBMTranslatedHeckeUnitTwist HBMTranslatedHeckeSmoothIdealSaving
  HBMTranslatedHeckeGlobalContinuation HBMTranslatedHeckeArbitraryLift HBMTranslatedHeckePositivity
  HBMTranslatedHeckePoleBound
open scoped Classical nonZeroDivisors Topology

theorem constants (A B ε : ℝ) (ap : 0<A) (bp : 0<B) (ep : 0<ε) :
    ∃ κ : ℝ,0<κ ∧ ∀ P : ℝ,1≤P → let η:=κ/P^5
      0<η ∧ η≤1/32 ∧ η<ε ∧ (A/η)^3*(16*B*P*η)^4*(8*B*P)<1 := by
  let C := A^3*16^4*8*B^5
  have cp : 0<C := by dsimp [C];positivity
  let κ := min (1/32) (min (ε/2) (1/(2*C)))
  have kp : 0<κ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  refine ⟨κ,kp,?_⟩
  intro P pp
  have pp' : 0<P := zero_lt_one.trans_le pp
  let η:=κ/P^5
  have yp : 0<η := div_pos kp (pow_pos pp' _)
  have yk : η≤κ := div_le_self kp.le (one_le_pow₀ pp)
  have kc : κ≤1/(2*C) := (min_le_right _ _).trans (min_le_right _ _)
  have small : κ*C≤1/2 := by
    have h := (le_div_iff₀ (show 0<2*C by positivity)).1 kc
    linarith
  refine ⟨yp,yk.trans (min_le_left _ _),lt_of_le_of_lt (yk.trans ((min_le_right _ _).trans (min_le_left _ _))) (by linarith),?_⟩
  change (A/η)^3*(16*B*P*η)^4*(8*B*P)<1
  have eq : (A/η)^3*(16*B*P*η)^4*(8*B*P)=κ*C := by
    dsimp [η,C];field_simp [kp.ne',pp'.ne']
  rw [eq];linarith

variable {K : Type*} [Field K] [NumberField K]

def parameter (q : ℕ) (t : Fin (rank K)→ℝ) (y : ℝ) := (q:ℝ)*(1+‖t‖)*(2+|y|)^2

theorem parameter_pos {q : ℕ} (ql : 1<q) (t : Fin (rank K)→ℝ) (y : ℝ) : 1≤parameter q t y := by
  apply one_le_mul_of_one_le_of_one_le
  · exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast ql.le) (by linarith [norm_nonneg t])
  · nlinarith [abs_nonneg y,sq_nonneg |y|]

theorem in_strip {β y : ℝ} (low : 7/8≤β) (hi : β≤1) {z : ℂ} (mem : z∈Metric.ball ((β:ℂ)+I*y) (1/8)) :
    3/4 ≤ z.re ∧ z.re≤2 ∧ ‖z‖≤2+|y| := by
  have h : ‖z-((β:ℂ)+I*y)‖<1/8 := by simpa only [Metric.mem_ball,dist_eq_norm] using mem
  have delta := (Complex.abs_re_le_norm (z-((β:ℂ)+I*y))).trans h.le
  rw [Complex.sub_re,Complex.add_re,Complex.ofReal_re,show (I*(y:ℂ)).re=0 by simp,add_zero,abs_le] at delta
  have hβ : 0≤β := by linarith
  have c : ‖(β:ℂ)+I*y‖≤β+|y| := by
    simpa [norm_mul,Real.norm_eq_abs,abs_of_nonneg hβ] using norm_add_le (β:ℂ) (I*y)
  have nz : ‖z‖≤‖z-((β:ℂ)+I*y)‖+‖(β:ℂ)+I*y‖ := by
    simpa only [sub_add_cancel] using norm_add_le (z-((β:ℂ)+I*y)) ((β:ℂ)+I*y)
  exact ⟨by linarith [delta.1],by linarith [delta.2],by linarith⟩

theorem displacement {σ β y : ℝ} (h : β≤σ) :
    dist ((σ:ℂ)+I*y) ((β:ℂ)+I*y)=σ-β := by
  rw [dist_eq_norm,add_sub_add_right_eq_sub,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.2 h)]

theorem repulsion {f : ℂ→ℂ} {β y η M : ℝ}
    (ep : 0<η) (es : η≤1/32) (bl : 1-η≤β) (bh : β≤1) (fz : f ((β:ℂ)+I*y)=0)
    (hp : ∀ z : ℂ,2/3<z.re → DifferentiableAt ℂ f z)
    (bounded : ∀ z : ℂ,3/4 ≤ z.re → z.re≤2 → ‖z‖≤2+|y| → ‖f z‖≤M) (mp : 0≤M) :
    ‖f (((1+η:ℝ):ℂ)+I*y)‖≤16*M*η := by
  let c := (β:ℂ)+I*y
  let z := ((1+η:ℝ):ℂ)+I*y
  have βl : 7/8≤β := by linarith
  have dd : dist z c=1+η-β := displacement (by linarith)
  have m : z∈ball c (1/8) := by rw [mem_ball,dd];linarith
  have hf : DifferentiableOn ℂ f (Metric.ball c (1/8)) := fun w hw =>
    (hp w (by linarith [(in_strip βl bh hw).1])).differentiableWithinAt
  have maps : MapsTo f (Metric.ball c (1/8)) (closedBall (f c) M) := by
    intro w hw;obtain ⟨l,h,n⟩ := in_strip βl bh hw
    rw [mem_closedBall,fz,dist_zero_right]
    exact bounded _ l h n
  have b := Complex.dist_le_div_mul_dist_of_mapsTo_ball hf maps m
  change dist (f z) (f ((β:ℂ)+I*y))≤M/(1/8)*dist z c at b
  rw [fz,dist_zero_right,dd] at b
  exact b.trans (by nlinarith [mul_nonneg mp (sub_nonneg.2 bl)])

#print axioms constants
#print axioms repulsion
end ThreeCubesResearch.HBMTranslatedHeckePolynomialWidth
