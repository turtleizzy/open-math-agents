import HBMTranslatedHeckeRadialContinuity

/-! A quadratic saving in the generator scale continues the Mellin
transform of the actual annular ideal series through the pole line
to the open two-thirds half-plane for a cubic field. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeMellinRegularity
open MeasureTheory NumberField HBMTranslatedIdealCounting HBMTranslatedHeckeRadialContinuity
  HBMTranslatedHeckeRadialNorm Filter Topology Asymptotics Set
open scoped Classical nonZeroDivisors Topology Asymptotics
variable {K : Type*} [Field K] [NumberField K] (J : NZ K)

theorem upper (a : NZ K→ℂ) {C Y₀ : ℝ} (h : ∀ Y,Y₀≤Y → ‖count J a Y‖≤C*Y^2) :
    (count J a)=O[atTop] (fun Y : ℝ => Y^(2:ℝ)) := by
  apply Asymptotics.IsBigO.of_bound C
  filter_upwards [eventually_ge_atTop Y₀] with Y hy
  rw [show (2:ℝ)=((2:ℕ):ℝ) from rfl,Real.rpow_natCast,Real.norm_of_nonneg (sq_nonneg Y)]
  exact h Y hy

theorem lower (a : NZ K→ℂ) (b : ℝ) :
    (count J a)=O[𝓝[>] 0] (fun Y : ℝ => Y^b) := by
  apply Asymptotics.IsBigO.of_bound 0
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (Real.exp_pos (-1)))] with Y yp ys
  rw [at_zero J a yp ys.le,norm_zero,zero_mul]

theorem regular (a : NZ K→ℂ) {C Y₀ : ℝ} (h : ∀ Y,Y₀≤Y → ‖count J a Y‖≤C*Y^2)
    {z : ℂ} (hz : z.re < -2) : DifferentiableAt ℂ (mellin (count J a)) z := by
  have l : LocallyIntegrableOn (count J a) (Ioi 0) := (HBMTranslatedHeckeRadialContinuity.continuous J a).locallyIntegrableOn measurableSet_Ioi
  apply mellin_differentiableAt_of_isBigO_rpow (a:= -2) (b:=z.re-1) l _ hz (lower J a _) (by linarith)
  simpa using upper J a h

theorem cubic (a : NZ K→ℂ) {C Y₀ : ℝ} (h : ∀ Y,Y₀≤Y → ‖count J a Y‖≤C*Y^2)
    {s : ℂ} (hs : 2/3<s.re) : DifferentiableAt ℂ (fun t => mellin (count J a) (-3*t)) s := by
  have hz : (-3*s).re < -2 := by simp [Complex.neg_re,Complex.mul_re];linarith
  exact (regular J a h hz).comp s (by fun_prop)

#print axioms cubic
end ThreeCubesResearch.HBMTranslatedHeckeMellinRegularity
