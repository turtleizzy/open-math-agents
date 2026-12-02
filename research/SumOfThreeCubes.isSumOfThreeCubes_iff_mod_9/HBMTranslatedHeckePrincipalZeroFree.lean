import HBMTranslatedHeckeRealHigh
import Mathlib.Topology.MetricSpace.Thickening

/-! A logarithmic zero-free region for cubic Dedekind zeta at all
heights. Omitting finitely many Euler factors keeps the same width,
independent of the ideal modulus. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckePrincipalZeroFree
open NumberField Complex Metric Set HBMTranslatedIdealCounting HBMTranslatedHeckePrincipalOmittedContinuation
  HBMTranslatedHeckeDedekindContinuation HBMTranslatedHeckeRealLine
open scoped Classical nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]

theorem bounded (deg : Module.finrank ℚ K=3) (H : ℝ) :
    ∃ δ : ℝ,0<δ ∧ ∀ β y : ℝ,|y|≤H → 1-δ≤β → β≤1 → cleared deg ((β:ℂ)+I*y)≠0 := by
  let f (y : ℝ) : ℂ:=1+I*y
  let S:=f '' Icc (-H) H
  let U:={z : ℂ | 2/3<z.re}
  have so : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have c : ContinuousOn (cleared deg) U := fun z hz => (HBMTranslatedHeckeDedekindContinuation.regular_at deg z hz).continuousAt.continuousWithinAt
  have op := c.isOpen_inter_preimage so (isClosed_singleton (x:=(0:ℂ))).isOpen_compl
  have compact : IsCompact S := isCompact_Icc.image (by dsimp [f];fun_prop)
  have line (y : ℝ) : cleared deg (f y)≠0 := by
    have h:=principal_line deg (1:NZ K) y
    exact fun hz => h (by dsimp only [f] at hz;rw [regularized,hz,zero_mul])
  have sub : S⊆U ∩ (cleared deg)⁻¹' {z : ℂ | z≠0} := by
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨by change 2/3<(1+I*(y:ℂ)).re;norm_num,line y⟩
  obtain ⟨δ,dp,openδ⟩ := compact.exists_cthickening_subset_open op sub
  refine ⟨δ,dp,?_⟩
  intro β y bound bl br
  have ym : f y∈S := mem_image_of_mem f (abs_le.1 bound)
  have dist : ((β:ℂ)+I*y)∈closedBall (f y) δ := by
    rw [mem_closedBall,dist_eq_norm]
    rw [show (β:ℂ)+I*y-f y=((β-1:ℝ):ℂ) by dsimp [f];push_cast;ring,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonpos (by linarith)];linarith
  exact (openδ (closedBall_subset_cthickening ym δ dist)).2

theorem full (deg : Module.finrank ℚ K=3) :
    ∃ c : ℝ,0<c ∧ ∀ β y : ℝ,1-c/(1+Real.log ((3+|y|)^3))≤β →
      cleared deg ((β:ℂ)+I*y)≠0 := by
  obtain ⟨k,kp,high⟩:=HBMTranslatedHeckeRealHigh.principal deg
  obtain ⟨δ,dp,low⟩:=bounded deg (300*k)
  let c:=min (k/16) δ
  refine ⟨c,lt_min (by positivity) dp,?_⟩
  intro β y bl
  let P:=(3+|y|)^3
  let L:=1+Real.log P
  have p1 : 1≤P := one_le_pow₀ (by linarith [abs_nonneg y])
  have l1 : 1≤L := by dsimp only [L];linarith [Real.log_nonneg p1]
  have lp:=zero_lt_one.trans_le l1
  have he : HBMTranslatedHeckePrincipalLandau.parameter (1:NZ K) y=P := by
    simp [HBMTranslatedHeckePrincipalLandau.parameter,HBMTranslatedIdealCounting.norm,P]
  by_cases br : 1<β
  · have b : 1<((β:ℂ)+I*y).re := by simpa using br
    rw [euler_agrees deg _ b]
    exact mul_ne_zero (sub_ne_zero.2 (fun h => by rw [h] at b;norm_num at b))
      (HBMTranslatedHeckeEuler.euler _ (HBMTranslatedHeckePositivity.omitted_norm _ 1) b).2
  by_cases hh : 300*(k/L)≤|y|
  · have hi:=high (1:NZ K) β y
    rw [he] at hi
    have b : 1-(k/L)/16≤β := by
      change 1-c/L≤β at bl
      have z:=div_le_div_of_nonneg_right (min_le_left (k/16) δ) lp.le
      change c/L≤(k/16)/L at z
      linarith [show (k/16)/L=(k/L)/16 by ring]
    have nz := hi hh b
    exact fun h => nz (by rw [regularized,h,zero_mul])
  · apply low β y
    · have e:=div_le_self kp.le l1;linarith
    · change 1-c/L≤β at bl
      have cp : 0≤c := le_min (by positivity) dp.le
      have e := (div_le_self cp l1).trans (min_le_right (k/16) δ)
      linarith
    · exact le_of_not_gt br

theorem omitted (deg : Module.finrank ℚ K=3) :
    ∃ c : ℝ,0<c ∧ ∀ (Q : NZ K) (β y : ℝ),1-c/(1+Real.log ((3+|y|)^3))≤β →
      regularized deg Q ((β:ℂ)+I*y)≠0 := by
  obtain ⟨c,cp,all⟩:=full deg
  let d:=min c (1/4)
  refine ⟨d,lt_min cp (by norm_num),?_⟩
  intro Q β y b
  let L:=1+Real.log ((3+|y|)^3)
  have l1 : 1≤L := by dsimp [L];linarith [Real.log_nonneg (one_le_pow₀ (by linarith [abs_nonneg y] : (1:ℝ)≤3+|y|) (n:=3))]
  have dl : d/L≤1/4 := (div_le_self (le_min cp.le (by norm_num)) l1).trans (min_le_right _ _)
  have bl : 1-c/L≤β := by
    change 1-d/L≤β at b;linarith [div_le_div_of_nonneg_right (min_le_left c (1/4:ℝ)) (zero_le_one.trans l1)]
  apply mul_ne_zero (all β y bl)
  apply removed_ne Q;change 0<((β:ℂ)+I*y).re
  simp;change 1-d/L≤β at b;linarith

#print axioms full
#print axioms omitted
end ThreeCubesResearch.HBMTranslatedHeckePrincipalZeroFree
