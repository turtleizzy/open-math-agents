import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic

/-! Remove every zero in the inner disk, with its precise multiplicity,
while keeping a holomorphic quotient over the entire outer disk. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeLandauFactor
open Complex Set Filter Metric MeromorphicOn Function
open scoped Classical Topology

def inner := closedBall (0:ℂ) (3/8)
def outer := closedBall (0:ℂ) (1/2)
theorem subset : inner⊆outer := closedBall_subset_closedBall (by norm_num)
theorem origin : (0:ℂ)∈outer := mem_closedBall_self (by norm_num)

def zeros (f : ℂ→ℂ) := divisor f inner
def factors (f : ℂ→ℂ) : ℂ→ℂ := ∏ᶠ u,(·-u)^(zeros f u)

theorem finite_support (f : ℂ→ℂ) : (zeros f).support.Finite :=
  (zeros f).finiteSupport (isCompact_closedBall ..)

theorem nonnegative {f : ℂ→ℂ} (af : AnalyticOnNhd ℂ f outer) (w : ℂ) : 0≤zeros f w :=
  (af.mono subset).divisor_nonneg w

theorem count_order {f : ℂ→ℂ} (af : AnalyticOnNhd ℂ f outer) (fz : f 0≠0) (w : ℂ)
    (wi : w∈inner) : (zeros f w : WithTop ℤ)=meromorphicOrderAt f w := by
  have o0 : meromorphicOrderAt f 0=0 := (af 0 origin).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.2 fz
  have fin := af.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
    (convex_closedBall (0:ℂ) (1/2:ℝ)).isPreconnected origin (subset wi) (by simp [o0])
  rw [zeros,divisor_apply (af.mono subset).meromorphicOn wi]
  lift meromorphicOrderAt f w to ℤ using fin with v eq
  simp

theorem remove {f : ℂ→ℂ} (af : AnalyticOnNhd ℂ f outer) (fz : f 0≠0) :
    ∃ g : ℂ→ℂ,AnalyticOnNhd ℂ g outer ∧ (∀ w∈inner,g w≠0) ∧
      ∀ w∈outer,f w=factors f w*g w := by
  let p:=factors f
  let g:=toMeromorphicNFOn (f/p) outer
  have hp (w : ℂ) : AnalyticAt ℂ p w := FactorizedRational.analyticAt (nonnegative af w)
  have hg : MeromorphicOn (f/p) outer := af.meromorphicOn.div (fun w _ => (hp w).meromorphicAt)
  have nf : MeromorphicNFOn g outer := meromorphicNFOn_toMeromorphicNFOn _ _
  have order (w : ℂ) (wo : w∈outer) : meromorphicOrderAt g w=meromorphicOrderAt f w-(zeros f w:WithTop ℤ) := by
    rw [meromorphicOrderAt_congr (hg.toMeromorphicNFOn_eq_self_on_nhdsNE wo),
      meromorphicOrderAt_div (af w wo).meromorphicAt (hp w).meromorphicAt,
      show meromorphicOrderAt p w=(zeros f w:WithTop ℤ) from
        FactorizedRational.meromorphicOrderAt_eq (zeros f) (finite_support f)]
  have ord0 (w : ℂ) (wi : w∈inner) : meromorphicOrderAt g w=0 := by
    rw [order w (subset wi),←count_order af fz w wi];simp
  have ag : AnalyticOnNhd ℂ g outer := by
    intro w wo
    apply (nf wo).meromorphicOrderAt_nonneg_iff_analyticAt.1
    by_cases wi : w∈inner
    · rw [ord0 w wi]
    · rw [order w wo,(zeros f).apply_eq_zero_of_notMem wi]
      simpa using (af w wo).meromorphicOrderAt_nonneg
  refine ⟨g,ag,fun w wi => (nf (subset wi)).meromorphicOrderAt_eq_zero_iff.1 (ord0 w wi),?_⟩
  intro w wo
  have pn := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hp w).meromorphicAt).1
    (FactorizedRational.meromorphicOrderAt_ne_top (zeros f))
  have eq : f =ᶠ[𝓝[≠] w] p*g := by
    filter_upwards [hg.toMeromorphicNFOn_eq_self_on_nhdsNE wo,pn] with v hv nv
    change _=p v*g v
    change g v=f v/p v at hv
    rw [hv];field_simp
  exact tendsto_nhds_unique_of_eventuallyEq ((af w wo).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (((hp w).mul (ag w wo)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) eq

#print axioms count_order
#print axioms remove
end ThreeCubesResearch.HBMTranslatedHeckeLandauFactor
