import Dec30CubeDetectFiber

/-! Grouping the prime-ideal series by rational prime norm. -/
namespace ThreeCubesResearch.CubeDetect

open NumberField Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section
open Ideal

variable {K : Type} [Field K] [NumberField K] {L p : ℕ} {m : ℤ}
open HBMTranslatedHeckeDegreeOneMertens HBMTranslatedHeckeMertens
  HBMTranslatedHeckeAbsolute HBMTranslatedIdealCounting HBMTranslatedHeckeEuler
  Filter Topology
open scoped nonZeroDivisors


def value (f : ℕ → ℝ) (s : ℝ) := ∑' p : ℕ, f p * (p:ℝ)^(-s)
def mass (K : Type) [Field K] [NumberField K] (p : ℕ) : ℝ := Nat.card (Fiber K p)

theorem grouped (K : Type) [Field K] [NumberField K] {s : ℝ} (a : 1< s) :
    value (mass K) s = ∑' P : First K, power s P.val := by
  let f : First K → ℝ := fun P => power s P.val
  let e := Equiv.sigmaFiberEquiv (index (K:=K))
  have ab : Summable (power s : PrimeIdeals K → ℝ) :=
    (summable_ideals K a).subtype (fun I : NZ K => I.val.IsMaximal)
  have v : Summable f := ab.subtype (fun P => (HBMTranslatedIdealCounting.norm K P.val).Prime)
  have g : Summable (fun x => f (e x)) := v.comp_injective e.injective
  refine Eq.trans ?_ (e.tsum_eq f)
  rw [g.tsum_sigma]
  unfold value
  apply tsum_congr
  intro p
  let : Fintype (Fiber K p) := Fintype.ofFinite _
  change mass K p * (p:ℝ)^(-s) = ∑' X : Fiber K p, f X.val
  have w (X : Fiber K p) : f X.val = (p:ℝ)^(-s) := by
    change (index X.val:ℝ)^(-s) = _
    rw [X.property]
  simp_rw [w]
  rw [tsum_fintype,sum_const,card_univ,nsmul_eq_mul,mass,Nat.card_eq_fintype_card]

theorem mass_limit (K : Type) [Field K] [NumberField K] :
    Tendsto (fun s : ℝ => value (mass K) s + Real.log (s-1)) (𝓝[>] 1)
      (𝓝 (HBMTranslatedHeckeDegreeOneMertens.constant K)) := by
  apply (HBMTranslatedHeckeDegreeOneMertens.asymptotic K).congr'
  filter_upwards [self_mem_nhdsWithin] with s h
  rw [grouped K (show 1< s from h)]

#print axioms mass_limit
end

end ThreeCubesResearch.CubeDetect
