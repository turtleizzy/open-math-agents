import CubicHarmonicBlockingDensity
import HarmonicCubeCancellation
import SquarefreeMertensReference

/-! For each admissible integer the zero upper harmonic density of true prime
cancellation failures is equivalent to integral solubility. At a counterexample
even the lower harmonic density is positive. -/
noncomputable section
namespace ThreeCubesResearch.PositiveDensityCubeCancellation
open Finset Filter PrimeDenominatorForms SumOfThreeCubes DegreeOnePrimeEuler
  SquarefreeMertensBlocks HarmonicCubeCancellation CubicHarmonicObstructionCover
  CubicHarmonicRoughRows SquarefreeBonferroni
open scoped Classical Topology

theorem obstruction (n : ℤ) (adm : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]))
    (unrep : ¬IsSumOfThreeCubes n) :
    ∃c₀:ℝ,0<c₀ ∧ ∀ᶠ X : ℕ in atTop,
      c₀*Real.log (Real.log X)≤exceptionalMass (FailsAt n) X := by
  obtain ⟨a,b,c,d,ha,hc,irr,repr⟩ := of_admissible adm unrep
  let K := max 3 n.natAbs
  apply CubicHarmonicBlockingDensity.density classical_mertens a b c d ha hc irr (FailsAt n) K
  intro z _ nz sq rough
  let f := val a b c d z
  have rr : IsSumOfThreeCubes ((f.natAbs:ℤ)^3*n) := by
    have h := repr z.1 z.2
    change IsSumOfThreeCubes (f^3*n) at h
    rw [Int.natCast_natAbs];rcases abs_choice f with e|e
    · rw [e];exact h
    · rw [e];obtain ⟨x,y,z,eq⟩ := h;exact ⟨-x,-y,-z,by linear_combination -eq⟩
  have large (p : ℕ) (pp : p.Prime) (pd : p∣f.natAbs) : K<p := by
    by_contra! le
    exact rough p ((mem_pool p K).mpr ⟨pp,le⟩) (Int.natCast_dvd.mpr pd)
  obtain ⟨p,pd,fail⟩ := hit unrep (Int.natAbs_pos.mpr nz) sq large rr
  exact ⟨p,fail.1,fail,Int.natCast_dvd.mpr pd⟩

def ZeroUpperDensity (E : ℕ→Prop) : Prop :=
  ∀ε:ℝ,0<ε → ∀ᶠ X : ℕ in atTop, exceptionalMass E X≤ε*Real.log (Real.log X)

theorem integrality_iff_zero_upper_density (n : ℤ) (adm : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) :
    IsSumOfThreeCubes n ↔ ZeroUpperDensity (FailsAt n) := by
  have positive : ∀ᶠ X : ℕ in atTop,0<Real.log (Real.log X) := by
    have h := (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually_gt_atTop 0
    exact h
  constructor
  · intro rep ε εp
    have empty (p : ℕ) : ¬FailsAt n p := by
      rintro ⟨_,_,_,q,_,_,_,_,_,_,unrep⟩
      obtain ⟨x,y,z,e⟩ := rep
      exact unrep ⟨q*x,q*y,q*z,by rw [e]; ring⟩
    filter_upwards [positive] with X hx
    simpa [exceptionalMass,empty] using (mul_pos εp hx).le
  · intro zero
    by_contra no
    obtain ⟨c,hc,h⟩ := obstruction n adm no
    obtain ⟨X,hx,ux,lx⟩ := ((positive.and ((zero (c/2) (by positivity)).and h))).exists
    exact (not_lt_of_ge (lx.trans ux)) (mul_lt_mul_of_pos_right (by linarith : c/2<c) hx)

/-- Arbitrarily large cutoffs of small normalized mass already suffice. -/
theorem integrality_iff_zero_lower_density (n : ℤ) (adm : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) :
    IsSumOfThreeCubes n ↔ ∀ ε : ℝ,0<ε → ∀ L : ℕ,∃ X : ℕ,L≤X ∧
      exceptionalMass (FailsAt n) X≤ε*Real.log (Real.log X) := by
  constructor
  · intro rep ε pos L
    exact ((eventually_ge_atTop L).and (((integrality_iff_zero_upper_density n adm).mp rep) ε pos)).exists
  · intro sparse
    by_contra no
    obtain ⟨c,hc,mass⟩ := obstruction n adm no
    have positive : ∀ᶠ X : ℕ in atTop,0<Real.log (Real.log X) :=
      (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually_gt_atTop 0
    obtain ⟨L,hL⟩ := eventually_atTop.mp (mass.and positive)
    obtain ⟨X,xl,hX⟩ := sparse (c/2) (by positivity) L
    obtain ⟨lower,lp⟩ := hL X xl
    exact (not_lt_of_ge (lower.trans hX)) (mul_lt_mul_of_pos_right (by linarith : c/2<c) lp)

#print axioms integrality_iff_zero_lower_density
#print axioms obstruction
#print axioms integrality_iff_zero_upper_density
end ThreeCubesResearch.PositiveDensityCubeCancellation
