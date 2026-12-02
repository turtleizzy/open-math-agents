import PrimeDenominatorForms
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A two-prime denominator forces one of two witnessed prime cancellations to
fail at a fixed unrepresented target. The finite counting theorem isolates
the exact two analytic estimates used to deduce reciprocal prime mass. -/
noncomputable section
namespace ThreeCubesResearch.SemiprimeHarmonicCancellation
open Finset SumOfThreeCubes
open scoped Classical

def Fails (n : ℤ) (a b p : ℕ) : Prop :=
  p.Prime ∧ ¬(p:ℤ)∣n ∧ ∃ q : ℕ, (q=1 ∨ q.Prime) ∧ q<p ∧ q^b≤p^a ∧
    ¬(q≠1 ∧ (q:ℤ)∣n) ∧ IsSumOfThreeCubes (((p:ℤ)*q)^3*n) ∧
    ¬IsSumOfThreeCubes ((q:ℤ)^3*n)

theorem local_record {n : ℤ} (unrep : ¬IsSumOfThreeCubes n) {a b p q : ℕ}
    (pp : p.Prime) (qp : q.Prime) (order : q<p) (size : q^b≤p^a)
    (pn : ¬(p:ℤ)∣n) (qn : ¬(q:ℤ)∣n)
    (rep : IsSumOfThreeCubes (((p:ℤ)*q)^3*n)) : Fails n a b q ∨ Fails n a b p := by
  by_cases co : IsSumOfThreeCubes ((q:ℤ)^3*n)
  · left
    refine ⟨qp,qn,1,Or.inl rfl,qp.one_lt,by simpa using (one_le_pow₀ qp.one_le : 1≤q^a),
      by simp,by simpa using co,by simpa using unrep⟩
  · exact Or.inr ⟨pp,pn,q,Or.inr qp,order,size,fun h => qn h.2,rep,co⟩

theorem finite_mass {ι : Type*} [DecidableEq ι] (S : Finset ι) (T : Finset ℕ)
    (p q : ι→ℕ) {n : ℤ} {a b : ℕ} (unrep : ¬IsSumOfThreeCubes n)
    (pairs : ∀ i ∈ S, (p i).Prime ∧ (q i).Prime ∧ q i < p i ∧
      (q i)^b ≤ (p i)^a ∧ ¬(p i:ℤ)∣n ∧ ¬(q i:ℤ)∣n ∧ p i∈T ∧ q i∈T ∧
      IsSumOfThreeCubes (((p i:ℤ)*q i)^3*n))
    (A main err : ℝ) (lower : main ≤ S.card)
    (upper : ∀ E : Finset ℕ, E⊆T →
      (((S.filter (fun i => p i∈E ∨ q i∈E)).card:ℕ):ℝ) ≤
      A*(∑ r ∈ E, (1:ℝ)/r)+err) :
    main ≤ A*(∑ r ∈ T.filter (Fails n a b), (1:ℝ)/r)+err := by
  classical
  let E := T.filter (Fails n a b)
  have covers : S.filter (fun i => p i∈E ∨ q i∈E) = S := by
    apply filter_eq_self.mpr
    intro i hi
    obtain ⟨pp,qp,lt,size,pn,qn,pT,qT,repr⟩ := pairs i hi
    rcases local_record unrep pp qp lt size pn qn repr with fail | fail
    · exact Or.inr (mem_filter.mpr ⟨qT,fail⟩)
    · exact Or.inl (mem_filter.mpr ⟨pT,fail⟩)
  have up := upper E (filter_subset ..)
  rw [covers] at up
  exact lower.trans up

#print axioms local_record
#print axioms finite_mass
end ThreeCubesResearch.SemiprimeHarmonicCancellation
