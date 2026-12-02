import SemiprimeHarmonicCancellation

/-! Prime-by-prime restrictions on both ends of a semiprime cancellation.
The analytic incidence hypotheses are explicit. -/
noncomputable section
namespace ThreeCubesResearch.SemiprimeProgressionDescent
open Finset SumOfThreeCubes
open scoped Classical

def Fails (n : ℤ) (S : ℕ → Prop) (a b p : ℕ) : Prop :=
  p.Prime ∧ S p ∧ ¬(p : ℤ)∣n ∧ ∃ q : ℕ, (q=1 ∨ (q.Prime ∧ S q)) ∧
    q<p ∧ q^b≤p^a ∧ ¬(q≠1 ∧ (q:ℤ)∣n) ∧ IsSumOfThreeCubes (((p:ℤ)*q)^3*n) ∧
    ¬IsSumOfThreeCubes ((q:ℤ)^3*n)

theorem hit {n : ℤ} {S : ℕ → Prop} {a b p q : ℕ}
    (unrep : ¬IsSumOfThreeCubes n) (pp : p.Prime) (qp : q.Prime)
    (sp : S p) (sq : S q) (order : q<p) (size : q^b≤p^a)
    (pn : ¬(p:ℤ)∣n) (qn : ¬(q:ℤ)∣n)
    (rep : IsSumOfThreeCubes (((p:ℤ)*q)^3*n)) : Fails n S a b q ∨ Fails n S a b p := by
  by_cases co : IsSumOfThreeCubes ((q:ℤ)^3*n)
  · left
    exact ⟨qp,sq,qn,1,Or.inl rfl,qp.one_lt,by simpa using (one_le_pow₀ qp.one_le : 1≤q^a),
      by simp,by simpa using co,by simpa using unrep⟩
  · exact Or.inr ⟨pp,sp,pn,q,Or.inr ⟨qp,sq⟩,order,size,fun h => qn h.2,rep,co⟩

theorem finite_mass {ι : Type*} [DecidableEq ι] (rows : Finset ι) (T : Finset ℕ)
    (S : ℕ → Prop) (p q : ι→ℕ) {n : ℤ} {a b : ℕ} (unrep : ¬IsSumOfThreeCubes n)
    (pairs : ∀ i ∈ rows, (p i).Prime ∧ (q i).Prime ∧ S (p i) ∧ S (q i) ∧
      q i < p i ∧ (q i)^b ≤ (p i)^a ∧ ¬(p i:ℤ)∣n ∧ ¬(q i:ℤ)∣n ∧ p i∈T ∧ q i∈T ∧
      IsSumOfThreeCubes (((p i:ℤ)*q i)^3*n))
    (A main err : ℝ) (lower : main ≤ rows.card)
    (upper : ∀ E : Finset ℕ, E⊆T →
      (((rows.filter (fun i => p i∈E ∨ q i∈E)).card:ℕ):ℝ) ≤
      A*(∑ l ∈ E, (1:ℝ)/l)+err) :
    main ≤ A*(∑ l ∈ T.filter (Fails n S a b), (1:ℝ)/l)+err := by
  classical
  let E := T.filter (Fails n S a b)
  have covers : rows.filter (fun i => p i∈E ∨ q i∈E) = rows := by
    apply filter_eq_self.mpr
    intro i hi
    obtain ⟨pp,qp,sp,sq,lt,size,pn,qn,pT,qT,repr⟩ := pairs i hi
    rcases hit unrep pp qp sp sq lt size pn qn repr with fail | fail
    · exact Or.inr (mem_filter.mpr ⟨qT,fail⟩)
    · exact Or.inl (mem_filter.mpr ⟨pT,fail⟩)
  have up := upper E (filter_subset ..)
  rw [covers] at up
  exact lower.trans up

/-- An averaged lower estimate uniform over sets gives a bound for the total
weight of prime ideals having fewer than their expected number of partners. -/
theorem small_fibers {ι : Type*} [DecidableEq ι] (T : Finset ι)
    (count weight : ι → ℝ) (err : ℝ)
    (lower : ∀ E ⊆ T, (∑ i ∈ E, weight i)-err ≤ ∑ i ∈ E, count i) :
    ∑ i ∈ T.filter (fun i => count i ≤ weight i / 2), weight i ≤ 2*err := by
  classical
  let E := T.filter (fun i => count i ≤ weight i / 2)
  have h := lower E (filter_subset ..)
  have scant : (∑ i ∈ E, count i) ≤ ∑ i ∈ E, weight i / 2 :=
    sum_le_sum fun i hi => (mem_filter.mp hi).2
  rw [←sum_div] at scant
  linarith

#print axioms hit
#print axioms finite_mass
#print axioms small_fibers
end ThreeCubesResearch.SemiprimeProgressionDescent
