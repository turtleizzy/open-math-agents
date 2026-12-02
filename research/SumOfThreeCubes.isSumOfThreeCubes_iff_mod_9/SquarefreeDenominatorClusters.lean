import CubicClusterSquarefreeValues
import CubicDenominatorClusterTransfer

/-! Arbitrarily large families of squarefree, pairwise coprime exact
denominators with spread of the order of the least denominator to the
two-thirds power. Any prescribed finite set of primes can be excluded. -/
namespace ThreeCubesResearch.SquarefreeDenominatorClusters
open CubicDenominatorClusterTransfer SumOfThreeCubes PrimeDenominatorForms

def conditions {h : ℕ} (C : ℤ) (D : Fin h → ℤ) : Prop :=
  (∀ i, Squarefree (D i).natAbs) ∧ ∀ i j, |D i-D j|^3≤C*(D i)^2

def Clusters (n : ℤ) (h : ℕ) (selected : Fin 3 → Prop) : Prop :=
  ∃ C : ℤ, 0<C ∧ Families n h selected (conditions C)

private theorem forms (h : ℕ) : FromForms h conditions := by
  intro a b c d ha hc irr
  obtain ⟨C,cp,vals⟩ := CubicClusterSquarefreeValues.values ha hc irr h
  refine ⟨C,cp,?_⟩
  intro M mp H
  obtain ⟨x,y,all,cop,gap⟩ := vals M mp H
  refine ⟨x,y,fun i => ⟨(all i).1,(all i).2.1,(all i).2.2.1⟩,cop,?_,gap⟩
  intro i
  simpa only [Int.natAbs_abs] using (all i).2.2.2

theorem all_coordinates {n : ℤ} (adm : ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9]))
    (unrep : ¬IsSumOfThreeCubes n) (h : ℕ) : Clusters n h (fun _ => True) :=
  CubicDenominatorClusterTransfer.all_coordinates (forms h) adm unrep

theorem every_target {n : ℤ} (adm : ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9])) (h : ℕ) :
    ∃ i : Fin 3, Clusters n h (fun j => j=i) :=
  CubicDenominatorClusterTransfer.every_target (forms h) adm

#print axioms every_target
#print axioms all_coordinates
end ThreeCubesResearch.SquarefreeDenominatorClusters
