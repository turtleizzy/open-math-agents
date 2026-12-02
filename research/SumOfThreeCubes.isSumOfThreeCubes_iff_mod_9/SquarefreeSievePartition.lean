import SquarefreeBonferroniExpansion
import SquarefreeSieveCoefficients

/-! The exact expansion of the lower sieve across an arbitrary family of disjoint blocks. -/
namespace ThreeCubesResearch.SquarefreeBonferroni
open Finset

private theorem inter_child {α : Type*} [DecidableEq α] (t A B : Finset α) (h:B⊆A) : (t∩A)∩B=t∩B := by
  rw [inter_assoc,inter_eq_right.mpr h]

theorem evaluate_partition {α ι : Type*} [DecidableEq α] [DecidableEq ι] (J : Finset ι)
    (P : ι→Finset α) (disj : ∀i∈J,∀j∈J,i≠j → Disjoint (P i) (P j))
    (w : ι→Finset α→ℝ) (f : α→ℝ) :
    evaluate (J.biUnion P) (fun t => ∏j∈J,w j (t∩P j)) f = ∏j∈J,evaluate (P j) (w j) f := by
  induction J using Finset.induction_on with
  | empty => simp [evaluate]
  | @insert i J hi ih =>
    have ds : Disjoint (P i) (J.biUnion P) := by
      rw [Finset.disjoint_left];intro a ha hb
      obtain ⟨j,hj,mem⟩ := mem_biUnion.mp hb
      exact Finset.disjoint_left.mp (disj i (mem_insert_self _ _) j (mem_insert_of_mem hj) (fun eq => hi (eq ▸ hj))) ha mem
    have di : ∀i∈J,∀j∈J,i≠j → Disjoint (P i) (P j) :=
      fun a ha b hb => disj a (mem_insert_of_mem ha) b (mem_insert_of_mem hb)
    rw [biUnion_insert,prod_insert hi,←ih di,evaluate_disjoint _ _ ds]
    congr 1;funext t
    rw [prod_insert hi]
    congr 1;apply prod_congr rfl;intro j hj
    rw [inter_child t (J.biUnion P) (P j) (subset_biUnion_of_mem P hj)]

private theorem evaluate_sums {α ι : Type*} [DecidableEq α] (P : Finset α) (J : Finset ι)
    (w : ι→Finset α→ℝ) (f : α→ℝ) :
    evaluate P (fun t => ∑j∈J,w j t) f = ∑j∈J,evaluate P (w j) f := by
  simp [evaluate,sum_mul];rw [sum_comm]

theorem evaluate_lower {α ι : Type*} [DecidableEq α] [DecidableEq ι] (J : Finset ι)
    (P : ι→Finset α) (disj : ∀i∈J,∀j∈J,i≠j → Disjoint (P i) (P j)) (r : ι→ℕ) (f : α→ℝ) :
    let U j (s : Finset α) := SquarefreeSieveCoefficients.upper s.card (r j)
    let E j (s : Finset α) := SquarefreeSieveCoefficients.tail s.card (r j)
    evaluate (J.biUnion P) (fun t => SquarefreeSieveCoefficients.coefficient J (fun j => (t∩P j).card) r) f=
      (∏j∈J,evaluate (P j) (U j) f)-
      ∑k∈J,∏j∈J,evaluate (P j) (fun s => if j=k then E j s else U j s) f := by
  dsimp only
  let U j (s : Finset α) := SquarefreeSieveCoefficients.upper s.card (r j)
  let E j (s : Finset α) := SquarefreeSieveCoefficients.tail s.card (r j)
  let L k j (s : Finset α) := if j=k then E j s else U j s
  have sub (u v : Finset α→ℝ) : evaluate (J.biUnion P) (fun t => u t-v t) f=
      evaluate (J.biUnion P) u f-evaluate (J.biUnion P) v f := by simp [evaluate,sub_mul,sum_sub_distrib]
  change evaluate (J.biUnion P) (fun t => (∏j∈J,U j (t∩P j))-(∑k∈J,∏j∈J,L k j (t∩P j))) f = _
  rw [sub,evaluate_partition J P disj U f,evaluate_sums]
  congr 1;apply sum_congr rfl;intro k hk
  exact evaluate_partition J P disj (L k) f

#print axioms evaluate_lower
end ThreeCubesResearch.SquarefreeBonferroni
