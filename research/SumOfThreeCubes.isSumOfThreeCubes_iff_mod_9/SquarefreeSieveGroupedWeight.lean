import SquarefreeSieveWeight

/-! The grouped main term and exact inclusion-exclusion for the fixed small primes. -/
namespace ThreeCubesResearch.SquarefreeBonferroni
open Finset

abbrev BlockIndex := ℕ×Fin 3
def blockSet (N : ℕ) : Finset BlockIndex := range N ×ˢ univ
def cutoffHalf (j : BlockIndex) := 3+j.1

private theorem survival_product {α : Type*} [DecidableEq α] (P : Finset α) (g : α→ℝ) :
    survival (P.toList.map g)=∏p∈P,(1-g p) := by
  have h (xs : List α) : survival (xs.map g)=(xs.map (fun p => 1-g p)).prod := by
    induction xs with
    | nil => simp [survival]
    | cons x xs ih => simp [survival,ih]
  rw [h];simp

theorem grouped_weight {α : Type*} [DecidableEq α] (N : ℕ) (P : BlockIndex→Finset α)
    (disj : ∀i∈blockSet N,∀j∈blockSet N,i≠j → Disjoint (P i) (P j)) (g : α→ℝ)
    (small : ∀j∈blockSet N,∀p∈P j, 0≤g p ∧ g p≤1/211)
    (mass : ∀j∈blockSet N,(∑p∈P j,g p)≤21/10) :
    (1/20:ℝ)*(∏p∈(blockSet N).biUnion P,(1-g p)) ≤
      evaluate ((blockSet N).biUnion P) (blockWeight (blockSet N) P cutoffHalf) g := by
  let xs (j : ℕ) (i : Fin 3) := (P (j,i)).toList.map g
  have good (j) (hj:j<N) (i:Fin 3) : ∀x∈xs j i,0≤x ∧ x≤1/211 := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    exact small (j,i) (by simp [blockSet,hj]) p (by simpa using hp)
  have lm (j) (hj:j<N) (i : Fin 3) : (xs j i).sum≤21/10 := by
    simpa [xs] using mass (j,i) (by simp [blockSet,hj])
  have nz (j : BlockIndex) (hj:j∈blockSet N) : truncation ((P j).toList.map g) (2*cutoffHalf j)≠0 := by
    have lt : j.1<N := (mem_range.mp (mem_product.mp hj).1)
    have h := block_reciprocal (xs j.1 j.2) (good j.1 lt j.2) (lm j.1 lt j.2) (cutoffHalf j)
    exact ne_of_gt (lt_trans (by norm_num) h)
  rw [weighted_model _ _ disj _ _ nz,prod_biUnion (fun i hi j hj => disj i hi j hj)]
  have b := blocked_main_term N xs good lm
  dsimp [blockSet,blockUpper,blockTail,xs,cutoffHalf] at b ⊢
  simp only [prod_product,sum_product, survival_product] at b ⊢
  simpa only [show ∀j:ℕ,2*(3+j)+1=7+2*j by intro j;omega] using b

noncomputable def withSmall {α : Type*} [DecidableEq α] (small rest : Finset α)
    (w : Finset α→ℝ) (t : Finset α) := (-1:ℝ)^(t∩small).card*w (t∩rest)

theorem eval_withSmall {α : Type*} [DecidableEq α] (small rest : Finset α) (hd : Disjoint small rest)
    (w : Finset α→ℝ) (f : α→ℝ) :
    evaluate (small∪rest) (withSmall small rest w) f=(∏ p∈small,(1-f p))*evaluate rest w f := by
  rw [show (∏p∈small,(1-f p))=evaluate small (fun t => (-1:ℝ)^t.card) f by
    simp only [sub_eq_add_neg,prod_one_add,evaluate,prod_neg]]
  exact (evaluate_disjoint small rest hd (fun t => (-1:ℝ)^t.card) w f).symm

#print axioms grouped_weight
#print axioms eval_withSmall
end ThreeCubesResearch.SquarefreeBonferroni
