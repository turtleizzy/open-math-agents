import SquarefreeSieveBlockValues
import SquarefreeBonferroniMainTerm

/-! The same multilinear weight bounds actual Boolean survival from below
and evaluates to the blocked independent main term. -/
namespace ThreeCubesResearch.SquarefreeBonferroni
open Finset

noncomputable def blockWeight {α ι : Type*} [DecidableEq α] [DecidableEq ι] (J : Finset ι)
    (P : ι→Finset α) (r : ι→ℕ) (t : Finset α) :=
  SquarefreeSieveCoefficients.coefficient J (fun j => (t∩P j).card) (fun j => 2*r j)

theorem weighted_pointwise {α ι : Type*} [DecidableEq α] [DecidableEq ι] (J : Finset ι)
    (P : ι→Finset α) (disj : ∀i∈J,∀j∈J,i≠j → Disjoint (P i) (P j)) (r : ι→ℕ) (hit : α→Bool) :
    evaluate (J.biUnion P) (blockWeight J P r) (fun p => if hit p then 1 else 0) ≤
    ∏j∈J,((survived ((P j).toList.filter hit).length:ℤ):ℝ) := by
  let h j := ((P j).toList.filter hit).length
  unfold blockWeight
  rw [evaluate_lower J P disj (fun j => 2*r j)]
  dsimp only
  simp_rw [bool_upper]
  have func (i j : ι) :
      evaluate (P i) (fun s => if i=j then SquarefreeSieveCoefficients.tail s.card (2*r i) else SquarefreeSieveCoefficients.upper s.card (2*r i))
        (fun p => if hit p then 1 else 0) =
      ((if i=j then ((h i).choose (2*r i+1):ℤ) else upper (h i) (r i)):ℝ) := by
    by_cases eq:i=j
    · simp [eq,bool_tail,h]
    · simp only [if_neg eq,bool_upper,h]
  simp_rw [func]
  exact_mod_cast pointwise J h r

private theorem product_ratio {ι : Type*} [DecidableEq ι] (J : Finset ι) (U E : ι→ℝ) (k : ι)
    (hk:k∈J) (nz:U k≠0) : (∏j∈J,if j=k then E j else U j) = (∏j∈J,U j)*(E k/U k) := by
  rw [←prod_erase_mul _ _ hk,if_pos rfl,←prod_erase_mul _ U hk]
  have h : (∏j∈J.erase k,if j=k then E j else U j)=∏j∈J.erase k,U j :=
    prod_congr rfl (fun j hj => if_neg (mem_erase.mp hj).1)
  rw [h];field_simp

theorem weighted_model {α ι : Type*} [DecidableEq α] [DecidableEq ι] (J : Finset ι)
    (P : ι→Finset α) (disj : ∀i∈J,∀j∈J,i≠j → Disjoint (P i) (P j)) (r : ι→ℕ) (f : α→ℝ)
    (nz : ∀j∈J,truncation ((P j).toList.map f) (2*r j)≠0) :
    let U j := truncation ((P j).toList.map f) (2*r j)
    let E j := elementary ((P j).toList.map f) (2*r j+1)
    evaluate (J.biUnion P) (blockWeight J P r) f=(∏j∈J,U j)*(1-∑k∈J,E k/U k) := by
  dsimp only
  let U j := truncation ((P j).toList.map f) (2*r j)
  let E j := elementary ((P j).toList.map f) (2*r j+1)
  unfold blockWeight
  rw [evaluate_lower J P disj (fun j => 2*r j)]
  dsimp only
  simp_rw [eval_upper]
  have func (i j : ι) :
      evaluate (P i) (fun s => if i=j then SquarefreeSieveCoefficients.tail s.card (2*r i) else SquarefreeSieveCoefficients.upper s.card (2*r i)) f=
      if i=j then E i else U i := by by_cases eq:i=j <;> simp [eq,eval_upper,eval_tail,E,U]
  simp_rw [func]
  change (∏j∈J,U j)-(∑k∈J,∏j∈J,if j=k then E j else U j)=_
  have factor : (∑k∈J,∏j∈J,if j=k then E j else U j)=∑k∈J,(∏j∈J,U j)*(E k/U k) :=
    sum_congr rfl (fun k hk => product_ratio J U E k hk (nz k hk))
  rw [factor,←mul_sum];ring

#print axioms weighted_pointwise
#print axioms weighted_model
end ThreeCubesResearch.SquarefreeBonferroni
