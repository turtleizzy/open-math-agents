import SquarefreeSieveBoolean
import SquarefreeSieveModulusLevel

/-! An upper sieve weight on the same support as the checked lower Bonferroni
weight. Its independent-model mean is at most twenty times the true survival. -/
noncomputable section
namespace ThreeCubesResearch.CubicHarmonicUpperWeight
open Finset SquarefreeBonferroni
open scoped Classical

def upperWeight {α ι : Type*} [DecidableEq α] (J : Finset ι)
    (P : ι→Finset α) (r : ι→ℕ) (t : Finset α) : ℝ :=
  ∏j∈J,SquarefreeSieveCoefficients.upper (t∩P j).card (2*r j)

private theorem union_lower {ι : Type*} [DecidableEq ι] (J : Finset ι) (x : ι→ℝ)
    (non : ∀i∈J, 0≤x i) (unit : ∀i∈J, x i≤1) :
    1-(∑i∈J,x i)≤∏i∈J,(1-x i) := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert i J out ih =>
    have mem (j : ι) (h : j∈J) : j∈insert i J := mem_insert_of_mem h
    have i0 := non i (mem_insert_self ..)
    have i1 := unit i (mem_insert_self ..)
    have h := ih (fun j hj => non j (mem _ hj)) (fun j hj => unit j (mem _ hj))
    have sn : 0≤∑j∈J, x j := sum_nonneg (fun j hj => non j (mem _ hj))
    rw [sum_insert out,prod_insert out]
    linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr i1),mul_nonneg i0 sn]

theorem model {α : Type*} [DecidableEq α] (N : ℕ) (P : BlockIndex→Finset α)
    (disj : ∀i∈blockSet N,∀j∈blockSet N,i≠j → Disjoint (P i) (P j)) (g : α→ℝ)
    (small : ∀j∈blockSet N,∀p∈P j,0≤g p ∧ g p≤1/211)
    (mass : ∀j∈blockSet N,(∑p∈P j,g p)≤21/10) :
    evaluate ((blockSet N).biUnion P) (upperWeight (blockSet N) P cutoffHalf) g ≤
      20*∏p∈(blockSet N).biUnion P,(1-g p) := by
  let J := blockSet N
  let xs (j : BlockIndex) := (P j).toList.map g
  let U j := blockUpper (xs j) j.1
  let V j := survival (xs j)
  let E j := blockTail (xs j) j.1
  have good (j : BlockIndex) (hj : j∈J) : ∀ x∈xs j,0≤x ∧ x≤1/211 := by
    intro x hx; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    exact small j hj p (by simpa using hp)
  have sm j (hj : j∈J) : (xs j).sum≤21/10 := by simpa [xs] using mass j hj
  have Up j (hj : j∈J) : 0<U j :=
    lt_trans (by norm_num : (0:ℝ)<10/83) (block_reciprocal (xs j) (good j hj) (sm j hj) (3+j.1))
  have En j (hj : j∈J) : 0≤E j := elementary_nonneg _ (fun x hx => (good j hj x hx).1) _
  have ratios : (∑j∈J,E j/U j) < 95/100 := by
    calc _ ≤ ∑j∈J,(83/10:ℝ)*tailTerm j.1 := sum_le_sum (fun j hj => block_ratio _ _ (good j hj) (sm j hj))
         _ = 3*(83/10:ℝ)*∑i∈range N,tailTerm i := by simp [J,blockSet,sum_product,←mul_sum]; ring
         _ < _ := grouped_margin N
  have r0 j (hj : j∈J) : 0≤E j/U j := div_nonneg (En _ hj) (Up _ hj).le
  have r1 j (hj : j∈J) : E j/U j≤1 := by
    have h := single_le_sum (f:=fun j => E j/U j) r0 hj
    linarith
  have bound j (hj : j∈J) : U j*(1-E j/U j)≤V j := by
    have m := (model_block (xs j) (fun x hx =>
      ⟨(good j hj x hx).1,(good j hj x hx).2.trans (by norm_num)⟩) (3+j.1)).2
    have tr : 2*(3+j.1)+1=7+2*j.1 := by omega
    rw [tr] at m
    rw [mul_sub,mul_one,show U j*(E j/U j)=E j by field_simp [(Up _ hj).ne']]
    exact sub_le_iff_le_add.mpr (by change U j ≤ V j+E j; dsimp [U,V,E,blockUpper,blockTail] at *; linarith only [m])
  have product := prod_le_prod (fun j hj => mul_nonneg (Up _ hj).le (sub_nonneg.mpr (r1 _ hj))) bound
  rw [prod_mul_distrib] at product
  have ub := union_lower J (fun j => E j/U j) r0 r1
  have beta : (1/20:ℝ)≤∏j∈J,(1-E j/U j) := by linarith only [ub,ratios]
  have top := (mul_le_mul_of_nonneg_left beta (prod_nonneg (fun j hj => (Up j hj).le))).trans product
  have upperEq : evaluate (J.biUnion P) (upperWeight J P cutoffHalf) g=∏j∈J,U j := by
    change evaluate (J.biUnion P) (fun t => ∏j∈J,SquarefreeSieveCoefficients.upper (t∩P j).card (2*cutoffHalf j)) g=_
    rw [evaluate_partition J P disj (fun j (t : Finset α) => SquarefreeSieveCoefficients.upper t.card (2*cutoffHalf j)) g]
    apply prod_congr rfl; intro j _
    exact eval_upper (P j) g _
  have trueEq : (∏p∈J.biUnion P,(1-g p))=∏j∈J,V j := by
    rw [prod_biUnion (fun i hi j hj => disj i hi j hj)]
    apply prod_congr rfl; intro j _
    have aux (ls : List α) : survival (ls.map g) = (ls.map (fun p => 1-g p)).prod := by
      induction ls with
      | nil => simp [survival]
      | cons x ls ih => simp [survival,ih]
    simp [V,xs,aux]
  change evaluate (J.biUnion P) (upperWeight J P cutoffHalf) g≤20*∏p∈J.biUnion P,(1-g p)
  rw [upperEq,trueEq]; linarith only [top]

theorem support {α ι : Type*} [DecidableEq α] [DecidableEq ι] (J : Finset ι)
    (P : ι→Finset α) (small : Finset α) (r : ι→ℕ) (t : Finset α)
    (hne : withSmall small (J.biUnion P) (upperWeight J P r) t ≠ 0) :
    withSmall small (J.biUnion P) (blockWeight J P r) t ≠ 0 := by
  let v := t∩J.biUnion P
  have non : upperWeight J P r v ≠ 0 := right_ne_zero_of_mul hne
  have cut (j : ι) (hj : j∈J) : (v∩P j).card≤2*r j := by
    by_contra bad
    exact non (prod_eq_zero hj (if_neg bad))
  have eqn : blockWeight J P r v=upperWeight J P r v := by
    unfold blockWeight SquarefreeSieveCoefficients.coefficient upperWeight
    rw [sum_eq_zero,sub_zero]
    intro j hj
    apply prod_eq_zero hj
    have h := cut j hj
    simp [SquarefreeSieveCoefficients.tail,show (v∩P j).card ≠ 2*r j+1 by omega]
  change (-1:ℝ)^_ * blockWeight J P r v≠0
  rwa [eqn]

theorem unit {α ι : Type*} [DecidableEq α] (J : Finset ι)
    (P : ι→Finset α) (small : Finset α) (r : ι→ℕ) (t : Finset α) :
    |withSmall small (J.biUnion P) (upperWeight J P r) t|≤1 := by
  simp only [withSmall,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,upperWeight,Finset.abs_prod]
  apply prod_le_one (fun _ _ => abs_nonneg _)
  intro j _
  unfold SquarefreeSieveCoefficients.upper
  split <;> simp

theorem pointwise {α ι : Type*} [DecidableEq α] [DecidableEq ι] (J : Finset ι)
    (P : ι→Finset α) (disj : ∀i∈J,∀j∈J,i≠j → Disjoint (P i) (P j))
    (small : Finset α) (ds : Disjoint small (J.biUnion P)) (r : ι→ℕ) (hit : α→Bool) :
    (if ∀p∈small∪J.biUnion P,hit p=false then 1 else 0) ≤
    evaluate (small∪J.biUnion P) (withSmall small (J.biUnion P) (upperWeight J P r))
      (fun p => if hit p then 1 else 0) := by
  rw [eval_withSmall _ _ ds,←product_no_hits,prod_union ds]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg (fun p _ => by cases hit p <;> norm_num))
  let f (p : α) := if hit p then (1:ℝ) else 0
  rw [prod_biUnion (fun i hi j hj => disj i hi j hj)]
  change _ ≤ evaluate (J.biUnion P) (fun t => ∏j∈J,SquarefreeSieveCoefficients.upper (t∩P j).card (2*r j)) f
  rw [evaluate_partition J P disj (fun j (t : Finset α) => SquarefreeSieveCoefficients.upper t.card (2*r j)) f]
  apply prod_le_prod (fun j _ => prod_nonneg (fun p _ => by cases hit p <;> norm_num))
  intro j _
  rw [show f=(fun p => if hit p then (1:ℝ) else 0) from rfl,bool_upper,product_no_hits]
  have nil : ((P j).toList.filter hit).length=0 ↔ ∀p∈P j,hit p=false := by simp [List.filter_eq_nil_iff]
  have b := bonferroni ((P j).toList.filter hit).length (r j)
  have u : ((survived ((P j).toList.filter hit).length : ℤ) : ℝ) ≤
      (upper ((P j).toList.filter hit).length (r j) : ℤ) := by exact_mod_cast b.1
  simpa [survived,nil,apply_ite] using u

#print axioms model
#print axioms support
#print axioms pointwise
end ThreeCubesResearch.CubicHarmonicUpperWeight
