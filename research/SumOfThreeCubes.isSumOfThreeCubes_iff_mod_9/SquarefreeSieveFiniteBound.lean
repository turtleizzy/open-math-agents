import SquarefreeSieveBoolean
import SquarefreeCubicWeightedError

/-! A single finite inequality for the actual cubic rough-value census. -/
namespace ThreeCubesResearch.SquarefreeBonferroni
open Finset SquarefreeCubicDensities

noncomputable def survivors (a b c d : ℤ) (X : ℕ) (P : Finset ℕ) :=
  ((Ico X (2*X)) ×ˢ (Ico X (2*X))).filter (fun z => ∀p∈P, actualHit a b c d z p=false)

def gridSurvivors (hit : ℕ × ℕ → ℕ → Bool) (X : ℕ) (P : Finset ℕ) :=
  ((Ico X (2*X)) ×ˢ (Ico X (2*X))).filter (fun z => ∀p∈P, hit z p=false)

theorem grid_finite_bound (a b c d : ℤ) (cop:IsCoprime a d) (model : RoughGrid a b c d) (X N : ℕ) (small : Finset ℕ) (P : BlockIndex→Finset ℕ)
    (disj : ∀i∈blockSet N,∀j∈blockSet N,i≠j → Disjoint (P i) (P j))
    (ds : Disjoint small ((blockSet N).biUnion P)) (prime : ∀p∈small∪(blockSet N).biUnion P,p.Prime)
    (hs : ∀p∈small,model.weight p≤1)
    (hg : ∀j∈blockSet N,∀p∈P j,0≤model.weight p ∧ model.weight p≤1/211)
    (hm : ∀j∈blockSet N,(∑p∈P j,model.weight p)≤21/10)
    (Q V e : ℕ) (he : 0<e) (hV:Q≤V^e)
    (hQ : ∀t∈(small∪(blockSet N).biUnion P).powerset,
      withSmall small ((blockSet N).biUnion P) (blockWeight (blockSet N) P cutoffHalf) t≠0 → (∏p∈t,p)≤Q) :
    let W := small∪(blockSet N).biUnion P
    (X:ℝ)^2*(1/20)*(∏p∈W,(1-model.weight p)) ≤
      ((gridSurvivors model.hit X W).card:ℝ) + Q*(3^(3^e)*V:ℕ)*(2*(X:ℝ)+Q) := by
  dsimp only
  let J := blockSet N
  let R := J.biUnion P
  let v := blockWeight J P cutoffHalf
  let w := withSmall small R v
  let g := model.weight
  let G := Ico X (2*X) ×ˢ Ico X (2*X)
  have dist := grid_discrepancy a b c d cop model X (small∪R) prime w (fun t _ => extended_abs J P small cutoffHalf t) Q V e he hQ hV
  have grouped := grouped_weight N P disj g hg hm
  have ext : (1/20:ℝ)*(∏p∈small∪R,(1-g p)) ≤ evaluate (small∪R) w g := by
    rw [prod_union ds,show w=withSmall small R v by rfl,eval_withSmall small R ds]
    have nn : 0≤∏p∈small,(1-g p) := prod_nonneg (fun p hp => sub_nonneg.mpr (hs p hp))
    simpa only [v,J,R,mul_left_comm] using mul_le_mul_of_nonneg_left grouped nn
  have total : (∑z∈G,evaluate (small∪R) w (fun p => if model.hit z p then 1 else 0))≤
      ((gridSurvivors model.hit X (small∪R)).card:ℝ) := by
    calc _ ≤ ∑z∈G,if ∀p∈small∪R,model.hit z p=false then (1:ℝ) else 0 :=
            sum_le_sum (fun z _ => extended_pointwise J P disj small ds cutoffHalf (model.hit z))
         _ = _ := by simp [gridSurvivors,G,Finset.sum_boole]
  have lower := (abs_le.mp dist).1
  have mz := mul_le_mul_of_nonneg_left ext (by positivity : 0≤(X:ℝ)^2)
  change (X:ℝ)^2*(1/20)*(∏p∈small∪R,(1-g p))≤_
  rw [mul_assoc]
  change _≤((gridSurvivors model.hit X (small∪R)).card:ℝ)+_
  dsimp only [G,g] at total mz
  linarith

theorem finite_bound (a b c d : ℤ) (cop:IsCoprime a d) (X N : ℕ) (small : Finset ℕ) (P : BlockIndex→Finset ℕ)
    (disj : ∀i∈blockSet N,∀j∈blockSet N,i≠j → Disjoint (P i) (P j))
    (ds : Disjoint small ((blockSet N).biUnion P)) (prime : ∀p∈small∪(blockSet N).biUnion P,p.Prime)
    (hs : ∀p∈small,density a b c d p≤1)
    (hg : ∀j∈blockSet N,∀p∈P j,0≤density a b c d p ∧ density a b c d p≤1/211)
    (hm : ∀j∈blockSet N,(∑p∈P j,density a b c d p)≤21/10)
    (Q V e : ℕ) (he : 0<e) (hV:Q≤V^e)
    (hQ : ∀t∈(small∪(blockSet N).biUnion P).powerset,
      withSmall small ((blockSet N).biUnion P) (blockWeight (blockSet N) P cutoffHalf) t≠0 → (∏p∈t,p)≤Q) :
    let W := small∪(blockSet N).biUnion P
    (X:ℝ)^2*(1/20)*(∏p∈W,(1-density a b c d p)) ≤
      ((survivors a b c d X W).card:ℝ) + Q*(3^(3^e)*V:ℕ)*(2*(X:ℝ)+Q) :=
  grid_finite_bound a b c d cop (homogeneousGrid a b c d cop) X N small P disj ds prime hs hg hm Q V e he hV hQ

#print axioms finite_bound
end ThreeCubesResearch.SquarefreeBonferroni
