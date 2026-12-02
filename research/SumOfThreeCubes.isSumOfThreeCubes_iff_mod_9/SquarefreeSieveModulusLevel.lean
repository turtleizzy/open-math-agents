import SquarefreeSieveExponent

/-! Bounding the actual integer modulus of every nonzero coefficient of the blocked weight. -/
namespace ThreeCubesResearch.SquarefreeBonferroni
open Finset

theorem modulus_level (N B : ℕ) (hb : 0<B) (small : Finset ℕ) (P : BlockIndex→Finset ℕ)
    (pr : ∀p∈small,0<p) (disj : ∀i∈blockSet N,∀j∈blockSet N,i≠j → Disjoint (P i) (P j))
    (ds : Disjoint small ((blockSet N).biUnion P))
    (size : ∀j∈blockSet N,∀p∈P j, p≤(B^7)^(2^(3*N-blockNumber j))) (t : Finset ℕ)
    (sub : t⊆small∪(blockSet N).biUnion P)
    (non : withSmall small ((blockSet N).biUnion P) (blockWeight (blockSet N) P cutoffHalf) t≠0) :
    (∏p∈t,p)≤(∏p∈small,p)*(B^(2^(3*N)))^95 := by
  let J := blockSet N
  let R := J.biUnion P
  let h j := (t∩P j).card
  have cs (j) (hj:j∈J) : (t∩R)∩P j=t∩P j := by rw [inter_assoc,inter_eq_right.mpr (subset_biUnion_of_mem P hj)]
  have nz : SquarefreeSieveCoefficients.coefficient J h (fun j => 2*cutoffHalf j)≠0 := by
    have n := right_ne_zero_of_mul non
    change SquarefreeSieveCoefficients.coefficient J (fun j => ((t∩R)∩P j).card) (fun j => 2*cutoffHalf j)≠0 at n
    -- Only values on J occur in the coefficient.
    have same : J.prod (fun j => SquarefreeSieveCoefficients.upper (((t∩R)∩P j).card) (2*cutoffHalf j))=
        J.prod (fun j => SquarefreeSieveCoefficients.upper (h j) (2*cutoffHalf j)) :=
      prod_congr rfl fun j hj => by rw [cs j hj]
    unfold SquarefreeSieveCoefficients.coefficient at n ⊢
    rw [same] at n
    convert n using 2
    apply sum_congr rfl;intro k hk
    apply prod_congr rfl;intro j hj
    simp only [cs j hj,h]
  have deck : t∩R=J.biUnion (fun j => t∩P j) := by
    ext p;simp only [R,mem_inter,mem_biUnion];aesop
  have sj : Set.PairwiseDisjoint (↑J) (fun j => t∩P j) := fun i hi j hj ne =>
    (disj i hi j hj ne).mono inter_subset_right inter_subset_right
  have bound (j) (hj:j∈J) : (∏p∈t∩P j,p)≤(B^7)^(h j*2^(3*N-blockNumber j)) := by
    calc _ ≤ ∏_p∈t∩P j,(B^7)^(2^(3*N-blockNumber j)) := prod_le_prod' (fun p hp => size j hj p (mem_inter.mp hp).2)
         _ = _ := by rw [prod_const,←pow_mul,Nat.mul_comm]
  have f : (∏p∈t∩R,p)≤(B^7)^(∑j∈J,h j*2^(3*N-blockNumber j)) := by
    rw [deck,prod_biUnion sj,←Finset.prod_pow_eq_pow_sum]
    exact prod_le_prod' bound
  have maxE := integer_exponent N h nz
  have exp : (B^7)^(∑j∈J,h j*2^(3*N-blockNumber j))≤(B^(2^(3*N)))^95 := by
    rw [←pow_mul,←pow_mul,Nat.mul_comm (2^(3*N)) 95]
    exact Nat.pow_le_pow_right hb maxE
  have sc : (∏p∈t∩small,p)≤∏p∈small,p := prod_le_prod_of_subset_of_one_le inter_subset_right (fun _ _ => Nat.zero_le _) (fun p hp _ => pr p hp)
  have union : (t∩small)∪(t∩R)=t := by rw [←inter_union_distrib_left,inter_eq_left.mpr sub]
  rw [←union,prod_union (ds.mono inter_subset_right inter_subset_right)]
  exact Nat.mul_le_mul sc (f.trans exp)

#print axioms modulus_level
end ThreeCubesResearch.SquarefreeBonferroni
