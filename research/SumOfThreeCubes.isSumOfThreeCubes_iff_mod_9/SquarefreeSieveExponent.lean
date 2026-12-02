import SquarefreeSieveGroupedWeight
import SquarefreeBonferroniLevel

/-! The exact integer support bound for blocks along the tower B, B², B⁴, … . -/
namespace ThreeCubesResearch.SquarefreeBonferroni
open Finset

def blockNumber (j : BlockIndex) : ℕ := 3*j.1+j.2.val

theorem blockNumber_lt {N : ℕ} {j : BlockIndex} (hj:j∈blockSet N) : blockNumber j<3*N := by
  have h := mem_range.mp (mem_product.mp hj).1
  have := j.2.isLt
  dsimp [blockNumber];omega

private theorem weighted_support {ι : Type*} [DecidableEq ι] (J : Finset ι) (h r : ι→ℕ) (v : ι→ℝ)
    (good : ∀i∈J,0≤v i ∧ v i≤1) (non : SquarefreeSieveCoefficients.coefficient J h r ≠ 0) :
    (∑i∈J,(h i:ℝ)*v i) ≤ 1+∑i∈J,(r i:ℝ)*v i := by
  rcases SquarefreeSieveCoefficients.support J h r non with all | ⟨k,hk,hke,rest⟩
  · have s := sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right (show (h i:ℝ)≤r i by exact_mod_cast all i hi) (good i hi).1)
    linarith
  · have s : (∑i∈J,(h i:ℝ)*v i)≤∑i∈J,((r i:ℝ)*v i + if i=k then v i else 0) := by
      apply sum_le_sum;intro i hi;by_cases eq:i=k
      · subst i;rw [if_pos rfl,hke];push_cast;apply le_of_eq;ring
      · rw [if_neg eq,add_zero];exact mul_le_mul_of_nonneg_right (by exact_mod_cast rest i hi eq) (good i hi).1
    rw [sum_add_distrib,sum_ite_eq' _ _ _,if_pos hk] at s
    linarith [(good k hk).2]

private theorem blockCaps (N : ℕ) :
    1+∑j∈blockSet N,((2*cutoffHalf j:ℕ):ℝ)/(2:ℝ)^(blockNumber j) ≤ 13+4/7 := by
  have sum := support_exponent (3*N)
  rw [sum_three_groups] at sum
  apply le_trans _ sum
  apply le_of_eq;congr 1
  rw [blockSet,sum_product]
  apply sum_congr rfl;intro j hj
  simp [Fin.sum_univ_succ,cutoffHalf,blockNumber,pow_add,pow_mul]
  ring

theorem integer_exponent (N : ℕ) (h : BlockIndex→ℕ)
    (non : SquarefreeSieveCoefficients.coefficient (blockSet N) h (fun j => 2*cutoffHalf j)≠0) :
    7*(∑j∈blockSet N,h j*2^(3*N-blockNumber j))≤95*2^(3*N) := by
  let J := blockSet N
  have good (j : BlockIndex) (_ :j∈J) : 0≤1/(2:ℝ)^(blockNumber j) ∧ 1/(2:ℝ)^(blockNumber j)≤1 := by
    constructor
    · positivity
    · apply (div_le_iff₀ (by positivity)).mpr;simpa using one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=blockNumber j)
  have S := weighted_support J h (fun j => 2*cutoffHalf j) (fun j => 1/(2:ℝ)^(blockNumber j)) good non
  simp only [mul_one_div] at S
  have d : (∑j∈J,(h j:ℝ)*(2:ℝ)^(3*N-blockNumber j))=(2:ℝ)^(3*N)*∑j∈J,(h j:ℝ)/2^blockNumber j := by
    rw [mul_sum];apply sum_congr rfl;intro j hj
    have le := (blockNumber_lt hj).le
    have p : (2:ℝ)^(3*N)=(2:ℝ)^(3*N-blockNumber j)*(2:ℝ)^(blockNumber j) := by rw [←pow_add,Nat.sub_add_cancel le]
    rw [p];field_simp
  have hm := mul_le_mul_of_nonneg_left (S.trans (blockCaps N)) (show 0≤(2:ℝ)^(3*N) by positivity)
  rw [←d] at hm
  have fin : (7:ℝ)*(∑j∈J,(h j:ℝ)*(2:ℝ)^(3*N-blockNumber j)) ≤ 95*(2:ℝ)^(3*N) := by linarith
  exact_mod_cast fin

#print axioms integer_exponent
end ThreeCubesResearch.SquarefreeBonferroni
