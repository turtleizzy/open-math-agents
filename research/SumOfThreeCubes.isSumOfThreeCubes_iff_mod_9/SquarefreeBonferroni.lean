import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-! The finite, pointwise lower bound for the blocked sieve used in
the quantitative squarefree denominator construction. -/
namespace ThreeCubesResearch.SquarefreeBonferroni
open Finset

def upper (hits trunc : ℕ) : ℤ :=
  ∑ k ∈ range (2*trunc+1), (-1:ℤ)^k * hits.choose k

def survived (hits : ℕ) : ℤ := if hits=0 then 1 else 0

theorem bonferroni (hits trunc : ℕ) :
    survived hits ≤ upper hits trunc ∧
    upper hits trunc-survived hits ≤ hits.choose (2*trunc+1) := by
  cases hits with
  | zero =>
    have base : upper 0 trunc=1 := by
      unfold upper
      rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
      · simp
      · intro i _ ne
        rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero ne)];simp
    simp [base,survived]
  | succ h =>
    have pos : (-1:ℤ)^(2*trunc)=1 := by rw [pow_mul];norm_num
    have b := Int.alternating_sum_range_choose_eq_choose (n:=h) (m:=2*trunc)
    rw [pos,one_mul] at b
    simp only [upper,survived,Nat.succ_ne_zero,if_false,b,sub_zero]
    have le : h.choose (2*trunc) ≤ (h+1).choose (2*trunc+1) := by rw [Nat.choose_succ_succ];omega
    exact ⟨by positivity,by exact_mod_cast le⟩

def errorTerm {ι : Type*} [DecidableEq ι] (s : Finset ι) (U E : ι→ℤ) (j : ι) : ℤ :=
  ∏ i ∈ s, if i=j then E i else U i

theorem vector_bound {ι : Type*} [DecidableEq ι] (s : Finset ι) (U I E : ι→ℤ)
    (nz : ∀ i, 0≤I i) (major : ∀ i, I i≤U i) (miss : ∀ i, U i-I i≤E i) :
    (∏ i ∈ s,U i)-(∏ i ∈ s,I i) ≤ ∑ j ∈ s,errorTerm s U E j := by
  have un (i) := (nz i).trans (major i)
  have en (i) : 0≤E i := (sub_nonneg.mpr (major i)).trans (miss i)
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have own : errorTerm (insert a s) U E a = E a*∏ i ∈ s,U i := by
      rw [errorTerm,prod_insert ha,if_pos rfl]
      congr 1
      apply prod_congr rfl
      intro i hi
      exact if_neg (show i≠a from fun eq => ha (eq ▸ hi))
    have prior (j) (hj : j∈s) : errorTerm (insert a s) U E j=U a*errorTerm s U E j := by
      dsimp [errorTerm];rw [prod_insert ha,if_neg (show a≠j from fun e => ha (e.symm ▸ hj))]
    have pe : 0≤∑ j ∈ s,errorTerm s U E j := by
      apply sum_nonneg; intro j _
      apply prod_nonneg;intro i _
      split
      · exact en i
      · exact un i
    rw [prod_insert ha,prod_insert ha,sum_insert ha,own,
      sum_congr rfl (fun j hj => prior j hj),←mul_sum]
    have term₁ := mul_le_mul_of_nonneg_right (miss a) (prod_nonneg (fun i _ => un i) : 0≤∏ i ∈ s,U i)
    have term₂ := (mul_le_mul_of_nonneg_left ih (nz a)).trans
      (mul_le_mul_of_nonneg_right (major a) pe)
    linear_combination term₁ + term₂

theorem pointwise {ι : Type*} [DecidableEq ι] (s : Finset ι) (hits trunc : ι→ℕ) :
    let U i := upper (hits i) (trunc i)
    let E i : ℤ := (hits i).choose (2*trunc i+1)
    (∏ i ∈ s,U i)-(∑ j ∈ s,errorTerm s U E j) ≤ ∏ i ∈ s,survived (hits i) := by
  dsimp only
  have h := vector_bound s (fun i => upper (hits i) (trunc i)) (fun i => survived (hits i))
    (fun i => ((hits i).choose (2*trunc i+1):ℤ))
    (fun i => by dsimp [survived];split <;> simp)
    (fun i => (bonferroni _ _).1) (fun i => (bonferroni _ _).2)
  linarith

#print axioms pointwise
end ThreeCubesResearch.SquarefreeBonferroni
