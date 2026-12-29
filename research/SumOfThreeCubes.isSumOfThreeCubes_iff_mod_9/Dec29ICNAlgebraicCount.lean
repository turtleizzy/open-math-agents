import Mathlib

/-! Counting the monomials and the total order at an approximated point. -/
namespace ThreeCubesResearch.ICN.Algebraic

open Finset

def size (k d : ℕ) : ℤ := ∑ m ∈ Ico k (d+1), ((m:ℤ)+1)
def weight (k d : ℕ) : ℤ :=
  ∑ m ∈ Ico k (d+1), ∑ j ∈ range (m+1), ((j:ℤ)+(d:ℤ)-m)

theorem twice (n : ℕ) : 2 * (∑ j ∈ range n, (j:ℤ)) = n*((n:ℤ)-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih]
    push_cast
    ring

theorem size_formula (k d : ℕ) (h : k ≤ d+1) :
    2*size k d = ((d:ℤ)-k+1)*(d+k+2) := by
  have pref (n : ℕ) : 2*∑ m ∈ range n, ((m:ℤ)+1) = n*((n:ℤ)+1) := by
    rw [sum_add_distrib,mul_add,twice,sum_const,card_range,nsmul_eq_mul]
    ring
  unfold size
  rw [sum_Ico_eq_sub _ h,mul_sub,pref,pref]
  push_cast
  ring

theorem weight_formula (k d : ℕ) (h : k ≤ d+1) :
    6*((d:ℤ)*size k d-weight k d) =
      ((d:ℤ)-k+1)*(d^2+(d:ℤ)*k+k^2+2*d+k) := by
  have pref (n : ℕ) :
      6*∑ m ∈ range n,
        ((d:ℤ)*(m+1)-∑ j ∈ range (m+1), ((j:ℤ)+d-m)) =
      ((n:ℤ)-1)*n*(n+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,mul_add,ih]
      simp only [sum_sub_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
      have eq := twice (n+1)
      push_cast at *
      linear_combination -3*eq
  unfold size weight
  rw [mul_sum,←sum_sub_distrib,sum_Ico_eq_sub _ h,mul_sub,pref,pref]
  push_cast
  ring

theorem jet_sum (e N : ℕ) (h : 0 < e) :
    N*((N:ℤ)-1) ≤ 2*e*(∑ j ∈ range N, ((j/e:ℕ):ℤ)) + 2*e*N := by
  have step (j : ℕ) : (j:ℤ) ≤ e*((j/e:ℕ):ℤ)+e := by
    have a := Nat.mod_add_div j e
    have b := Nat.mod_lt j h
    exact_mod_cast (show j ≤ e*(j/e)+e by omega)
  have s := sum_le_sum (s:=range N) (fun i _ => step i)
  rw [sum_add_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul] at s
  linarith [twice N]

noncomputable def cutoff : ℝ := (Real.sqrt 33 - 1)/8

theorem exact_cutoff :
    0 < cutoff ∧ cutoff < 3/5 ∧
    1 - (1+cutoff+cutoff^2)/(3*(1+cutoff)) = cutoff := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 33 by norm_num)
  have i := Real.sqrt_nonneg (33:ℝ)
  unfold cutoff
  have p : 0 < (Real.sqrt 33 - 1)/8 := by nlinarith
  refine ⟨p, by nlinarith, ?_⟩
  field_simp
  have q : (8 + (Real.sqrt 33 - 1)) ≠ 0 := by linarith
  field_simp
  nlinarith

#print axioms size_formula
#print axioms weight_formula
#print axioms jet_sum
#print axioms exact_cutoff

end ThreeCubesResearch.ICN.Algebraic
