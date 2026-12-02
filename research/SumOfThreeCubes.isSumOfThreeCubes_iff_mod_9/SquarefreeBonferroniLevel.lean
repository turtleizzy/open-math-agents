import Mathlib.Tactic

/-! Uniform bound on supported modulus exponents for the grouped lower sieve. -/
namespace ThreeCubesResearch.SquarefreeBonferroni
open Finset

theorem sum_three_groups (m : ℕ):
    (∑ k∈range (3*m), (6+2*((k/3:ℕ):ℝ):ℝ)/(2:ℝ)^k)=
    ∑ i∈range m,(7/4:ℝ)*(6+2*i)/(8:ℝ)^i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 3*(m+1)=3*m+3 by omega,sum_range_succ,sum_range_succ,sum_range_succ,ih,sum_range_succ]
    have H (k : ℕ) (hk:k<3) : (3*m+k)/3=m := by omega
    rw [show 3*m/3=m by omega,H 1 (by decide),H 2 (by decide)]
    rw [show (2:ℝ)^(3*m)=(8:ℝ)^m by rw [pow_mul];norm_num]
    rw [pow_add,pow_add,pow_mul]
    norm_num
    ring

theorem support_exponent (N : ℕ) :
    1+(∑ k∈range N,(6+2*((k/3:ℕ):ℝ):ℝ)/(2:ℝ)^k) ≤ 13+4/7 := by
  have geom (m : ℕ) : (∑i∈range m,(7/4:ℝ)*(6+2*i)/(8:ℝ)^i)+
      (88/7+4*m)/(8:ℝ)^m = 88/7 := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [sum_range_succ,Nat.cast_succ,pow_succ]
      field_simp at ih ⊢
      linear_combination 32*ih
  have H := geom N
  have clip : (∑k∈range N,(6+2*((k/3:ℕ):ℝ):ℝ)/(2:ℝ)^k)≤
      ∑k∈range (3*N),(6+2*((k/3:ℕ):ℝ):ℝ)/(2:ℝ)^k :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => by positivity)
  rw [sum_three_groups] at clip
  linarith [show 0≤(88/7+4*(N:ℝ))/(8:ℝ)^N by positivity]

#print axioms support_exponent
end ThreeCubesResearch.SquarefreeBonferroni
