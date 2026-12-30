import Mathlib

/-! The differential equation for a binomial tail and its simple nonzero roots. -/
namespace ThreeCubesResearch.IX.Binomial

open Polynomial Finset

/-- The part of the binomial expansion from exponent k onward. -/
noncomputable def high (n k : ℕ) : ℤ[X] :=
  (X+1)^n - ∑ j ∈ range k, (n.choose j : ℤ[X])*X^j

variable {n k : ℕ}

theorem high_monic (hn : 0 < n) (hk : k ≤ n) : (high n k).Monic := by
  have hm : (X+(1:ℤ[X])).Monic := by simpa using monic_X_add_C (1:ℤ)
  apply (hm.pow n).sub_of_left
  apply degree_lt_degree
  have hd : (X+(1:ℤ[X])).natDegree = 1 := by simpa using natDegree_X_add_C (1:ℤ)
  rw [hm.natDegree_pow, hd, mul_one]
  apply lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n:=n-1) ?_) (by omega)
  intro j hj
  rw [← C_eq_natCast]
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_X_pow]
  have := mem_range.mp hj
  omega

theorem high_succ (n k : ℕ) :
    high n (k+1)=high n k-(n.choose k : ℤ[X])*X^k := by
  unfold high
  rw [sum_range_succ]
  ring

theorem x_derivative_monomial (a : ℕ) :
    (X : ℤ[X])*derivative (X^a) = (a:ℤ[X])*X^a := by
  cases a with
  | zero => simp
  | succ a =>
    rw [derivative_X_pow,Nat.succ_sub_one, C_eq_natCast,pow_succ]
    ring

theorem high_derivative (hk : k ≤ n) :
    (X+1)*(X*derivative (high n k)) - (n:ℤ[X])*X*high n k =
        (k:ℤ[X])*(n.choose k : ℤ[X])*X^k := by
  induction k with
  | zero =>
    cases n with
    | zero => simp [high]
    | succ n =>
      simp only [high, range_zero, sum_empty, sub_zero, derivative_pow, C_eq_natCast,
        derivative_add, derivative_X, derivative_one, add_zero, mul_one, Nat.succ_sub_one,
        Nat.cast_zero, zero_mul]
      rw [pow_succ]
      ring
  | succ k ih =>
    have h1 := ih (by omega)
    have he : (n.choose (k+1):ℤ[X]) * ((k:ℤ[X])+1) =
        (n.choose k:ℤ[X]) * ((n:ℤ[X])-k) := by
      have h := congrArg (fun a : ℕ => (a:ℤ[X])) (Nat.choose_succ_right_eq n k)
      simpa only [Nat.cast_mul, Nat.cast_sub (by omega : k ≤ n), Nat.cast_add, Nat.cast_one] using h
    have hd : (X:ℤ[X])*derivative ((n.choose k:ℤ[X])*X^k) =
        (n.choose k:ℤ[X])*((k:ℤ[X])*X^k) := by
      rw [derivative_natCast_mul,mul_left_comm,x_derivative_monomial]
    rw [high_succ,derivative_sub, mul_sub X,hd,pow_succ,Nat.cast_succ]
    linear_combination h1 - X * X^k * he

theorem high_simple {K : Type*} [Field K] [CharZero K] (hk : 0 < k) (hn : k ≤ n)
    {x : K} (hx : x ≠ 0) (hz : aeval x (high n k)=0) :
    x+1 ≠ 0 ∧ aeval x (derivative (high n k)) ≠ 0 := by
  have h := congrArg (aeval (R:=ℤ) x) (high_derivative hn)
  simp only [map_sub, map_mul, map_add, aeval_X, map_one, map_natCast, map_pow, hz,
    mul_zero, sub_zero] at h
  have hc : (n.choose k : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hn).ne'
  have hk' : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hne := h.trans_ne (mul_ne_zero (mul_ne_zero hk' hc) (pow_ne_zero _ hx))
  exact ⟨left_ne_zero_of_mul hne, right_ne_zero_of_mul (right_ne_zero_of_mul hne)⟩

#print axioms high_monic
#print axioms high_derivative
#print axioms high_simple

end ThreeCubesResearch.IX.Binomial
