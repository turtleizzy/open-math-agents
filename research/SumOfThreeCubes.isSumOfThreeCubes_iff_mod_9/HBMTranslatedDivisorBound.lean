import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic

/-! An explicit divisor estimate for completing the composite-modulus
frequency sums. It also bounds arbitrary fixed powers of the divisor
weights in the average type I estimates. -/
namespace ThreeCubesResearch.HBMTranslatedDivisorBound
open Finset

private theorem prime_power {p k : ℕ} (hp : p.Prime) (hk : 0<k) (e : ℕ) :
    (e+1)^k≤(if p<2^k then k^k else 1)*p^e := by
  split_ifs with small
  · have r := Nat.mod_lt e hk
    have ed := Nat.div_add_mod e k
    have le1 : e+1≤k*(e/k+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
    have le2 : e/k+1≤2^(e/k) := Nat.lt_two_pow_self
    have prod : e/k*k≤e := Nat.div_mul_le_self e k
    calc
      _ ≤ (k*(e/k+1))^k := Nat.pow_le_pow_left le1 k
      _ = k^k*(e/k+1)^k := mul_pow ..
      _ ≤ k^k*(2^(e/k))^k := by gcongr
      _ = k^k*2^(e/k*k) := by rw [pow_mul]
      _ ≤ k^k*2^e := by gcongr; omega
      _ ≤ k^k*p^e := by gcongr; exact hp.two_le
  · have le1 : e+1≤2^e := Nat.lt_two_pow_self
    rw [one_mul]
    calc
      _ ≤ (2^e)^k := Nat.pow_le_pow_left le1 k
      _ = (2^k)^e := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
      _ ≤ _ := Nat.pow_le_pow_left (by omega) e

/-- For every positive integer k and nonzero n, τ(n)^k≤(k^k)^(2^k)·n. -/
theorem tau_pow {n k : ℕ} (hn : n≠0) (hk : 0<k) :
    n.divisors.card^k≤(k^k)^(2^k)*n := by
  let small := n.primeFactors.filter (fun p => p<2^k)
  have card : small.card≤2^k := by
    have h : small⊆range (2^k) := fun p hp => mem_range.2 (mem_filter.1 hp).2
    simpa only [card_range] using card_le_card h
  calc
    _ = ∏ p ∈ n.primeFactors,(n.factorization p+1)^k := by rw [Nat.card_divisors hn,prod_pow]
    _ ≤ ∏ p ∈ n.primeFactors,(if p<2^k then k^k else 1)*p^n.factorization p :=
      prod_le_prod' (fun p hp => prime_power (Nat.prime_of_mem_primeFactors hp) hk _)
    _ = (k^k)^small.card*n := by
      rw [prod_mul_distrib,←Nat.prod_primeFactors_pow_factorization hn,←prod_filter]
      simp [small]
    _ ≤ _ := by gcongr; exact Nat.pow_pos hk
/-- This explicit cutoff permits the exponent k to grow with the box size. -/
theorem constant_cutoff (k : ℕ) : (k^k)^(2^k)≤2^(2^(3*k)) := by
  have one : k≤2^k := Nat.lt_two_pow_self.le
  calc
    _ ≤ ((2^k)^k)^(2^k) := by gcongr
    _ = 2^(k*k*2^k) := by rw [pow_mul,pow_mul]
    _ ≤ 2^((2^k)*(2^k)*(2^k)) := by gcongr <;> omega
    _ = 2^(2^(3*k)) := by rw [←pow_add,←pow_add]; congr 2; omega

#print axioms constant_cutoff
#print axioms tau_pow
end ThreeCubesResearch.HBMTranslatedDivisorBound
