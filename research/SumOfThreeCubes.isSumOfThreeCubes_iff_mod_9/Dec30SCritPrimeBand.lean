import Dec30SCritSupply

/-! A dyadic prime count from the central binomial coefficient.
We use the Erdős splitting at the square root and two thirds in
Mathlib.NumberTheory.Bertrand, retaining the primes in the last interval. -/
namespace ThreeCubesResearch.SCrit.Dyadic
open Finset
variable {n p s : ℕ}

def strip (n : ℕ) : Bits := (2*n).primesLE.filter (n < ·)

theorem mem_strip : p ∈ strip n ↔ Nat.Prime p ∧ n < p ∧ p ≤ 2*n := by
  rw [strip,mem_filter,Nat.mem_primesLE]
  tauto

theorem central_piece (h : 4 ≤ n) (pr : Nat.Prime p) :
    p ^ n.centralBinom.factorization p ≤
      (if p ≤ (2*n).sqrt then 2*n else 1) *
      (if p ≤ 2*n/3 then p else 1) *
      (if n < p then 2*n else 1) := by
  have a : p ^ n.centralBinom.factorization p ≤ 2*n :=
    Nat.pow_factorization_choose_le (by omega)
  have b := pr.two_le
  by_cases k : p ≤ (2*n).sqrt
  · rw [if_pos k]
    exact a.trans ((Nat.le_mul_of_pos_right _ (by split <;> omega)).trans
      (Nat.le_mul_of_pos_right _ (by split <;> omega)))
  rw [if_neg k,one_mul]
  by_cases l : n < p
  · rw [if_pos l]
    exact a.trans (Nat.le_mul_of_pos_left _ (by split <;> omega))
  rw [if_neg l,mul_one]
  split_ifs with m
  · have t : n.centralBinom.factorization p ≤ 1 :=
      Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (lt_of_not_ge k))
    exact (Nat.pow_le_pow_right pr.pos t).trans_eq (pow_one _)
  rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul
    (by omega) (by omega) (by omega),pow_zero]

theorem central_upper (h : 4 ≤ n) :
    n.centralBinom ≤
    (2*n)^((2*n).sqrt+1) * 4^(2*n/3) * (2*n)^(#(strip n)) := by
  have a : n.centralBinom = ∏ p ∈ (2*n).primesLE, p ^ n.centralBinom.factorization p := by
    apply Eq.symm
    refine Eq.trans ?_ (Nat.prod_pow_factorization_centralBinom n)
    apply prod_filter_of_ne
    intro p _ k
    by_contra e
    rw [Nat.factorization_eq_zero_of_not_prime _ e,pow_zero] at k
    exact k rfl
  rw [a]
  apply (prod_le_prod' (fun p hp => central_piece h (Nat.prime_of_mem_primesLE hp))).trans
  rw [prod_mul_distrib,prod_mul_distrib,← prod_filter,← prod_filter,← prod_filter,
    prod_const,prod_const]
  refine Nat.mul_le_mul (Nat.mul_le_mul ?_ ?_) le_rfl
  · apply Nat.pow_le_pow_right (by omega)
    apply le_trans _ (card_range ((2*n).sqrt+1)).le
    exact card_le_card fun p hp => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hp).2)
  apply le_trans _ (primorial_le_four_pow _)
  rw [primorial_eq_prod_primesLE]
  apply prod_le_prod_of_subset_of_one_le'
  · intro p hp
    obtain ⟨u,v⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨v,Nat.prime_of_mem_primesLE u⟩
  exact fun _ hp _ => (Nat.prime_of_mem_primesLE hp).one_lt.le

theorem central_cost (h : 4 ≤ n) (e : 64*(s+1)^2 ≤ n) :
    3*(s+(s+1)*((2*n).sqrt+1)) ≤ n := by
  have f : ((2*n).sqrt+2)^2 ≤ 6*n := by
    nlinarith [Nat.sqrt_le (2*n),
      show 4*(2*n).sqrt ≤ (2*n).sqrt*(2*n).sqrt+4 by
        nlinarith [sq_nonneg (((2*n).sqrt:ℤ)-2)]]
  apply le_trans (b := 3*(s+1)*((2*n).sqrt+2)) (by linarith)
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Nat.zero_le n)
  have t := Nat.mul_le_mul e f
  nlinarith [Nat.zero_le ((s+1)^2*((2*n).sqrt+2)^2)]

theorem prime_strip_count (hs : 32 ≤ s) :
    2^s ≤ 3*(s+1)*#(strip (2^s)) := by
  have e : 64*(s+1)^2 ≤ 2^s := by
    induction s,hs using Nat.le_induction with
    | base => decide
    | succ s h ih =>
      rw [pow_succ 2 s]
      nlinarith
  have h : 4 ≤ 2^s := by nlinarith
  have u := (Nat.four_pow_lt_mul_centralBinom _ h).trans_le
    (Nat.mul_le_mul_left _ (central_upper h))
  rw [show (4:ℕ) = 2^2 by decide,← pow_mul,← pow_mul] at u
  have t : (2:ℕ)^(2*2^s) <
      2^(s+((s+1)*((2*2^s).sqrt+1)+2*(2*2^s/3)+(s+1)*#(strip (2^s)))) := by
    rw [pow_add 2 s,pow_add,pow_add,pow_mul (2:ℕ) (s+1),pow_mul (2:ℕ) (s+1),
      pow_succ' 2 s]
    exact u
  have v := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp t
  have w := central_cost h e
  rw [mul_assoc 3]
  omega

#print axioms central_upper
#print axioms central_cost
#print axioms prime_strip_count

end ThreeCubesResearch.SCrit.Dyadic
