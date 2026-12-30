import Dec30QCDrawThin

/-! An elementary subpower estimate uniform in the number and multiplicity of prime factors. -/
namespace ThreeCubesResearch.QC

namespace Draw

open Finset

variable {k n p e : ℕ}

def loss (n : ℕ) := n.divisors.card * 24^n.primeFactors.card

def penalty (k p : ℕ) := if p < 48^k then (24*k)^k else 1

theorem small_digit (hk : 0 < k) (hp : 2 ≤ p) :
    ((e+1)*24)^k ≤ (24*k)^k * p^e := by
  have top : e+1 ≤ k*2^(e/k) := calc
    _ ≤ (e/k+1)*k := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self _)
    _ = _ := Nat.mul_comm _ _
    _ ≤ _ := Nat.mul_le_mul_left _ Nat.lt_two_pow_self
  calc
    _ ≤ (k*2^(e/k)*24)^k := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ top) _
    _ = (24*k)^k * 2^(e/k*k) := by rw [pow_mul]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by decide)
      (Nat.div_mul_le_self _ _)).trans (Nat.pow_le_pow_left hp _))

theorem large_digit (he : 0 < e) (h : 48^k ≤ p) :
    ((e+1)*24)^k ≤ p^e := by
  have f : 24 ≤ 24^e := le_self_pow₀ (by decide) he.ne'
  calc
    _ ≤ (2^e * 24^e)^k := Nat.pow_le_pow_left (Nat.mul_le_mul Nat.lt_two_pow_self f) _
    _ = (48^k)^e := by rw [← mul_pow,← pow_mul,mul_comm e k,pow_mul]; rfl
    _ ≤ _ := Nat.pow_le_pow_left h _

theorem penalty_product (hk : 0 < k) (s : Finset ℕ) :
    ∏ p ∈ s, penalty k p ≤ ((24*k)^k)^(48^k) := by
  have e : (s.filter fun p => p < 48^k).card ≤ 48^k := by
    apply le_trans _ (card_range (48^k)).le
    apply card_le_card
    intro p ep
    exact mem_range.mpr (mem_filter.mp ep).2
  rw [← prod_filter_mul_prod_filter_not s (fun p => p < 48^k)]
  rw [prod_congr rfl (show ∀ p ∈ s.filter (fun p => p < 48^k),
      penalty k p = (24*k)^k from fun _ ep => if_pos (mem_filter.mp ep).2),
    prod_eq_one (show ∀ p ∈ s.filter (fun p => ¬ p < 48^k), penalty k p = 1 from
      fun _ ep => if_neg (mem_filter.mp ep).2),prod_const,mul_one]
  exact Nat.pow_le_pow_right (by positivity) e

theorem loss_power (hk : 0 < k) (hn : 0 < n) :
    (loss n)^k ≤ ((24*k)^k)^(48^k) * n := by
  rw [loss,Nat.card_divisors hn.ne',← prod_const,← prod_mul_distrib,← prod_pow]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, penalty k p * p^n.factorization p := by
      apply prod_le_prod'
      intro p ep
      obtain ⟨pr,d,h⟩ := Nat.mem_primeFactors.mp ep
      unfold penalty
      split
      · exact small_digit hk pr.two_le
      rw [one_mul]
      exact large_digit (pr.factorization_pos_of_dvd h d) (by omega)
    _ = (∏ p ∈ n.primeFactors, penalty k p)*n := by
      rw [prod_mul_distrib]
      exact congrArg _ (Nat.prod_factorization_pow_eq_self hn.ne')
    _ ≤ _ := Nat.mul_le_mul_right _ (penalty_product hk _)

#print axioms loss_power

end Draw

end ThreeCubesResearch.QC
