import Dec26InverseTail
import Mathlib.Data.Nat.Totient

namespace ThreeCubesResearch.InverseSquare
open Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta

variable {a : ℕ → ℝ} {M Y : ℕ}

theorem supported (hM : M ≠ 0) {n : ℕ} (h : residual a M n ≠ 0) :
    Squarefree n ∧ n ∣ M := by
  have hn : n ≠ 0 := by intro e; rw [e,ArithmeticFunction.map_zero] at h; contradiction
  unfold residual linearPart at h
  rw [euler_pos _ hn,Finsupp.prod,Nat.support_factorization] at h
  have hc (p : ℕ) (hp : p ∈ n.primeFactors) : n.factorization p = 1 ∧ p ∣ M := by
    have hz : lin (if p ∣ M then a p else 0) (n.factorization p) ≠ 0 := by
      intro e
      exact h (Finset.prod_eq_zero hp e)
    have hi := (Nat.prime_of_mem_primeFactors hp).dvd_iff_one_le_factorization hn
    have hl := hi.mp (Nat.dvd_of_mem_primeFactors hp)
    have he : n.factorization p = 1 := by
      by_contra hf
      obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n.factorization p by omega)
      rw [hi,add_comm,lin] at hz
      contradiction
    refine ⟨he,by_contradiction fun hf => hz ?_⟩
    rw [if_neg hf, he, lin]
  have ht (p : ℕ) (hp : p ∉ n.primeFactors) : n.factorization p = 0 := by
    rw [← Nat.support_factorization] at hp
    exact Finsupp.notMem_support_iff.mp hp
  constructor
  · apply Nat.squarefree_of_factorization_le_one hn
    intro p
    by_cases hp : p ∈ n.primeFactors
    · exact (hc p hp).1.le
    · simp [ht p hp]
  · apply (Nat.factorization_le_iff_dvd hn hM).mp
    intro p
    by_cases hp : p ∈ n.primeFactors
    · rw [(hc p hp).1]
      exact ((Nat.prime_of_mem_primeFactors hp).dvd_iff_one_le_factorization hM).mp (hc p hp).2
    · simp [ht p hp]

theorem residual_sum (a : ℕ → ℝ) (hM : M ≠ 0) (hY : M ≤ Y) :
    firstSum Y (residual a M) = ∏ p ∈ M.primeFactors, (1 + a p) := by
  have hs : M.divisors ⊆ Icc 1 Y := by
    intro d hd
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, (Nat.divisor_le hd).trans hY⟩
  have hh : (residual a M).IsMultiplicative := mult_euler _
  have hg := hh.mul (isMultiplicative_zeta.natCast (R := ℝ))
  calc
    _ = ∑ d ∈ M.divisors, residual a M d := by
      refine (Finset.sum_subset hs ?_).symm
      intro d _ hd
      exact by_contradiction fun hz => hd (Nat.mem_divisors.mpr ⟨(supported hM hz).2,hM⟩)
    _ = (residual a M * ζ) M := coe_mul_zeta_apply.symm
    _ = _ := by
      rw [hg.multiplicative_factorization _ hM]
      refine Finset.prod_congr M.support_factorization ?_
      intro p hp
      have pp := Nat.prime_of_mem_primeFactors hp
      have dp := Nat.dvd_of_mem_primeFactors hp
      have he := (pp.dvd_iff_one_le_factorization hM).mp dp
      obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le he
      change (residual a M * ζ) (p^M.factorization p) = 1 + a p
      rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow pp, hi, add_comm 1 i,
        Finset.sum_range_succ',Finset.sum_range_succ']
      unfold residual
      simp only [pow_linear _ pp,if_pos dp]
      simp [lin,add_comm]

theorem local_product (hM : M ≠ 0)
    (ha : ∀ p ∈ M.primeFactors, a p = 1 / ((p:ℝ)-1)) :
    (∏ p ∈ M.primeFactors, (1 + a p)) = (M:ℝ)/M.totient := by
  have hh : (M.totient:ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hM)).ne'
  have he (p : ℕ) (hp : p ∈ M.primeFactors) : 1 < (p:ℝ) := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  calc
    _ = ∏ p ∈ M.primeFactors, (p:ℝ)/((p:ℝ)-1) := by
      refine Finset.prod_congr rfl ?_
      intro p hp
      rw [ha p hp]
      have hh := (sub_pos.mpr (he p hp)).ne'
      field_simp
      ring
    _ = _ := by
      rw [Finset.prod_div_distrib,div_eq_div_iff _ hh,mul_comm]
      · have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.totient_mul_prod_primeFactors M)
        simp only [Nat.cast_mul,Nat.cast_prod] at h
        refine h.trans ?_
        congr 1
        refine Finset.prod_congr rfl ?_
        intro p hp
        rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_lt.le,Nat.cast_one]
      · exact (Finset.prod_pos fun p hp => sub_pos.mpr (he p hp)).ne'

/-- Exact version of the finite identity including the local normalizing factor. -/
theorem finite_normalized (hM : M ≠ 0) (hY : M ≤ Y)
    (ha : ∀ p ∈ M.primeFactors, a p = 1 / ((p:ℝ)-1)) :
    firstSum Y (linearPart a) * (firstSum Y (inverseAway a M))^2 -
      (M:ℝ)/M.totient = tail Y (linearPart a) (inverseAway a M) := by
  rw [← local_product hM ha, ← residual_sum a hM hY, finite_inverse]

theorem positive (hM : M ≠ 0) (hY : M ≤ Y)
    (ha : ∀ p ∈ M.primeFactors, a p = 1 / ((p:ℝ)-1))
    (ht : |tail Y (linearPart a) (inverseAway a M)| < 1) :
    0 < firstSum Y (linearPart a) := by
  have hp : 0 < (M.totient:ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hM)
  have hh : 1 ≤ (M:ℝ)/M.totient := (one_le_div hp).mpr (by exact_mod_cast Nat.totient_le M)
  rw [← finite_normalized hM hY ha] at ht
  by_contra! hc
  have he := mul_nonpos_of_nonpos_of_nonneg hc (sq_nonneg (firstSum Y (inverseAway a M)))
  linarith [(abs_lt.mp ht).1]

#print axioms finite_normalized
#print axioms positive
end ThreeCubesResearch.InverseSquare
