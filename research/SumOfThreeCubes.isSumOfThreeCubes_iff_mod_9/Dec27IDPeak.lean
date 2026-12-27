import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! Each residue class of roots costs one factor of the factorial
and one exceptional value, even at primes with large valuations. -/

namespace ThreeCubesResearch.ID
open Finset
variable {p X H : ℕ} {A : ℕ → ℕ}

private theorem sector {B : Finset ℕ} {f : ℕ → ℕ} {d : ℕ}
    (h : ∀ i ∈ B, f i < d) (hi : Set.InjOn f ↑B) :
    (∑ i ∈ B, (f i + 1).factorization p) ≤ d.factorial.factorization p := by
  have hB : B.image f ⊆ range d := by
    rintro _ hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact mem_range.mpr (h i hi)
  rw [Nat.factorial_eq_prod_range_add_one, Nat.factorization_prod_apply (by simp)]
  have ht := sum_le_sum_of_subset (f:=fun j => (j+1).factorization p) hB
  rwa [sum_image hi] at ht

theorem distances {B : Finset ℕ} {j : ℕ}
    (h : B ⊆ range X) (hj : j<X) (ne : j∉B) :
    (∑ i ∈ B, ((i:ℤ)-j).natAbs.factorization p) ≤ X.factorial.factorization p := by
  have low : (∑ i ∈ B with i<j, ((i:ℤ)-j).natAbs.factorization p)
      ≤ j.factorial.factorization p := by
    refine le_trans (le_of_eq ?_) (sector (B:=B.filter (· < j)) (f:=fun i => j-i-1)
      (by intro i hi; have := (mem_filter.mp hi).2;omega) ?_)
    · apply sum_congr rfl
      intro i hi
      have := (mem_filter.mp hi).2
      rw [show ((i:ℤ)-j).natAbs=j-i-1+1 by omega]
    intro i hi k hk h'
    have := (mem_filter.mp hi).2
    have := (mem_filter.mp hk).2
    dsimp only at h'
    omega
  have high : (∑ i ∈ B with ¬ i<j, ((i:ℤ)-j).natAbs.factorization p)
      ≤ (X-j).factorial.factorization p := by
    have bnd (i : ℕ) (hi : i ∈ B.filter fun i => ¬i<j) : j < i ∧ i < X := by
      obtain ⟨hb,hl⟩ := mem_filter.mp hi
      have ne' : i ≠ j := by rintro rfl; contradiction
      exact ⟨by omega,mem_range.mp (h hb)⟩
    refine le_trans (le_of_eq ?_) (sector (B:=B.filter fun i => ¬i<j)
      (f:=fun i => i-j-1) (by intro i hi; have := bnd i hi;omega) ?_)
    · apply sum_congr rfl
      intro i hi
      have := bnd i hi
      rw [show ((i:ℤ)-j).natAbs=i-j-1+1 by omega]
    intro i hi k hk h'
    have := bnd i hi
    have := bnd k hk
    dsimp only at h'
    omega
  have hdiv := Nat.factorial_mul_factorial_dvd_factorial_add j (X-j)
  rw [Nat.add_sub_of_le hj.le] at hdiv
  have hval := (Nat.factorization_le_iff_dvd
    (mul_ne_zero (Nat.factorial_ne_zero j) (Nat.factorial_ne_zero (X-j)))
    (Nat.factorial_ne_zero X)).mpr hdiv
  rw [Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)] at hval
  rw [←sum_filter_add_sum_filter_not B (· < j)]
  exact (Nat.add_le_add low high).trans (hval p)

theorem peak (hp : p.Prime) {B : Finset ℕ} (h : B ⊆ range X)
    (ha : ∀ i ∈ B, A i ≠ 0 ∧ A i ≤ H)
    (sep : ∀ i ∈ B, ∀ j ∈ B, ∀ k : ℕ, p^k∣A i → p^k∣A j → (p:ℤ)^k∣(i:ℤ)-j) :
    (∑ i ∈ B, (A i).factorization p) ≤ X.factorial.factorization p + Nat.log p H := by
  by_cases hn : B.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp hn]
  obtain ⟨j,hj,maximal⟩ := B.exists_max_image (fun i => (A i).factorization p) hn
  rw [←sum_erase_add _ _ hj]
  refine Nat.add_le_add ?_ (Nat.le_log_of_pow_le hp.one_lt ?_)
  · refine le_trans (sum_le_sum ?_) (distances
      (Subset.trans (erase_subset j B) h) (mem_range.mp (h hj)) (notMem_erase _ _))
    intro i hi
    obtain ⟨hne,hb⟩ := mem_erase.mp hi
    apply (hp.pow_dvd_iff_le_factorization (by omega : ((i:ℤ)-j).natAbs ≠ 0)).mp
    have hsep := sep i hb j hj _ ((hp.pow_dvd_iff_le_factorization (ha i hb).1).mpr le_rfl)
      ((hp.pow_dvd_iff_le_factorization (ha j hj).1).mpr (maximal i hb))
    simpa only [Int.natAbs_pow,Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hsep
  exact (Nat.le_of_dvd (Nat.pos_of_ne_zero (ha j hj).1)
    ((hp.pow_dvd_iff_le_factorization (ha j hj).1).mpr le_rfl)).trans (ha j hj).2

#print axioms peak
end ThreeCubesResearch.ID
