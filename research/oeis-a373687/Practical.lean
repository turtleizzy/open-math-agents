import Mathlib
import FormalConjecturesForMathlib.NumberTheory.PracticalNumbers

/-!
# Practical multiples of `2^a * 3^b`

The finite subset-sum argument and Margenstern’s multiplication lemma are adapted
from @timzbinden08-afk’s OMA proof `oeis-a373421.R1.H2.R1.H1.lean`. Here the
conclusion uses `Nat.IsPractical` from the Formal Conjectures library.
-/

namespace A373687

/-- A finset of naturals is complete when each element is at most one more than the sum of the
smaller elements. -/
private def Complete (S : Finset ℕ) : Prop := ∀ x ∈ S, x ≤ 1 + ∑ y ∈ S.filter (· < x), y

/-- Every number up to the total of a complete finset is a sum of some of its elements. -/
private lemma complete_subsetSum (S : Finset ℕ) (hS : Complete S) :
    ∀ N ≤ ∑ y ∈ S, y, ∃ T ⊆ S, ∑ y ∈ T, y = N := by
  induction S using Finset.induction_on_max with
  | empty =>
    intro N hN
    exact ⟨∅, Finset.empty_subset _, by simp at hN ⊢; omega⟩
  | insert M S hlt ih =>
    have hMS : M ∉ S := fun h => lt_irrefl _ (hlt M h)
    have hS' : Complete S := by
      intro x hx
      have h1 := hS x (Finset.mem_insert_of_mem hx)
      have hxM := hlt x hx
      rwa [Finset.filter_insert, if_neg (by omega)] at h1
    have hM := hS M (Finset.mem_insert_self M S)
    rw [Finset.filter_insert, if_neg (lt_irrefl M), Finset.filter_true_of_mem hlt] at hM
    intro N hN
    rw [Finset.sum_insert hMS] at hN
    by_cases h : N ≤ ∑ y ∈ S, y
    · obtain ⟨T, hT, hsum⟩ := ih hS' N h
      exact ⟨T, hT.trans (Finset.subset_insert M S), hsum⟩
    · obtain ⟨T, hT, hsum⟩ := ih hS' (N - M) (by omega)
      refine ⟨insert M T, Finset.insert_subset_insert M hT, ?_⟩
      have hMT : M ∉ T := fun h => hMS (hT h)
      rw [Finset.sum_insert hMT, hsum]
      omega

/-- The divisors of a practical number form a complete finset. -/
private lemma complete_divisors {m : ℕ} (hm : Nat.IsPractical m) : Complete m.divisors := by
  intro x hx
  have hxm : x ≤ m := Nat.divisor_le hx
  have hx0 : 0 < x := Nat.pos_of_mem_divisors hx
  obtain ⟨T, hT, hsum⟩ := hm (x - 1) (by omega)
  have hsub : T ⊆ m.divisors.filter (· < x) := by
    intro d hd
    rw [Finset.mem_filter]
    refine ⟨hT hd, ?_⟩
    have hdle : d ≤ ∑ i ∈ T, i := Finset.single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i) hd
    omega
  have h2 : ∑ i ∈ T, i ≤ ∑ y ∈ m.divisors.filter (· < x), y :=
    Finset.sum_le_sum_of_subset (f := fun i : ℕ => i) hsub
  omega

/-- A practical number represents every number up to the sum of its divisors. -/
lemma practical_subsetSum_sigma {m : ℕ} (hm : Nat.IsPractical m) {N : ℕ}
    (hN : N ≤ ∑ d ∈ m.divisors, d) : ∃ T ⊆ m.divisors, ∑ d ∈ T, d = N :=
  complete_subsetSum _ (complete_divisors hm) N hN

/-- Margenstern's lemma: if `m` is practical and `0 < n ≤ σ(m) + 1` then `m * n` is practical. -/
theorem practical_mul {m n : ℕ} (hm : Nat.IsPractical m) (hn0 : 0 < n)
    (hn : n ≤ ∑ d ∈ m.divisors, d + 1) : Nat.IsPractical (m * n) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simpa using hm
  have hmn : 0 < m * n := Nat.mul_pos hm0 hn0
  intro N hN
  have hr : N % n < n := Nat.mod_lt _ hn0
  have hq : N / n ≤ m := Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact hN)
  obtain ⟨R, hR, hRs⟩ := practical_subsetSum_sigma hm (N := N % n) (by omega)
  obtain ⟨Q, hQ, hQs⟩ := hm (N / n) hq
  refine ⟨R ∪ Q.image (n * ·), ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Nat.mem_divisors.mpr
        ⟨Dvd.dvd.mul_right (Nat.dvd_of_mem_divisors (hR hx)) n, hmn.ne'⟩
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
      refine Nat.mem_divisors.mpr ⟨?_, hmn.ne'⟩
      rw [Nat.mul_comm m n]
      exact Nat.mul_dvd_mul_left n (Nat.dvd_of_mem_divisors (hQ hd))
  · have hdisj : Disjoint R (Q.image (n * ·)) := by
      rw [Finset.disjoint_left]
      intro x hxR hxQ
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hxQ
      have hd0 : 0 < d := Nat.pos_of_mem_divisors (hQ hd)
      have h1 : n * d ≤ N % n := by
        rw [← hRs]; exact Finset.single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i) hxR
      have h2 : n ≤ n * d := Nat.le_mul_of_pos_right n hd0
      omega
    symm
    rw [Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hn0 h),
      ← Finset.mul_sum, hRs, ← hQs]
    have := Nat.div_add_mod N n
    omega

private lemma practical_one : Nat.IsPractical 1 := by
  intro m hm
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
  · exact zero_mem_subsetSums _
  · exact ⟨{1}, by simp, by simp⟩

private lemma practical_two_pow (a : ℕ) : Nat.IsPractical (2 ^ a) := by
  induction a with
  | zero => simpa using practical_one
  | succ a ih =>
    rw [pow_succ]
    refine practical_mul ih (by decide) ?_
    have h := Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _)
      (Nat.one_mem_divisors.mpr (by positivity : (2 : ℕ)^a ≠ 0))
    omega

theorem practical_two_pow_mul_three_pow {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    Nat.IsPractical (2 ^ a * 3 ^ b) := by
  induction b with
  | zero => simpa using practical_two_pow a
  | succ b ih =>
    rw [pow_succ, ← mul_assoc]
    refine practical_mul ih (by decide) ?_
    have htwo : 2 ∣ 2^a * 3^b := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
    have hsum := Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors.mpr ⟨htwo, by positivity⟩)
    omega

/-- All positive multipliers through `σ(2^a * 3^b) + 1` give practical numbers. -/
theorem practical_family {a b t : ℕ} (ha : 1 ≤ a) (ht : 0 < t)
    (hbound : t ≤ (∑ d ∈ (2^a * 3^b).divisors, d) + 1) :
    Nat.IsPractical (2^a * 3^b * t) :=
  practical_mul (practical_two_pow_mul_three_pow ha b) ht hbound

/-- The two geometric sums give a uniform lower bound on the divisor sum. -/
theorem divisor_sum_lower {a b : ℕ} (ha : 3 ≤ a) (hb : 2 ≤ b) :
    65 * (2^a * 3^b) ≤ 24 * (∑ d ∈ (2^a * 3^b).divisors, d) := by
  rw [Nat.Coprime.sum_divisors_mul (Nat.Coprime.pow a b (by decide : Nat.Coprime 2 3)),
    Nat.sum_divisors_prime_pow Nat.prime_two, Nat.sum_divisors_prime_pow Nat.prime_three]
  let S := ∑ i ∈ Finset.range (a+1), (2 : ℕ)^i
  let T := ∑ j ∈ Finset.range (b+1), (3 : ℕ)^j
  have hS : S + 1 = 2^a * 2 := by
    simpa [S, pow_succ] using geom_sum_mul_add (1 : ℕ) (a + 1)
  have hT : T * 2 + 1 = 3^b * 3 := by
    simpa [T, pow_succ] using geom_sum_mul_add (2 : ℕ) (b + 1)
  have hA : 8 ≤ (2 : ℕ)^a := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ha
  have hB : 9 ≤ (3 : ℕ)^b := Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) hb
  have hST := Nat.mul_le_mul (by omega : 15 * 2^a ≤ 8 * S) (by omega : 13 * 3^b ≤ 9 * T)
  change 65 * (2^a * 3^b) ≤ 24 * (S * T)
  nlinarith only [hST]

/-- The multiplier bound used in the pentagonal representation. -/
theorem practical_family_of_bound {a b t : ℕ} (ha : 3 ≤ a) (hb : 2 ≤ b)
    (ht : 0 < t) (hbound : 3*t ≤ 8*(2^a * 3^b)) : Nat.IsPractical (2^a * 3^b * t) := by
  apply practical_family (by omega) ht
  have := divisor_sum_lower ha hb
  omega

/-- The dyadic subfamily has the particularly simple multiplier bound `2 * 2^a`. -/
theorem practical_dyadic {a t : ℕ} (ht : 0 < t) (hbound : t ≤ 2 * 2^a) :
    Nat.IsPractical (2^a * t) := by
  apply practical_mul (practical_two_pow a) ht
  rw [Nat.sum_divisors_prime_pow Nat.prime_two]
  have hs : (∑ i ∈ Finset.range (a+1), (2 : ℕ)^i)+1=2^a*2 := by
    simpa [pow_succ] using geom_sum_mul_add (1:ℕ) (a+1)
  omega

end A373687
