import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

/-! Exact divisor moments of the square part of a positive discriminant. -/

namespace ThreeCubesResearch.Dec27GE.SquarePart

open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2ba958218c85945e8a19307aa663f5479b57b7b2/proofs/PowerfulNumbersDensity.error_term_improvement.R1.H2.lean#L208-L223 (via LTS Wiki)
-- LeanClassics.SquarefreeCount, PowerfulNumbers, Copyright 2026 Sky
-- (GitHub ChironTheCentaur), Apache-2.0.
lemma sq_dvd_iff {a b d : ℕ} (ha : Squarefree a) (hb : b ≠ 0) (hd : d ≠ 0) :
    d * d ∣ b ^ 2 * a ↔ d ∣ b := by
  have ha0 : a ≠ 0 := ha.ne_zero
  constructor
  · intro h
    rw [← Nat.factorization_le_iff_dvd hd hb]
    rw [← Nat.factorization_le_iff_dvd (by positivity) (by positivity)] at h
    intro p
    have hp := h p
    have h1 := ha.natFactorization_le_one p
    rw [Nat.factorization_mul hd hd, Nat.factorization_mul (pow_ne_zero 2 hb) ha0,
      Nat.factorization_pow] at hp
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hp
    omega
  · intro h
    exact (Nat.mul_dvd_mul h h).trans (by rw [sq]; exact Dvd.intro a rfl)

theorem divisor_mass (n f k : ℕ) (hn : 0 < n) (he : n = k*f^2) (hk : Squarefree k) :
    (∑ d ∈ n.divisors, if d^2 ∣ n then Nat.totient d else 0) = f := by
  have hf : f ≠ 0 := by
    rintro rfl
    simp [he] at hn
  have hd : f ∣ n := by
    rw [he, sq]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hu : n.divisors.filter (fun d => d^2 ∣ n) = f.divisors := by
    ext d
    by_cases hd0 : d = 0
    · simp [hd0]
    rw [mem_filter, Nat.mem_divisors, Nat.mem_divisors]
    have htest : d^2 ∣ n ↔ d ∣ f := by
      rw [he, mul_comm k, sq d]
      exact sq_dvd_iff hk hf hd0
    rw [htest]
    exact ⟨fun h => ⟨h.2, hf⟩, fun h => ⟨⟨h.1.trans hd, hn.ne'⟩, h.1⟩⟩
  rw [← sum_filter, hu, Nat.sum_totient]

def hit (n b : ℕ) : ℕ := if b^2 ∣ n then 1 else 0

theorem pair_moment (n f k : ℕ) (hn : 0 < n) (he : n = k*f^2) (hk : Squarefree k)
    (B : Finset ℕ) : (∑ b ∈ B, hit n b)^2 =
      ∑ b ∈ B, ∑ c ∈ B, hit n (Nat.lcm b c) := by
  have hf : f ≠ 0 := by
    rintro rfl
    simp [he] at hn
  have hs (d : ℕ) : hit n d = if d ∣ f then 1 else 0 := by
    by_cases hd : d = 0
    · simp [hit, hd, hn.ne', hf]
    unfold hit
    rw [he, mul_comm k, sq d]
    simp only [sq_dvd_iff hk hf hd]
  rw [sq, sum_mul]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun c _ => ?_
  simp only [hs, Nat.lcm_dvd_iff]
  by_cases hb : b ∣ f <;> simp [hb]

theorem incidence_lower {ι : Type} (s : Finset ι) (n f k : ι → ℕ)
    (hn : ∀ i ∈ s, 0 < n i) (he : ∀ i ∈ s, n i = k i * (f i)^2)
    (hk : ∀ i ∈ s, Squarefree (k i)) (B : Finset ℕ) :
    (∑ b ∈ B, ∑ i ∈ s, hit (n i) b)^2 ≤
      #{i ∈ s | 0 < ∑ b ∈ B, hit (n i) b} *
        (∑ b ∈ B, ∑ c ∈ B, ∑ i ∈ s, hit (n i) (Nat.lcm b c)) := by
  let T (i : ι) := ∑ b ∈ B, hit (n i) b
  let H (i : ι) := if 0 < T i then (1 : ℕ) else 0
  have hm : (∑ b ∈ B, ∑ i ∈ s, hit (n i) b) = ∑ i ∈ s, H i * T i := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    change T i = _
    by_cases h : 0 < T i
    · simp [H, h]
    · simp [Nat.eq_zero_of_not_pos h]
  have hs : #{i ∈ s | 0 < T i} = ∑ i ∈ s, H i ^ 2 := by
    rw [card_eq_sum_ones, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : 0 < T i <;> simp [H, h]
  have ht : (∑ b ∈ B, ∑ c ∈ B, ∑ i ∈ s, hit (n i) (Nat.lcm b c)) =
      ∑ i ∈ s, T i ^ 2 := by
    calc
      _ = ∑ b ∈ B, ∑ i ∈ s, ∑ c ∈ B, hit (n i) (Nat.lcm b c) :=
        sum_congr rfl fun _ _ => sum_comm
      _ = _ := by
        rw [sum_comm]
        exact sum_congr rfl fun i hi =>
          (pair_moment (n i) (f i) (k i) (hn i hi) (he i hi) (hk i hi) B).symm
  rw [hm, ht]
  exact (sum_mul_sq_le_sq_mul_sq s H T).trans_eq (congrArg (· * _) hs.symm)

#print axioms sq_dvd_iff
#print axioms divisor_mass
#print axioms pair_moment
#print axioms incidence_lower

end ThreeCubesResearch.Dec27GE.SquarePart
