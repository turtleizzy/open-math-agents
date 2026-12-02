import SmoothPrimeCancellationPower

/-! Exact counts and sharp proportions for cancellation of inert primes
(p ≡ 2 mod 3, including p = 2) and their powers. At every coprime target
the proportion of divisible triples strictly exceeds 1/(e+1), and equals
p²/(p² + e(p² - 1)) at every depth p^(3e+k+1). -/
namespace ThreeCubesResearch.InertPrimeCancellation
open CancellationCounts SmoothPrimeCancellation

theorem cube_bijective {p : ℕ} [Fact p.Prime] (hi : p % 3 = 2) :
    Function.Bijective (fun x : ZMod p => x ^ 3) := by
  have hp : p.Prime := Fact.out
  apply Finite.injective_iff_bijective.mp
  let q := p / 3
  let e := 2 * q + 1
  have he : 3 * e = 2 * (p - 1) + 1 := by
    have := hp.two_le
    dsimp only [e, q]
    omega
  have inv (x : ZMod p) : (x ^ 3) ^ e = x := by
    by_cases hx : x = 0
    · subst hx
      simp [e]
    · calc
        (x ^ 3) ^ e = x ^ (3 * e) := by rw [← pow_mul]
        _ = x ^ (2 * (p - 1) + 1) := by rw [he]
        _ = (x ^ (p - 1)) ^ 2 * x := by rw [pow_add, pow_one, mul_comm 2, pow_mul]
        _ = x := by rw [ZMod.pow_card_sub_one_eq_one hx]; simp
  intro x y h
  dsimp only at h
  calc
    x = (x ^ 3) ^ e := (inv x).symm
    _ = (y ^ 3) ^ e := by rw [h]
    _ = y := inv y

theorem count_mod_prime {p : ℕ} [Fact p.Prime] (hi : p % 3 = 2) (n : ℤ) :
    count p n = p ^ 2 := by
  have cond (x : V p) :
      sumCubes (fun i => ((x i).val : ℤ)) ≡ n [ZMOD (p : ℤ)] ↔
      (∑ j : Fin 3, ((x j).val : ZMod p) ^ 3) = (n : ZMod p) := by
    rw [← ZMod.intCast_eq_intCast_iff]
    simp [sumCubes]
  unfold count
  simp_rw [cond]
  exact PrimitiveCubeCounts.fiber p (fun _ u => u ^ 3) 0 (cube_bijective hi) (n : ZMod p)

theorem count_eq_zero_add_primitive (p : ℕ) [NeZero p] (n : ℤ) :
    count p n = (if (p : ℤ) ∣ n then 1 else 0) + primitiveRows p n := by
  unfold count primitiveRows
  have zero_iff : sumCubes (fun i => (((0 : V p) i).val : ℤ)) ≡ n [ZMOD (p : ℤ)] ↔ (p : ℤ) ∣ n := by
    have h0 : sumCubes (fun i => (((0 : V p) i).val : ℤ)) = 0 := by
      simp [sumCubes]
    rw [h0, Int.modEq_iff_dvd, sub_zero]
  have split (d : V p) :
      (if sumCubes (fun i => ((d i).val : ℤ)) ≡ n [ZMOD (p : ℤ)] then (1 : ℕ) else 0) =
      (if d = 0 ∧ sumCubes (fun i => ((d i).val : ℤ)) ≡ n [ZMOD (p : ℤ)] then 1 else 0) +
      (if d ≠ 0 ∧ sumCubes (fun i => ((d i).val : ℤ)) ≡ n [ZMOD (p : ℤ)] then 1 else 0) := by
    by_cases hz : d = 0 <;> simp [hz]
  simp_rw [split]
  rw [Finset.sum_add_distrib]
  congr 1
  have hsum : (∑ d : V p, if d = 0 ∧ sumCubes (fun i => ((d i).val : ℤ)) ≡ n [ZMOD (p : ℤ)] then 1 else 0) =
      if sumCubes (fun i => (((0 : V p) i).val : ℤ)) ≡ n [ZMOD (p : ℤ)] then 1 else 0 := by
    rw [Finset.sum_eq_single (0 : V p)]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum]
  simp only [zero_iff]

theorem primitiveRows_dvd {p : ℕ} [Fact p.Prime] (hi : p % 3 = 2) {n : ℤ} (hd : (p : ℤ) ∣ n) :
    primitiveRows p n = p ^ 2 - 1 := by
  have h := count_eq_zero_add_primitive p n
  rw [count_mod_prime hi, if_pos hd] at h
  omega

theorem primitiveRows_zero {p : ℕ} [Fact p.Prime] (hi : p % 3 = 2) :
    primitiveRows p 0 = p ^ 2 - 1 :=
  primitiveRows_dvd hi (dvd_zero _)

theorem primitiveRows_not_dvd {p : ℕ} [Fact p.Prime] (hi : p % 3 = 2) {n : ℤ} (hnd : ¬(p : ℤ) ∣ n) :
    primitiveRows p n = p ^ 2 := by
  have h := count_eq_zero_add_primitive p n
  rw [count_mod_prime hi, if_neg hnd] at h
  omega

theorem finite_bound {p : ℕ} [Fact p.Prime] (hi : p % 3 = 2) (n : ℤ) :
    primitiveRows p 0 ≤ primitiveRows p n := by
  rw [primitiveRows_zero hi]
  by_cases hd : (p : ℤ) ∣ n
  · rw [primitiveRows_dvd hi hd]
  · rw [primitiveRows_not_dvd hi hd]; omega

theorem zero_row_not_dvd {p : ℕ} [Fact p.Prime] (k : ℕ) {n : ℤ} (hnd : ¬(p : ℤ) ∣ n) :
    rowCount (0 : V p) (p ^ k) n = 0 := by
  apply Finset.sum_eq_zero
  intro t _
  apply if_neg
  intro hmod
  have hlow := hmod.of_mul_right ((p ^ k : ℕ) : ℤ)
  have hz : sumCubes (fun i => (((0 : V p) i).val : ℤ) + (p : ℤ) * ((t i).val : ℤ)) ≡ 0 [ZMOD (p : ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-(p : ℤ) ^ 2 * sumCubes (fun i => ((t i).val : ℤ)), ?_⟩
    simp [sumCubes, Fin.sum_univ_three]
    ring
  apply hnd
  have hdvd := Int.modEq_iff_dvd.mp (hz.symm.trans hlow)
  simpa using hdvd

theorem count_pow_not_dvd {p : ℕ} [Fact p.Prime] (hi : p % 3 = 2) (k : ℕ)
    {n : ℤ} (hnd : ¬(p : ℤ) ∣ n) :
    count (p ^ (k + 1)) n = (p ^ k) ^ 2 * p ^ 2 := by
  have hp3 : p ≠ 3 := by omega
  rw [pow_succ, all_rows hp3, zero_row_not_dvd k hnd, primitiveRows_not_dvd hi hnd, zero_add]

/-- Exact coprime-target proportion for inert prime powers:
the divisible fraction at depth p^(3e+k+1) is exactly p² / (p² + e(p² - 1)). -/
theorem exact_coprime {p : ℕ} [Fact p.Prime] (hi : p % 3 = 2) (e k : ℕ)
    {n : ℤ} (hnd : ¬(p : ℤ) ∣ n) :
    p ^ 2 * count (p ^ (3 * e) * p ^ (k + 1)) ((p : ℤ) ^ (3 * e) * n) =
      (p ^ 2 + e * (p ^ 2 - 1)) *
        rowCount (0 : V (p ^ e)) ((p ^ e) ^ 2 * p ^ (k + 1)) (((p ^ e : ℕ) : ℤ) ^ 3 * n) := by
  have hp3 : p ≠ 3 := by omega
  have hp : p.Prime := Fact.out
  rw [power_total hp3, power_divisible_row, count_pow_not_dvd hi k hnd, primitiveRows_zero hi]
  have hpow : (p ^ e) ^ 6 = p ^ (6 * e) := by rw [← pow_mul, mul_comm]
  rw [hpow]
  ring

/-- For every coprime target and e ≥ 1, the divisible fraction at an inert prime
strictly exceeds 1/(e+1); in particular for e = 1 it strictly exceeds 1/2. -/
theorem strict_coprime {p : ℕ} [Fact p.Prime] (hi : p % 3 = 2) {e : ℕ} (he : 0 < e) (k : ℕ)
    {n : ℤ} (hnd : ¬(p : ℤ) ∣ n) :
    count (p ^ (3 * e) * p ^ (k + 1)) ((p : ℤ) ^ (3 * e) * n) <
      (e + 1) *
        rowCount (0 : V (p ^ e)) ((p ^ e) ^ 2 * p ^ (k + 1)) (((p ^ e : ℕ) : ℤ) ^ 3 * n) := by
  have hp : p.Prime := Fact.out
  have hp2 : 0 < p ^ 2 := pow_pos hp.pos 2
  have h1 : 1 ≤ p ^ 2 := by nlinarith [hp.two_le]
  have hrow_pos : 0 < rowCount (0 : V (p ^ e)) ((p ^ e) ^ 2 * p ^ (k + 1)) (((p ^ e : ℕ) : ℤ) ^ 3 * n) := by
    rw [power_divisible_row, count_pow_not_dvd hi k hnd]
    have hp0 : 0 < p := hp.pos
    positivity
  have hex := exact_coprime hi e k hnd
  have hlt : p ^ 2 + e * (p ^ 2 - 1) < (e + 1) * p ^ 2 := by
    have : e * (p ^ 2 - 1) + e = e * p ^ 2 := by
      calc
        e * (p ^ 2 - 1) + e = e * (p ^ 2 - 1 + 1) := by ring
        _ = e * p ^ 2 := by rw [Nat.sub_add_cancel h1]
    nlinarith
  have hmul : p ^ 2 * count (p ^ (3 * e) * p ^ (k + 1)) ((p : ℤ) ^ (3 * e) * n) <
      p ^ 2 * ((e + 1) * rowCount (0 : V (p ^ e)) ((p ^ e) ^ 2 * p ^ (k + 1)) (((p ^ e : ℕ) : ℤ) ^ 3 * n)) := by
    rw [hex]
    calc
      (p ^ 2 + e * (p ^ 2 - 1)) *
          rowCount (0 : V (p ^ e)) ((p ^ e) ^ 2 * p ^ (k + 1)) (((p ^ e : ℕ) : ℤ) ^ 3 * n)
        < ((e + 1) * p ^ 2) *
          rowCount (0 : V (p ^ e)) ((p ^ e) ^ 2 * p ^ (k + 1)) (((p ^ e : ℕ) : ℤ) ^ 3 * n) :=
        Nat.mul_lt_mul_of_pos_right hlt hrow_pos
      _ = p ^ 2 * ((e + 1) *
          rowCount (0 : V (p ^ e)) ((p ^ e) ^ 2 * p ^ (k + 1)) (((p ^ e : ℕ) : ℤ) ^ 3 * n)) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- Uniform lower bound 1/(e+1) at every inert prime p ≡ 2 mod 3 (including p = 2)
and every target n, for every depth p^(3e+k+1). -/
theorem power_bound {p : ℕ} [Fact p.Prime] (hi : p % 3 = 2) (e k : ℕ) (n : ℤ) :
    count (p ^ (3 * e) * p ^ (k + 1)) ((p : ℤ) ^ (3 * e) * n) ≤
      (e + 1) * rowCount (0 : V (p ^ e)) ((p ^ e) ^ 2 * p ^ (k + 1)) (((p ^ e : ℕ) : ℤ) ^ 3 * n) := by
  have hp3 : p ≠ 3 := by omega
  have base : (p ^ k) ^ 2 * primitiveRows p n ≤ count (p ^ (k + 1)) n := by
    rw [pow_succ p k, all_rows hp3]; omega
  have bound : (p ^ k) ^ 2 * primitiveRows p 0 ≤ count (p ^ (k + 1)) n :=
    (Nat.mul_le_mul_left ((p ^ k) ^ 2) (finite_bound hi n)).trans base
  have B := Nat.add_le_add_left (Nat.mul_le_mul_left e bound) (count (p ^ (k + 1)) n)
  rw [power_total hp3, power_divisible_row]
  have hpow : (p ^ e) ^ 6 = p ^ (6 * e) := by rw [← pow_mul, mul_comm]
  rw [hpow]
  calc
    p ^ (6 * e) * (count (p ^ (k + 1)) n + e * (p ^ k) ^ 2 * primitiveRows p 0)
      = p ^ (6 * e) * (count (p ^ (k + 1)) n + e * ((p ^ k) ^ 2 * primitiveRows p 0)) := by ring
    _ ≤ p ^ (6 * e) * (count (p ^ (k + 1)) n + e * count (p ^ (k + 1)) n) := Nat.mul_le_mul_left _ B
    _ = _ := by ring

theorem one_half {p : ℕ} [Fact p.Prime] (hi : p % 3 = 2) (k : ℕ) (n : ℤ) :
    count (p ^ 3 * p ^ (k + 1)) ((p : ℤ) ^ 3 * n) ≤
      2 * rowCount (0 : V p) (p ^ 2 * p ^ (k + 1)) ((p : ℤ) ^ 3 * n) := by
  have h := power_bound hi 1 k n
  rw [power_divisible_row] at h
  rw [divisible_row]
  simpa using h

theorem dyadic_four_sevenths (k : ℕ) {n : ℤ} (hodd : ¬(2 : ℤ) ∣ n) :
    4 * count (2 ^ 3 * 2 ^ (k + 1)) ((2 : ℤ) ^ 3 * n) =
      7 * rowCount (0 : V 2) (2 ^ 2 * 2 ^ (k + 1)) ((2 : ℤ) ^ 3 * n) := by
  have h := exact_coprime (p := 2) (by decide) 1 k hodd
  have hd := divisible_row (p := 2) (2 ^ (k + 1)) n
  rw [power_divisible_row] at h
  change rowCount (0 : V 2) (2 ^ 2 * 2 ^ (k + 1)) ((2 : ℤ) ^ 3 * n) = 2 ^ 6 * count (2 ^ (k + 1)) n at hd
  rw [hd]
  simpa using h

#print axioms cube_bijective
#print axioms count_mod_prime
#print axioms exact_coprime
#print axioms strict_coprime
#print axioms power_bound
#print axioms one_half
#print axioms dyadic_four_sevenths
end ThreeCubesResearch.InertPrimeCancellation
