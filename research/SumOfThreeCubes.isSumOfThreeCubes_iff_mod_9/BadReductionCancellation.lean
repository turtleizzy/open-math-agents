import SmoothPrimeCancellationPower

/-! Exact cancellation proportions for bad-reduction targets at every prime p ≠ 3
(both split and inert). Whenever n = p^(3a) * m with p ∣ m and ¬ p³ ∣ m (so
v_p(m) ∈ {1, 2}), the divisible fraction for p^(3e) * n at every depth
p^(3(a+e)+k+3) is exactly (a+1)/(a+1+e), completely independent of p. In
particular, for a = 0 the inert bound 1/(e+1) is attained identically at every
inert prime. -/
namespace ThreeCubesResearch.BadReductionCancellation
open CancellationCounts SmoothPrimeCancellation

theorem zero_row_of_not_dvd_cube {p : ℕ} [Fact p.Prime] (k : ℕ)
    {m : ℤ} (hnd : ¬((p : ℤ) ^ 3 ∣ m)) :
    rowCount (0 : V p) (p ^ (k + 2)) m = 0 := by
  apply Finset.sum_eq_zero
  intro t _
  apply if_neg
  intro hmod
  have hmod3 : sumCubes (fun i => (((0 : V p) i).val : ℤ) + (p : ℤ) * ((t i).val : ℤ)) ≡ m
      [ZMOD ((p : ℤ) ^ 3)] := by
    have hmul : (p : ℤ) * ((p ^ (k + 2) : ℕ) : ℤ) = (p : ℤ) ^ 3 * ((p ^ k : ℕ) : ℤ) := by
      push_cast; ring
    rw [hmul] at hmod
    exact hmod.of_mul_right ((p ^ k : ℕ) : ℤ)
  have hz : sumCubes (fun i => (((0 : V p) i).val : ℤ) + (p : ℤ) * ((t i).val : ℤ)) ≡ 0
      [ZMOD ((p : ℤ) ^ 3)] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-sumCubes (fun i => ((t i).val : ℤ)), ?_⟩
    simp [sumCubes, Fin.sum_univ_three]
    ring
  apply hnd
  have hdvd := Int.modEq_iff_dvd.mp (hz.symm.trans hmod3)
  simpa using hdvd

theorem count_val_one_or_two {p : ℕ} [Fact p.Prime] (notThree : p ≠ 3) (k : ℕ)
    {m : ℤ} (hd : (p : ℤ) ∣ m) (hnd : ¬((p : ℤ) ^ 3 ∣ m)) :
    count (p ^ (k + 3)) m = (p ^ (k + 2)) ^ 2 * primitiveRows p 0 := by
  have hm0 : m ≡ 0 [ZMOD (p : ℤ)] := by
    rw [Int.modEq_iff_dvd, zero_sub, dvd_neg]
    exact hd
  rw [show p ^ (k + 3) = p ^ (k + 2) * p by ring, all_rows notThree,
    zero_row_of_not_dvd_cube k hnd, primitiveRows_congr hm0, zero_add]

theorem count_bad_reduction {p : ℕ} [Fact p.Prime] (notThree : p ≠ 3) (a k : ℕ)
    {m : ℤ} (hd : (p : ℤ) ∣ m) (hnd : ¬((p : ℤ) ^ 3 ∣ m)) :
    count (p ^ (3 * a) * p ^ (k + 3)) ((p : ℤ) ^ (3 * a) * m) =
      p ^ (6 * a) * ((a + 1) * (p ^ (k + 2)) ^ 2 * primitiveRows p 0) := by
  have htot := power_total notThree a (k + 2) m
  rw [count_val_one_or_two notThree k hd hnd] at htot
  rw [htot]
  ring

/-- For every prime p ≠ 3, every bad-reduction target n = p^(3a) * m with
v_p(m) ∈ {1, 2}, every e ≥ 0 and k ≥ 0, the divisible fraction at depth
p^(3(a+e)+k+3) is identically (a + 1) / (a + 1 + e). -/
theorem exact_bad_fraction {p : ℕ} [Fact p.Prime] (notThree : p ≠ 3) (a e k : ℕ)
    {m : ℤ} (hd : (p : ℤ) ∣ m) (hnd : ¬((p : ℤ) ^ 3 ∣ m)) :
    (a + 1) *
        count (p ^ (3 * e) * (p ^ (3 * a) * p ^ (k + 3)))
          ((p : ℤ) ^ (3 * e) * ((p : ℤ) ^ (3 * a) * m)) =
      (a + 1 + e) *
        rowCount (0 : V (p ^ e)) ((p ^ e) ^ 2 * (p ^ (3 * a) * p ^ (k + 3)))
          (((p ^ e : ℕ) : ℤ) ^ 3 * ((p : ℤ) ^ (3 * a) * m)) := by
  have hLHS : count (p ^ (3 * e) * (p ^ (3 * a) * p ^ (k + 3)))
        ((p : ℤ) ^ (3 * e) * ((p : ℤ) ^ (3 * a) * m)) =
      p ^ (6 * (e + a)) * ((e + a + 1) * (p ^ (k + 2)) ^ 2 * primitiveRows p 0) := by
    have h1 := count_bad_reduction notThree (e + a) k hd hnd
    have hm1 : p ^ (3 * (e + a)) * p ^ (k + 3) = p ^ (3 * e) * (p ^ (3 * a) * p ^ (k + 3)) := by
      rw [Nat.mul_add, pow_add, mul_assoc]
    have hm2 : (p : ℤ) ^ (3 * (e + a)) * m = (p : ℤ) ^ (3 * e) * ((p : ℤ) ^ (3 * a) * m) := by
      rw [Nat.mul_add, pow_add, mul_assoc]
    rw [hm1, hm2] at h1
    exact h1
  rw [hLHS, power_divisible_row, count_bad_reduction notThree a k hd hnd]
  have hpow : (p ^ e) ^ 6 * p ^ (6 * a) = p ^ (6 * (e + a)) := by
    rw [← pow_mul, mul_comm e 6, ← pow_add, ← Nat.mul_add]
  calc
    (a + 1) * (p ^ (6 * (e + a)) * ((e + a + 1) * (p ^ (k + 2)) ^ 2 * primitiveRows p 0))
      = (a + 1 + e) * ((p ^ e) ^ 6 * p ^ (6 * a) * ((a + 1) * (p ^ (k + 2)) ^ 2 * primitiveRows p 0)) := by
        rw [hpow]; ring
    _ = _ := by ring

/-- Setting a = 0 proves that the uniform inert-prime lower bound 1/(e+1) is
attained identically at every prime p ≠ 3 whenever v_p(m) ∈ {1, 2}. -/
theorem attained_at_val_one_or_two {p : ℕ} [Fact p.Prime] (notThree : p ≠ 3) (e k : ℕ)
    {m : ℤ} (hd : (p : ℤ) ∣ m) (hnd : ¬((p : ℤ) ^ 3 ∣ m)) :
    count (p ^ (3 * e) * p ^ (k + 3)) ((p : ℤ) ^ (3 * e) * m) =
      (e + 1) *
        rowCount (0 : V (p ^ e)) ((p ^ e) ^ 2 * p ^ (k + 3)) (((p ^ e : ℕ) : ℤ) ^ 3 * m) := by
  have h := exact_bad_fraction notThree 0 e k hd hnd
  simpa [add_comm] using h

#print axioms zero_row_of_not_dvd_cube
#print axioms count_val_one_or_two
#print axioms count_bad_reduction
#print axioms exact_bad_fraction
#print axioms attained_at_val_one_or_two
end ThreeCubesResearch.BadReductionCancellation
