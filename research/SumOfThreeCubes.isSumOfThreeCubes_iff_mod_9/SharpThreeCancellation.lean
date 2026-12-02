import TernaryCancellationMass

/-! Sharp proportions for the division by three step at every congruence
depth of at least five. Counts are for ordered triples of residue classes. -/
namespace ThreeCubesResearch.SharpThreeCancellation
open CancellationCounts TernaryCancellationMass

theorem total (k : ℕ) (n : ℤ) :
    count (27*3^k) (27*n) = 729*(count (3^k) n+2*(3^k)^2) := by
  have h := count_primitive (k+1) (27*n)
  have six : rows (27*n)=6 := by
    rw [table,show 27*n%9=0 by omega]; decide
  rw [show 3*3^(k+1)=9*3^k by ring,divisible_row,six,
      show (9*3^k)*3=27*3^k by ring] at h
  rw [h]
  ring

private theorem positive_rows (n : ℤ) (h : ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9])) :
    1≤rows n := by
  rw [table]
  change ¬(n%9=4 ∨ n%9=5) at h
  have ge := Int.emod_nonneg n (by decide : (9:ℤ)≠0)
  have lt := Int.emod_lt_of_pos n (by decide : (0:ℤ)<9)
  generalize n%9=a at *
  interval_cases a <;> first | decide | omega

theorem lower (k : ℕ) (n : ℤ) (h : ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9])) :
    (3^(k+2))^2 ≤ 3*count (3^(k+2)) n := by
  have H := count_primitive k n
  rw [show 3^(k+2)=(3*3^k)*3 by ring,H]
  have pos := Nat.mul_le_mul_left (27*(3^k)^2) (positive_rows n h)
  simp only [mul_one] at pos
  nlinarith

theorem one_seventh (k : ℕ) (n : ℤ) (h : ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9])) :
    count (27*3^(k+2)) (27*n) ≤ 7*rowCount 0 (9*3^(k+2)) (27*n) := by
  rw [total,divisible_row]
  have H := lower k n h
  omega

private theorem zero_row (q : ℕ) (n : ℤ) (h : ¬9∣n) : rowCount 0 (3*q) n=0 := by
  apply Finset.sum_eq_zero
  intro t _
  apply if_neg
  intro eq
  have m : 3*((3*q:ℕ):ℤ)=9*(q:ℤ) := by push_cast; ring
  rw [m] at eq
  have low := eq.of_mul_right (q:ℤ)
  have z : sumCubes (fun i => ((0 : V 3) i).val+3*((t i).val:ℤ)) ≡ 0 [ZMOD 9] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-3*sumCubes (fun i => (t i).val),?_⟩
    simp [sumCubes,Fin.sum_univ_three]
    ring
  apply h
  simpa only [sub_zero] using Int.modEq_iff_dvd.mp (z.symm.trans low)

theorem attained (k : ℕ) (n : ℤ) (h : n≡3 [ZMOD 9] ∨ n≡6 [ZMOD 9]) :
    count (27*3^(k+2)) (27*n) = 7*rowCount 0 (9*3^(k+2)) (27*n) := by
  change n%9=3 ∨ n%9=6 at h
  have no : ¬9∣n := by omega
  have one : rows n=1 := by
    rw [table]
    rcases h with h|h <;> rw [h] <;> decide
  have H := count_primitive k n
  rw [zero_row _ _ no,one] at H
  rw [total,divisible_row,show 3^(k+2)=(3*3^k)*3 by ring,H]
  ring

#print axioms total
#print axioms lower
#print axioms one_seventh
#print axioms attained
end ThreeCubesResearch.SharpThreeCancellation
