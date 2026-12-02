import SmoothPrimeCancellationMass

/-! The sharp split-prime cancellation fraction at seven, at all depths. -/
namespace ThreeCubesResearch.SmoothPrimeCancellation
open CancellationCounts
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

set_option maxRecDepth 10000 in
theorem rows_seven (n : ℤ) :
    primitiveRows 7 n = ([54,90,27,27,27,27,90] : List ℕ)[(n%7).toNat]! := by
  rw [primitiveRows_congr (Int.mod_modEq n 7).symm]
  have nonneg := Int.emod_nonneg n (by decide : (7:ℤ)≠0)
  have lt := Int.emod_lt_of_pos n (by decide : (0:ℤ)<7)
  generalize n%7 = a at *
  interval_cases a <;> decide +kernel

theorem seven_bound (n : ℤ) : primitiveRows 7 0 ≤ 2*primitiveRows 7 n := by
  rw [rows_seven 0,rows_seven n]
  have nonneg := Int.emod_nonneg n (by decide : (7:ℤ)≠0)
  have lt := Int.emod_lt_of_pos n (by decide : (0:ℤ)<7)
  generalize n%7=a at *
  interval_cases a <;> decide

theorem seven_one_third (k : ℕ) (n : ℤ) :
    count (7^3*7^(k+1)) ((7:ℤ)^3*n) ≤
      3*rowCount (0:V 7) (7^2*7^(k+1)) ((7:ℤ)^3*n) :=
  one_third (p:=7) (by decide) k n (seven_bound n)

private theorem zero_row_of_nonzero {p : ℕ} [Fact p.Prime] (q : ℕ) (n : ℤ)
    (hn : ¬n ≡ 0 [ZMOD (p:ℤ)]) : rowCount (0:V p) q n = 0 := by
  apply Finset.sum_eq_zero
  intro t _
  apply if_neg
  intro eq
  apply hn
  have low := eq.of_mul_right (q:ℤ)
  apply low.symm.trans
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-(p^2)*sumCubes (fun i => (t i).val),?_⟩
  simp [sumCubes,Fin.sum_univ_three]
  ring

theorem seven_attained (k : ℕ) (n : ℤ)
    (hn : n%7=2 ∨ n%7=3 ∨ n%7=4 ∨ n%7=5) :
    count (7^3*7^(k+1)) ((7:ℤ)^3*n) =
      3*rowCount (0:V 7) (7^2*7^(k+1)) ((7:ℤ)^3*n) := by
  have nz : ¬n ≡ 0 [ZMOD (7:ℤ)] := by change ¬n%7=0; omega
  have B : primitiveRows 7 n=27 := by
    rw [rows_seven]
    rcases hn with h|h|h|h <;> rw [h] <;> decide
  have zero : primitiveRows 7 0=54 := by rw [rows_seven]; decide
  have T := total (p:=7) (by decide) (k+1) n
  have D := divisible_row (p:=7) (7^(k+1)) n
  simp only [Nat.cast_ofNat] at T D
  rw [T,D,pow_succ 7 k,all_rows (p:=7) (by decide),
    zero_row_of_nonzero _ _ nz,B,zero]
  ring

#print axioms rows_seven
#print axioms seven_one_third
#print axioms seven_attained
end ThreeCubesResearch.SmoothPrimeCancellation
