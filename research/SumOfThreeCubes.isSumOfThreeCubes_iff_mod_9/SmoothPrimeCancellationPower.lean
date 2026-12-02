import SmoothPrimeCancellationMass

namespace ThreeCubesResearch.SmoothPrimeCancellation
open CancellationCounts

/-- The primitive contribution increases linearly with the cancelled exponent,
after removing the exact digit multiplicity p^(6e). -/
theorem power_total {p : ℕ} [Fact p.Prime] (notThree : p ≠ 3) (e k : ℕ) (n : ℤ) :
    count (p^(3*e)*p^(k+1)) ((p:ℤ)^(3*e)*n) =
      p^(6*e)*(count (p^(k+1)) n + e*(p^k)^2*primitiveRows p 0) := by
  induction e with
  | zero => simp
  | succ e ih =>
    have update := total notThree (3*e+(k+1)) ((p:ℤ)^(3*e)*n)
    rw [pow_add p (3*e) (k+1),ih] at update
    calc
      _ = count (p^3*(p^(3*e)*p^(k+1))) ((p:ℤ)^3*((p:ℤ)^(3*e)*n)) := by congr 1 <;> ring
      _ = _ := by rw [update]; ring

/-- Common divisibility by a modulus d extracts its cube and leaves exactly
d^6 unrestricted lifts of each smaller solution. -/
theorem power_divisible_row (d q : ℕ) [NeZero d] (n : ℤ) :
    rowCount (0:V d) (d^2*q) ((d:ℤ)^3*n) = d^6*count q n := by
  have nz : (d:ℤ)^3≠0 := pow_ne_zero _ (by exact_mod_cast (NeZero.ne d))
  have cond (x : Fin 3 → ℤ) : sumCubes (fun i => ((0:V d) i).val+(d:ℤ)*x i) ≡ (d:ℤ)^3*n
      [ZMOD (d:ℤ)*((d^2*q:ℕ):ℤ)] ↔ sumCubes x ≡ n [ZMOD (q:ℤ)] := by
    have E : sumCubes (fun i => ((0:V d) i).val+(d:ℤ)*x i)=(d:ℤ)^3*sumCubes x := by
      simp [sumCubes,Fin.sum_univ_three]; ring
    rw [E,show (d:ℤ)*((d^2*q:ℕ):ℤ)=(d:ℤ)^3*q by push_cast; ring]
    simp only [Int.modEq_iff_dvd,←mul_sub]
    exact mul_dvd_mul_iff_left nz
  unfold rowCount count
  simp_rw [cond]
  rw [show d^6=(d^2)^3 by ring]
  apply repeat_sum (d^2) q (fun x => if sumCubes x ≡ n [ZMOD (q:ℤ)] then 1 else 0)
  intro x y h
  have period : sumCubes x ≡ sumCubes y [ZMOD (q:ℤ)] := by
    simpa only [sumCubes,Fin.sum_univ_three] using (((h 0).pow 3).add ((h 1).pow 3)).add ((h 2).pow 3)
  have equiv : (sumCubes x ≡ n [ZMOD (q:ℤ)]) ↔ (sumCubes y ≡ n [ZMOD (q:ℤ)]) :=
    ⟨fun a => period.symm.trans a,fun a => period.trans a⟩
  simp only [equiv]

theorem power_proportion {p : ℕ} [Fact p.Prime] (notThree : p ≠ 3) (e k : ℕ) (n : ℤ)
    (finiteBound : primitiveRows p 0 ≤ 2*primitiveRows p n) :
    count (p^(3*e)*p^(k+1)) ((p:ℤ)^(3*e)*n) ≤
      (2*e+1)*rowCount (0:V (p^e)) ((p^e)^2*p^(k+1)) (((p^e:ℕ):ℤ)^3*n) := by
  have base : (p^k)^2*primitiveRows p n ≤ count (p^(k+1)) n := by
    rw [pow_succ p k,all_rows notThree]; omega
  have bound := Nat.mul_le_mul_left ((p^k)^2) finiteBound
  have twice : (p^k)^2*primitiveRows p 0 ≤ 2*count (p^(k+1)) n := by
    calc
      _ ≤ (p^k)^2*(2*primitiveRows p n) := bound
      _ = 2*((p^k)^2*primitiveRows p n) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 2 base
  have B := Nat.add_le_add_left (Nat.mul_le_mul_left e twice) (count (p^(k+1)) n)
  rw [power_total notThree,power_divisible_row]
  calc
    _ = p^(6*e)*(count (p^(k+1)) n + e*((p^k)^2*primitiveRows p 0)) := by ring
    _ ≤ p^(6*e)*(count (p^(k+1)) n + e*(2*count (p^(k+1)) n)) := Nat.mul_le_mul_left _ B
    _ = _ := by ring

#print axioms power_divisible_row
#print axioms power_proportion
#print axioms power_total
end ThreeCubesResearch.SmoothPrimeCancellation
