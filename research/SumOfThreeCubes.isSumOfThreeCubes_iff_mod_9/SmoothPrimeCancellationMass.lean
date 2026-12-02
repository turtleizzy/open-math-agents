import SmoothPrimeCancellation

/-! Lifting the all-divisible row and conditioning the one-third proportion
on the single finite-field inequality between primitive row counts. -/
namespace ThreeCubesResearch.SmoothPrimeCancellation
open CancellationCounts
variable {p : ℕ} [Fact p.Prime]

private theorem cube_period (q : ℕ) (x y : Fin 3 → ℤ)
    (h : ∀ i,x i ≡ y i [ZMOD (q:ℤ)]) :
    sumCubes x ≡ sumCubes y [ZMOD (q:ℤ)] := by
  simpa only [sumCubes,Fin.sum_univ_three] using (((h 0).pow 3).add ((h 1).pow 3)).add ((h 2).pow 3)

theorem divisible_row (q : ℕ) (n : ℤ) :
    rowCount (0:V p) (p^2*q) ((p:ℤ)^3*n) = p^6*count q n := by
  have nonzero : (p:ℤ)^3≠0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero)
  have cond (x : Fin 3 → ℤ) : sumCubes (fun i => ((0:V p) i).val+(p:ℤ)*x i) ≡ (p:ℤ)^3*n
      [ZMOD (p:ℤ)*((p^2*q:ℕ):ℤ)] ↔ sumCubes x ≡ n [ZMOD (q:ℤ)] := by
    have E : sumCubes (fun i => ((0:V p) i).val+(p:ℤ)*x i) = (p:ℤ)^3*sumCubes x := by
      simp [sumCubes,Fin.sum_univ_three]; ring
    rw [E,show (p:ℤ)*((p^2*q:ℕ):ℤ)=(p:ℤ)^3*q by push_cast; ring]
    simp only [Int.modEq_iff_dvd,←mul_sub]
    exact mul_dvd_mul_iff_left nonzero
  unfold rowCount count
  simp_rw [cond]
  rw [show p^6=(p^2)^3 by ring]
  apply repeat_sum (p^2) q (fun x => if sumCubes x ≡ n [ZMOD (q:ℤ)] then 1 else 0)
  intro x y hxy
  have ok := cube_period q x y hxy
  by_cases h : sumCubes x ≡ n [ZMOD (q:ℤ)]
  · simp [h,ok.symm.trans h]
  · have hy : ¬sumCubes y ≡ n [ZMOD (q:ℤ)] := fun hh => h (ok.trans hh)
    simp [h,hy]

theorem primitiveRows_congr {n m : ℤ} (eq : n ≡ m [ZMOD (p:ℤ)]) :
    primitiveRows p n = primitiveRows p m := by
  unfold primitiveRows
  apply Finset.sum_congr rfl
  intro d _
  have iff' (v : ℤ) : (v ≡ n [ZMOD (p:ℤ)]) ↔ (v ≡ m [ZMOD (p:ℤ)]) :=
    ⟨fun h => h.trans eq, fun h => h.trans eq.symm⟩
  simp_rw [iff']

theorem total (notThree : p ≠ 3) (k : ℕ) (n : ℤ) :
    count (p^3*p^k) ((p:ℤ)^3*n) =
      p^6*count (p^k) n + (p^2*p^k)^2*primitiveRows p 0 := by
  have eq := all_rows notThree (k+2) ((p:ℤ)^3*n)
  have low : (p:ℤ)^3*n ≡ 0 [ZMOD (p:ℤ)] :=
    Int.modEq_iff_dvd.mpr ⟨-(p^2*n),by ring⟩
  rw [show p^(k+2)=p^2*p^k by ring,show p^2*p^k*p=p^3*p^k by ring,
    divisible_row,primitiveRows_congr low] at eq
  exact eq

/-- The finite-field estimate B(0) ≤ 2 B(n) suffices, including n = 0 mod p.
At a nonzero residue B(n) is the entire finite-field point count. -/
theorem one_third (notThree : p ≠ 3) (k : ℕ) (n : ℤ)
    (finiteBound : primitiveRows p 0 ≤ 2*primitiveRows p n) :
    count (p^3*p^(k+1)) ((p:ℤ)^3*n) ≤
      3*rowCount (0:V p) (p^2*p^(k+1)) ((p:ℤ)^3*n) := by
  have base : (p^k)^2*primitiveRows p n ≤ count (p^(k+1)) n := by
    rw [pow_succ p k,all_rows notThree]
    omega
  have bound := (Nat.mul_le_mul_left ((p^k)^2) finiteBound).trans
    (show (p^k)^2*(2*primitiveRows p n) ≤ 2*count (p^(k+1)) n by
      rw [show (p^k)^2*(2*primitiveRows p n)=2*((p^k)^2*primitiveRows p n) by ring]
      exact Nat.mul_le_mul_left 2 base)
  have mult := Nat.mul_le_mul_left (p^6) bound
  rw [total notThree,divisible_row]
  calc
    _ = p^6*count (p^(k+1)) n + p^6*((p^k)^2*primitiveRows p 0) := by ring
    _ ≤ p^6*count (p^(k+1)) n + p^6*(2*count (p^(k+1)) n) :=
      Nat.add_le_add_left mult _
    _ = _ := by ring

#print axioms divisible_row
#print axioms total
#print axioms one_third
end ThreeCubesResearch.SmoothPrimeCancellation
