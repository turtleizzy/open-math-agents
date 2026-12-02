import SharpThreeCancellation

/-! Exact stabilization of the normalized cube counts at three, for all
nonzero targets. The same recurrence covers the growing count at zero. -/
namespace ThreeCubesResearch.ThreeAdicCubeDensity
open CancellationCounts TernaryCancellationMass SharpThreeCancellation

private theorem square_level (k e : ℕ) :
    (3^(k+3*e))^2 = 729^e*(3^k)^2 := by
  rw [pow_add,pow_mul,mul_pow,pow_right_comm (3^3:ℕ) e 2]
  ring

theorem iterate (k e : ℕ) (n : ℤ) :
    count (3^(k+3*e)) ((27:ℤ)^e*n) = 729^e*(count (3^k) n+2*e*(3^k)^2) := by
  induction e with
  | zero => simp
  | succ e ih =>
    have deeper : 3^(k+3*(e+1))=27*3^(k+3*e) := by
      rw [show k+3*(e+1)=(k+3*e)+3 by omega,pow_add]; ring
    rw [deeper,show (27:ℤ)^(e+1)*n=27*(27^e*n) by ring,total,ih,square_level]
    ring

private theorem empty_zero_row (q : ℕ) (m : ℤ) (hm : ¬27∣m) :
    rowCount 0 (9*q) m=0 := by
  apply Finset.sum_eq_zero
  intro t _
  apply if_neg
  intro eq
  rw [show 3*((9*q:ℕ):ℤ)=27*(q:ℤ) by push_cast; ring] at eq
  have low := eq.of_mul_right (q:ℤ)
  have zero : sumCubes (fun i => ((0 : V 3) i).val+3*((t i).val:ℤ)) ≡ 0 [ZMOD 27] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-sumCubes (fun i => (t i).val),?_⟩
    simp [sumCubes,Fin.sum_univ_three]
    ring
  apply hm
  simpa only [sub_zero] using Int.modEq_iff_dvd.mp (zero.symm.trans low)

theorem base (k : ℕ) (m : ℤ) (hm : ¬27∣m) :
    3*count (3^(k+3)) m=(3^(k+3))^2*rows m := by
  have H := count_primitive (k+1) m
  rw [show 3*3^(k+1)=9*3^k by ring,empty_zero_row _ _ hm] at H
  rw [show 3^(k+3)=(9*3^k)*3 by ring,H]
  ring

/-- For n=27^e*m with 27 not dividing m, the density C_q(n)/q²
equals 2e + rows(m)/3 beyond the stated finite threshold. -/
theorem stable (k e : ℕ) (m : ℤ) (hm : ¬27∣m) :
    3*count (3^(k+3+3*e)) ((27:ℤ)^e*m) =
      (3^(k+3+3*e))^2*(6*e+rows m) := by
  rw [iterate,square_level]
  calc
    _ = 729^e*(3*count (3^(k+3)) m + 6*e*(3^(k+3))^2) := by ring
    _ = _ := by rw [base k m hm]; ring

/-- The ratio of the divisible count to the full count is exactly
(6e+b)/(6e+b+6), where b is obtained from the finite nine-entry table. -/
theorem divisible_fraction (k e : ℕ) (m : ℤ) (hm : ¬27∣m) :
    (6*e+rows m+6)*rowCount 0 (9*3^(k+3+3*e)) (27*(27^e*m)) =
      (6*e+rows m)*count (27*3^(k+3+3*e)) (27*(27^e*m)) := by
  rw [divisible_row,total]
  calc
    _ = 729*((6*e+rows m)*count (3^(k+3+3*e)) (27^e*m)
        +2*(3*count (3^(k+3+3*e)) (27^e*m))) := by ring
    _ = _ := by rw [stable k e m hm]; ring

/-- At the singular target zero the normalized count at depths 3e is 1+2e. -/
theorem zero_target (e : ℕ) : count (3^(3*e)) 0=729^e*(1+2*e) := by
  have initial : count 1 0=1 := by decide
  simpa [initial] using iterate 0 e 0

#print axioms iterate
#print axioms base
#print axioms stable
#print axioms divisible_fraction
#print axioms zero_target
end ThreeCubesResearch.ThreeAdicCubeDensity
