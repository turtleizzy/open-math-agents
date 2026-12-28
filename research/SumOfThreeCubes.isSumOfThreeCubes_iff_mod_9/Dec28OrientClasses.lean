import Dec28OrientThree

/-! One fixed residual realizes all assignments of unit classes to three disjoint parts. -/
namespace ThreeCubesResearch.ResidualTransfer

open EisensteinResidual QuadraticAlgebra

variable {m M P : ℕ} {H a b c d r s t f T : ℤ}

theorem FullPairs.partition (h : FullPairs M m 0 d T H)
    (g : Good f P m) (p : Partition m a b c) (hd : (m:ℤ)∣H)
    (cr : IsCoprime (m:ℤ) r) (cs : IsCoprime (m:ℤ) s) (ct : IsCoprime (m:ℤ) t)
    (u v : ℤ) : ∃ X Z : ℤ, X^2-X*Z+Z^2=H ∧ IsCoprime X Z ∧ X+Z ≡ d [ZMOD M] ∧
       X+Z ≡ r [ZMOD a] ∧ X ≡ s [ZMOD b] ∧ Z ≡ t [ZMOD c] ∧
       3*T^2*(u*X+v*Z)^2 ≤ H*(u^2+u*v+v^2) := by
  obtain ⟨x,z,cp,hq,eu,ev,ew⟩ := scalar_ready g p hd cr cs ct
  obtain ⟨X,Z,n,cx,mark,a1,a2,dr⟩ := h x z cp (by simpa using hq) u v
  rw [show (0:ℕ)+1=1 by rfl,pow_one] at a1 a2
  have da : a∣(m:ℤ) := by rw [p.eq];exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
  have db : b∣(m:ℤ) := by rw [p.eq];exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
  have dc : c∣(m:ℤ) := by rw [p.eq];exact dvd_mul_left ..
  exact ⟨X,Z,n,cx,mark,((a1.add a2).of_dvd da).trans eu,
    (a1.of_dvd db).trans ev,(a2.of_dvd dc).trans ew,dr⟩

theorem Good.base {Y : ℤ} (g : Good f P m) (dv : (m:ℤ)∣Y^3-f) : IsCoprime (m:ℤ) Y := by
  apply GUCone.Approx.root_unit _ (Int.modEq_iff_dvd.mpr dv).symm
  exact CRSplit.coprime_of_prime (fun q hq d => (g.prime q hq d).2.2.1)

#print axioms FullPairs.partition
#print axioms Good.base

end ThreeCubesResearch.ResidualTransfer
