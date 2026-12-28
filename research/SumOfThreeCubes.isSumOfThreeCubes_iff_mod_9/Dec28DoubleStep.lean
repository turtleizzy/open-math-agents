import Dec28DoubleAct

/-! The auxiliary factor obtained from the short interval meets every local condition. -/
namespace ThreeCubesResearch.CubicBalance

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer
variable {n K a b c y : ℤ} {P M : ℕ} {B : Eis}

def collisions (n m : ℤ) (B : Eis) (y : ℤ) := m*((-27*bad n B y)*B.norm)

theorem disk_step (r : Range n P M) (km : (M:ℤ)∣K) (sm : 210∣K)
    (hB : Rel K B 0) (dy : K∣y) (hc : c≠0) (nb : B.norm≠0) (v : bad n B y≠0) (a : ℤ) :
    ∃ x : ℤ, a≤x ∧ x≤a+28^(collisions n c B y).natAbs.primeFactors.card ∧
      let α := D n ⟨1+K*x,y⟩ B
      Good n P α.norm ∧ Rel K α 1 ∧ IsCoprime c α.norm := by
  have ne : collisions n c B y≠0 :=
    mul_ne_zero hc (mul_ne_zero (mul_ne_zero (by decide : (-27:ℤ)≠0) v) nb)
  obtain ⟨x,l,u,cp⟩ := disk_sieve sm hB dy ne n a
  have e := disk_rel n x hB dy
  have fr := (Free.one P).congr r (show (D n ⟨1+K*x,y⟩ B).norm ≡ 1 [ZMOD M] by
    simpa using (e.of_dvd km).norm)
  refine ⟨x,l,u,?_,e,cp.of_mul_left_left⟩
  apply support r fr (B:=B) (x:=1+K*x) (y:=y) (g:=1) (by simp)
  intro p hp _ pd dv
  have d := (cp.of_mul_left_right.of_isCoprime_of_dvd_left pd).of_isCoprime_of_dvd_right dv
  have q := (Nat.isCoprime_iff_coprime.mp d)
  exact hp.not_dvd_one (by rw [← q.gcd_eq_one];simp)

#print axioms disk_step

end ThreeCubesResearch.CubicBalance
