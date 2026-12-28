import Dec28MarkedHit

/-! Rotation by a cubic argument preserves both coordinates of the prescribed residue. -/
namespace ThreeCubesResearch.CubicBalance

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer

variable {n k C D t Y d β : ℤ} {P M : ℕ} {U : Vec ℤ} {T : Eis}

def rotor (S : Eis) (n v : ℤ) := S*J 1 (3*n*v^3)

theorem rotor_norm (S : Eis) (n v : ℤ) : (rotor S n v).norm=S.norm*normSix n v := by
  rw [rotor,map_mul,norm_J,normSix]
  ring

theorem rotor_sum (S : Eis) (n v : ℤ) : ell (rotor S n v)=ell S+9*n*difference S*v^3 := by
  simp [ell,rotor,J,difference]
  ring

variable {v c m : ℤ} {S : Eis}

theorem rotor_preserves (dv : m∣v) (S : Eis) (n : ℤ) : Rel m (rotor S n v) S := by
  have a := dvd_mul_of_dvd_right (dvd_pow dv (by decide : 3≠0)) (3*n)
  have j : Rel m 1 (J 1 (3*n*v^3)) := by
    constructor <;> apply Int.modEq_iff_dvd.mpr
    · simpa [J] using a
    simpa [J] using dvd_mul_of_dvd_right a 2
  simpa [rotor] using (Rel.refl S).mul j.symm

theorem norm_six_free (dv : m∣v) (n : ℤ) : IsCoprime m (normSix n v) := by
  refine cop_mod (show IsCoprime m 1 from ⟨0,1,by ring⟩) ?_
  rw [Int.modEq_iff_dvd,normSix,add_sub_cancel_left]
  exact dvd_mul_of_dvd_right (dvd_pow dv (by decide)) _

theorem guard_congr (e : c ≡ k [ZMOD m]) (n : ℤ) : rawGuard n c ≡ rawGuard n k [ZMOD m] := by
  have a := (e.pow 4).add (e.mul_left (8*n))
  have b := ((e.pow 3).sub_right n).mul_left 4
  exact a.mul (b.mul ((a.pow 3).add ((b.pow 3).mul_left n)))

theorem full_free (r : Range n P M) (g : Good n P d) : IsCoprime d (4*(M:ℤ)) := by
  have c : IsCoprime d 2 := (g.coprime r).symm.of_isCoprime_of_dvd_right
    ((r.primes Nat.prime_two).mpr (by have := r.seven;omega))
  exact (show IsCoprime d 4 by simpa using c.pow_right (n:=2)).mul_right (g.coprime r).symm

#print axioms rotor_preserves
#print axioms rotor_sum
#print axioms guard_congr

end ThreeCubesResearch.CubicBalance
