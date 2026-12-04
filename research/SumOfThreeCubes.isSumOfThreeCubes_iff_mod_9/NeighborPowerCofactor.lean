import SquareAvoidAt72

/-! At a fixed level, the factor h−1 accounts for all the prescribed small primes.
The other factor is coprime to any given modulus after choosing the exponent. -/
namespace ThreeCubesResearch.NeighborPowerCofactor
open SumOfThreeCubes

def cofactor (h : ℤ) (N : ℕ) := h-(h-1)^(3*N)

theorem represented (h : ℤ) (N : ℕ) :
    IsSumOfThreeCubes (((h-1)^N*cofactor h N)^6*(72*h)) := by
  simpa [cofactor,←pow_mul,Nat.mul_comm N 3] using SquareAvoidAt72.twist h ((h-1)^N)

theorem prime_support {h : ℤ} {N p : ℕ} (hp : p.Prime)
    (hd : (p:ℤ)∣(h-1)^N*cofactor h N) : ∃ x : ℤ, (p:ℤ)∣h-x^(3*N) := by
  have pp := Nat.prime_iff_prime_int.mp hp
  rcases pp.dvd_mul.mp hd with hv | hv
  · exact ⟨1,by simpa using pp.dvd_of_dvd_pow hv⟩
  · exact ⟨h-1,hv⟩

theorem avoids_small {h : ℤ} {N p : ℕ} (hN : 0<N) (hp : p.Prime) (he : p-1∣3*N) :
    ¬(p:ℤ)∣cofactor h N := by
  let : Fact p.Prime := ⟨hp⟩
  intro hd
  have z := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  change ((h-(h-1)^(3*N):ℤ):ZMod p)=0 at z
  push_cast at z
  by_cases zero : (h:ZMod p)-1=0
  · rw [zero,zero_pow (by omega : 3*N≠0),sub_zero] at z
    exact one_ne_zero (by linear_combination z-zero : (1:ZMod p)=0)
  · obtain ⟨j,hj⟩ := he
    rw [hj,pow_mul,ZMod.pow_card_sub_one_eq_one zero,one_pow] at z
    exact zero z

/-- The exponent N may simultaneously be any prescribed multiple and avoid all
primes of any positive modulus in the varying cofactor. -/
theorem prescribed (h : ℤ) (R M : ℕ) (hR : 0<R) (hM : 0<M) :
    ∃ N : ℕ, 0<N ∧ R∣N ∧ M.Coprime (cofactor h N).natAbs ∧
      IsSumOfThreeCubes (((h-1)^N*cofactor h N)^6*(72*h)) := by
  let N := R*M.factorial
  have hN : 0<N := Nat.mul_pos hR (Nat.factorial_pos _)
  refine ⟨N,hN,dvd_mul_right _ _,?_,represented h N⟩
  apply Nat.coprime_of_dvd
  intro p hp hpm hpc
  have fac : p-1∣M.factorial := Nat.dvd_factorial (by have := hp.two_le; omega)
    (by have := Nat.le_of_dvd hM hpm; omega)
  have dv : p-1∣3*N := fac.trans ((dvd_mul_left _ _).trans (dvd_mul_left _ _))
  exact avoids_small hN hp dv (Int.natAbs_dvd_natAbs.mp (by simpa using hpc))

#print axioms prescribed
end ThreeCubesResearch.NeighborPowerCofactor
