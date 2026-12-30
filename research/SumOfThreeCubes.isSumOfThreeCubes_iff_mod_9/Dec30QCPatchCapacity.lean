import Dec30QCPatchLift

/-! Removing excluded prime factors still leaves a large supply of small matched prime powers. -/
namespace ThreeCubesResearch.QC

namespace Patch
noncomputable section
open Stride DyadicCount FX.Mesh
variable {n D K w c z t : ℤ} {A U V W v N : Vec} {T : ℕ → Vec}
variable {Z X p q d B Q L C G G₀ r g h : ℕ}

variable {Y M : ℕ}
open Finset

theorem card_primes (hd : 0 < d) (small : d ≤ 2^X) : d.primeFactors.card ≤ X := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
  rw [← Finset.prod_const]
  apply le_trans _ ((Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd d)).trans small)
  exact Finset.prod_le_prod' (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)

theorem prime_cap (hp : p.Prime) (hy : 0 < Y) (d : p^h ∣ Nat.lcmUpto Y) :
    p^h ≤ Y := by
  have e := (hp.pow_dvd_iff_le_factorization (Nat.lcmUpto_ne_zero Y)).mp d
  rw [Nat.factorization_lcmUpto _ hp] at e
  exact (Nat.pow_le_pow_right hp.pos e).trans (Nat.pow_log_le_self _ hy.ne')

theorem cap (hy : 0 < Y) (m : M ∣ Nat.lcmUpto Y) : M ≤ Y^M.primeFactors.card := by
  have nz := Nat.pos_of_dvd_of_pos m (Nat.lcmUpto_pos _)
  apply (Nat.prod_primeFactors_pow_factorization nz.ne').le.trans
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod' (fun p hp =>
    prime_cap (Nat.prime_of_mem_primeFactors hp) hy ((Nat.ordProj_dvd M p).trans m))

theorem cost (hd : 0 < d) (small : d ≤ 2^X) (hy : 0 < Y) :
    part d (Nat.lcmUpto Y) ≤ Y^X := by
  have a : (part d (Nat.lcmUpto Y)).primeFactors ⊆ d.primeFactors := by
    intro p hp
    have pr := Nat.prime_of_mem_primeFactors hp
    have w := Nat.dvd_of_mem_primeFactors hp
    exact pr.mem_primeFactors (pr.dvd_of_dvd_pow (w.trans (Nat.gcd_dvd_right _ _))) hd.ne'
  exact (cap hy (part_dvd d (Nat.lcmUpto Y))).trans (Nat.pow_le_pow_right hy
    ((Finset.card_le_card a).trans (card_primes hd small)))

theorem capacity (hd : 0 < d) (small : d ≤ 2^X) (hy : 0 < Y) :
    2^Y ≤ (Y+1)*(free d (Nat.lcmUpto Y)*Y^X) := by
  apply (Chebyshev.two_pow_le_mul_lcmUpto _).trans
  exact Nat.mul_le_mul_left _ ((split_eq d (Nat.lcmUpto Y)).ge.trans
    (Nat.mul_le_mul_left _ (cost hd small hy)))

#print axioms capacity

end
end Patch

end ThreeCubesResearch.QC
