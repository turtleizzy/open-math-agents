import Dec30QCPatchCapacity

/-! A largest divisor below the target inherits the overshoot bound from the individual primes. -/
namespace ThreeCubesResearch.QC

namespace Patch
noncomputable section
open Stride DyadicCount FX.Mesh
variable {n D K w c z t : ℤ} {A U V W v N : Vec} {T : ℕ → Vec}
variable {Z X p q d B Q L C G G₀ r g h : ℕ}

variable {Y M : ℕ}
open Finset

theorem divisor (hy : 0 < Y) (hz : 0 < Z) (hl : 0 < L)
    (lo : Z^100 ≤ L^3*Q) (hi : L^3*Q < M) (m : M ∣ Nat.lcmUpto Y) :
    ∃ G₀, G₀ ∣ M ∧ Normalized G₀ Z Y L Q := by
  have pm := Nat.pos_of_dvd_of_pos m (Nat.lcmUpto_pos _)
  let S := M.divisors.filter fun w => w*Z^100 ≤ L^3*Q
  have mem (w) : w ∈ S ↔ w ∣ M ∧ w*Z^100 ≤ L^3*Q := by
    simp [S,Nat.mem_divisors,pm.ne']
  have nS : S.Nonempty := ⟨1,(mem 1).mpr ⟨one_dvd _,by simpa using lo⟩⟩
  let G₀ := S.max' nS
  obtain ⟨d,v⟩ := (mem G₀).mp (max'_mem S nS)
  have pg := Nat.pos_of_dvd_of_pos d pm
  have u : G₀ < M := (Nat.le_mul_of_pos_right G₀ (pow_pos hz 100)).trans_lt (v.trans_lt hi)
  refine ⟨G₀,d,pg,hz,hl,v,?_⟩
  obtain ⟨w,e⟩ := d
  obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd (show w ≠ 1 by
    intro t; rw [t,mul_one] at e; omega)
  have a : G₀*p ∣ M := by rw [e]; exact Nat.mul_dvd_mul_left G₀ pd
  have b : p ≤ Y := by
    simpa using prime_cap (h:=1) hp hy (by
      rw [pow_one]; exact (dvd_mul_left p G₀).trans (a.trans m))
  have c : G₀ < G₀*p := by simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt pg
  by_contra! k
  apply c.not_ge
  refine le_max' _ _ ((mem _).mpr ⟨a,?_⟩)
  rw [mul_right_comm]
  exact (Nat.mul_le_mul_left _ b).trans k.le

#print axioms divisor

end
end Patch

end ThreeCubesResearch.QC
