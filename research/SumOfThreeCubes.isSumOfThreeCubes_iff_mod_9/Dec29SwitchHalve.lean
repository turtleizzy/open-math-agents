import Dec29SwitchGrid

/-! Cancel a short integer from a congruence at a squared prime power. -/
namespace ThreeCubesResearch.Switch

open Stride RootBarrier

variable {B p a : ℕ} {m j r s w : ℤ} {A W : Vec}

theorem halve (hp : p.Prime) (e : B=p^a) (n : r≠0) (b : |r|≤(B:ℤ))
    (h : (↑(B*B:ℕ):ℤ)∣r*w) : (B:ℤ)∣w := by
  have x : r.natAbs≤ B := by rw [←Int.natCast_natAbs] at b;exact_mod_cast b
  have z := Int.natCast_dvd.mp h
  rw [Int.natAbs_mul,←Nat.dvd_gcd_mul_iff_dvd_mul] at z
  apply Int.natCast_dvd.mpr
  have m := Nat.gcd_dvd_left (B*B) r.natAbs
  have e2 : B*B=p^(a+a) := by rw [e,pow_add]
  have d := m.trans (dvd_of_eq e2)
  obtain ⟨i,_,t⟩ := (Nat.dvd_prime_pow hp).mp d
  have l := (Nat.gcd_le_right (B*B) (Int.natAbs_pos.mpr n)).trans x
  rw [t,e] at l
  have v : (B*B).gcd r.natAbs∣B := by
    rw [t,e]
    exact Nat.pow_dvd_pow _ ((Nat.pow_le_pow_iff_right hp.one_lt).mp l)
  exact Nat.dvd_of_mul_dvd_mul_left (show 0< B by rw [e];exact pow_pos hp.pos _)
    (z.trans (mul_dvd_mul_right v _))

theorem Lattice.half (h : Lattice A W (B*B) r s) (hp : p.Prime) (e : B=p^a)
    (nz : r≠0 ∨ s≠0) (b : |r|≤(B:ℤ)) (c : |s|≤(B:ℤ)) (u : m*s=j*r) :
    Lattice A W B m j := by
  obtain ⟨v,k⟩ := h
  rcases nz with n|n
  · apply halve hp e n b
    refine ⟨m*v,?_⟩
    linear_combination m*k+slope A W 1*u
  · apply halve hp e n c
    refine ⟨j*v,?_⟩
    linear_combination j*k+slope A W 2*u

#print axioms halve
#print axioms Lattice.half

end ThreeCubesResearch.Switch
