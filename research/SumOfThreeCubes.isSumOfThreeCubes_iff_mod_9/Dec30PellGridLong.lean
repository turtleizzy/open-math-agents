import Dec30PellGridReturn

/-! Arbitrarily large split primes with Pell orbit longer than any fixed multiple of the square root. -/
namespace ThreeCubesResearch.PellGrid

open NX.Toric

set_option maxHeartbeats 1600000

variable {n : ℤ} {P : Test}

namespace Seed
variable (s : Seed n P)

def Long (C p : ℕ) : Prop :=
  s.Good p ∧ (n:ZMod p)≠0 ∧ (s.u:ZMod p)≠0 ∧ 3 ∣ p-1 ∧
  ∃ r : ZMod p, r^2=(discr s.u s.v:ZMod p) ∧
    ∀ j : ℕ, j ∣ p-1 → ((s.U:ZMod p)+r*s.V)^j=1 → C^2*p < j^2

theorem long_exists (C D : ℕ) : ∃ p : ℕ, D< p ∧ s.Long C p := by
  let d := discr s.u s.v
  have dp : 0< d := s.signs.2.1
  have u := s.pos
  have i := s.neg
  let T := D + 4 + d.natAbs + s.u.natAbs + s.v.natAbs + (ell s.u s.v).natAbs +
    s.V.natAbs + n.natAbs
  obtain ⟨p,hp,v,e,w⟩ := Sieve.sequence_prime
    (fun j => (lucas s.U j).natAbs) (by omega : 1≤2*s.U.natAbs+1)
    (lucas_size s.un) (by omega : 0<12*d.natAbs) C T
  let : Fact p.Prime := ⟨hp⟩
  unfold T at v
  have small : 3< p := by omega
  have two : (2:ZMod p)≠0 := by simpa using (away (x:=2) (by decide) (by omega : (2:ℤ).natAbs< p))
  have cp : IsCoprime (3:ℤ) (p:ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Nat.coprime_comm,hp.coprime_iff_not_dvd]
    exact Nat.not_dvd_of_pos_of_lt (by decide) small
  have m : 3 ∣ p-1 := by
    have t := (ZMod.natCast_eq_natCast_iff p 1 (12*d.natAbs)).mp (by simpa using e)
    have k := t.of_dvd (show 3 ∣ 12*d.natAbs by exact ⟨4*d.natAbs,by ring⟩)
    exact (Nat.modEq_iff_dvd' (by omega : 1≤ p)).mp k.symm
  obtain ⟨r,g,l⟩ := root_of_one dp (by omega) small e
  have b : (s.V:ZMod p)≠0 := away s.vn (by omega)
  refine ⟨p,by omega,⟨hp,two,cp,away u.ne' (by omega),away s.signs.1.ne' (by omega)⟩,
    away s.nz (by omega),away i.ne (by omega),m,r,g,?_⟩
  exact fun j a z => w j a (s.returned g (mul_ne_zero (mul_ne_zero two l) b) j z)

#print axioms long_exists
end Seed

end ThreeCubesResearch.PellGrid
