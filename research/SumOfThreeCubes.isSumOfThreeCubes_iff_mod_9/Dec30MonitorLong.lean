import Dec30MonitorSequence

/-! Every fixed Pell seed has long periods at all sufficiently late members of the universal sequence. -/
namespace ThreeCubesResearch.Monitor

open Finset PellGrid CubeDetect NX.Toric
open scoped Classical

set_option maxHeartbeats 1800000

variable {p B j : ℕ} {n m : ℤ} {P : Test}

open PellGrid.Seed

variable {f : ℕ → ℕ} {s : Seed n P} {S : Finset ℕ}

def bound (s : Seed n P) :=
  4 + 12*(discr s.u s.v).natAbs + s.u.natAbs + s.v.natAbs +
    (ell s.u s.v).natAbs + s.U.natAbs + s.V.natAbs + n.natAbs

theorem Strong.long (h : Strong B p) (a : bound s ≤ B) :
    s.Long (3000*B.factorial) p := by
  let d := discr s.u s.v
  have dp : 0< d := s.signs.2.1
  have u := s.pos
  have i := s.neg
  obtain ⟨hp,v,e',m,w'⟩ := h
  unfold bound at a
  have e := e' (12*d.natAbs) (by omega) (by unfold d;omega)
  have w := w' s.U s.un (by omega)
  unfold d at dp e
  let : Fact p.Prime := ⟨hp⟩
  have small : 3< p := by omega
  have two : (2:ZMod p)≠0 := by simpa using (away (x:=2) (by decide) (by omega : (2:ℤ).natAbs< p))
  have cp : IsCoprime (3:ℤ) (p:ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Nat.coprime_comm,hp.coprime_iff_not_dvd]
    exact Nat.not_dvd_of_pos_of_lt (by decide) small
  obtain ⟨r,g,l⟩ := root_of_one dp (by omega) small e
  have b : (s.V:ZMod p)≠0 := away s.vn (by omega)
  refine ⟨⟨hp,two,cp,away u.ne' (by omega),away s.signs.1.ne' (by omega)⟩,
    away s.nz (by omega),away i.ne (by omega),m,r,g,?_⟩
  exact fun j a z => w j a (s.returned g (mul_ne_zero (mul_ne_zero two l) b) j z)

theorem Universal.long (a : Universal f) (h : bound s ≤ j) :
    s.Long (3000*(f j).factorial) (f (j+1)) :=
  (a.step _).long (h.trans (a.mono.id_le _))

#print axioms Universal.long

end ThreeCubesResearch.Monitor
