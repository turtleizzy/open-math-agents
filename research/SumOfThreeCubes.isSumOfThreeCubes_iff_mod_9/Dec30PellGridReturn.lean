import Dec30PellGridLucas

/-! Short return times imply divisibility in the integral recurrence. -/
namespace ThreeCubesResearch.PellGrid

open NX.Toric

set_option maxHeartbeats 1600000

variable {n : ℤ} {P : Test}

namespace Seed
variable (s : Seed n P)

theorem un : s.U≠0 := by
  have h := s.norm
  intro x
  rw [x] at h
  have k := s.signs.2.1
  nlinarith only [h,mul_nonneg k.le (sq_nonneg s.V)]

theorem returned {p : ℕ} [Fact p.Prime] {r : ZMod p}
    (hr : r^2=(discr s.u s.v:ZMod p)) (full : (2:ZMod p)*r*s.V≠0)
    (j : ℕ) (w : s.lambda r ^ j=1) : p ∣ (lucas s.U j).natAbs := by
  have a : s.lambda r+s.lambda (-r)=2*(s.U:ZMod p) := by unfold lambda;ring
  have b := s.inverse r hr
  have h := lucas_id a b j
  have t := congrArg (fun v => v^j) b
  simp only [mul_pow,w,one_pow,one_mul] at t
  have c : s.lambda r-s.lambda (-r)=2*r*s.V := by unfold lambda;ring
  rw [w,t,c,sub_self] at h
  have z : (lucas s.U j:ZMod p)=0 := (mul_eq_zero.mp h.symm).resolve_left full
  simpa only [Int.natAbs_natCast] using
    (Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp z))

end Seed

theorem away {x : ℤ} {p : ℕ} (h : x≠0) (u : x.natAbs< p) : (x:ZMod p)≠0 := by
  intro e
  have b := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp e)
  rw [Int.natAbs_natCast] at b
  exact (Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr h) u) b

theorem root_of_one {x : ℤ} {p : ℕ} [hp : Fact p.Prime] (h : 0< x)
    (k : x.natAbs< p) (n : 3< p)
    (z : (p:ZMod (12*x.natAbs))=1) : ∃ r : ZMod p, r^2=x ∧ r≠0 := by
  have c := (ZMod.natCast_eq_natCast_iff p 1 (12*x.natAbs)).mp (by simpa using z)
  have d := c.of_dvd (show 4*x.natAbs ∣ 12*x.natAbs from
    ⟨3,by ring⟩)
  have t : p%(4*x.natAbs)=1 := by
    rw [Nat.ModEq] at d
    rw [d,Nat.mod_eq_of_lt (by omega : 1<4*x.natAbs)]
  have x0 := away h.ne' k
  have r : legendreSym p x=1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.mod_right x
      (hp.out.odd_of_ne_two (by omega)), t, jacobiSym.one_right]
  obtain ⟨u,hu⟩ := (legendreSym.eq_one_iff p x0).mp r
  exact ⟨u,by rw [sq,←hu],by rintro rfl; simp [x0] at hu⟩

#print axioms Seed.returned
#print axioms root_of_one

end ThreeCubesResearch.PellGrid
