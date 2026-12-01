import Mathlib

namespace A373687

/-- These three doubling families cover every argument above the finite certificate. -/
theorem exists_scale {n : ℕ} (hn : 248832 < n) :
    ∃ M a b : ℕ, M = 2^a * 3^b ∧ 3 ≤ a ∧ 2 ≤ b ∧
      4*M^2 < 3*n ∧ 3*n ≤ 8*M^2 := by
  let P := fun j : ℕ => 3*n ≤ 4*(432*2^j)^2
  have hP : ∃ j, P j := by
    refine ⟨3*n, ?_⟩
    have hg := Nat.lt_two_pow_self (n := 3*n)
    dsimp [P]
    nlinarith [Nat.one_le_two_pow (n := 3*n)]
  have hpos : 0 < Nat.find hP := by
    by_contra! h
    have hz : Nat.find hP = 0 := by omega
    have hh := Nat.find_spec hP
    rw [hz] at hh
    dsimp [P] at hh
    omega
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hnext := Nat.find_spec hP
  have hprev := Nat.find_min hP (show j < Nat.find hP by omega)
  rw [hj] at hnext
  simp only [P, pow_succ] at hnext
  dsimp [P] at hprev
  let t := 2^j
  have hlow : 4*(432*t)^2 < 3*n := by simpa [t] using hprev
  have hupp : 3*n ≤ 4*(864*t)^2 := by convert hnext using 1; dsimp [t]; ring
  by_cases ha : 3*n ≤ 8*(432*t)^2
  · exact ⟨432*t,4+j,3,by dsimp [t]; rw [pow_add]; ring,by omega,by decide,hlow,ha⟩
  by_cases hb : 3*n ≤ 8*(576*t)^2
  · exact ⟨576*t,6+j,2,by dsimp [t]; rw [pow_add]; ring,by omega,by decide,by nlinarith,hb⟩
  · exact ⟨648*t,3+j,4,by dsimp [t]; rw [pow_add]; ring,by omega,by decide,by nlinarith,by nlinarith⟩

end A373687
