import Residual646Family
import ResidualPadic

/-! The member with a=19189 has simultaneous points over every p-adic
integer ring, although the cubic-unit obstruction rules out integer points. -/

namespace ThreeCubesResearch.Residual646LocalFamily

open ResidualPadic

private theorem common {p : ℕ} [Fact p.Prime] (u : ℤ)
    (value : 185940259165*(u:ZMod p)^3-3=0) (slope : 3*185940259165*(u:ZMod p)^2≠0) :
    ∃ z v : ℤ_[p], z^3+7065729848270*v^3=114 := by
  obtain ⟨v,h⟩ := simple (p:=p) 185940259165 (-3) u (by push_cast;linear_combination value)
    (by simpa using slope)
  exact ⟨0,v,by push_cast at h;linear_combination 38*h⟩

private theorem small2 : 185940259165*((1:ℤ):ZMod 2)^3-3=0 ∧ 3*185940259165*((1:ℤ):ZMod 2)^2≠0 := by decide +kernel
private theorem small19 : 185940259165*((4:ℤ):ZMod 19)^3-3=0 ∧ 3*185940259165*((4:ℤ):ZMod 19)^2≠0 := by decide +kernel
private theorem small5 : Smooth 7065729848270 114 5 := ⟨4,0,by decide +kernel⟩
private theorem small7 : Smooth 7065729848270 114 7 := ⟨0,1,by decide +kernel⟩

theorem padic (p : ℕ) [Fact p.Prime] : ∃ z u : ℤ_[p], z^3+7065729848270*u^3=114 := by
  by_cases p2 : p=2
  · subst p; exact common (p:=2) 1 small2.1 small2.2
  by_cases p19 : p=19
  · subst p; exact common (p:=19) 4 small19.1 small19.2
  by_cases p3 : p=3
  · subst p
    obtain ⟨z,hz⟩ := PairSumFibers.three_lift 7065729848384 2 (by decide) (by decide)
    exact ⟨z,-1,by push_cast at hz; linear_combination hz⟩
  apply lift (m:=7065729848270) (n:=114)
  by_cases p5 : p=5
  · subst p;exact small5
  by_cases p7 : p=7
  · subst p;exact small7
  have hp : p.Prime := Fact.out
  have big : 11≤p := by
    by_contra! small
    interval_cases p <;> contradiction
  have two := prime_ne_zero (by decide : Nat.Prime 2) p2
  have three := prime_ne_zero (by decide : Nat.Prime 3) p3
  have nt := prime_ne_zero (by decide : Nat.Prime 19) p19
  have target : (114:ZMod p)≠0 := by
    rw [show (114:ZMod p)=2*3*19 by norm_num]
    exact mul_ne_zero (mul_ne_zero two three) nt
  by_cases non : (7065729848270:ZMod p)≠0
  · exact regular big (by simpa using non) (by simpa using target)
  have m0 : (7065729848270:ZMod p)=0 := not_ne_iff.mp non
  have d : (185940259165:ZMod p)=0 := by
    rw [show (7065729848270:ZMod p)=2*19*185940259165 by norm_num] at m0
    exact (mul_eq_zero.mp m0).resolve_left (mul_ne_zero two nt)
  have eq : (155422009554:ZMod p)^3=114 := by
    calc
      (155422009554:ZMod p)^3 = (114:ZMod p)+185940259165*20191292856267046086990 := by norm_num
      _ = (114:ZMod p) := by rw [d];ring
  have z0 : (155422009554:ZMod p)≠0 := by
    intro bad
    apply target
    simpa [bad] using eq.symm
  exact ⟨155422009554,0,by push_cast;simpa using eq,
    Or.inl (mul_ne_zero three (pow_ne_zero _ z0))⟩

/-- At every prime a single p-adic quadruple satisfies both equations for
the rationally fixed cofactor, while the binomial prevents an integer quadruple. -/
theorem joined_local_global :
    (∀ (p : ℕ) [Fact p.Prime], ∃ x y z u : ℤ_[p],
      x^3+y^3+z^3=114 ∧ x^3+y^3=7065729848270*u^3) ∧
    (¬∃ x y z u : ℤ, x^3+y^3+z^3=114 ∧ x^3+y^3=7065729848270*u^3) := by
  constructor
  · intro p _
    obtain ⟨z,u,h⟩ := padic p
    exact ⟨19189*u,u,z,u,by linear_combination h,by ring⟩
  · rintro ⟨x,y,z,u,h,e⟩
    exact Residual646Family.example_binomial z u (by linear_combination h-e)

end ThreeCubesResearch.Residual646LocalFamily
