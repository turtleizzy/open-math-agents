import Dec30NXULift

/-! The forbidden sum of two coordinates exists over every ring of p-adic integers. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Tangent

theorem r2 : ∀ r : ZMod 2, r≠0 → r=1 := by decide
theorem f2 : F (1:ZMod 2) 0 1=0 := by decide
theorem d2 : -(3*(1:ZMod 2)^2)≠0 := by decide
theorem f3 : ∀ a : ZMod 3, F a 0 (-a)=0 := by decide
theorem d3 : ∀ a : ZMod 3, a≠0 → a*(2*0+a)≠0 := by decide

variable {p : ℕ} [hp : Fact p.Prime] {u : ℤ}

theorem at_all (h : ¬2∣u) : At p u := by
  by_cases q : p=2
  · subst p
    have a : ((u:ZMod 2)=0 ↔ 2∣u) := by simpa using ZMod.intCast_zmod_eq_zero_iff_dvd u 2
    have n := mt a.mp h
    have t : (u:ZMod 2)=1 := r2 _ n
    apply lift_d (b:=0) (d:=1)
    · rw [t];exact f2
    exact d2
  by_cases i : (u:ZMod p)=0
  · exact dividing q i
  by_cases r : p=3
  · subst p
    apply lift_b (b:=0) (d:=-(u:ZMod 3))
    · exact f3 _
    exact d3 _ i
  have l : 5≤p := by
    have m := hp.out.two_le
    have n : p≠4 := by rintro rfl;exact (by decide : ¬Nat.Prime 4) hp.out
    omega
  obtain ⟨b,d,e,c⟩ := residue l i
  exact c.elim (lift_b e) (lift_d e)

theorem adic (h : ¬2∣u) :
    ∃ x y z : ℤ_[p], x^3+y^3+z^3=target u ∧ x+y=u := by
  obtain ⟨b,d,e⟩ := at_all (p:=p) h
  refine ⟨3*b+2*u,-3*b-u,-3*d,?_,by ring⟩
  unfold target
  push_cast
  exact sub_eq_zero.mp ((transfer (u:ℤ_[p]) b d).trans (by rw [e,mul_zero]))

#check adic
#print axioms adic
end Tangent

end ThreeCubesResearch.NX
