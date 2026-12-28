import Dec27IDOrbitTransfer
import Dec27IDSplitLimit

/-! The split transfer at the ramified prime. -/
namespace ThreeCubesResearch.ID.Orbit.Transfer

variable {n p q r h k s z : ℤ}

private theorem classes : ∀ a r : ZMod 9, 3*r≠0 →
    7*a^3-r^3=1 ∨ 7*a^3-r^3= -1 ∨ (3*a≠0 ∧ 7*a^3-r^3= -(3*a)) := by
  decide +kernel

private theorem uncube : ∀ n h : ZMod 9, n*h^3=1 ∨ n*h^3= -1 → n=1 ∨ n= -1 := by
  decide +kernel

private theorem mod_three : ∀ x a r b : ZMod 3, x≠0 → a≠0 → r≠0 →
    x*(a*(b^2-1))≠b^2*r^2 := by decide +kernel

private theorem unit_square {b a j : ℤ}
    (ha : ¬(3:ℤ)∣a) (hr : ¬(3:ℤ)∣r) (hh : ¬(3:ℤ)∣h)
    (hs : ¬(3:ℤ)∣s) (he : h*s*(a*(b^2-1)+3*j)=b^2*r^2) : False := by
  have hx : ¬(3:ℤ)∣h*s := fun d => hs ((Int.prime_three.dvd_mul.mp d).resolve_left hh)
  have hz := mod_three _ _ _ (b:ZMod 3)
    ((ZMod.intCast_zmod_eq_zero_iff_dvd (h*s) 3).not.mpr hx)
    ((ZMod.intCast_zmod_eq_zero_iff_dvd a 3).not.mpr ha)
    ((ZMod.intCast_zmod_eq_zero_iff_dvd r 3).not.mpr hr)
  have he' := congrArg (fun i : ℤ => (i:ZMod 3)) he
  push_cast at he' hz
  rw [show (3:ZMod 3)=0 by decide,zero_mul,add_zero] at he'
  exact hz he'

private theorem bad_class {b a : ℤ}
    (ha : ¬(3:ℤ)∣a) (hr : ¬(3:ℤ)∣r)
    (hd : (9:ℤ)∣n*h^3+3*a)
    (hk : k=3*n*h^3+a*(3*b)^2)
    (hs : h*k*s=(3*b)^2*r^2)
    (hu : (3:ℤ)∣s → (9:ℤ)∣n) : False := by
  have hn : ¬(9:ℤ)∣n*h^3 := by omega
  have hh : ¬(3:ℤ)∣h := by
    rintro ⟨t,rfl⟩
    exact hn ⟨3*n*t^3,by ring⟩
  have hs' : ¬(3:ℤ)∣s := fun d => hn (dvd_mul_of_dvd_left (hu d) _)
  obtain ⟨j,hj⟩ := hd
  have hk' : k=9*(a*(b^2-1)+3*j) := by linear_combination hk+3*hj
  exact unit_square (j:=j) (b:=b) ha hr hh hs' (mul_left_cancel₀
    (by decide : (9:ℤ)≠0) (by linear_combination hs-h*s*hk'))

theorem unit_third (hc : p*q*(p+q)-r^3=n*h^3)
    (hk : k=3*n*h^3+(p+q)*(p-q)^2)
    (hs : h*k*s=(p-q)^2*r^2)
    (hu : (3:ℤ)∣s → (9:ℤ)∣n)
    (hd : (3:ℤ)∣p-q) (hr : ¬(3:ℤ)∣r) :
    (9:ℤ)∣n-1 ∨ (9:ℤ)∣n+1 := by
  obtain ⟨b,hb⟩ := hd
  rw [hb] at hk hs
  have he : (9:ℤ)∣n*h^3-(7*(p+q)^3-r^3) := by
    have hp : p=q+3*b := by omega
    subst p
    exact ⟨-(q+3*b+q)*(3*q^2+9*q*b+7*b^2),by linear_combination -hc⟩
  have he' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mpr he
  have hr' := (ZMod.intCast_zmod_eq_zero_iff_dvd (3*r) 9).not.mpr (by omega)
  push_cast at he' hr'
  have co := classes ((p:ZMod 9)+q) r hr'
  rw [←sub_eq_zero.mp he'] at co
  rcases or_assoc.symm.mp co with u|⟨ha,he⟩
  · rcases uncube _ _ u with e|e
    · left
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp
      push_cast
      rw [e,sub_self]
    · right
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp
      push_cast
      rw [e,neg_add_cancel]
  · have ha' : ¬(9:ℤ)∣3*(p+q) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).not.mp
      push_cast
      exact ha
    have he'' : (9:ℤ)∣n*h^3+3*(p+q) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp
      push_cast
      rw [he,neg_add_cancel]
    exact (bad_class (by omega) hr he'' hk hs hu).elim

#print axioms unit_third

end ThreeCubesResearch.ID.Orbit.Transfer
