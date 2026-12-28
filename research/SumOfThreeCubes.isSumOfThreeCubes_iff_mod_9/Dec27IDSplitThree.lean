import Dec27IDSplitInvariant

/-! The norm on the right of the invariant is a cube times
an integer congruent to the square of the reduced sum modulo nine. -/
namespace ThreeCubesResearch.ID.SplitForm

private theorem units : ∀ a : ZMod 9, 3*a≠0 → a^6=1 := by decide +kernel

variable {A E s z t : ℤ}

theorem sixth (he : ¬(3:ℤ)∣E) : (9:ℤ)∣E^6-1 := by
  have h : ¬ (9:ℤ)∣3*E := by omega
  have h' := (ZMod.intCast_zmod_eq_zero_iff_dvd (3*E) 9).not.mpr h
  push_cast at h'
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp
  push_cast
  rw [units _ h',sub_self]

theorem F_unit (he : ¬(3:ℤ)∣E) : (9:ℤ)∣F A E s z t-s^2 := by
  obtain ⟨r,hr⟩ := sixth he
  let x := A^2*E*(s-3*z)
  refine ⟨s^2*r-2*s*E^3*x+9*x^2+3*A^2*((s+9*t)*A^2+2*s*E^2)^2,?_⟩
  unfold F x
  linear_combination s^2*hr

theorem F_ramified (ha : ¬(3:ℤ)∣A) (he : (3:ℤ)∣E) :
    ∃ m : ℤ, (9:ℤ)∣m-s^2 ∧ F A E s z t=27*m := by
  obtain ⟨r,hr⟩ := sixth ha
  obtain ⟨e,rfl⟩ := he
  let u := s*e^3-A^2*e*(s-3*z)
  let v := t*A^2+2*s*e^2
  refine ⟨27*u^2+A^2*(s*A^2+9*v)^2,
    ⟨3*u^2+s^2*r+2*A^4*s*v+9*A^2*v^2,?_⟩,?_⟩
  · linear_combination s^2*hr
  · unfold F u v
    ring

theorem F_split {A E s z t : ℤ} (he : E≠0) : ∃ m q : ℤ, (9:ℤ)∣m-s^2 ∧ q≠0 ∧ F A E s z t=q^3*m := by
  by_cases h : (3:ℤ)∣E
  · by_cases a : (3:ℤ)∣A
    · obtain ⟨e,rfl⟩ := h
      obtain ⟨b,rfl⟩ := a
      obtain ⟨m,q,hm,hq,hh⟩ :=
        F_split (s:=s) (z:=z) (t:=t) (A:=b) (E:=e) (by omega)
      refine ⟨m,9*q,hm,mul_ne_zero (by decide) hq,?_⟩
      unfold F at hh ⊢
      linear_combination 729*hh
    obtain ⟨m,hm,hf⟩ := F_ramified (s:=s) (z:=z) (t:=t) a h
    exact ⟨m,3,hm,by decide,by norm_num;exact hf⟩
  exact ⟨F A E s z t,1,F_unit h,by decide,by ring⟩
termination_by E.natAbs
decreasing_by omega

#print axioms F_unit
#print axioms F_ramified
#print axioms F_split

end ThreeCubesResearch.ID.SplitForm
