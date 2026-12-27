import Dec26CuspPlaces

/-! Completeness of the local conditions for the equation with right side −1. -/
namespace ThreeCubesResearch.CuspIndex
open PairSumFibers

variable {n s v : ℤ}

private theorem lift_minus (D : ℤ) (h : (D:ZMod 9)= -1) :
    ∃ z : ℤ_[3], z^3=D := by
  have hd : 9 ∣ D+1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp (by simp [h])
  have h27 : D%27=8 ∨ D%27=17 ∨ D%27=26 := by omega
  rcases h27 with h8|h17|h26
  · apply three_lift D 2 (by decide)
    norm_num
    omega
  · apply three_lift D 5 (by decide)
    norm_num
    omega
  · apply three_lift D 8 (by decide)
    norm_num
    omega

private theorem lift_sign (D : ℤ) (h : (D:ZMod 9)=1 ∨ (D:ZMod 9)= -1) :
    ∃ z : ℤ_[3], z^3=D := by
  rcases h with h|h
  · obtain ⟨z,hz⟩ := lift_minus (-D) (by simp [h])
    push_cast at hz
    exact ⟨-z,by linear_combination -hz⟩
  exact lift_minus D h

private theorem lift_nine (h : Nine n s) :
    ∃ x z : ℤ_[3], x^3+((s:ℤ_[3])-x)^3+z^3=n := by
  unfold Nine at h
  rw [← or_assoc] at h
  rcases h with h|h
  · obtain ⟨z,hz⟩ := lift_sign (n-s^3) (by push_cast; exact h)
    push_cast at hz
    exact ⟨0,z,by linear_combination hz⟩
  · obtain ⟨z,hz⟩ := lift_sign (n-7*s^3) (by push_cast; exact h)
    push_cast at hz
    exact ⟨-(s:ℤ_[3]),z,by linear_combination hz⟩

private theorem smooth_two : ∀ N d : ZMod 2, d≠0 → ∃ x z : ZMod 2,
    x^3+(d-x)^3+z^3=N ∧ (3*z^2≠0 ∨ 3*d*(2*x-d)≠0) := by decide

theorem sufficient (h : Places n s v) : IntegralAtAll n s v := by
  obtain ⟨hc,hh,hr⟩ := h
  intro p hp
  by_cases hf : ((s^3-4*n:ℤ):ZMod p)=0
  · obtain ⟨k,hk⟩ := at_factor hc hf
    push_cast at hk
    exact ⟨k,0,hk⟩
  apply local_value hc
  push_cast at hf
  by_cases h₃ : p=3
  · subst p
    exact lift_nine hh
  by_cases h₂ : p=2
  · subst p
    have h4 : (4:ZMod 2)=0 := (CharP.cast_eq_zero_iff (ZMod 2) 2 4).mpr (by decide)
    have hs : (s:ZMod 2)≠0 := fun e => hf (by simp [e,h4])
    obtain ⟨x,z,he,der⟩ := smooth_two n s hs
    exact lift_fiber n s x z he der
  have pp := hp.out
  have h5 : 5≤p := by by_contra! bad; interval_cases p <;> norm_num at *
  by_cases hs : (s:ZMod p)=0
  · obtain ⟨z,hz⟩ := hr p pp h5 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hs)
    have hn : z≠0 := by
      intro e
      apply hf
      rw [← hz,e,hs]
      ring
    have h3 : (3:ZMod p)≠0 := fun h =>
      (Nat.not_dvd_of_pos_of_lt (by decide : 0<3) (by omega : 3<p))
        ((CharP.cast_eq_zero_iff (ZMod p) p 3).mp h)
    exact lift_fiber n s 0 z (by simp [hs,hz]) (Or.inl (mul_ne_zero h3 (pow_ne_zero _ hn)))
  obtain ⟨x,z,he,der⟩ := good_reduction h5 n s hs
  exact lift_fiber n s x z he der

theorem local_iff (n s v : ℤ) : IntegralAtAll n s v ↔ Places n s v :=
  ⟨necessary,sufficient⟩

#print axioms local_iff

end ThreeCubesResearch.CuspIndex
