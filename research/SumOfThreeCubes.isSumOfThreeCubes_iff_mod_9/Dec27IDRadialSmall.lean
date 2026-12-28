import Dec27IDRadialNecessary

/-! A primitive Pell factor supported on two and three divides six. -/
namespace ThreeCubesResearch.ID.Radial

def Smooth (x : ℤ) := ∀ p : ℕ, p.Prime → ¬ (p:ℤ)∣2 → ¬ (p:ℤ)∣3 → ¬ (p:ℤ)∣x

private theorem two : ∀ m l : ZMod 4,
    2*m^2+2*m*l-l^2=0 → 2*m=0 ∧ 2*l=0 := by decide +kernel

private theorem three : ∀ m l : ZMod 9,
    2*m^2+2*m*l-l^2=0 → 3*m=0 ∧ 3*l=0 := by decide +kernel

variable {m l : ℤ}

theorem not_four (hc : IsCoprime m l) : ¬ (4:ℤ)∣D m l := by
  intro h
  obtain ⟨a,b,hc⟩ := hc
  have e := congrArg (fun z : ℤ => (z:ZMod 4)) hc
  have q := (ZMod.intCast_zmod_eq_zero_iff_dvd (D m l) 4).mpr h
  unfold D at q
  push_cast at e q
  obtain ⟨u,v⟩ := two _ _ q
  exact (by decide : (2:ZMod 4)≠0) (by linear_combination (a:ZMod 4)*u+(b:ZMod 4)*v-2*e)

theorem not_nine (hc : IsCoprime m l) : ¬ (9:ℤ)∣D m l := by
  intro h
  obtain ⟨a,b,hc⟩ := hc
  have e := congrArg (fun z : ℤ => (z:ZMod 9)) hc
  have q := (ZMod.intCast_zmod_eq_zero_iff_dvd (D m l) 9).mpr h
  unfold D at q
  push_cast at e q
  obtain ⟨u,v⟩ := three _ _ q
  exact (by decide : (3:ZMod 9)≠0) (by linear_combination (a:ZMod 9)*u+(b:ZMod 9)*v-3*e)

theorem small (hc : IsCoprime m l) (hs : Smooth (D m l)) : |D m l| ≤ 6 := by
  have dv : (D m l).natAbs∣6 := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p t pr hp
    by_cases ht : t=0
    · simp [ht]
    have hd : (p:ℤ)∣D m l := (Int.natCast_dvd ..).mpr ((dvd_pow_self _ ht).trans hp)
    have h : (p:ℤ)∣2 ∨ (p:ℤ)∣3 := by
      by_contra! bad
      exact hs p pr bad.1 bad.2 hd
    have e : p=2 ∨ p=3 := by
      rcases h with h|h
      · exact .inl ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (by exact_mod_cast h))
      · exact .inr ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp (by exact_mod_cast h))
    by_cases h1 : t=1
    · rcases e with rfl|rfl <;> norm_num [h1]
    have h2 : p^2∣(D m l).natAbs := (pow_dvd_pow p (by omega : 2 ≤ t)).trans hp
    have h2' := (Int.natCast_dvd ..).mpr h2
    rcases e with rfl|rfl
    · exact (not_four hc (by simpa using h2')).elim
    · exact (not_nine hc (by simpa using h2')).elim
  have hb := Nat.le_of_dvd (by decide : 0<6) dv
  rw [abs_le]
  omega

#print axioms small

end ThreeCubesResearch.ID.Radial
