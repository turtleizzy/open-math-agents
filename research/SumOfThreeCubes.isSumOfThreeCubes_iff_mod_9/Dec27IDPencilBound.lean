import Dec27IDPencilEquations
import Dec27IDRadialSmall

/-! The support argument for the Pell divisor in Dec27IDRadialSmall
applies also to the quartic after changing the checks at two and three. -/
namespace ThreeCubesResearch.ID.Pencil

theorem supported {a v : ℤ} (hc : IsCoprime a v) (h : P a v ∣ 72*a^9*v^5) :
    Radial.Smooth (P a v) := by
  intro p hp h₂ h₃ hP
  have pp := Nat.prime_iff_prime_int.mp hp
  have h72 : ¬ (p:ℤ) ∣ 72 := by
    rw [show (72:ℤ)=2^3*3^2 by decide]
    intro hx
    rcases pp.dvd_or_dvd hx with he|he
    · exact h₂ (pp.dvd_of_dvd_pow he)
    · exact h₃ (pp.dvd_of_dvd_pow he)
  have hv : ¬ (p:ℤ) ∣ v := by
    intro he
    have h₁ : (p:ℤ) ∣ (3*a^2*v-2*v^3)*v := dvd_mul_of_dvd_right he _
    have h₄ : (p:ℤ) ∣ 3*a^4 := by
      rw [show 3*a^4=P a v+(3*a^2*v-2*v^3)*v by unfold P;ring]
      exact dvd_add hP h₁
    have ha := pp.dvd_of_dvd_pow ((pp.dvd_or_dvd h₄).resolve_left h₃)
    exact pp.not_isUnit (hc.isUnit_of_dvd' ha he)
  have ha := pp.dvd_of_dvd_pow ((pp.dvd_or_dvd
    ((pp.dvd_or_dvd (hP.trans h)).resolve_right (fun hh => hv (pp.dvd_of_dvd_pow hh)))).resolve_left h72)
  have h₅ : (p:ℤ) ∣ 2*v^4 := by
    rw [show 2*v^4=P a v-(3*a^3-3*a*v^2)*a by unfold P;ring]
    exact dvd_sub hP (dvd_mul_of_dvd_right ha _)
  exact hv (pp.dvd_of_dvd_pow ((pp.dvd_or_dvd h₅).resolve_left h₂))

private theorem two : ∀ m l : ZMod 4,
    3*m^4-3*m^2*l^2+2*l^4=0 → 2*m=0 ∧ 2*l=0 := by decide +kernel

private theorem three : ∀ m l : ZMod 9,
    3*m^4-3*m^2*l^2+2*l^4=0 → 3*m=0 ∧ 3*l=0 := by decide +kernel

variable {m l : ℤ}

theorem not_four (hc : IsCoprime m l) : ¬ (4:ℤ)∣P m l := by
  intro h
  obtain ⟨a,b,hc⟩ := hc
  have e := congrArg (fun z : ℤ => (z:ZMod 4)) hc
  have q := (ZMod.intCast_zmod_eq_zero_iff_dvd (P m l) 4).mpr h
  unfold P at q
  push_cast at e q
  obtain ⟨u,v⟩ := two _ _ q
  exact (by decide : (2:ZMod 4)≠0) (by linear_combination (a:ZMod 4)*u+(b:ZMod 4)*v-2*e)

theorem not_nine (hc : IsCoprime m l) : ¬ (9:ℤ)∣P m l := by
  intro h
  obtain ⟨a,b,hc⟩ := hc
  have e := congrArg (fun z : ℤ => (z:ZMod 9)) hc
  have q := (ZMod.intCast_zmod_eq_zero_iff_dvd (P m l) 9).mpr h
  unfold P at q
  push_cast at e q
  obtain ⟨u,v⟩ := three _ _ q
  exact (by decide : (3:ZMod 9)≠0) (by linear_combination (a:ZMod 9)*u+(b:ZMod 9)*v-3*e)

theorem smooth_bound (hc : IsCoprime m l) (hs : Radial.Smooth (P m l)) : |P m l| ≤ 6 := by
  have dv : (P m l).natAbs∣6 := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p t pr hp
    by_cases ht : t=0
    · simp [ht]
    have hd : (p:ℤ)∣P m l := (Int.natCast_dvd ..).mpr ((dvd_pow_self _ ht).trans hp)
    have h : (p:ℤ)∣2 ∨ (p:ℤ)∣3 := by
      by_contra! bad
      exact hs p pr bad.1 bad.2 hd
    have e : p=2 ∨ p=3 := by
      rcases h with h|h
      · exact .inl ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (by exact_mod_cast h))
      · exact .inr ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp (by exact_mod_cast h))
    by_cases h1 : t=1
    · rcases e with rfl|rfl <;> norm_num [h1]
    have h2 : p^2∣(P m l).natAbs := (pow_dvd_pow p (by omega : 2 ≤ t)).trans hp
    have h2' := (Int.natCast_dvd ..).mpr h2
    rcases e with rfl|rfl
    · exact (not_four hc (by simpa using h2')).elim
    · exact (not_nine hc (by simpa using h2')).elim
  have hb := Nat.le_of_dvd (by decide : 0<6) dv
  rw [abs_le]
  omega


theorem noEquations {r d : ℚ} {b k e : ℤ} (hd : 2 < |d|) (h : Equations r d b k e) :
    False := by
  let a := r.num
  let v := (r.den:ℤ)
  have hv : 0<v := by unfold v;exact_mod_cast r.den_pos
  have ha : (a:ℚ)=r*v := by unfold a v;push_cast;rw [Rat.mul_den_eq_num]
  have hc : IsCoprime a v := r.isCoprime_num_den
  have hs := (abs_le.mp (smooth_bound hc (supported hc (equationsDvd h ha)))).2
  have hP := clearRoot h.root ha
  unfold P at hs hP
  have h₄ : 5*v^4 ≤ 24 := by nlinarith [sq_nonneg (2*a^2-v^2)]
  have hv1 : v=1 := by
    by_contra h'
    have h₂ : 4≤v^2 := by nlinarith [show 2≤v by omega]
    nlinarith [mul_self_le_mul_self (by decide : (0:ℤ)≤4) h₂]
  rw [hv1] at hs hP
  have ha1 : a^2≤1 := by
    by_contra! hh
    have h₂ : 2≤a^2 := by omega
    nlinarith [mul_nonneg (show 0≤a^2-2 by omega) (sq_nonneg a)]
  have ineq : -1≤a ∧ a≤1 := by constructor <;> nlinarith
  obtain ⟨h₁,h₂⟩ := ineq
  rw [lt_abs] at hd
  interval_cases a <;> norm_num at hP <;> rcases hd with hd|hd <;> linarith

#print axioms noEquations
end ThreeCubesResearch.ID.Pencil
