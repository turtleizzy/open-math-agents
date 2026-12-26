import Dec26UASection

/-! Integral scaling of the first Laurent section. -/

namespace ThreeCubesResearch.UASection

private theorem two {a b r : ℤ} (hab : IsCoprime a b)
    (h : D a b ∣ r * X a b) : 4 ∣ r := by
  by_cases hb : 2 ∣ b
  · have ha : ¬2 ∣ a := fun h' => Int.prime_two.not_isUnit (hab.isUnit_of_dvd' h' hb)
    obtain ⟨c,rfl⟩ := hb
    have hd : (256:ℤ) ∣ D a (2*c) := ⟨216*a^9*c^9, by unfold D; ring⟩
    have he := hd.trans h
    apply Int.prime_two.pow_dvd_of_dvd_mul_right 2
      (show ¬(2:ℤ) ∣ a^18 from fun e => ha (Int.prime_two.dvd_of_dvd_pow e))
    unfold X at he
    ring_nf at he ⊢
    omega
  · have he := (show 4 ∣ D a b from ⟨27*a^9*b^9, by unfold D; ring⟩).trans h
    have hx : ¬2 ∣ X a b := by
      rintro ⟨k,hk⟩
      apply hb
      apply Int.prime_two.dvd_of_dvd_pow (n := 18)
      unfold X at hk
      refine ⟨k - 32*a^18 - 144*a^15*b^3 + 72*a^12*b^6 + 27*a^6*b^12 + 14*b^18, ?_⟩
      linear_combination hk
    exact Int.prime_two.pow_dvd_of_dvd_mul_right 2 hx he

private theorem three {a b r : ℤ} (hab : IsCoprime a b)
    (h : D a b ∣ r * X a b) : 27 ∣ r := by
  have hp : Prime (3:ℤ) := by norm_num
  by_cases ha : 3 ∣ a
  · have hb : ¬3 ∣ b := fun h' => hp.not_isUnit (hab.isUnit_of_dvd' ha h')
    obtain ⟨c,rfl⟩ := ha
    have hd : (729:ℤ) ∣ D (3*c) b := ⟨2916*c^9*b^9, by unfold D; ring⟩
    have he := hd.trans h
    apply hp.pow_dvd_of_dvd_mul_right 3
      (show ¬(3:ℤ) ∣ b^18 from fun e => hb (hp.dvd_of_dvd_pow e))
    unfold X at he
    ring_nf at he ⊢
    omega
  · have he := (show 27 ∣ D a b from ⟨4*a^9*b^9, by unfold D; ring⟩).trans h
    have hx : ¬3 ∣ X a b := by
      rintro ⟨k,hk⟩
      apply ha
      apply hp.dvd_of_dvd_pow (n := 18)
      unfold X at hk
      refine ⟨k - 21*a^18 - 96*a^15*b^3 + 48*a^12*b^6 + 18*a^6*b^12 + 9*b^18, ?_⟩
      linear_combination hk
    exact hp.pow_dvd_of_dvd_mul_right 3 hx he

theorem first_coordinate {a b r : ℤ} (hab : IsCoprime a b)
    (h : D a b ∣ r * X a b) : 108 ∣ r := by
  have := two hab h
  have := three hab h
  omega

theorem integral_iff (r : ℤ) :
    (∃ a b : ℤ, a ≠ 0 ∧ b ≠ 0 ∧ IsCoprime a b ∧ D a b ∣ r * X a b ∧
      D a b ∣ r * Y a b ∧ D a b ∣ r * Z a b) ↔ 108 ∣ r := by
  constructor
  · rintro ⟨a,b,_,_,hc,hx,_⟩
    exact first_coordinate hc hx
  · rintro ⟨c,rfl⟩
    have h : D (1:ℤ) 1 ∣ 108*c := by simp [D]
    exact ⟨1,1,one_ne_zero,one_ne_zero,⟨1,0,by norm_num⟩,dvd_mul_of_dvd_left h _,
      dvd_mul_of_dvd_left h _,dvd_mul_of_dvd_left h _⟩

#print axioms first_coordinate
#print axioms integral_iff
end ThreeCubesResearch.UASection
