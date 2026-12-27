import Dec27IDDivisor

/-! Recovery of integral cubes, including all parity and 3-adic conditions. -/
namespace ThreeCubesResearch.ID.Divisor

variable {n s z D L : ℤ}

theorem nine (hp : D*L = 27*((Q s z)^3-n*s^3)) (hg : D+L+9*R s z = 0) :
    9 ∣ D := by
  have h : D^2 = -27*((Q s z)^3-n*s^3) - 9*D*R s z := by
    linear_combination D*hg - hp
  obtain ⟨u,hu⟩ := Int.prime_three.dvd_of_dvd_pow (show (3:ℤ) ∣ D^2 from
    ⟨-9*((Q s z)^3-n*s^3) - 3*D*R s z,by linear_combination h⟩)
  rw [hu] at h
  have hu2 : 3 ∣ u^2 := by
    refine ⟨-((Q s z)^3-n*s^3)-u*R s z,?_⟩
    apply mul_left_cancel₀ (show (9:ℤ) ≠ 0 by decide)
    linear_combination h
  obtain ⟨v,hv⟩ := Int.prime_three.dvd_of_dvd_pow hu2
  exact ⟨v,by rw [hu,hv]; ring⟩

theorem recover (hc : IsCoprime s (3*z)) (hd : s^2 ∣ D-P s z) (h9 : 9 ∣ D) :
    ∃ x : ℤ, D = factor s z x := by
  obtain ⟨t,ht⟩ := hd
  have hcop : IsCoprime (3:ℤ) s :=
    (hc.of_isCoprime_of_dvd_right (dvd_mul_right _ _)).symm
  have hv : (9:ℤ) ∣ 3*(s+z)-t := by
    have hh : IsCoprime (9:ℤ) (s^2) := by
      rw [show (9:ℤ)=3^2 by decide]
      exact hcop.pow_right.pow_left
    apply hh.dvd_of_dvd_mul_left
    rw [show s^2*(3*(s+z)-t) = 9*(2*s^2*z-3*s*z^2+3*z^3)-D by
      unfold P Q at ht
      linear_combination ht]
    exact dvd_sub (dvd_mul_right _ _) h9
  obtain ⟨x,hx⟩ := hv
  refine ⟨x,?_⟩
  unfold factor
  linear_combination ht - s^2*hx

theorem point (hs : s ≠ 0) (hc : IsCoprime s (3*z))
    (hp : D*L = 27*((Q s z)^3-n*s^3)) (hd : s^2 ∣ D-P s z)
    (hg : D+L+9*R s z = 0) :
    ∃ x : ℤ, x^3 + (s-x)^3 + z^3 = n ∧ D = factor s z x ∧ L = factor s z (s-x) := by
  obtain ⟨x,hx⟩ := recover hc hd (nine hp hg)
  have hy : L = factor s z (s-x) := by linear_combination hg - hx - sum s z x
  refine ⟨x,?_,hx,hy⟩
  rw [hx,hy,product] at hp
  apply mul_right_cancel₀ (pow_ne_zero 3 hs)
  apply mul_left_cancel₀ (show (27:ℤ) ≠ 0 by decide)
  linear_combination -hp

/-- Any common divisor m of s and n-z³ gives a sufficient window of width
2|s³m|. The choices m=1 and m=s give the cubic and quartic windows. -/
theorem iff_window (hs : s ≠ 0) (hc : IsCoprime s (3*z))
    {m : ℤ} (hm : m ≠ 0) (hms : m ∣ s) (hmz : m ∣ n-z^3) :
    (∃ x : ℤ, x^3 + (s-x)^3 + z^3 = n) ↔
    ∃ D L : ℤ, D*L = 27*((Q s z)^3-n*s^3) ∧ s^2 ∣ D-P s z ∧
      (D+L+9*R s z).natAbs < (s^3*m).natAbs := by
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨factor s z x, factor s z (s-x),?_,residue s z x,?_⟩
    · rw [product,hx]
    · rw [sum,Int.natAbs_zero]
      exact Int.natAbs_pos.mpr (mul_ne_zero (pow_ne_zero 3 hs) hm)
  · rintro ⟨D,L,hp,hd,hb⟩
    have hg := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (gain hc hp hd hms hmz) hb
    obtain ⟨x,hx,-⟩ := point hs hc hp hd hg
    exact ⟨x,hx⟩

theorem iff_cube (hs : s ≠ 0) (hc : IsCoprime s (3*z)) :
    (∃ x : ℤ, x^3 + (s-x)^3 + z^3 = n) ↔
    ∃ D L : ℤ, D*L = 27*((Q s z)^3-n*s^3) ∧ s^2 ∣ D-P s z ∧
      (D+L+9*R s z).natAbs < s.natAbs^3 := by
  simpa only [mul_one,Int.natAbs_pow] using
    iff_window hs hc (show (1:ℤ) ≠ 0 by decide) (one_dvd _) (one_dvd (n-z^3))

#print axioms nine
#print axioms recover
#print axioms point
#print axioms iff_window
#print axioms iff_cube

end ThreeCubesResearch.ID.Divisor
