import Dec30QCHesseQuartic

/-! Sharpening the quartic bound on levels not divisible by eight. -/
namespace ThreeCubesResearch.QC

namespace Hesse

private theorem reduce_two {w f : ℤ} (hw : ¬8∣w) (h : w ∣ 2^9*f) : w ∣ 4*f := by
  have hw' : ∃ d u : ℤ, w = d*u ∧ d∣4 ∧ ¬2∣u := by
    by_cases h₂ : 2∣w
    · obtain ⟨a,rfl⟩ := h₂
      by_cases ha : 2∣a
      · obtain ⟨b,rfl⟩ := ha
        exact ⟨4,b,by ring,dvd_refl _,by omega⟩
      · exact ⟨2,a,rfl,by decide,ha⟩
    · exact ⟨1,w,by ring,one_dvd _,h₂⟩
  obtain ⟨d,u,rfl,hd,hu⟩ := hw'
  have hc : IsCoprime u (2^9) := (Int.prime_two.coprime_iff_not_dvd.mpr hu).symm.pow_right
  exact mul_dvd_mul hd (hc.dvd_of_dvd_mul_left (dvd_of_mul_left_dvd h))

theorem small_quartic {n p q k : ℤ} (he : Level n p q k) (hc : IsCoprime p q)
    (hn : ¬8∣n) (h : Return n p q k) : det n p q k ∣ 12*F n p q k := by
  by_cases hq : 2∣q
  · have hp : IsCoprime (2:ℤ) p := Int.prime_two.coprime_iff_not_dvd.mpr
      (fun hp => Int.prime_two.not_isUnit (hc.isUnit_of_dvd' hp hq))
    have h₁ : IsCoprime (2:ℤ) (3*(p^3+2*p*q*k+n)) := by
      have h₀ : ¬2∣p^3 := Int.prime_two.coprime_iff_not_dvd.mp hp.pow_right
      obtain ⟨a,ha⟩ := hq
      rw [level_eq he,ha]
      ring_nf
      apply Int.prime_two.coprime_iff_not_dvd.mpr
      omega
    have hw : ¬8 ∣ det n p q k := by
      rintro ⟨w,hw⟩
      apply hn
      apply (show IsCoprime 8 (3*(p^3+2*p*q*k+n)) from h₁.pow_left (m:=3)).dvd_of_dvd_mul_left
      obtain ⟨a,ha⟩ := hq
      refine ⟨a^2*k^2*(p^2+3*a*k)-w,?_⟩
      unfold det at hw
      rw [ha] at hw ⊢
      linear_combination -hw
    rw [show 12*F n p q k=4*(3*F n p q k) by ring]
    apply reduce_two hw
    rw [← mul_assoc]
    exact quartic he hc h
  · rw [show 12*F n p q k=4*(3*F n p q k) by ring]
    exact dvd_mul_of_dvd_right (odd_quartic he hc
      (Int.prime_two.coprime_iff_not_dvd.mpr hq) h) _

#print axioms small_quartic

end Hesse

end ThreeCubesResearch.QC
