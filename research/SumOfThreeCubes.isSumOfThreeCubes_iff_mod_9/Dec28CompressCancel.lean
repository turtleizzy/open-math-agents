import Dec28CompressCRT

/-! Clear the fixed denominator and control common primes outside the modulus. -/
namespace ThreeCubesResearch.Compress

variable {n m a b j c : ℤ}

theorem Row.cancel (h : Row n m a b j) (hm : 108∣m) :
    ∃ c, 6*c=A a b j ∧ value a b j c ≡ n [ZMOD m] := by
  have d : 108*m ∣ 108*n-scaled a b j := by
    apply dvd_trans _ h.eq.dvd
    rw [sq]
    exact mul_dvd_mul_right hm _
  obtain ⟨u,hu⟩ := d
  have v : 108∣A a b j^3 := by
    unfold scaled at hu
    exact ⟨m*u-n+b^3*L a b j,by linear_combination hu⟩
  have h2 := Int.prime_two.dvd_of_dvd_pow (dvd_trans (by decide : (2:ℤ)∣108) v)
  have h3 := Int.prime_three.dvd_of_dvd_pow (dvd_trans (by decide : (3:ℤ)∣108) v)
  obtain ⟨c,hc⟩ : 6∣A a b j := by omega
  rw [normalize hc.symm] at hu
  exact ⟨c,hc.symm,Int.modEq_iff_dvd.mpr ⟨u,by linarith⟩⟩

theorem input_dvd {p : ℤ} (hp : Prime p) : p∣D a b j ↔ p∣a*b*j := by
  unfold D
  simp only [hp.dvd_mul, hp.dvd_pow_iff_dvd (by decide : 3≠0)]

theorem L_one {p : ℤ} (dp : p∣a*b*j) : p∣L a b j-1 := by
  have h : p∣v a b j := by
    rw [v,sq,←mul_assoc]
    exact dvd_mul_of_dvd_left dp _
  simpa only [L,add_sub_cancel_left] using dvd_pow h (by decide : 3≠0)

theorem unmarked {p : ℤ} (hp : Prime p) (h2 : ¬p∣2)
    (he : 6*c=A a b j) (hd : p∣D a b j) (hc : p∣c) (hz : p∣z a b j) :
    p∣a ∧ p∣b := by
  have h := L_one ((input_dvd hp).mp hd)
  have ne : ¬p∣L a b j := by
    intro d
    exact hp.not_isUnit (isUnit_of_dvd_one (by simpa using dvd_sub d h))
  have u : ¬p∣L a b j+1 := by
    intro d
    exact h2 (by
      rw [show (2:ℤ)=L a b j+1-(L a b j-1) by ring]
      exact dvd_sub d h)
  have t : p∣a*L a b j*(L a b j+1) := by
    change p∣A a b j
    rw [←he]
    exact dvd_mul_of_dvd_right hc 6
  exact ⟨(hp.dvd_or_dvd ((hp.dvd_or_dvd t).resolve_right u)).resolve_right ne,
    (hp.dvd_or_dvd hz).resolve_right ne⟩

end ThreeCubesResearch.Compress
